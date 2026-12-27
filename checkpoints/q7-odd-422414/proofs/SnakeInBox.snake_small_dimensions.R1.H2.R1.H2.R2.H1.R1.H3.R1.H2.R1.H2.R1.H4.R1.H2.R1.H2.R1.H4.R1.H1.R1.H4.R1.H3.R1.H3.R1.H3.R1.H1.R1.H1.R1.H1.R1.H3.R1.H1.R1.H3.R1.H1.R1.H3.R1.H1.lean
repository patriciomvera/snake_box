import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12483584058) (lf 90119) (lf 90119)) (lf 15637749897) (lf 15906480269) (lf 8389566517)) (node (node (lf 3154239499) (lf 126457662455886) (lf 3154239499) (lf 3154239499)) (lf 62125695688721) (lf 48934106587207) (lf 3326217)) (node (lf 47832446984199) (lf 66524279136309) (lf 6510338135) (lf 3293509)) (node (lf 88521223381137) (lf 125358554317000) (lf 1925227) (lf 3375485))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 114363102445710) (lf 66528306077785)) (node (node (lf 927820697673220230) (lf 128657893703776) (lf 927820697673220230) (lf 927820697673220230)) (lf 1466419) (lf 53332287348809) (lf 3178789)) (node (lf 1946378259) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 368681) (lf 1035945575865450695) (lf 68726792478797) (lf 10939924496))) (node (node (node (lf 110512261243017) (lf 113261912113206) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 123709085573321) (lf 208915800236140)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 837768498751226002) (lf 136903762043081) (lf 3457327)) (node (lf 12684894365) (lf 846779546229620890) (lf 1612345848116068390) (lf 3260777)) (node (lf 30239724199943) (lf 15638143177) (lf 8855504637150434525356) (lf 10939990040))) (node (node (node (lf 11476885643) (lf 126456320278586) (lf 11476885643) (lf 11476885643)) (lf 97318524510351) (lf 5704933395) (lf 1056881)) (node (lf 117108257235091) (lf 31339772796967) (lf 14094516378) (lf 3440955)) (node (lf 1318945) (lf 175930450772000) (lf 66527500754985) (lf 3359091)) (node (lf 8486322021408760414342) (lf 129206509461643) (lf 132506990739664) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 43435743043599) (lf 139104933028021)) (node (node (lf 5301723143) (lf 138552290541646) (lf 5301723143) (lf 5301723143)) (lf 7583703081) (lf 47834326425623) (lf 3457297)) (node (lf 100615582834823) (lf 66524279136281) (lf 778327) (lf 3244363)) (node (lf 88521156264080) (lf 56630687948871) (lf 1630361895557480490) (lf 3473789))) (node (node (node (lf 11208351879) (lf 113261375242286) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 53331750412361) (lf 13872528070710125199416)) (node (node (lf 82209907429036952849072140) (lf 15435874405) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3557187603) (lf 66526426882073) (lf 3309861)) (node (lf 3959644171) (lf 172627285393450) (lf 860261) (lf 3375457)) (node (lf 1482915) (lf 1035945575865442438) (lf 68727060930605) (lf 9664225296))) (node (node (node (lf 1006739467) (lf 15369420854) (lf 1006739467) (lf 1006739467)) (lf 15906349229) (lf 123709085573265) (lf 16980484285)) (node (node (lf 10134659219) (lf 138554169589866) (lf 10134659219) (lf 10134659219)) (lf 3825639445) (lf 123709622493337) (lf 3277107)) (node (lf 2214813719) (lf 103916399599773) (lf 15638257863) (lf 3391851)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 62129722695761) (lf 113259898847256))) (node (node (node (lf 9887797121271134789642) (lf 138550948364346) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 792729753094504590) (lf 118211795902611) (lf 3195139)) (node (lf 1237015) (lf 1396146674501828646) (lf 1843357) (lf 3350935)) (node (lf 6509830173) (lf 614467) (lf 108807751488355205353373736) (lf 3178869)) (node (lf 7046766631) (lf 7315497035) (lf 1085497268139327664) (lf 10469810204)))) (node (node (node (node (lf 89070240874630) (lf 15436374118) (lf 89070240874630) (lf 89070240874630)) (lf 58827831861259) (lf 12322848423038629232654) (lf 2040039)) (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849709) (lf 12617996332616565440534) (lf 3391773)) (node (lf 88520954929289) (lf 8120639513) (lf 12987084341976450662432) (lf 3457359)) (node (lf 319523) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 3408255))) (node (node (node (lf 13356032135) (lf 15369355310) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 62128917192781) (lf 16712016089)) (node (node (lf 7674566190327676371080) (lf 16107044965) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3959840787) (lf 53332287234073) (lf 3309863)) (node (lf 102814874558603) (lf 103916399648939) (lf 1908965) (lf 3539297)) (node (lf 1482925) (lf 5973352521) (lf 132507057873101) (lf 9664503824))) (node (node (node (lf 2885902347) (lf 136351656640566) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 132505178579089) (lf 8658067577)) (node (lf 12013723795) (lf 12148170901) (lf 136904298930329) (lf 3408183)) (node (lf 1812127759) (lf 851282596235411612) (lf 15504007335) (lf 3178861)) (node (lf 96218610196615) (lf 12175328511995280900106) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 918828892453707914) (lf 15435874371) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 1744981) (lf 3326211)) (node (lf 5838675991) (lf 12416639155) (lf 1679517) (lf 3473729)) (node (lf 270353) (lf 696397) (lf 128108608430249) (lf 3252619)) (node (lf 11879653543) (lf 7315496973) (lf 203417436569650) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 113813078204559) (lf 1892535)) (node (node (lf 113811198713999) (lf 138552827412566) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 14430134423) (lf 3440927)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 15101272225) (lf 3277139)) (node (lf 1368227) (lf 118210990497927) (lf 1941613) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 136351119769646) (lf 92919001325703) (lf 92919001325703)) (lf 3288702989) (lf 101553901283135817486237712) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 16912449637) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816485367955) (lf 119311441764505) (lf 3309867)) (node (lf 12550627467) (lf 846779546229620890) (lf 57731273482279) (lf 3424615)) (node (lf 1368103) (lf 13490512009) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 13624254603) (lf 117660227125306) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417102) (lf 132506252353681) (lf 8658034801)) (node (lf 14161436819) (lf 16443187381) (lf 1728715) (lf 3522871)) (node (lf 1288081172622163990) (lf 8657510433) (lf 66528037642343) (lf 3375473)) (node (lf 127005875364007) (lf 13758980235) (lf 132507057856721) (lf 138548666662936))) (node (node (node (lf 1140973575) (lf 117661569302606) (lf 1140973575) (lf 1140973575)) (lf 26941189333009) (lf 1777877) (lf 3482023)) (node (lf 47832446984211) (lf 12282290327) (lf 16980385997) (lf 3178821)) (node (lf 2214830097) (lf 1876169) (lf 136904835670185) (lf 3449251)) (node (lf 12416589993) (lf 13758980237) (lf 8389599349) (lf 11678277678))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825064995) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 1695823) (lf 66528305913909)) (node (node (lf 5301723147) (lf 128656685744206) (lf 5301723147) (lf 5301723147)) (lf 3288702993) (lf 48934106587159) (lf 3178765)) (node (lf 84023517546404981246148614) (lf 3825655849) (lf 6510338127) (lf 3342661)) (node (lf 123705863938201) (lf 1630279) (lf 1630362445917470794) (lf 3391869))) (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (lf 129205167055019) (lf 113813011087502) (lf 66528305946681)) (node (node (lf 927837190347636870) (lf 131956428636256) (lf 927837190347636870) (lf 927837190347636870)) (lf 32439284441139) (lf 66526963769431) (lf 3195173)) (node (lf 1946378251) (lf 1116994424494424216) (lf 126459139874978) (lf 3490135)) (node (lf 10773348927599370633250) (lf 963883583378350214) (lf 68726792478765) (lf 95667175669776))) (node (node (node (lf 756688309946753158) (lf 117659958689846) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 132505178595529) (lf 16980549869)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 119311441666201) (lf 3522863)) (node (lf 12684861589) (lf 102816283967642) (lf 1612345298024710182) (lf 3309929)) (node (lf 56628540203047) (lf 14564270217) (lf 9298226494919463764140) (lf 95667712540696))) (node (node (node (lf 13624369291) (lf 128655343566906) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 5839151123) (lf 1056865)) (node (lf 99516339658901) (lf 31339772796951) (lf 1843413) (lf 3473723)) (node (lf 2214830105) (lf 1441222253261226016) (lf 66528037642313) (lf 3391859)) (node (lf 1384489) (lf 15772246155) (lf 132506990739632) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 15033172003) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 12322848423588720623686) (lf 139104664330421)) (node (node (lf 43433863536647) (lf 123159664394326) (lf 43433863536647) (lf 43433863536647)) (lf 7583703057) (lf 12617996333166656897094) (lf 3211543)) (node (lf 118207768879239) (lf 3825639449) (lf 778319) (lf 3293515)) (node (lf 1008894837687255184) (lf 47834057990151) (lf 130307900137643) (lf 3539325))) (node (node (node (lf 13355835527) (lf 117659421818926) (lf 13355835527) (lf 13355835527)) (lf 8633913991695816810658) (lf 62128917192783) (lf 13872528070710125068344)) (node (node (lf 88520417992841) (lf 15436914790) (lf 88520417992841) (lf 88520417992841)) (lf 32439284424723) (lf 66526963769429) (lf 3326245)) (node (lf 10404224881745549475850) (lf 172627285393434) (lf 893029) (lf 3408225)) (node (lf 1417385) (lf 1646665) (lf 110016382146554406048989228) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 132505178595473) (lf 139104597409980)) (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 7852204085) (lf 136903762026649) (lf 3309875)) (node (lf 2214813711) (lf 139100906021037) (lf 15638257831) (lf 3441003)) (node (lf 88859811084653856798556166) (lf 58829174317131) (lf 62129722695729) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 13825065027) (lf 86321394720907) (lf 86321394720907)) (lf 96768768688270) (lf 14295916691) (lf 3227907)) (node (lf 1677910035) (lf 1396146674501828630) (lf 2072789) (lf 3375425)) (node (lf 2214797329) (lf 680003) (lf 136905372803303) (lf 3195253)) (node (lf 3825606697) (lf 5167996941) (lf 7852548147) (lf 15369207836)))) (node (node (node (node (lf 1105927) (lf 15704342563) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 114912858300615) (lf 2040023)) (node (node (lf 113809185431691) (lf 128657222615126) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 14564384979) (lf 3490077)) (node (lf 6789122479188201341064) (lf 94300641405253634983526424) (lf 12987084341976450596896) (lf 3490127)) (node (lf 352291) (lf 118211393167559) (lf 129758144315562) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 126455514972206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 53331750395921) (lf 16712016057)) (node (node (lf 7674638247921714299016) (lf 16108003440) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92484965266054652776169490) (lf 66526963769369) (lf 3162411)) (node (lf 10537361547) (lf 103916399648923) (lf 1941733) (lf 3162467)) (node (lf 1876141) (lf 14027399367) (lf 132507057873069) (lf 15369109520))) (node (node (node (lf 5033385995) (lf 138550679928886) (lf 5033385995) (lf 5033385995)) (lf 26941189316623) (lf 132506252353737) (lf 8658067569)) (node (lf 14161207443) (lf 16443154611) (lf 136903761928345) (lf 3424567)) (node (lf 6375563287) (lf 1135011022027194524) (lf 15503777959) (lf 3244397)) (node (lf 127005338443943) (lf 13893214411) (lf 13577380161132188991536) (lf 128653061865496))) (node (node (node (lf 918828892453732493) (lf 15704342595) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288719405) (lf 7852433491) (lf 3350935)) (node (lf 47832447000599) (lf 12416639143) (lf 2072733) (lf 3506497)) (node (lf 6509830161) (lf 11953940565911115726914) (lf 136905372803273) (lf 3375481)) (node (lf 12416524455) (lf 14027432139) (lf 203417436438578) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 16643981347) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 114363102478534) (lf 1761463)) (node (node (lf 113811198697611) (lf 15033213024) (lf 113811198697611) (lf 113811198697611)) (lf 132503030800529) (lf 972895731106496662) (lf 3473695)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 123709555343520) (lf 3293523)) (node (lf 1400995) (lf 127008023109831) (lf 68727060930667) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 138550143057966) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 123709085573325) (lf 1711438235534524524)) (node (node (lf 1204243) (lf 16913309820) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 123709622509769) (lf 3359023)) (node (lf 837755303000948874) (lf 103366643826858) (lf 56631493189671) (lf 3457383)) (node (lf 30239724216359) (lf 14564335817) (lf 139104396091565) (lf 136349106503696))) (node (node (node (lf 10403045515) (lf 123157785346106) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 8265082710607389065360) (lf 8658034785)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 1728667) (lf 3211577)) (node (lf 1288081172622163982) (lf 175925618933792) (lf 62129454243913) (lf 3408241)) (node (lf 127005338427527) (lf 129206375243915) (lf 132507057856689) (lf 10940022812))) (node (node (node (lf 3154255887) (lf 123159127523406) (lf 3154255887) (lf 3154255887)) (lf 62125695688745) (lf 2007253) (lf 3514795)) (node (lf 3691175943) (lf 828762948696850582) (lf 15101173917) (lf 3195205)) (node (lf 6509830173) (lf 1745101) (lf 9150666052579048063144) (lf 3539321)) (node (lf 11879653513) (lf 1712333) (lf 8121131093) (lf 12214255651))))) (node (node (node (node (node (lf 1138823) (lf 13825761358) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 44535523139599) (lf 112434676557187076642734132)) (node (node (lf 43433863536651) (lf 131955220676686) (lf 43433863536651) (lf 43433863536651)) (lf 7583703085) (lf 48934106488855) (lf 3244303)) (node (lf 100615582834835) (lf 3825655833) (lf 794719) (lf 3211591)) (node (lf 123705863938193) (lf 56630151028807) (lf 1630362445917470762) (lf 3416479))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (lf 129204361715851) (lf 1712209) (lf 66527500640313)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 3691421747) (lf 53332287348761) (lf 3227941)) (node (lf 3959660571) (lf 1531963) (lf 128658163130530) (lf 3539287)) (node (lf 1384611) (lf 1035941177416278150) (lf 59930564993069) (lf 100065222246416))) (node (node (node (lf 900812294115631238) (lf 123157516910646) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686285) (lf 114912858284177) (lf 139104664527037)) (node (node (lf 5570256915) (lf 131957099724906) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 136903762043033) (lf 3211569)) (node (lf 12684861581) (lf 103916399665309) (lf 15638257891) (lf 3342697)) (node (lf 56628003266567) (lf 15638012041) (lf 9298240007367613317292) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 12470386349580669698066) (lf 3162371)) (node (lf 117108525703317) (lf 31339772698647) (lf 1843405) (lf 3506491)) (node (lf 2214830097) (lf 1441222253261226016) (lf 66528037642281) (lf 3424627)) (node (lf 3288670247) (lf 1053955576194228362) (lf 132506990543024) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 12322848423588720623630) (lf 1117027413064843444)) (node (node (lf 5301985295) (lf 14362124374) (lf 5301985295) (lf 5301985295)) (lf 91882494582086001678942224) (lf 12617996333166656897046) (lf 3244315)) (node (lf 118209782161559) (lf 8120639541) (lf 1843297) (lf 3342667)) (node (lf 123156108116120) (lf 56630151012359) (lf 129758144512202) (lf 3359103))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (lf 8633859947400709554314) (lf 53331750412305) (lf 13872528070709319761976)) (node (node (lf 97317584773263) (lf 15704342629) (lf 97317584773263) (lf 97317584773263)) (lf 3959873587) (lf 53332287332377) (lf 3162407)) (node (lf 102814874558611) (lf 172627285327898) (lf 958565) (lf 3490145)) (node (lf 1482921) (lf 5973286983) (lf 110016824881924623227781164) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 128655075131446) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 132506252353741) (lf 1056863)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (lf 12416622771) (lf 136904298930377) (lf 3326259)) (node (lf 2214780943) (lf 139100906021021) (lf 128108608413863) (lf 3457387)) (node (lf 88859811120682653817520134) (lf 58829174300683) (lf 62129722499121) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 96768768655502) (lf 14430134419) (lf 3260675)) (node (lf 1677910023) (lf 1396146674501730326) (lf 1745053) (lf 3408193)) (node (lf 270361) (lf 811075) (lf 132506789404873) (lf 3277173)) (node (lf 7046832169) (lf 7315529805) (lf 6644457523) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 15704809578) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 114912858300559) (lf 2039991)) (node (node (lf 96216999387271) (lf 131955757547606) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 14564384967) (lf 3359007)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 106390194929471083827036192) (lf 3260753)) (node (lf 417827) (lf 127007486189767) (lf 1062978719843958954) (lf 3473791))) (node (node (node (lf 9740205152083657170950) (lf 128654538260526) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3020251149) (lf 53331750363153) (lf 136905641238745)) (node (node (lf 7674638256168252850316) (lf 16643981413) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816619602099) (lf 123709622509781) (lf 3244331)) (node (lf 12550643867) (lf 103916399583387) (lf 2007269) (lf 3309923)) (node (lf 1876149) (lf 14564270279) (lf 139104127639757) (lf 126453501706256))) (node (node (node (lf 5033517067) (lf 12482797626) (lf 5033517067) (lf 5033517067)) (lf 25841409253391) (lf 123709085524113) (lf 8658067553)) (node (lf 12013756563) (lf 12685090997) (lf 9150593986187843240136) (lf 3473719)) (node (lf 6375563279) (lf 3825606689) (lf 1044962122311188646) (lf 3342701)) (node (lf 100616656707719) (lf 129206509478091) (lf 13577380161132188794928) (lf 131951596797976))) (node (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 5973385237) (lf 3416479)) (node (lf 3691175955) (lf 100617327796375) (lf 16980386005) (lf 3522881)) (node (lf 794657) (lf 1679561) (lf 136905372803241) (lf 3408249)) (node (lf 11342766217) (lf 1679563) (lf 203416228479026) (lf 138548935098396)))) (node (node (node (node (lf 4764917767) (lf 16644333688) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 936862535504150670) (lf 136354878636214)) (node (node (lf 113811198697607) (lf 15369764960) (lf 113811198697607) (lf 113811198697607)) (lf 797232803100295312) (lf 1777753) (lf 3490079)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 1859683) (lf 3408215)) (node (lf 1466531) (lf 118211393151111) (lf 62129722712141) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 102266795671606) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 132505178595533) (lf 1711438235534524524)) (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 837769598330101922) (lf 136904298930391) (lf 3408175)) (node (lf 1279039888305635348) (lf 103366643826842) (lf 1612345848116297798) (lf 3178857)) (node (lf 56628003282983) (lf 15638077641) (lf 132507057627309) (lf 138548129792016))) (node (node (node (lf 11476787339) (lf 12483076154) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 1728595) (lf 1056889)) (node (lf 86321931657363) (lf 16443220149) (lf 1663131) (lf 3359035)) (node (lf 1288081172622131214) (lf 175930450837552) (lf 62129454243881) (lf 3457393)) (node (lf 8486322024707362447522) (lf 15772278987) (lf 132507057660081) (lf 95667980976156))) (node (node (node (lf 5301739535) (lf 13825253454) (lf 5301739535) (lf 5301739535)) (lf 3288719377) (lf 1745045) (lf 3547567)) (node (lf 5838659591) (lf 1515577) (lf 16980385949) (lf 3227973)) (node (lf 6509830169) (lf 1876173) (lf 9150634525732254580904) (lf 3187075)) (node (lf 15637815465) (lf 15906513101) (lf 8121131061) (lf 12215148598))))) (node (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 44535523106831) (lf 139104933028053)) (node (node (lf 3154239495) (lf 136353267253326) (lf 3154239495) (lf 3154239495)) (lf 3288670225) (lf 52232641470535) (lf 3375377)) (node (lf 118207768879251) (lf 8120639543) (lf 6376054863) (lf 3342663)) (node (lf 123705863905425) (lf 56630687899719) (lf 1630362445917274154) (lf 3441021))) (node (node (node (lf 10134610055) (lf 11677491246) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 53331750412365) (lf 13872528070710125199448)) (node (node (lf 82209907429028706310520840) (lf 138553498501216) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3959857203) (lf 66526426882121) (lf 3260709)) (node (lf 3959644179) (lf 32439015923739) (lf 827491) (lf 3318163)) (node (lf 1417379) (lf 1035945575462789254) (lf 68727060930637) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 12214640694) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 132506252353743) (lf 16980549821)) (node (node (lf 5570453523) (lf 136355146301546) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 136904298930389) (lf 3162419)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 128108608643239) (lf 3359083)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 7453250302387237781643) (lf 136351925076026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688294) (lf 14430150867) (lf 3187075)) (node (lf 954862087519248530) (lf 30239992635415) (lf 2072801) (lf 3522875)) (node (lf 270365) (lf 581699) (lf 108807456308923179341512744) (lf 3539315)) (node (lf 3825541159) (lf 5436448843) (lf 132506722107568) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 12322848423588720590862) (lf 1135041811574325428)) (node (node (lf 81605370723237347941498886) (lf 15369683030) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524526737) (lf 12617996333166656798742) (lf 3375389)) (node (lf 1253401) (lf 8120639529) (lf 53332287299617) (lf 3359055)) (node (lf 123156108116112) (lf 56630687883271) (lf 129758144512170) (lf 3383707))) (node (node (node (lf 13355901063) (lf 11677769774) (lf 13355901063) (lf 13355901063)) (lf 8633913990596238000266) (lf 62127843434513) (lf 16712114409)) (node (node (lf 6493974569610265067656) (lf 15705350250) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 66526963769417) (lf 3211559)) (node (lf 10537361555) (lf 1414162721943142426) (lf 1876195) (lf 3514795)) (node (lf 1876137) (lf 7047028807) (lf 139104396091627) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 131953610063926) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 123709085556881) (lf 25636634718)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 12685058227) (lf 123709622395033) (lf 3359031)) (node (lf 6375612439) (lf 139100905906333) (lf 15504007367) (lf 3539307)) (node (lf 100617059377319) (lf 12175202411205714526218) (lf 62129454063665) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 96218677297294) (lf 117661972979858) (lf 3293443)) (node (lf 3691192343) (lf 1396146124410372118) (lf 2072781) (lf 3440961)) (node (lf 6509830169) (lf 630857) (lf 132506789404841) (lf 3342709)) (node (lf 7046897705) (lf 5436448781) (lf 203417436569682) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 16107044899) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 114912858267791) (lf 1892567)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 14430134471) (lf 3408159)) (node (lf 7969822190145161576596) (lf 136901614297269) (lf 15101272273) (lf 3162451)) (node (lf 811043) (lf 113812943986823) (lf 129207784521898) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 131953073193006) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 62128917192721) (lf 1121530463204868280)) (node (node (lf 7674638256168252850312) (lf 16644874360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 100617462112403) (lf 136903762043093) (lf 3260715)) (node (lf 12550627475) (lf 102816351084699) (lf 1892455) (lf 3359079)) (node (lf 1026919682631073954) (lf 15638012103) (lf 139104127639725) (lf 128652524994576))) (node (node (node (lf 11476770955) (lf 113262180548666) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417126) (lf 132505178546321) (lf 1056893)) (node (lf 14161240211) (lf 12416622741) (lf 9150562459341049888920) (lf 3506487)) (node (lf 1288047087359016974) (lf 8657510449) (lf 1908841) (lf 3285391)) (node (lf 100617059360903) (lf 15772262603) (lf 13577380161131920359472) (lf 136349643374616))) (node (node (node (lf 1140973579) (lf 16643981379) (lf 1140973579) (lf 1140973579)) (lf 3288719401) (lf 1745107) (lf 3449251)) (node (lf 5838659603) (lf 12282388647) (lf 15101239453) (lf 3547567)) (node (lf 2214830105) (lf 1745097) (lf 132506789159081) (lf 3424633)) (node (lf 15637749927) (lf 15906480331) (lf 2007157) (lf 11677319203)))) (node (node (node (node (lf 4765048839) (lf 16912449571) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 114363102478478) (lf 2039929)) (node (node (lf 783705509597364358) (lf 126458870415456) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961228892078224) (lf 53332287348821) (lf 3522847)) (node (lf 1269787) (lf 136901614182553) (lf 7181492323) (lf 3424599)) (node (lf 1859747) (lf 127007486173319) (lf 62129722712109) (lf 9663963152))) (node (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 114912858316945) (lf 208915800236148)) (node (node (lf 3422740499) (lf 131956831289446) (lf 3422740499) (lf 3422740499)) (lf 819754100241744018) (lf 123709622509721) (lf 3440943)) (node (lf 1279039888305635340) (lf 103366643761306) (lf 1612345848116297766) (lf 3211625)) (node (lf 56628540153895) (lf 14027399305) (lf 9298240007368016167116) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 15369453626) (lf 13624270987) (lf 13624270987)) (lf 97318524510375) (lf 5839167571) (lf 8657969249)) (node (lf 99516071190675) (lf 1499191) (lf 14161633435) (lf 3391803)) (node (lf 1288081172219478030) (lf 175930450837536) (lf 66527500755017) (lf 3482023)) (node (lf 8486285992611741450374) (lf 13893197963) (lf 132506789224625) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 15369617486) (lf 43433863553039) (lf 43433863553039)) (lf 7583703087) (lf 1761367) (lf 3383707)) (node (lf 5838921751) (lf 3825655861) (lf 1135030265628426396) (lf 3260741)) (node (lf 6509830161) (lf 1876181) (lf 9150666052578913616040) (lf 3219847)) (node (lf 15637881001) (lf 1941709) (lf 8389566549) (lf 12482723875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23463d782811059 0x234e145827f0f45 0x235621585030815 0x235e1b3836d0a79) (w 0x23660c881970a7d 0x107a46dc3bb0701 0x1cda46ec4230766 0x1e3c34a47378f1e)) (q (w 0x1afa470c6eb11bf 0x156445248e38ef2 0x1e3c37548e5913e 0x23a6470836091cf) (w 0x1bd2475c05d013d 0x23b61b186f58cfa 0x1bbc3bbc7790eed 0x23be1b186290ddf))) (q (q (w 0xe02478c28b06c5 0x1e3c35d48f38986 0x23de282851491eb 0x156431348f982ea) (w 0x23f646f872891f7 0x23fe33f878d0c9d 0x1e32480c78f0ee5 0x193c39489038f1e)) (q (w 0x1dca483c515120b 0x156447d853d0e6e 0x1b763c786dc9213 0x242e45f84370f69) (w 0x150c486c6790e75 0x240e4818772921f 0x1dcc31449118c9e 0x1aee47386ba9227)))) (q (q (q (w 0x236a480c9010d9d 0x245621083f387e6 0x1e3448bc78f0eb1 0x10fc22283809233) (w 0x246e33e869e887f 0x95a48ec22304dd 0x23d43ac491f8386 0x248e3cb864e9243)) (q (w 0x2496327867d0f31 0x1d7c34d469f8d3e 0xe0c21049278d82 0x245648a84229253) (w 0x1eba495c20d04b1 0x175a496c17502e2 0x1d641b185150c4a 0x1082497c6eb0e52))) (q (q (w 0x1df436349318892 0x24ce18382e88d8f 0xecc1d2843d0701 0x8fc120864a926b) (w 0x24e636e86ea926f 0x19540ba835f0652 0x24f62d785e09277 0x57249fc5af0b19)) (q (w 0x146a4a0c36111c2 0xd3419e4943888e 0x251e4048010928b 0x44a4a4c67f0f01) (w 0x1cbc396494b8632 0x1c424a6c6f30e5b 0x114c28d47118ebe 0x1c4e3978712929f))))) (q (q (q (q (w 0x1a524a8c6770da5 0x1e1437649539292 0x1e1436f49558f06 0x216a4abc6970dbf) (w 0x195c45349598cc6 0x257627988a692b7 0x424afc8210021 0x20040084961901a)) (q (w 0xdcc33987029003 0x11041c049638d56 0x146c27c84f50883 0x1106272844092cb) (w 0xe023c9c7930c9d 0x259426784c909f2 0x249649286d892cb 0x13e627c84f50701))) (q (q (w 0xd8225cc4b911e5 0x19e436048f3929a 0x25a6378825b12cf 0x21e24b5c5091131) (w 0x1b3a4b6c50b0a12 0x2404176496f8f1e 0x240645288450c56 0xbb44b8c96f0dd5)) (q (w 0x25d633d86d692e7 0x1a6438fc7790e3d 0x25e64a8869892ef 0x25d634e897505dd) (w 0x1e523fec7fd0021 0x193c360897b8ebe 0x1b0a4bec25b0d83 0xc1c44b46c38cfa)))) (q (q (q (w 0x13bc1c0497f9086 0x260e15682ee9303 0x211442184a310a1 0x261e3c28782930b) (w 0x229233dc67b0d39 0x1a8a34ec845060e 0x1b6e0d186db0efe 0x6da4c4c4e30701)) (q (w 0xdca404c88f1012 0x14d4325498b8df2 0x20840db498d8a66 0x19cc35548219176) (w 0xb2438186738346 0x1d8c2f942c986e6 0x88c13346ab8cea 0x21144b98364931f))) (q (q (w 0x25ce36f86d086cb 0x1c3a4c8c2ad0655 0x264e394870f8f1e 0x1a6a4cac97902ad) (w 0x15ac44849978e22 0x19444524999912a 0x197c452499b8caa 0x1974452499d8cb2)) (q (w 0x238c369499f8cc6 0x26862b684f891c7 0xb6c23e814301cd 0x268e284882a8287) (w 0x108420d805f013d 0x269e284888e934b 0x26a620d83f50701 0x1e324d5c50b1051)))))) (q (q (q (q (q (w 0x1e36327836111ce 0x221a4d6c5590a81 0x142444b49af8a16 0x22d436d83129363) (w 0x1b6e3fc80108627 0x222a3fcc8050021 0x227a402c5090a0a 0x147c45049b38a0a)) (q (w 0x39a4dbc505136b 0x141444e49b985a2 0x26f6282880c9377 0x26fe04d822104d5) (w 0x249e12d892702b9 0x77a49ac9350bcd 0xef42be41df8332 0x1fb24e0c5e50bc6))) (q (q (w 0x1e5a4e1c861024a 0x1a7c0ae47978e5e 0x228c32d88ca938b 0xf042f3499d933a) (w 0x19e43ae49c78776 0x20ac25188389393 0x14cc1fe85c49397 0x273e3c78746939b)) (q (w 0xe7c21049d18ee6 0x2756106832c93a7 0x193413e896906c5 0xf2422e84e092d3) (w 0x276620985e093af 0x1d92490c9210ba5 0x17c437089db8ef2 0x170a4eec2ad0656)))) (q (q (q (w 0x178c13383fd0482 0x70c451882d0bce 0xba42ab88e50372 0x19d43b986d10c52) (w 0x17c43b087630cfe 0x227c28f889d0c9a 0x229445385f91142 0x278624e849a93bf)) (q (w 0x15e02b805d015d 0x16142e989170e8d 0x16144e88628922f 0x2294326859b11ca) (w 0x1e3e3c7876093c7 0x179c2f183fd0b85 0x1d1a4f2c1af03fe 0xf92473c35f11ce))) (q (q (w 0x18fa4f3c4e107ea 0x19d43c189e98bf2 0x27b60fc829c93d7 0x27be31f895506bd) (w 0x126a4b4c1c312d1 0x13841e984190972 0x1e024f8c46d020e 0x27d62c189f3939e)) (q (w 0x27de3b187850da1 0x27e615685f105d2 0x17c431f89490ec1 0x252632682ad0ec3) (w 0x10824fdc4790935 0x14cc2e149fd884a 0xb3416a833c93ff 0x280e4c387749403))))) (q (q (q (q (w 0x6e40e1826d1059 0x281e375835e940b 0xba2504c9390655 0xab4106825d11c6) (w 0x17d4243854291c7 0x19d433c87630e76 0x121e17486d10daa 0xd0c505c23f0459)) (q (w 0x1745054a0d867a 0x1992505c33d0686 0xc3508a0f8efa 0x81c1078a118346) (w 0x1ebc0b289689427 0x21ec3f38961012e 0x16c2858135026e 0x2034471885b1416))) (q (q (w 0x25a6150824d00ea 0x25a250ac5fb0c55 0x141445049698a0a 0x121c445496992d2) (w 0x14dc4ef851f0c26 0x1afc12d82711142 0x25a417486d30cee 0x10542f3448780ea)) (q (w 0x121e282848692d3 0x1b3c33f87810c7d 0x27c43e680ef05da 0x22942fc864d026e) (w 0x277e285887b0c26 0x216a50bc7850ec5 0x26c4b089df13f2 0x142c2fc887b013a)))) (q (q (q (w 0x1414453882d114a 0x20144dd8613136e 0x11b44f34487890e 0x17c44fb82ea93bf) (w 0x170c2f288a293f3 0x80c130823f13c6 0xab442d833d0686 0x105407789f90542)) (q (w 0x27c427087cd07a6 0x17e445089bb0a6e 0x11b44538613114a 0x21ec04d809d12c2) (w 0x26dc282882d0a16 0x278e24381c3100a 0x47c09b89dd10b5 0x27404d896113c6))) (q (q (w 0x229428585f910f6 0x26dc28288a7105a 0x121c0e188050c26 0x201430b89b2890f) (w 0x9c41b14487890e 0x278e106825c93bb 0x1414422861b1009 0x1f32243c48713f3)) (q (w 0x184c34e4a198612 0x121e24388050c36 0x225a50dc3c30089 0x224250ec8c10c2e) (w 0x287650e86110c26 0xd8250fc307118d 0xbea510c2590d76 0x14142434a238542))))))) (q (q (q (q (q (q (w 0x199c3328002890f 0x199e1d983a68ccb 0x10823adc9870eb5 0x17e42f94a25805e) (w 0x108c333841e944f 0x28a611e822e8ccf 0x20b2515c7850d79 0x27642aa4a2d84de)) (q (w 0x9bc514826c93b3 0x28be15682ea9453 0xd7c375867f0d9e 0x6640cd826e8d9f) (w 0xc1c3eb4a299452 0x24e41964a31860a 0x7760cc81dc9467 0x28d6433820d1071))) (q (q (w 0x18fc4f9c9f30b11 0x28de32683430406 0xf2451b82a10ec1 0x228a3b0c64d09c2) (w 0x1d2c22185830b36 0xf241e986770702 0x17bc21184210eca 0x17e422e849708ce)) (q (w 0x18aa3b2c613114a 0x286624e84b91432 0x55c137807b1059 0x28b251bc0e9005a) (w 0x55c480807b0372 0x12e43e680ef0612 0x193451b849b093a 0x184c452861b108a)))) (q (q (q (w 0x2406285887b073a 0xc2441681c305d9 0x42c01687cd04de 0x1b4c50c849b01d2) (w 0x1a6433f86770ee6 0x1ebc0b289010d2a 0x80c2cd88a30896 0x211432685890b06)) (q (w 0x184c45285f90c36 0xe7421183c90842 0x281234ac50b10f6 0xc240b182ed13ba) (w 0x126c074810b0f9a 0x1bac3b986d11432 0x1d1c3a4867f0cea 0xe7421183d30d2a))) (q (q (w 0x4d409c87e712c2 0x19343b0811f026e 0x22942fc861b108a 0x142c43d87650c26) (w 0x1a561e984228cff 0x17e433f894910b5 0x229c4508845114a 0x26ec309861b090e)) (q (w 0x201430b89b3136e 0x110c1c044878a0a 0xffc20d85c50cff 0x1d1e270849708ce) (w 0x1d8601380cf0021 0x9723b2c2ad065d 0x19f437349018386 0x1b9e3c587650cfb))))) (q (q (q (q (w 0x221a502c613110d 0x70c2a14a19860e 0x67c2978522945b 0x1840318596946f) (w 0x184c2fc88a49473 0x216c373863a9477 0x19341ce8961026e 0x21144538a3b023e)) (q (w 0x165c1018a390c36 0x21ec1ee858d0b32 0x185c2828a370a16 0x27ea373c487100a) (w 0x2734221838108ce 0x108c20d876107fa 0x165c2c682410dce 0x28dc43d8a3907ba))) (q (q (w 0x121c40286170a16 0x1b9e282889d101a 0x165c2c682410e8d 0x1d1e30b8a3707ba) (w 0x1d8621289dd0bcd 0x178c2f283bd08b5 0x2036285887a88b7 0x121c44e86e70e8e)) (q (w 0x17c2cb44878a0a 0x121c40246e780ba 0x1d1e1838362890f 0x228c4e6c5af0b1d) (w 0x96c12e88d10406 0xba436986770d7e 0x19de243882d0386 0x203233cc6790de1)))) (q (q (q (w 0x1b4e1ee86bf8a0a 0x9aa406c03104d9 0x19e43ae49fb8446 0x1d764b982e88cf3) (w 0x1a7251dc5050f99 0xb7c40286130a0a 0x18543098842947b 0x27e651e89f8947f)) (q (w 0x17d251ec6490b19 0x18442914a41855a 0x291630c85229487 0xd8a523c19f0a45) (w 0x13ac4c04a498dd6 0x234449082589497 0x1382468c64d105a 0x44490c13708da))) (q (q (w 0x17404c80970452 0x16d42758380949b 0x291c211858d0726 0x20144dd86bf0c2e) (w 0x2112527c6d3090e 0xcf415085050cee 0x2934008809d0452 0x27e4270846d0c92)) (q (w 0x186c35f89bd00ea 0x293c2cb805d1366 0x26ec523858d0b6e 0x121c36988050c2e) (w 0x228c47288d08cef 0x1d404b809d0a0a 0x165c10186130d7e 0x16342d78599149e)))))) (q (q (q (q (q (w 0x201430b89bb148e 0x42468c4870da6 0xeec24d49f9937a 0xe041c9841b149b) (w 0x11b406784eb14a3 0x16d433b88d113f2 0x291c2cb858d00ba 0x20144dd86bf0c2e)) (q (w 0x19de24386d3149e 0x1b4e0d8860d126d 0x138409b84eb045e 0x162449688e691a3) (w 0x193428288a10d3a 0x26cc4db86130c36 0x239e40286770c2e 0x13ac369822d0132))) (q (q (w 0x121c10188d10792 0x1afc4de89bb0cee 0x2346402846d0c26 0x3bc0b181c306c9) (w 0x211434e87e7105a 0x2e413885050c9a 0x26cc309861b013e 0x126c1e184150c2e)) (q (w 0xe0420c834301a2 0xf4c1a5807109d6 0x28ec24384f3031a 0xcfc35f89bb13e2) (w 0x27e4236813711a2 0x25c41754365900a 0x24b4077893786be 0x26428288450d3a)))) (q (q (q (w 0xd0c51d82a106ca 0x26ec326813713e2 0x234440286130c36 0xbaa1b2c6bf13f2) (w 0x234618480ef132a 0x25c625c81070935 0x58c156812511a1 0x2114452885b0fce)) (q (w 0x238e0e188e291a3 0x28ec468c50511a1 0xf4c20c836512e2 0x184c30d86bf1376) (w 0x201423684f300ea 0x29421b2c48713f2 0x138406784eb09de 0x121c4fc846d06ca))) (q (q (w 0xd9635f89bb100a 0x106c27584ef11b5 0x238e18488e2932b 0x6c4167822d067d) (w 0x13cc4688a0d057e 0x26f433b848709ba 0x28ec40286130c36 0x121c4ca83d30972)) (q (w 0xe7400380751376 0x1afc1b2809d100a 0x216c471882c91a3 0x14144508845114a) (w 0x2404515876291c7 0x20b4156820d0bea 0x1414450884510b6 0xc045094995936e))))) (q (q (q (q (w 0xbbc174827901ea 0x1af4368890104b6 0x70c2fa87630cea 0xa8426d8a0a84f3) (w 0x229441687af04f2 0x21bc44d88a1108a 0x184c4de85051016 0x265404b8013136e)) (q (w 0xe74468849b08ba 0x1afc1b2809d004e 0x186c30b89b300ea 0x8b213cc677100a) (w 0xd1c15f43018da6 0x11744ca8a0b067e 0x17404d805f09c2 0x1d413c800b00b6))) (q (q (w 0x1afc4de8677090e 0x201430b89b30c36 0x125c26c842284f3 0xe4c526842086cb) (w 0xafc27580d10702 0x19d630d84ef0686 0x1eba369c5051059 0x108a3b1c50500f6)) (q (w 0x27e41ce88d189ba 0xd2c1168675026e 0x1afc13c8365068e 0x19dc40289bb137a) (w 0x42c4fc4675890e 0x104c25c89710936 0x1afc4dd880507a6 0x4dc1ce89f8932b)))) (q (q (q (w 0x1afc40284e10846 0x13ac18049b784f2 0x19d44db84dd067e 0x1afc13c83650c26) (w 0x19dc40289bb137a 0xf7c2704675890e 0x20141b286750272 0x292a33ac2790d7e)) (q (w 0xf7c4dbc4230726 0x25ce4b9832893e3 0x111451d876311c5 0xe041c98421132a) (w 0x19dc4f8861309d6 0x185c4d986d30c36 0x9e44db83d30cea 0x1afc24388051376))) (q (q (w 0x19de3af874c8ceb 0x1afc13c83650ce9 0x90c1354365900a 0x7c41354675847e) (w 0x7c401681e08da7 0x18323a6c26b04de 0x80c473476385a6 0xfcc222849b0e9a)) (q (w 0x13ac1c083930842 0x26f41e483d309b2 0x1afc13c86170c36 0xd9424388051376) (w 0x26ec35f8279136e 0x9ba13cc487100a 0x1e143a4436580c2 0x1082243c6d107e7)))))))) (q (q (q (q (q (q (q (w 0xa4c13646bf8886 0x201628f8a1c8e9b 0x1782471c67d0651 0x28ac3a448e78ada) (w 0x26562cc85828e93 0x179a4d9c5990bc1 0x1df438b49bb84e2 0x26f62fc88888e2f)) (q (w 0x146c4f8c4e30881 0x282e1ee84e093f3 0x28361a1819b1419 0x1ee2478c64d11e1) (w 0x9fc515c83704fa 0x234c5154a3b849a 0x28ae2cd864091a7 0x12d425d83d30701))) (q (q (w 0x29362cd85d4948f 0x108a39cc7790e71 0x13941c047798736 0x294623c8380949f) (w 0xa7a529c3930835 0x7f42be4a558362 0xe0252bc5e10bca 0x179225ac4b50976)) (q (w 0x13341c04a59888e 0x136425a849a94b7 0x139425a4a5d87ea 0x29862718a4e94bf) (w 0x106a531c4a90c55 0x27d43204a6587ba 0x259c12c49f58c9a 0x29a6223841a94cf)))) (q (q (q (w 0x1be23e0c7c10021 0x1be61b98003141e 0xa8e15182ab1421 0xe020d2c1a50021) (w 0x258c0d14a0f88a6 0x29ae23784e092c7 0x29b632382dd06a5 0x1e92479c8f30a21)) (q (w 0xfd42704a6f80f6 0x1424078815894e3 0xcac4ab815a94e7 0x240c3154a7582e2) (w 0x1442481c5f90c9e 0x185c2914a77920a 0xbac4bc815c8a47 0x29ee32b835e94f3))) (q (q (w 0x17d22e1c3ff0b85 0x160a53ec589064e 0x13241c04a7f8b36 0x131c52d44c9899e) (w 0x283e2268a0e94b7 0x179c2f082470b85 0xb4c16e833a9503 0x56c47e85149507)) (q (w 0x562542c07d085a 0x5943df4a87824a 0x1b4c1374a898f36 0x108401489a48da7) (w 0x18c02d841e934b 0x16d62da858c9517 0x264e28a89930815 0x17424bcc97905d5))))) (q (q (q (q (w 0x1ac0334a8d8856 0x2a462148514951f 0x1c8a549c1f103bd 0x1e5e247864f0f2e) (w 0x1e4254ac7910c9d 0x193c3c1c7830f0a 0x1c0c1b947918c76 0x2a5e3c0863c8e07)) (q (w 0x14f4327897b0e75 0x190239dc8370ab2 0x1cbc391497b92aa 0x193c3c186408e47) (w 0x1e5e07f87968f07 0xcbc54cc67d0f31 0x1bd453d4a9b8c9e 0x1b6637b86d8953b))) (q (q (w 0x1bde32782eb0f32 0x106a54fc17d14ed 0x111c550c41f0056 0x2a9636c82ee9547) (w 0x2a9e20d8aa1074d 0x23ea554c42b0ba9 0x3fc0ac49119222 0x246648c864e9557)) (q (w 0xdca556c5590a79 0x1d6c31d46fd8dfa 0x1c041b9475b8ba2 0x150c0f485688e03) (w 0x4e42704aaf8a7a 0x2a6654c864e9563 0x20ca559c0ff05d5 0x2a64195473b8e76)))) (q (q (q (w 0x2ad623c851a9533 0x235255bc5570bc5 0x1f40ad48d58712 0x26e606589b89573) (w 0x1832160c19d0581 0x14d4307460d8a6a 0x14960cf85248c1f 0x8a215fc19d057d)) (q (w 0x66c11542298336 0x8be0cd822e8457 0x782116c19b0459 0x67415e41e18332) (w 0x170629985c0857b 0x15fa2bdc5310af5 0x14cc2e2457f8a62 0x16fe29985be8b8b))) (q (q (w 0x290a2bec5310af9 0x67c5224a43833e 0x1d8e29a8762948b 0x852291c19f0a45) (w 0x196447d42158326 0x159e294856691f7 0xf3a1e8c36907a1 0x64c10b43cf86d2)) (q (w 0x15a62948568842f 0xaca302c52d0c09 0x6440e442b3832a 0x16b629585ac8393) (w 0x11922d5c52b0b55 0x64c109446586d6 0x7360c881cc8427 0xe420e5c1910395)))))) (q (q (q (q (q (w 0x65c290439186ce 0x242632c89088a43 0x284a189c81b0625 0x198c4794a138326) (w 0x264e281899291e7 0x1e32542c50b1509 0x66c1804abb8cae 0x24be32e892e8603)) (q (w 0xa337c66f0005 0x19a400146718ce2 0x19ae33580028cd3 0x68a001c66d0005) (w 0x1a8c0d1466d8d42 0x1a8e35281a28d43 0x68a352c6a70345 0x1bec1b941a38d52))) (q (q (w 0xdce37f83728d4f 0x193a354c7990c9d 0x1e14348464f8f2a 0x1a263af86888d23) (w 0x1cca349c72f0d25 0x1df435646fb8efa 0x1ace3be86b28d5b 0x19a237fc77f0ed5)) (q (w 0x1dfc35046698efe 0x1a9e3bf86a68d43 0x1a8a335c7710cd5 0x1dc437e46a38ee2) (w 0x1ade3ab86b68dfb 0x1d0238ac7570e29 0x1d5c001472f8eae 0x1a963ab86a48007)))) (q (q (q (w 0x1c2a1b9c75706e5 0x1c9c38d470b8e4e 0x19be393866e8e37 0x1a02380c7270e01) (w 0x1ba436646818dd2 0x19c637486708d9b 0x420ccc1990021 0x67c00841a98352)) (q (w 0x66e0cd8010833f 0x420cec19d0021 0x204400841a7834e 0x1c9e40c80108dd3) (w 0x42399c7db0021 0x20540084741903a 0x463d080108eaf 0x6da004c009036d))) (q (q (w 0x3c0db400d801a 0x149c1b68520801f 0x14862978524836f 0x2aaa292c65706b9) (w 0x5cc542475f8a12 0x1dc628487968ed7 0xcaa3bec3830835 0x15f42f3477f8dbe)) (q (w 0x1e164ff82470356 0x240ce479594ae 0x35c5064797801a 0x23fc37540d78016) (w 0x1e861c1841c8f33 0x2a9a3edc9190ba9 0x1dfc34b481187a6 0x179c12389fe8eff))))) (q (q (q (q (w 0x19dc32748158bc2 0x206641a883714fe 0x57407e80f70ce1 0x24663cc8362903b) (w 0x8b24bdc97b06c1 0x2436d4a8580ba 0x1e0a555c00d001e 0x2af641a88370b36)) (q (w 0x5623edc59b0fb5 0xd7a55fc9230cf6 0x16642f24ac18f32 0x261c13886411587) (w 0x2622562ca951576 0x9042e249899062 0x2b262c68597158f 0x17ba565c0290331))) (q (q (w 0x1c043a14acd8bee 0x1a8439f8566959f 0x23ec4e88a7e95a3 0x108a47dc5f90a3e) (w 0x42c36d49d187ba 0x169c4b14ad392e2 0xf7456445a78b52 0x258e08f875e8b53)) (q (w 0x2aaa56ac5b30bc5 0x22437c4aab9062 0x2b66338870695af 0x10ac56dc1750a25) (w 0x1d56339875495bb 0x16aa56fc59b0c75 0x155c4d945ab8ea6 0xedc1d985e09367)))) (q (q (q (w 0x17941de85e295c3 0x123c00a841095c7 0x54338438b8716 0x2b96207840b009e) (w 0x1192573c2e30565 0x2ba62f885ef018e 0x2bae2d883d70b19 0x1442576c17514ed)) (q (w 0x2a52577c35f129a 0x2bce41c8af193d6 0x292c5708ad30935 0xf5c1f184d91062) (w 0x16bc30b8a370b1a 0xf2c2d2858295a7 0x1341094af58cda 0x10342c185890b4a))) (q (q (w 0x1adc1b984270796 0x17c457482ad0e32 0x262a35bc827105e 0x11c3324af595ea) (w 0x42c37b86db055e 0x1fdc41380e9020e 0xc0426d834295ef 0xab43328825008e)) (q (w 0x119c2fa82a1055e 0x2bd457b849b08ba 0x14fc1c1838d037e 0x188431185fd0a7a) (w 0x147c30d88230d6e 0xfcc38986171066 0x2a54491873913b6 0x20c456988350f26))))))) (q (q (q (q (q (q (w 0x12743fb8827105e 0x272c25584a3095e 0x20e457684b30f86 0x2b72180caf31076) (w 0xc0441b89230e5a 0x1ade2fc8ade8603 0x1f0e1a1834b0459 0x1782412c1350679)) (q (w 0x20c37c4ad3884a 0x2b7e16782be95bb 0x24f2579c343067e 0xcfa57ac3bb0782) (w 0xf0440a4af78262 0xa24187852495f3 0x2bf6311863e95f7 0x20ea57fc9870c7d))) (q (q (w 0x36406b4b0195e2 0x2c06580883881af 0x2c0e1ba856d1029 0xc0441684e71601) (w 0x47406480e68603 0x13b41c040c98236 0xffc5634b0589e2 0x852563c58d0b2e)) (q (w 0x144a35ac6a30d6a 0x18441804905920a 0x2b16562883a960f 0x1242584c2fd06c5) (w 0xe02585c46301ee 0x109c56e4b0d8ae6 0x102c208845f0852 0xe241c58b0b0916)))) (q (q (q (w 0x130425b83808717 0x134c2658380896f 0x127c0418ad68997 0xe24585838b0822) (w 0x236a1c5c4270852 0x271246dc47907f6 0xe2c24784050a1e 0x208c41580ff0712)) (q (w 0x209c41786150c26 0x1e4c38f83010fee 0x2c1c419864f0e22 0xe2e491872d15b6) (w 0x20b2287c5b10bc1 0x7e4555438b8716 0x16d61eb85b49557 0xcec19f80d5057d))) (q (q (w 0x2aec2e6864095af 0x2b760b088ff0f02 0x283c4a781611589 0x2b7428d4ac59062) (w 0x2b1c1e4840b084a 0x20ac1c48ac5106e 0x1c4c51b883b0c26 0x262430888331246)) (q (w 0xc041c584e309ca 0x19b4359821295bb 0x20ec5628abc960f 0xe2c27184e51312) (w 0x276c2f74ac595ba 0x139c5624add8f26 0x139452d4ac58716 0xc045628831161f))))) (q (q (q (q (w 0xb7430743018716 0xe2e01e811a85bb 0x2622562c23d0539 0x1652588c37706f6) (w 0x283c28745958792 0x2c4e14c85e88a1f 0xe0258ac0ef02b1 0x16cc55543fb87f6)) (q (w 0x192a555c5e10bce 0xf243be4b178b76 0x20b424e8aec8efb 0x106c1da8aa69633) (w 0x138408f815a9637 0xe0c03a848b08ba 0x8a258ec41b083e 0x1a843624b1f8482))) (q (q (w 0x28dc2c6428d851a 0x17d416386048d8b 0x173c1b14b218bde 0x1ca437585130b9f) (w 0x572591c2fd11fe 0xf745634b258906 0x2aac3078636964f 0x19242d484ff068a)) (q (w 0x4dc27080d9067a 0xedc02e86db0452 0x107c550837506ee 0x16341208aa70836) (w 0x2b6a27fc3dd0b2e 0x2aae21288ff0e52 0x1844180882909fe 0x2c644188a430c26)))) (q (q (q (w 0x2b3431b44ff905a 0x1c7c58e8b23164a 0x1aa448d879313b6 0xc04414841f00ea) (w 0x12043b68b20959b 0x172424f853d06e6 0x14f21b9c5130a22 0xe0c1db8175159a)) (q (w 0xc044148aa70836 0x1e4c39c882b1066 0xeac0ba83728b93 0x160c41d859d1496) (w 0x20dc2e483c91032 0x187c413882f1062 0x276c39c851f1056 0x1ca454a83f30f26))) (q (q (w 0xdce41a883311fe 0x1f7431b817b1611 0x2054279864304e2 0xddc2b98ae1126a) (w 0x2a9c20d8aa106ea 0xa942f845c99062 0x168438081a30c02 0x6fc1c384711076)) (q (w 0x14fc29e83811496 0x8dc2f085570ae6 0xf4c2c185890b32 0x20c41b985c90792) (w 0x20a43fb8827105e 0x1ce428f882b0602 0x2a541f9879313b6 0x20d441986a90dea)))))) (q (q (q (q (q (w 0x184c41184ff1556 0x20b458c86110c2a 0xe1e02e841e86e7 0x106a1f0c3e10b2e) (w 0x248436d44ff872a 0x9041f08aa10452 0x17261ee858d0b2e 0x1a9a070c0e101b5)) (q (w 0x1c1236dc7050862 0x1b6c1c847dd8d4e 0x10942e446db8a26 0xa1414486728b93) (w 0x5d42e485129033 0xc0441488ff0e52 0x172641688310a46 0x14fc00f81750db5))) (q (q (w 0x20bc41b873b0ab2 0x147c23f8301104e 0x1e4c39c88ff0e52 0x20cc57684ab095e) (w 0x6fc29f46db8c2e 0xb84314473b8ac2 0x1d8428948378a7e 0x20dc2ab862502ea)) (q (w 0x1dcc39486eb0be2 0x276c57687390db6 0x20cc28f88ff0f26 0x189630d88230c2e) (w 0x112c03a80a70f45 0xfac119841b0846 0x160c2c283c907ce 0x1a8434085a5006a)))) (q (q (q (w 0xe4438287070d4e 0x14f429f8383003e 0x1cec31285fd0c42 0x12bc25584b30db6) (w 0x1a1c39c83f315da 0x147c47f8793152a 0x208c41985c9106a 0x20bc23f861b0c2e)) (q (w 0xc0441487f7104e 0xd61b98839105a 0x2bb2053c0ff02b9 0x20b41b980351396) (w 0xdce1fa8a50806b 0x19fa1f5c3f70bc1 0x15cc40a45a5887a 0x294a2e4c3810886))) (q (q (w 0x2bd452846258886 0x1a061fb87848cff 0x295a1f5c3eb1029 0x155c40a46818d02) (w 0x107c1c183d30a7a 0xe7c21146878842 0x17ce2fb85f28d4f 0x1702246c0ff0919)) (q (w 0x173c31646db86f6 0x1cb43bb86eb0a2a 0x1456491879311fe 0x2c022e7c3970841) (w 0x20c401a84e514b6 0x1d407489c48ec3 0xe4c210841b14ba 0xc044148b110882))))) (q (q (q (q (w 0x13944c481611062 0x2c9c55e4785806a 0x20ec1808829146e 0x1e8c3088b008f47) (w 0x1664138897a8f47 0x20ec2b985e10bce 0x165c05688ea8fef 0xe541db8a370bce)) (q (w 0xf74550841b083e 0x208e4188b110882 0x14f42f784810c4d 0x1e4c39c89db0eee) (w 0x2a0441985570a3e 0x17e441188351606 0x1e1441587f71072 0x58427289890f46))) (q (q (w 0x2c4422087610a36 0x20c41808829006a 0xd601a84e71076 0x29e2180c6090c6d) (w 0x19f4196448181de 0x1d8633180348bdf 0x20b432b84e71075 0x1caa01ac0350ec2)) (q (w 0x1612395c51113d6 0x1a7431447618406 0x1e8e110833e8f0b 0x8e41f784750591) (w 0x4f609f813d03d6 0xd0a164c31110a1 0x166c48b43ef8446 0x158c2b285a688eb)))) (q (q (q (w 0x159633c8a4c8ac7 0x2bba33cc5f910a1 0x19c23fbc4b30622 0xd7a411c1270252) (w 0xb2c31f4829861a 0x9dc336482d86be 0x13dc1c0482f84e6 0xc2c1af483189f6)) (q (w 0x9cc13b81a29067 0xcfc1678342906b 0x3c00687fc906f 0x23b43c548eb9092) (w 0x245e09a833e91db 0x9b2475c00911d5 0xa5c1354935812a 0x2626111833e92f7))) (q (q (w 0x272e2a585df04d9 0x9ba4f5c09b0845 0x293a555c6d303c2 0x143c52d4a4f88f2) (w 0xa5c13644c7898e 0x138411183e48a1f 0x23aa55ec34314e2 0x13ec26448eb9092)) (q (w 0x2b6e3318922959b 0x782577c09904d9 0x7dc0f04af58aa6 0x2c260e982669603) (w 0x2c4619f80d50675 0x2c6627783950701 0x2c761ce80970841 0x106a590c7390a7d))))))))) (q (q (q (q (q (q (q (q (w 0xb4c15f4b238886 0x2ca63518708964b 0x2cae0d582911381 0x174c29f824f0b09) (w 0x19344e4890d0cee 0x2cb653f88a69393 0x23c2597c9c90f11 0x28cc1b048f18dea)) (q (w 0x193418289369663 0x2cce1678352926f 0x3440ce4b358486 0x138423b83fa966f) (w 0x18f259cc3b307f7 0x1ddc3144b3b8b46 0x2cfe1108af2967b 0x1596145856506c1))) (q (q (w 0x2d060cd819904dd 0xd825a1c2ad05d1 0x1d741954b4582f2 0x2d1e1ff85c48ebb) (w 0x2c7e2cb8b1f0b19 0x150a3a4c7490b0d 0x2ce420f4b498706 0xf742cb4b398846)) (q (w 0x7140de8a109697 0x164651b8590837b 0x1f761b387dd0721 0x95a5a6c5570a7d) (w 0x1aec12b4b4f8d86 0xdb42938a108d77 0x1bac4b782e896a3 0xb7632382dc96a7)))) (q (q (q (w 0x285c2c489d70be9 0x147c48086bd07e6 0x240612485c48d7b 0x1af6156820d0d79) (w 0x11ba4ebc27d06c1 0x2ac6558847788ee 0x13823e1c7c30679 0x280c31e4b5588ee)) (q (w 0x2d660e1889e96af 0x108235fc3970d7d 0x2d6e2218815076e 0x24da5aec51f0b09) (w 0xedc1d34937855a 0xe9e1da83a696bf 0x17825b0c51f0be1 0xfdc2cb4b638ae6))) (q (q (w 0x1ec3d543f78b1e 0x26ac01a4b65811a 0x2d9e1c4840e9357 0x21125b4c08d1389) (w 0x4943f14b5996b2 0x4943f84b6b90ae 0x4943f34b6d90ca 0x2dc62d9858e96df)) (q (w 0x233253cc0ff14f1 0x10ac2064b738cc2 0x22fc1c4841096eb 0x197c5464b77910a) (w 0x163c480833e951b 0x238c354490187ee 0x84c33786b891c7 0x3400488008427))))) (q (q (q (q (w 0x664133480190be 0x2de600680090336 0x9ac133805b1595 0x200600788009597) (w 0xce25bdc2bf0679 0x8840cd4b7d857e 0x2e065888aca96ff 0xcfa5bcc00f16f1)) (q (w 0x11ec3064b819702 0x18a25c2c64b1707 0x156459e4b5796ae 0xff44ff4b3d8f0e) (w 0x13821fec5e30bce 0xb5419d4b8781b2 0x7e40f982669713 0x2e2e1a58ad683e7))) (q (q (w 0x2e36137821b1451 0x163a595c5bb1655 0xcfa2dbc21b0b6e 0x2e225c7c2190cea) (w 0x10dc4424b89859a 0x283c2f34b91885a 0x2e562d785e29727 0x22bc3db828f0f2d)) (q (w 0x2e6606c89e6972f 0x212a5bdca0116f5 0x1fc3d24b9b8a3e 0x2e7e1ff85c0973b) (w 0xce25d0c19d0685 0x34c4f343398572 0x2e9611185969747 0x192a5d3c5210aa9)))) (q (q (q (w 0x74449a4b9f973e 0x2d4e5a9835c9753 0x113e22784550701 0x2eae013802d04d9) (w 0x18ea5d6c21b16e1 0x10ac2894baf8ca6 0x2ece2ac85d29763 0x245a5dac03f0229)) (q (w 0x2fc5734917869a 0x283c5814ae7858a 0xd1c3254bb786ee 0x16bc3254bb98c12) (w 0x2ef622b83809777 0x16125dfc3c10afd 0xf7420f4bc1841a 0x112404c841e9787))) (q (q (w 0x229c32d88ce978b 0x198c4ad499b9336 0x147c487864e92b7 0x1f1430d87ca921f) (w 0x2f261de857e978f 0x2f2e25184a90f99 0x2f2c3eb84a51149 0x222c25987ca9797)) (q (w 0x2f3e2b98a60979b 0x2f365e58bcd112d 0x1f4a5e8c61b128d 0x99a5e9c8a1094a) (w 0x253a5eac26d00ba 0x9b25ebc3750992 0x2d6a5ecc1fd03ee 0x15d41fe4b5b86ea)))))) (q (q (q (q (q (w 0x2c560b18b1497b7 0x2f76427842b1081 0x146a5efc05900e1 0x2344204be1896a) (w 0x290e2978a4297c7 0x148a522c52f1489 0x11ec16e45238a5e 0x170e29985c285bb)) (q (w 0xd8257ac03115e9 0x194c5264be58cae 0x1e5e0078796949b 0x27a25f3c44316c5) (w 0x194c51549e98ca2 0x1236284848c9457 0x2ae2595c1b31655 0x14245854ab98a16))) (q (q (w 0x20a632888289617 0x2b6a053c509014d 0x65c5a84adb8a0a 0x2ec632f8bb096a3) (w 0x84a2b2c6610ac9 0x5dc49b42138326 0x2f6e0d58bda926f 0x240a488c6591221)) (q (w 0x194c3ad49038ca2 0x20461ba88108eb7 0x169a4f7c65713dd 0x196c3fb45a78a56) (w 0x158e29485628fef 0x6f2416c6571059 0x142440e41bd8322 0x2fa63288790903b)))) (q (q (q (w 0x2ec25bac50316e9 0x196435b4bb18a06 0x275e32b89d68d6f 0x1fda59fc00b167d) (w 0x195c47147f782fa 0x2fb612085c097d7 0x23e3358685011d 0x4ea342c85f1001)) (q (w 0x2e4a09dc005000e 0xf745e24801852e 0x2fbe28f853e90bf 0x2c025f8c3dd1671) (w 0x7222a6c0310a9a 0x9041174bf3803e 0x27fa5fac26717aa 0x6e4136437586ea))) (q (q (w 0x2fd42f14bf780ea 0x2fe629e81b90aae 0x2fee29885330bc5 0x2ff644483891185) (w 0x2ffe0d6861903bd 0x30060ec81cf1381 0x199a1bac3750af9 0xf24270457d80ca)) (q (w 0x301628f88c89807 0x301e4618559119d 0x8a2604c0990841 0x163c605c58d00ca) (w 0x72635781c8981b 0x10be3d7842f10f5 0x2892160c2c105f5 0xfdc2e24a25813a))))) (q (q (q (q (w 0x15644634c0f8b1e 0x3c5a04c11917a 0x3400787409827 0x2ce260ac8b70012) (w 0x17e444c4c1787be 0x306e10d82669833 0x62e22584470315 0x2ca60ec40100e1)) (q (w 0x73c17d4c1f8132 0x2e0e5c18b169843 0x22ea226c44d0bd1 0x257a611c8b70bf2) (w 0x3400787410bf2 0x1d02612cc230012 0x3c0cf4c279622 0x30a62978009001a))) (q (q (w 0x2332615c2b50f2d 0x20342114c2d8bf2 0x147c556480d813a 0x4dc5c3833c985f) (w 0x1a9e04e86a69863 0x19c2619c2231701 0xcfa61ac1230242 0x30de1a18c2b0692)) (q (w 0xd0a61cc09504dd 0x11744f34c3b819e 0x30fe5c48ad6987b 0x2e7c5c286db0c19) (w 0x31065cf82d90db7 0x2e12621c1d704dd 0x163a5c2c6db048e 0x722622cc0f048e)))) (q (q (q (w 0xdd41fe41c98d42 0x2bc63288af086eb 0x2a9a623c1371595 0x129c3134c4987ba) (w 0x129e32885a70ac6 0x17e42ac8b2f0c79 0x18da2b1c59b0ca6 0xcf228cc2dd0a32)) (q (w 0x14243e54b2f868e 0x142430b87ca9897 0x80c4f989e8989b 0x17e44a487c70686) (w 0x2cdc5e386130fae 0x297426e83df004e 0x1f6420d84210792 0x1f4428f847f09ce))) (q (q (w 0xe4c53287d3189a 0x1f3c27183811896 0x1f3c4f8827909ca 0x142c3e4494984f2) (w 0x243ab49499292 0x27ce457800f001a 0x66a52ec2191621 0x1fe25e3c00f0012)) (q (w 0x21fc007800d0012 0x22040e188409897 0x8343a4892a989b 0x313e26586368e93) (w 0xba2628c4510701 0x147c0e18bc1090e 0x11cc5674487855a 0xebc0f6856907d2))))))) (q (q (q (q (q (q (w 0x150c2c485f50be2 0x83424382570a7e 0x19dc48689670a3e 0xba43688a170daa) (w 0x1f2a243c1c3055a 0x2132368c0ff01de 0x241236ac83d041a 0x244b04acf8cb6)) (q (w 0x2d0a629c00d001e 0x3c44214925924a 0x1eba62ac6d10f8a 0x314a62bc16b02de) (w 0x243744c53913a 0x3166455800d001e 0x1aa262dc1c31685 0x70c4604b4f969e))) (q (q (w 0x112c2f34c5d90a2 0x3186329864e98bf 0x318e1c4808d0821 0x2c52632c0ff05d9) (w 0x3fc4ba4b15824a 0x319e13f836092eb 0x31a6182816d06bd 0x2f4635c2ab05dd)) (q (w 0xcac028821498db 0x10042e24c6f8652 0x79c16581a28803 0x42c0cd4c718a5a) (w 0x18244cf4c73820e 0x23443d4c7592b6 0x249e046892698ef 0x24ac42681c31179)))) (q (q (q (w 0x19744654c7984b6 0x5b43e84c7b8cc2 0x2466183891898fb 0x19020e8c1d104d9) (w 0x1bd45f24c7f8cae 0x2b842cc8c7f0f16 0xed428d816104e2 0x29a41c083b70bce)) (q (w 0x245a534c88f141e 0x2c9c4b64c818446 0x1c0c21885129907 0x2e02218c4ab095e) (w 0xf8c2cb4c858492 0x2a462578a90990f 0x72a644c2b90679 0x2d0c00d8c6f0342))) (q (q (w 0x1b744b78a2f055a 0x31be00d81ca8343 0x2022645c0751785 0x2f0a646c34b068e) (w 0x21e43d68c8f8132 0x3246212842b086e 0x274a649c30f0b4d 0x2fcc29f4c95812e)) (q (w 0x1ab45f9c559155a 0x25b264bc66d0e6e 0x19dc2c24c998132 0x327604d826a9937) (w 0x27464fc1d704d9 0x328e1ee8aa09943 0x329604983df083d 0x225a653c1290cc9))))) (q (q (q (q (w 0x1a8c2d54ca993d2 0xf742718a688b57 0x1aa44b68c8309ca 0x1a8e32b8639146e) (w 0x1a8e35186111951 0x1e04351827917d5 0xab419486dd0cfa 0x1a8e10188431126)) (q (w 0x31862cd8c9b18c1 0x20222f7c5ef0d51 0x2b02655c2950522 0x1aa2656c50502ea) (w 0x25fc517835f029e 0x28aa0a7c8430cae 0x80c19486dd0f02 0x2f9c5534caf90b2))) (q (q (w 0x25b41e48599088e 0x2fac2c4858504f2 0x32bc44a8611100a 0x2544375814f0c3e) (w 0x1b8436e867d0cee 0x1a8c15683290dc6 0x53e42c88430406 0x111c553837714d1)) (q (w 0x1ac435c81a08d47 0x6c07a80510cde 0xba451783290656 0x686156896f0dba) (w 0x1b862d883d70b25 0x23fc51781530655 0xab432b896f0dba 0x32be1ee896c94d3)))) (q (q (q (w 0x1bda658c4490a35 0x32c44b68a990292 0x5c43d68ca909a2 0x31a41af87cb02c2) (w 0x68444586eb0f02 0x195c403886d195a 0x1e0a0d0c843055a 0x163c2cb8599195e)) (q (w 0x1e0e4498657146e 0x14dc308897f0341 0x32c20d0c24d0f06 0x13dc2274783959a) (w 0x13ec264851b1953 0x1eb40b885649967 0x1f922b2c4250892 0x59c65ac7ad1966))) (q (q (w 0xd7c3e5816102e2 0x32b4375888b18d2 0x29a632b888f14d2 0x1a942ff871908c9) (w 0x82409385f10bea 0x2a545f58a99142e 0x138c2e447198cae 0x32de44784471022)) (q (w 0x28ac14589551689 0x61c0c187ad0fca 0x32dc44a85650a36 0x1c6413c896d09a2) (w 0xc0c17f83050f96 0x224428f8a6912fe 0x195c31c8807111a 0x159642182ad0b02)))))) (q (q (q (q (q (w 0x25fa38cca691085 0x159438c89558c22 0x53e42c814f0342 0x5c40b38cb51115) (w 0x686447816102ea 0x159654c82e3157d 0x6860b681a10f95 0x2042534c07504d9)) (q (w 0x6e41324cb58876 0x32e607d866484cb 0x2e52134c20304d1 0x2b8c5254cbb8ade) (w 0x32fe0148b00997b 0x330610181b904cd 0x210c3e5879918d1 0x181623986049987))) (q (q (w 0x2162662c1b905d1 0x2822663c843055a 0xc044044a09824a 0x134414882950ae6) (w 0x25fc445889509f2 0xd6c331866105fa 0xc06447827106c2 0x3d407d80490cc9)) (q (w 0x1260928a8702b6 0x19b21adc4e704f1 0x19ec09f82390092 0xbfc19586e50d26) (w 0x21b41b0835f0606 0x4944218807111a 0x8e62b98b928093 0x225c44a84f909ea)))) (q (q (q (w 0x198c32e86611116 0x1f9450483010092 0x1261ad888f09e6 0x1f94092877f1629) (w 0xd6c02487cb09e6 0x22644218859198e 0x2a62024c1a1029e 0x3ec0ae414f855a)) (q (w 0x49c0948665010e 0x2b6c2b2882f0cf6 0xc060ba8cad0f1a 0xc0618082ff1959) (w 0x222a27ac27f1575 0x223443682790602 0x195c4158843100e 0x25fc38c43019132))) (q (q (w 0x1c660c3851a8acb 0x134444a87ad08b2 0x2aec661827f04fa 0x22642b281a10cae) (w 0x12442c83011056 0x96c0aa89908eff 0x28260e18a1c82ab 0x1bac47a86dd02aa)) (q (w 0x5560d0861f17ca 0x15cc2b58c49196d 0x22543d6845918be 0x554138827f04fa) (w 0xc042b2877f12da 0x124415884310b2 0xebc2b441559132 0x2a62180c53f0a86))))) (q (q (q (q (w 0x1aa436c82ab18da 0x271c1ff83808557 0x138c50745658bca 0x23d64b982e88eff) (w 0x25ce12e815105dd 0x21e256dc20d1125 0x49c6534b15881a 0x2252653c66d18db)) (q (w 0x29662cc859b14b2 0x238a65bc0f51971 0x296c4a748e3841a 0x32e652d851a929f) (w 0x13de27b84fb0882 0x146c661c4fb14b5 0x155c5ca88949993 0x96c2a0827104fe))) (q (q (w 0x68c3378015003a 0xbbc449820b040a 0xbfc15688e30652 0x1b6439c8c5b0606) (w 0x1e4c15586df0d86 0x22344368a950d52 0x222c3318279100e 0x20ac42c88430386)) (q (w 0x2162155c1550092 0x198c13c8843124a 0x93c1ae49259116 0x1b7c37a832918b7) (w 0x24941568a950d52 0x124415884310b2 0x25fc445866304f2 0x17c430285f4924b)))) (q (q (q (w 0x1bec3b781b70c0b 0xbfc665c66d0ce6 0x316c1744ccd8606 0x1b641948205199a) (w 0x1aa436f8a170dea 0x223415688e3152a 0x20ac4218859100e 0x9e40aa86390092)) (q (w 0x249430f888b0cc6 0x17f42f842ab8556 0x1cd639a81a3036e 0x249604380810cdd) (w 0x179262dc20504ad 0x1eb422c8ccd8b5e 0x9c413f827d112a 0x2d4c47a8adb199f))) (q (q (w 0x70c32e82ad11eb 0x1f9627e87e495b7 0x82c102866f0e69 0xbac1958329017a) (w 0x1bac4b786dd0f1e 0x21b44498ccf06ba 0x70456d8807111a 0x23d632e88f50376)) (q (w 0x1eb422c89a10bcd 0x9c413f827d112a 0xca436e86eb06ba 0x223c66388f5041a) (w 0x25fc56d88910cba 0x20ac0aa82ab112e 0x23d642c88430092 0x179a4d0c4790ac9)))))))) (q (q (q (q (q (q (q (w 0x4943f24adb888e 0x1f94504875c8fcb 0x1d7642182ad0c3e 0x210c156835b1531) (w 0x8140d14a098fca 0xb9407a8257124a 0x259c33d815902b6 0xd5c4c886e30dca)) (q (w 0x1f94504864d06b2 0x21b43ae830305fe 0x210c42c8807111a 0xaac0aa80491056) (w 0x198c656404991ea 0x1b9c0308b3882ab 0x9e457842ab8b2e 0x20221abc899112e))) (q (q (w 0x16f458643598aea 0x2ef22dec5e50bce 0x16f62de86e388a2 0x1d7614d82991011) (w 0xd5e024861506ad 0xb6616c82d50c95 0x5740ad801d18d9 0x9ac2b080750cda)) (q (w 0x80c104890f0a7e 0x16645fa85850372 0x246c0d682c31382 0x1ce454a83f30d52) (w 0x1e323f2c51f0f26 0x105458a48f584e2 0x27042128bd900ea 0xf2447a8ccd172a)))) (q (q (q (w 0x1c4c44785af0b1a 0x198c47a4a099246 0x2f541178266961b 0x2c343f28809039e) (w 0x22445958a091126 0x22344368619148a 0x9e442c8807111e 0x2254024888b0cc6)) (q (w 0x1223f2c357112e 0x1f963f28a098c2a 0x251a586cc91120d 0x198c5604b15820a) (w 0x2d4e331878c9583 0xc3440c84311619 0x201c446886d02aa 0x2d4c33188ff0e52))) (q (q (w 0x225c415888b04f2 0x1abc28f8bf28863 0x201c44682850d42 0xc34187804905be) (w 0x198c13c87930e72 0x2244560878d1116 0x225c445866304f2 0x12421888930c32)) (q (w 0x10c6504882b0fca 0x27323f2c03f0231 0x9340d88a371816 0x282621883570b5e) (w 0x194114823f1705 0x282451b89cd0b1a 0xd5c2d78431049a 0x239e22b88e68453))))) (q (q (q (q (w 0x8a602486190451 0x282647f86eb18cd 0x198c13c8229112a 0x16b2114c4311116) (w 0xe1437e47558eaa 0x1d4c29e887908e2 0x155c22584510702 0x179457187ad0b5a)) (q (w 0x9c413e82730bc6 0x16242cc83e90f1a 0x21b42e3851f1782 0x83431c888f111a) (w 0x1ce454a83f31122 0x198c42c82790f26 0x319c44a4ac19116 0x9e447f86eb1582))) (q (q (w 0x2b06449888b0cc6 0x2c362b684570bcd 0x2b045a9c6190091 0x185421883570452) (w 0xfcc2c442298092 0x8a21abc51f152a 0xc02114c88b02ea 0x2b0633984318e8a)) (q (w 0x2e5644b8af11131 0x139465786a312d9 0x226451b8c830452 0x261c4f44bbd972a) (w 0xf244fa4bf38dda 0x32d452c86a317eb 0x2fcc5f2827112da 0x225c44c82290a3e)))) (q (q (q (w 0x2ef44498891172a 0x1e041428c968d47 0x18f44148be515f6 0x166c60c851f17e6) (w 0x2ef444986a3112a 0xb7c403888d1122 0x12444b88990cae 0x2ef2351c0490c32)) (q (w 0x146a52cc0490c32 0x1f2c0c38ab50aca 0x9c43d6831108b2 0x2f944eb835f112a) (w 0x223c28f8bf30ac6 0x2d4c44845638cae 0x2e5452c88930ac6 0x8a444c88970d46))) (q (q (w 0x8a427380490c2a 0x158e49288348453 0x8a22b2c5770701 0xefc08a42298342) (w 0x275e18387de8d47 0xff252cc07d014d 0x88457b4afb8432 0x2d4e09a8c3695ef)) (q (w 0xcf41a1823f06a5 0x19ac346812a972b 0x1a3621280b28257 0x27ba5dec09d04d9) (w 0x15d44274c0b8bf2 0xdac2484c3791d6 0x9b401a4c8386ce 0x9c403a81b904a6)))))) (q (q (q (q (q (w 0x325e14383629923 0x25e43af4cad8606 0x26c369497981fe 0x333e1c48a2c998f) (w 0x4aa668c2ff0cd9 0x30e2095c0830112 0x1f44e24c398446 0x335604e826e99a7)) (q (w 0x1ee266bc3c50089 0x2e465c887ab0856 0x144421b84a31195 0xa6c2f34cd98a26) (w 0x1f1266dc44b0aea 0x572164ca310592 0x9b266ec0f1011a 0x2f1a66fc293039e))) (q (q (w 0x1ec3dc4bc7801a 0x25f60e1897c99c3 0x338e14c829b0f2d 0x33960e18389121d) (w 0x2882673c42b120d 0x1e92674c27d00fe 0x2aa2675c7bb060e 0x198c4454aa984fe)) (q (w 0x346158b2e99db 0x33c6071811299df 0xe2a51aca35118d 0x1a2c081438b8632) (w 0x1a2e360825c8207 0xc4a360c0e3022d 0x15dc62f4cf3858a 0x4b44b04cf58536)))) (q (q (q (w 0x19845044cf78262 0x5ec0bf879c9413 0x33ee1c4854299f3 0x221267ec04d0cdd) (w 0x1fca67fc8830b36 0x286442049d793ae 0x23ac1838c149433 0x340e0bd878c9a03)) (q (w 0x34004800f0e4d 0x341e0bd87e29a0b 0xff2681c6631a05 0x1be2684c5e30492) (w 0x10a40e2845f88be 0x243c24583cd0796 0x128c6318b671616 0x1c7c32787110712))) (q (q (w 0x28dc37343cb8f26 0x1be62cd875a8853 0x2312631c1c317dd 0x2a1a685c865041a) (w 0x5943f34d0d82d2 0x1e9c092879c9a1f 0x5f60be87d49a23 0x3412689c0f10fad)) (q (w 0xe2445f4d059166 0x1f2425988869a2b 0x1eec259879a9a2f 0x14442898d17085a) (w 0x1f245b58a729a2f 0x1f6425288989a33 0x62e0c585e49a37 0x5be0b9816f0f35))))) (q (q (q (q (w 0x18fa68eccff1111 0x226444b8d1f9832 0x348e1ee8b1e9a43 0x303254fc4a5153d) (w 0x11ec3074c0d8b5e 0x349e48188cc9a4b 0x34a6434820d1191 0x34ae30d8615112d)) (q (w 0xff2693cd271195 0x30b45b04d2d8ade 0x26e417d4b61918a 0xf041e289a50232) (w 0x14c43ca8377076e 0x166c3c849a5902a 0xf5e1eb8ac69373 0x12963ea84a51129))) (q (q (w 0x34be3ce84370fe1 0x30725e9cbd31125 0x92c2004c1d8496 0x10060c88c708497) (w 0x2d9a5dbc379176d 0x14146864b678a0e 0x249e28589268a0b 0x2eca281c5031521)) (q (w 0x2fec4e04a918cb2 0x2e0e0d88b829383 0x29e2583c193160d 0x14ac2d54a798a12) (w 0x1e0e0c087828b57 0x32ca11cc3770471 0x141c66e4bb38302 0x1d56295875498e3)))) (q (q (q (w 0xa8a5abc65116ad 0x6cc2de42a3832a 0x2da62858b688b7b 0x3392280c50119b1) (w 0x137419f45078a0e 0x2f5e1bc8bd69967 0x2aa2281c65b0a05 0x197448c4aa98cc2)) (q (w 0x1f6e32987da9233 0x16f24d0cbfb1341 0x2bac1eb45bd8532 0x33662168b6687af) (w 0x2d864658b61117d 0x298a66ec47713cd 0x1f544658895185a 0x33961208bc694c7))) (q (q (w 0x2282686c1b51495 0x3c45434d318b36 0x34d63888b669a67 0x135a69bc2f10675) (w 0xbea26bc51b156a 0x1e7255ac2cf17fe 0x2a26544816302d6 0x303a5ffcc8310d9)) (q (w 0xaec0ce4c838492 0x2164251885a9a73 0xdd61ba89c090b3 0x33e667c8d0f0f5d) (w 0x1f5c4338d330fe5 0x128c44c4d0f912e 0x156462c4d3b914e 0x30966828c250c52))))))) (q (q (q (q (q (q (w 0xe423eec5fb0fb9 0x98420f4d3d8e0e 0x169c5d745918b22 0x34fe092832a8b4f) (w 0x314a6a0c2030651 0x350e4048c150946 0x228a56ccad90721 0x351646588950946)) (q (w 0x219a34fc69f1a1d 0x6e44874d0f90b2 0x6e45144d478706 0x352e10c8bc69a93) (w 0x303a6a6c1cf17a9 0xc443e04d4f8336 0x77e0fa81de8f83 0x1e826a8c27f04ad))) (q (q (w 0x186c6a247a1884a 0x2fa464986289aa7 0x224460c88290ab2 0x186c69d880710da) (w 0x143447f86eb0ee6 0x324e25784ab0946 0x128c649861b0341 0x2bb62868aed1aa6)) (q (w 0x128c649c61b0451 0xcfc1a58cee9aab 0x355c10e8cee9aaf 0x26061c9898099df) (w 0x66a6abca090069 0x356619f833d0576 0x355a086c10d1629 0x2341e54b1582ea)))) (q (q (q (w 0xf8c1ef88c5110a 0x21d440b88951562 0xd430d800b1162 0xd821e5cb15117e) (w 0x1a344c946bb8d76 0xf7444280a30712 0x1aec51d8a3d0792 0x2a4c0ef84ef00e2)) (q (w 0x41417d8a450372 0x2f1c3fb87d50632 0x35141a6834b0406 0x1f0c1a18b2f112a) (w 0x1c9c15d861b1ab2 0x2bb401a850d0796 0x77e58a88bf1166 0x4e41e5c1370e4d))) (q (q (w 0x5d458a81df0d1b 0x1aee6aa8a7683bf 0x44a0efc17503be 0x21e23fbc0dd0302) (w 0x29dc251861b1762 0x23fc1388729137e 0x321a4c9c6bb0f1a 0x264c0ef4225844a)) (q (w 0x3c17e8c209327 0x434597834b06be 0x1f2c44782bb1ab2 0x12cc30d810d928e) (w 0x23fc3758a770946 0x264c0ef8aed0d76 0x88c15d834283bf 0x29dc2518bd09527))))) (q (q (q (q (w 0x77c4c9813715db 0x44a0efc1750d76 0x29da4c9c1171436 0x77e0ef850d1aa6) (w 0x286e0d1801519f9 0x233a0efc17503bd 0x13cc3f94b1589ea 0x20e413f8d0317a3)) (q (w 0x232c41c8b151196 0x2ec4443483983be 0x1ca413889bf162b 0x77c46588ff0f1a) (w 0x73c00749bf9072 0xc4c08282c305f6 0x186c44b8a9f0fae 0xd7c142828905fa))) (q (q (w 0x1bac1a182190f1a 0x232c45b82df11fe 0x77c4df87410576 0x26c60b4a9f9072) (w 0x305e0ef8839116e 0x308647f87291761 0x23fc3948c171629 0x28a260bc1df1196)) (q (w 0x2f0c21088c71a8e 0x140421287bb0132 0x230447f8729120a 0x2a7c44b8c171072) (w 0x3084443450183be 0x186c0ef88cb0a02 0x20e61ee86668a03 0x2a7e142828919e5)))) (q (q (q (w 0x29cc6818a9902aa 0x248c33d81330fe6 0x186c433811f112e 0x77c46582df137e) (w 0x4dc3a049bf8a02 0x14040ef89bf182f 0x2a640878a9e9843 0x1fcc34f8d0302aa)) (q (w 0x3084097861b10ce 0x232c16f89bf0e82 0x5d4280811f03be 0x6540cb85f483bf) (w 0xe1e03283868a03 0x2ad234fc09112f5 0x88c5d049bf9402 0x1e640864a939526))) (q (q (w 0x325a086c4a30966 0xa546a644b3861e 0x273411f8b828f33 0x73c1334a9f981a) (w 0x2c5584ab5852a 0x3562610c0651743 0x23d413547a38f46 0x2c558805f00ca)) (q (w 0x143468f8d3a91eb 0x186c47f87810946 0x3334449450d94ee 0x2ba4482851f084a) (w 0x188c186882f0e2e 0x9c437589db06be 0x22343c688ff0f26 0x12ac2518891100e)))))) (q (q (q (q (q (w 0x143453b80350c36 0x192465e471783be 0x9c4574cbfb1563 0x143438b87a311e6) (w 0x186c47a810d03be 0x43635d850d0e2e 0x14361da83b90231 0x2bb238bc5a50835)) (q (w 0x43608681370272 0x23ce031805b0ccd 0x1632086c10d0d75 0x43235dc5af09ba) (w 0xfc628410d82ea 0x24402b84ed016a 0x23d614b869f00d6 0x117a576c44b0841))) (q (q (w 0x112c652445f88c6 0x321e284889298a3 0x8a264bc2d505f5 0x1e2435b4ca58a12) (w 0xd6c4b5859b1392 0x224444a851f0ab2 0x321c30a89b10a12 0x27ba3c4c9a30c32)) (q (w 0x13a40c489a505fa 0x25c01389f902c2 0xfac60c86bf0782 0x14241ad896b0f2a) (w 0x269c3c48aa3088e 0x186465a86151362 0x11d23c4c27912da 0x224444a851f0ab2)))) (q (q (q (w 0x19341ad896b0a12 0x186464386151362 0x9b41388cd50406 0x25b43c4809d03ae) (w 0x1e54686800888eb 0x11d422386bf052a 0x27466a826d0432 0x186465a878903ae)) (q (w 0x25b44d3861504f2 0x139c2d44475994a 0x2a8c550843b148a 0x9e44b6847507ba) (w 0x75c04e8a288877 0x1e26285887e88eb 0x1f224d1c50b1101 0x142c44249a582da))) (q (q (w 0x9bc0fc8d4a9393 0x11045504cbd84da 0x186c21d4cf384f2 0x33f628588888877) (w 0x224268fc509128d 0x142444a4d478a12 0x1f0e15d87c29a97 0x29fc4e78781175d)) (q (w 0x2ab25d7c51f0b36 0x106c3c083830e6e 0x147c13c89f10d6e 0x29fc4e78a969a9b) (w 0x306428f8d4d0792 0xd6c4b5859b0a12 0x193464386151362 0x352c6a3896d134e))))) (q (q (q (q (w 0x2a5c1ad8b26952f 0x11ba54bc96d146e 0x9e4270846f89c6 0x2a5e30d8a969a9b) (w 0x220a6a9c043078d 0xc444f74d558a16 0x23ec3be89089aaf 0x1df64578c230a3e)) (q (w 0x347c1ef8a8b1a99 0x2a5c13c84470876 0x293c6578af891f7 0x20444d389431636) (w 0x3292484c279088e 0xdd412482411966 0x2c8c0c380ad0316 0x2d6c5af8577013e))) (q (q (w 0x138c1c084e9102a 0x9e422388111212 0x2b45c9418b934e 0x20e4532809f16be) (w 0x111c21d86150316 0x138c47d800b134e 0x9e454b835b1212 0x86406f8bc68317)) (q (w 0x329415d834301b6 0x136426e8189020a 0x2d7c2bb8c991646 0x23ec21d881516b6) (w 0x2424271838109d2 0x269c223881106b6 0xd6e54b82790316 0x165c5af82611725)))) (q (q (q (w 0xd6c657883914ca 0x10ec271818b148a 0x269c54b8279088e 0x1a0429883ea8317) (w 0x2054298879486b7 0x62e30d818a8877 0x1782340c5f91aad 0x25b23cac5310a66)) (q (w 0x62e30c861b0316 0x1eaa40ac50b10ad 0x142c42048398a16 0x1934367450b8316) (w 0x2426183850a91f7 0x22da54bc1c31aa1 0x22ac45988bb0efa 0x185c13c849d148e))) (q (q (w 0x62c28488428efb 0x19e45d7884a8a13 0x62c427884d10a6 0x2c6e2fc896a95f3) (w 0x14225afc3df1741 0x184c4d74baf860e 0x1792484c9091933 0x261c31d859913ba)) (q (w 0x18a43bd87750dea 0x1e243268a810aae 0x2cf435b49dd99fa 0x185c4d189dd1392) (w 0x139c67e864d0bf2 0x12d428d81611aaa 0x326413c84e50f12 0x23b431d49dd9212)))))))))) (q (q (q (q (w 0x1784138859911db 0x1dd259ec64d0bce 0x2cf42ab862915fe 0x9e428d81610c9a) (w 0x13943c484b50bf2 0x2bfe13c84e719fa 0x1d9254bca970a15 0x88c40a8a2f02a6)) (q (w 0x163c1018a971356 0x19f44c3863b0b32 0x1dec3ba86c30db2 0x2bfc4e485590c52) (w 0x17e429186171346 0x139c67e850b0c9a 0x326413c890913ba 0x1d963ca8a5e82a7))) (q (q (w 0x25244d483091091 0x9e425f84bb092a 0x41c4a447758316 0x9c18383110ffa) (w 0x108426c83df0936 0xe040c583930c4a 0x9e427184e50f2a 0x242630f8af8902b)) (q (w 0xe4c20d83c9060e 0x16a430b84e30702 0x148c13c84e509ce 0x6bc0d98d009353) (w 0x1dd440a89a9036a 0x9e4271818b0c3e 0x22dc1c0477582a6 0x28c225dc4bd0976)))) (q (q (w 0x126c0138741020e 0x106c21084d907be 0x214445b83810726 0x62c3ba84bb0c26) (w 0x54c13c84e309ca 0x12543be841a8977 0x1d9430b8a370b52 0x9e427284e7097a)) (q (w 0x7c56c449582a6 0x14f429f858900a2 0x246c39b89cf02ae 0x2ec314877b0ee6) (w 0x21343fe86790a3e 0x214c41f87fb1096 0xabc18b0c9a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(26,11677712430),(36,117660227911766),(43,6494024117452704669832),(71,1582191371073917348503010435743750),(83,1288077325875019790),(100,534854176828936409132123234440),(107,1053958323832209555),(112,64383048328715367900954771),(129,118477903405421912725274630),(134,614087779472288341232139903070),(149,195614475623089175148057739279),(157,102265051635847),(158,3166841945927421368051857252186153759438774298),(161,12684796050),(167,576512433309802522),(169,118211460317279),(170,794680),(171,849340353049943516124188703782305064068860971717594340891758443020302),(183,83572548182049),(190,1080947480969617441),(197,1499231),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,14362001441),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(219,194620672491619),(222,2089335797133173826439968242941962),(228,2028374673607142817089751238328326),(229,10847144907794660253702),(230,10847144912192706764806),(232,792729753027199111),(238,1035927981531660455),(239,614090803521052000414520320094),(240,1035927981128999046),(249,101716571013289),(265,163425616307353245215308726278),(266,10994736874783114616842),(267,10994736881380184383498),(274,129207784300683),(276,14362820694),(277,1053944579064430763),(278,1053937981860438154),(279,1053944578930204810),(284,9187564041576979701936),(293,138554573168781),(306,792729753094307879),(308,792729752825872427),(316,1835103),(326,2271877479334687806636249575604240),(337,2028404386284037923462673126735878),(341,8670996659617236861067),(345,11289668611578937106450),(350,102266796671155),(351,100067639189650),(352,56221839838157080735432850),(356,136351656902713),(364,139104060121269),(366,2007229),(384,891425031574052344718489354278),(393,614054529363309102598229131288),(412,6936818044362321772691),(427,4722848424660931526698),(428,75264524651110567131840598),(429,623996742093032377856596467912),(434,788221204657979531),(441,125358889853128),(442,623996742093032377854448730280),(451,114363102224523),(453,65288746528717261354746001),(456,12027664488512367419398),(467,1035947225669755014),(485,8855279413732316332144),(487,1486230763086635018),(488,1486246156249423882),(491,138554237534413),(496,1058470171206344843),(501,9298244509318241714379),(503,1058448728716075162),(505,3416427),(507,129207784546474),(509,1026935627563204762),(510,9298244509318241452204),(512,1819518574713471015),(532,129208052473995),(535,8265069165717538734161),(536,1010267275345448851108805279782),(541,623996742093032377856596476104),(543,1026937277300465809),(544,1026944424327389391),(550,8892393620598513311920),(551,1026944424327389329),(557,72846488503903778604712080),(559,2028456387020017684960776139390982),(562,1522263958689046546),(567,123709421150354),(570,70729798237272470224715911),(571,14363025554),(576,28411823044005510519136270),(579,19940691831599649017217128282678812719),(582,1540279456911474743),(586,119311441723487),(594,8855401009271242760281),(595,4192710258614144095408718211193115768867061794),(601,11806492734449621663761),(602,1026944424662982860),(603,1121521666105204940),(604,1026940026482163865),(605,118211459407929),(611,75264524660127665212891353),(612,1026944424662892697),(613,1121521666105114777),(619,74961702814824861019668632),(634,563012082136899616),(635,9187505493131348148381),(636,139103523578056),(639,1040445877025063113),(640,24830951459),(641,12987052816778052313120),(642,1288082823701569558),(643,38689574294818503111663663),(644,14362075190),(645,13825204278),(646,7416487435122425118868),(647,1085463728604979342),(650,316949224232501754411876810784),(652,9187523507528649867425),(656,1917155),(657,1859799),(658,175930249510960),(678,128106460790951),(689,247607957051781782249547120655),(690,8892380107599735521449),(691,13282160193960348811304),(692,13282196226605859799080),(701,1117024664621465768),(702,69521130766643865874161798),(703,1117024664621220008),(712,584378731421040985658298343599),(714,1062978719843696715),(722,1085492868750647503),(723,63140865388220204789723465664258441250),(724,9298240006267967496396),(725,277331515939561726010775109666),(726,13429788193594314162220),(730,139103993348301),(731,1139539913509036205),(734,1121528812594897041),(735,1135039063399416012),(736,1080994218401956012),(737,138554371817644),(738,1135039063399170220),(740,623997044324487280414646984908),(743,936862535436583047),(759,576512433309696026),(761,203426093482034),(770,112443752373287389384572978),(774,136355885252788),(775,138554908508340),(786,1085485721589465289),(807,28455207006),(818,14351864145614343323654),(819,8486466158039661658246),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,103915594293390),(827,3481963),(828,1116992771535577142),(829,3514655),(830,3547451),(831,9335137998015148269772),(832,68727597170713),(834,837768498281513018),(835,7261726632733512488302100442046562),(836,3481873),(837,4722789847075960176654),(838,1080966725309087856),(840,3416349),(841,3514653),(842,113813212414094),(846,1117015865104793657),(847,1085463728873414795),(848,14499591230488700059682),(849,65289705903524282327285908),(850,14794739135668052885538),(851,1040445326933483655),(852,28992077918),(853,229255959691314),(854,3186983),(857,3186987),(858,2150183021712667094620374800023562),(859,1711436585998622827),(861,1139543212648317083),(862,46547592122298197973786638),(863,1085481323139809415),(864,65288783476248604570755222),(865,3547439),(866,129758144544970),(867,3186995),(870,3350835),(871,4722632226037676900374),(872,117657945169943),(873,96218677321870),(874,8633913996085943459883),(876,3547447),(877,76473708756678421285077164),(878,3383611),(879,3416379),(880,132506923409578),(881,1085492868750647441),(883,129207784038539),(884,1035908187906162790),(887,3088705),(890,3547457),(891,4722789852024635015190),(892,4612208498113751351376),(893,3187043),(894,14647165200672710262850),(895,3219829),(896,14942313105852063088706),(897,15052993570294320398402),(901,3318091),(903,3383631),(904,3481935),(905,3514703),(906,3285329),(907,8892357580805170086086),(908,1013428677374058641),(909,3318099),(911,3449175),(913,3514711),(915,1080944184179867760),(917,38690238458675448513232928),(918,3514721),(919,3285353),(921,702641815480746012),(922,67133518578305132504567109716080394274),(923,3383655),(924,3449191),(925,13208413748962376736809),(928,1116972981198831736),(931,11806492734450561318944),(932,32644945066125572801159182),(934,788222854663643278),(938,307042983687456028022492430370),(939,1053922586415644778),(941,4612208498113818460240),(942,8892294512816187121750),(943,1288077325875019802),(944,1630397080600928354),(945,136355885252787),(949,4722803380417313587217),(952,576509136654090295),(955,3449209),(956,1040449725315760270),(959,132506453811409),(961,8412728721337704718481),(962,7626800096939074717809861051875424),(964,15369617503),(966,70375052804128),(967,3383667),(968,576529479565672542),(969,28186771550),(970,16175112400),(971,1026919683100868776),(972,1085468127255666827),(976,932356183070220359),(977,6936818045462168944774),(992,5608467799828595679289),(993,626468388938756412872705859722),(1005,4612194984015461744688),(1006,2454461270237363581950908420382726),(1010,65289410679054060817121425),(1019,55616380669045303061651592),(1020,927821796849270862),(1022,819735405792378934),(1024,72846340947976033335107729),(1026,65977879126102),(1028,963869287847886934),(1030,932356185352691847),(1032,1035945575999725773),(1036,15089945614031377539106),(1038,1012721393541574235948188811274),(1040,1135006073687965820),(1041,15089733922307694616582),(1042,103366643826845),(1044,1441220608355901472),(1046,1711543788650274848),(1047,14315123789751940145186),(1048,125359426699421),(1049,1441222253059768345),(1050,14905419600110645796898),(1051,102816485294234),(1052,113259362115600),(1068,8265105217604838694970),(1071,1058469621383159953),(1128,113812742299790),(1129,131953073455153),(1130,100949475365906288218857546),(1131,196819561537603),(1132,196819561537571),(1133,15302598865),(1134,113813011112078),(1135,3383583),(1136,2629919),(1137,4722848419710780194863),(1138,9150621011627119288416),(1139,1085497268072161425),(1140,157788508913696),(1141,819754099772031030),(1142,38690238436163495139868704),(1143,38690090862208706440200224),(1144,15975389326820925243409),(1145,8486466158036507517062),(1146,596756014164352414424990097547),(1147,12987084341976047943712),(1148,1585337444088873040),(1149,3505147117172846493718),(1150,2892063),(1151,27717009502),(1152,76171182131347188388020378),(1153,563016480183746616),(1154,576514084926259232),(1155,4722803383716452892704),(1156,623994323983120657236835778614),(1157,8855473062466563088465),(1158,3481959),(1159,4722848424660931493926),(1160,4464634545523806421080),(1161,15200693644017212915768),(1162,8412692695292820635790),(1163,139100771664029),(1164,544987235649716256),(1165,3547423),(1166,1058448728514674830),(1167,11142297321521979711530),(1168,118211057508499),(1169,28723642462),(1170,14942159963120948363279),(1171,2914801762269296590870),(1172,114363101986887),(1173,11142315338119512449038),(1174,15033565217),(1175,1020099166546597750554042433568),(1176,1013423728900579470),(1177,1396182408629731366),(1178,792729752825897095),(1179,3505147116621345792022),(1180,2629947),(1181,4612122900030594367530),(1182,1139543212648366288),(1183,1139543212648317130),(1184,4722789847625044770830),(1185,1085491219751624864),(1186,1139513522008596634),(1187,963850593868234838),(1188,10201325592),(1189,55314591967526261657600136),(1190,2892097),(1191,75264524628598617919791264),(1192,3449143),(1193,3121439),(1194,1040449173881274425),(1195,2580767),(1196,123157785616442),(1197,16913268865),(1198,123155839418464),(1199,1134987379708313724),(1200,1008886590141939808),(1201,1288114711418036256),(1202,9335079445721024561305),(1203,3481903),(1204,8892375592454631850127),(1205,138552827412575),(1206,14362984543),(1207,3383607),(1208,68916704763853643288092819),(1209,767614100285683728870908674075),(1210,1292580925502537766),(1211,2810143),(1212,3209985700644520198170),(1213,1085463728873414798),(1214,38689426680315922522431502),(1215,1117010367546572857),(1216,9335079440223802351815),(1217,1396148323769171990),(1218,9150593984536427307062),(1219,3416445),(1220,1058449279075868826),(1221,14315123807345938333762),(1222,16980418748),(1223,1058448728581857446),(1224,172627285434394),(1225,455612715245090992391564951686),(1226,1630433364417462346),(1227,2744607),(1228,9187528005075795230806),(1229,138555109933185),(1230,136355549806721),(1231,16644833409),(1232,132505715474608),(1233,126457662455903),(1234,113259898847265),(1235,15369683039),(1238,13208413754460270542886),(1239,136353267253343),(1240,136353804124255),(1241,132505110683753),(1242,1053965465020031072),(1243,9335079440223466766478),(1244,4722929496602325114974),(1245,132506722107441),(1246,1135020363916157006),(1247,467997858884264306003884032134),(1248,9150670557827942449320),(1249,1035930179346415643),(1250,576512431497592846),(1251,132505715417264),(1252,131955220676703),(1253,8892380109248801398926),(1254,1139543212648317098),(1255,3383659),(1256,129206509420686),(1257,1040445877024571527),(1258,1414189110826229786),(1259,1116992773615460380),(1260,596758434119240261596547211430),(1261,3449203),(1263,8634044613675988443274),(1264,968389381894357081),(1265,11142315338119445266446),(1266,76171219020309195453202601),(1267,1053957775351300234),(1268,25502392441),(1269,932356186829086859),(1270,833263249520951440),(1271,68727261823008),(1272,125359426773199),(1273,1053941280395296874),(1274,4612172466017593450570),(1275,3039543),(1276,1026944424595808416),(1277,1058448728581857422),(1278,113812742193233),(1279,1135037413930401964),(1280,102816753819802),(1281,3121529),(1282,118211325395022),(1283,226507985715232),(1284,62128715587616),(1285,129206710821018),(1286,8633918497494601515146),(1287,1085492869623087313),(1288,2028404384168011861222355525255174),(1289,2170465435547780508135207559380998),(1290,13872528070708245995576),(1291,3416435),(1292,1117005969499996217),(1293,16616688715104353277841031299877453839),(1294,8053899350),(1295,1117021357562339383),(1296,4722582681493101084686),(1297,828762947891413043),(1298,936862533691826311),(1299,1666400589724663858),(1300,8633913992245169733770),(1301,208915598811243),(1302,13208332681418425950255),(1303,1396148323836420118),(1305,176475576025114),(1306,9150639005139001606187),(1307,1884387),(1308,129207784136843),(1309,131951059410991),(1310,1139539913509257405),(1311,16710811702),(1312,1666385743700254775),(1313,2040035),(1314,1859767),(1315,8412728726839155613899),(1316,1855553418979311648),(1317,16980410568),(1318,13577366650333239574576),(1319,125359426838728),(1320,125358889861320),(1321,968388282987135177),(1322,1080963428250878096),(1323,74962293209726508034818248),(1324,10551929466763845304337),(1325,1121521666642092236),(1326,846779546028318867),(1327,125359426838743),(1328,15302664392),(1329,7626810007715084128178996790558776),(1330,129206576603334),(1331,1914056233065988110),(1332,96768768655375),(1333,963886882047082642),(1334,134702859387036),(1335,819734300642893839),(1336,14094540954),(1337,1288077324331466777),(1338,3468253625724946227214),(1339,576514084926324768),(1340,3209985700644520198158),(1341,175930249510944),(1342,916185040805901156987932467227),(1343,13356005721448725102666),(1344,9298244509318241878224),(1345,134702725243050),(1346,1053937981860438159),(1347,10551960980964577091606),(1348,85772108693537),(1349,114363102093451),(1350,13577312604388730871887),(1351,61057026490673648194666635),(1352,13577348635934797389872),(1353,71031291808897980798419078),(1354,27918336094),(1356,576512433309761562),(1357,4722789853673566847002),(1358,238052656480288),(1359,76473708761182573218447534),(1360,114363102478471),(1361,1085491219147604103),(1362,1950088878576943126),(1363,8486466158589753508040),(1364,13577312604388260962351),(1365,8486322025257252274310),(1366,13208413754460270772294),(1367,7302553858654636807934968194465862),(1368,1139543212178251952),(1369,1396163716999209010),(1370,1085468127255675049),(1371,132506990280809),(1372,1288072926284955665),(1373,68725785362464),(1374,63476206430597398605807754),(1375,576512431497625622),(1376,487304290122605574901487157182466651111458),(1377,132505111232621),(1378,797232803033186448),(1379,1135039063265132746),(1380,9298240006267967471818),(1381,792729753094414482),(1382,1026944424662507673),(1383,544988887534665760),(1384,2271889873848535090615370251567138),(1385,132506990739537),(1386,1085496718383251629),(1387,846779546498138282),(1389,1085495068646301872),(1390,576524530555273298),(1391,103916064104594),(1392,132506990485703),(1393,132506990485680),(1394,67963555842068352477073370509482319890),(1395,1378133375638200343),(1396,139104395698352),(1397,132506923581645),(1398,1085481322938507406),(1399,932341891634348177),(1400,8389599326),(1401,842273197286178962),(1402,109413622153383),(1403,846779546028187787),(1405,623994626214584604382704558251),(1406,14020102025499160289337),(1408,1049465169229701254),(1409,9298244509318174605513),(1410,15302459549),(1411,247605539200129040543652315146),(1412,1040428282691272873),(1413,188022327394323),(1414,1085494517279621265),(1415,136904500322521),(1416,103366643761299),(1417,8892393620597372199057),(1418,106394622638955428831830048),(1419,1139544862318100653),(1420,9335092958169510043847),(1421,1135024761962668127),(1422,968388282986668167),(1423,8670987639222433071242),(1424,1896072624640639014),(1425,1085481323207401670),(1426,134702389682322),(1427,1135039063265132751),(1428,12212194965348715659298),(1429,9335169526511208620205),(1430,896344759033901351275193958474),(1431,1139513522210095258),(1432,4722632221638757974042),(1433,1135011021960085660),(1434,1135011021960126620),(1435,98416425255046),(1436,1026934528051200142),(1437,14020102025498824892461),(1439,842273197621723275),(1440,788210208669253766),(1441,1396148323836420134),(1442,1441222252724199441),(1443,138554573168812),(1444,1612398074918617126),(1445,129207784562858),(1446,1612416766616289318),(1447,4722789847626051567654),(1448,29922832695026112912244742),(1449,8412557571358597644445),(1450,117661301424274),(1451,4612231017761222754360),(1452,8486511180284925698087),(1453,9298244509316563935374),(1454,1630362445917511722),(1455,117661637238923),(1456,916151800548483178192161341490),(1457,1121528814205796553),(1458,113259361722383),(1459,12322888959833724805134),(1460,576504186167099414),(1461,927843788289327131),(1462,1080966175620202523),(1463,1008892084880891931),(1464,1085496717980573866),(1465,138554572284028),(1466,12322934001327489499150),(1467,6774919088359350094984720541106190),(1468,8412526042313250930856),(1469,6936818046562150334610),(1470,56826413423925238221193362),(1471,842269349062525062),(1472,846779546095444138),(1473,1139547061341356205),(1474,76473708756678421285077169),(1475,111062688153747),(1476,102816753819818),(1477,9334894774494990540970),(1478,6862977020473640075402),(1479,842269349196808334),(1480,1080977169931051089),(1481,8892375604000980631728),(1482,9298001285247925452954),(1483,4746529559774594979481672800354320),(1484,8634004066435935133834),(1485,1035927977034801206),(1486,6715263404610951700495),(1487,9335151511563211866284),(1488,117661301694603),(1489,8634004052691838460042),(1490,1058470170803527855),(1491,1053969871657287846),(1492,792729753027223687),(1493,96768768532615),(1494,1085496717980590253),(1495,117655865122873),(1496,1585329197751590944),(1497,1026944420635943057),(1498,65289410570967669760229521),(1499,9298244509318174744777),(1500,1139547610761617589),(1501,1139544862318485692),(1502,932341891634348167),(1503,1117024664621359272),(1504,13355929156955920621615),(1505,129206576603278),(1506,1013423729169260689),(1507,1026919682631098536),(1508,1117024664621293736),(1509,1117015863091470423),(1510,1117015867252736089),(1511,1121528814004633825),(1512,139104864895004),(1513,8634085150470546735193),(1514,96768768655499),(1515,1085491218744606873),(1516,128104850071694),(1517,9298280541963685331113),(1518,8855364996965891448886),(1519,918845935957803149),(1520,8412728725739174199456),(1521,927841582420713487),(1522,175930249445408),(1523,1121528814205788361),(1524,563016481660305502),(1525,563001634427650090),(1526,1080994218401956011),(1527,1612347497450889254),(1528,1058471270650429582),(1529,21542969465),(1530,7489941103260308619359),(1531,96768767614991),(1532,59487841451501625295229686656497401895),(1533,16175112368),(1534,9298194954321929101383),(1535,1540348726613663766),(1536,614091105974070521880817033383),(1537,14094123083),(1538,1135035757280157795),(1539,9298276032309361516649),(1540,936862535235526801),(1541,68727597367328),(1542,76473450479738993033724076),(1543,9298240006267967209642),(1544,9150639029324163661929),(1545,564555066033151200969620537478),(1546,1116991675178483832),(1547,9150427318911669158008),(1548,1135024761962668118),(1549,1058442681200779430),(1550,130302598029450),(1551,62871780364736984255660168),(1552,117660294930571),(1553,138555109974133),(1554,511826555561590536343259357589864579014712),(1555,74960337634145321691955320),(1556,124806650757288),(1557,8412557571359201657000),(1558,1135039055613829232),(1559,13208413754460539248710),(1560,111063292403859),(1561,1058449279075877039),(1562,15089733908563463725062),(1563,75264229273503114548084790),(1564,8670811983992216232071),(1565,842270998262898835),(1566,1053955572838252627),(1567,846779546699481258),(1568,76473708756678421285118124),(1569,824254950485901447),(1570,9298240006267967250602),(1571,842269899086971035),(1572,8671005660219488985288),(1573,927840490828922958),(1574,8486430115490425069607),(1575,75264635327079107953885337),(1576,132505043869835),(1577,1008905284121591904),(1578,117659959230487),(1579,123154966257689),(1580,1035926881885814886),(1581,11142099159290017587238),(1582,9150620988537844391975),(1583,1085495067438088337),(1584,4612194984015730294826),(1585,13208350699117684908079),(1586,1396163716999208998),(1587,1441222257086423072),(1588,175930450829337),(1589,11437247068317056942099),(1590,14351864159359312551942),(1591,10847144907794660253719),(1592,10551929466763308433433),(1593,968367938397724810),(1594,134705208270977),(1595,1008919572671488015),(1596,747786514375139103323181146126),(1597,16644964481),(1598,126454038577185),(1599,25502392428),(1600,1139539910891790493),(1601,76171182140359338062487722),(1602,8744598960837414461610),(1603,128657222615135),(1604,846779546430816403),(1605,129206576603151),(1606,9335016375533689962582),(1607,1058460275534323857),(1608,51680335159311),(1609,12483747926),(1610,1040445877024596103),(1611,6973693518111768363158),(1613,1914089222441812010),(1614,932341891634380939),(1615,824255500577259655),(1616,932345739992227975),(1617,129206576603271),(1618,14362820703),(1619,2028404386283927211470834052063238),(1620,1026944424125636753),(1621,8892294512816187367510),(1622,11806492698165737947153),(1624,1013428677307007121),(1626,1035951623716331725),(1627,14351864157160289263626),(1628,9187505493131415617696),(1629,9335137998015349260457),(1630,68915671633582329186009230),(1631,1049465169229701263),(1632,96768767647783),(1633,1121521666642092189),(1634,1396207697464320050),(1635,932341341543014539),(1636,9187505493131415257245),(1637,503638508511075218679651362702857299361826),(1638,1139543212648169648),(1639,108202661326189092844003375),(1640,117269494108169190139822114),(1641,4722789864667475001361),(1642,932341341542989959),(1643,1049431081818857606),(1644,100949106403997718168084494),(1645,1121528812259319953),(1646,8634040110076361064586),(1647,824254950418817166),(1648,1080943082922696719),(1649,8892357563211104788625),(1650,1067478468093370536),(1651,38689795628729638756933664),(1652,4722722293081549570065),(1653,1116992772810154000),(1654,123159664664662),(1655,76472970648196653763477643),(1656,55617266144289887205113992),(1657,8412670174545568653407),(1658,1085481323140030609),(1659,8264983604474263158880),(1660,123155772473377),(1661,13208332681419566997542),(1662,138552290541663),(1663,8855491110951476633678),(1664,9150404814659709632569),(1665,53332622573597),(1666,1080962878159519856),(1667,927827291655487521),(1668,9298244509318241558704),(1669,8855491099955487432747),(1670,16980181173),(1671,9150593984536695742522),(1672,837755302261776400),(1673,1116976278525370391),(1674,8855473044873370263623),(1675,7140022261010161706786314215211040),(1676,708163969013839111175342243872),(1677,9298122867041077305433),(1678,9298240005716868702286),(1680,14020660539479160782934),(1681,8670987641971212140682),(1682,16913440948),(1683,76171477301707687473119288),(1684,9298212957725321977899),(1685,12281905238),(1686,76171219020334484220641449),(1687,8855139796093801996316),(1688,8634085101539662078048),(1689,86441664482177448709169177),(1690,15680196381248863199246),(1691,846779546699489450),(1692,842273747645841542),(1693,9298167937122211668057),(1694,15052930516600733884422),(1695,172627285393437),(1696,172634801659954),(1697,74961665921321318558793817),(1698,9150666047630171045977),(1699,126458199326815),(1700,8633913992243559088167),(1701,131955757547615),(1703,623994324019996159026714984582),(1704,1360149213027319846),(1705,4706053881015717925517962442309766),(1706,128656685744223),(1708,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a043fa893710d1 0xdd41248241067e 0x25240c480ad0bca 0x9e40b084e909ce) (w 0xd0c47d86848483 0x25c463981a9034e 0x100c23f81570482 0x184c28d81610976)) (q (w 0x13741e483ab0c2e 0xfac2bb855700ea 0x2cdc07484e714ca 0x136424d8421004e) (w 0x18941ef84950726 0x138c27287950702 0x27d20abc15304f2 0x41c0c480ad1586))) (q (q (w 0x233c4638741100a 0xf7c24d802702ae 0x299421083c909b2 0x1e541c083930c4a) (w 0x13a427184e509ce 0x9e424a851b08fe 0x1ada0abc1530c26 0x22dc4578c251406)) (q (w 0x6bc0d988b31176 0x1af441d4241836a 0x1a0443488c91186 0x6ac1a9822d067e) (w 0x2ac1e3857b035a 0x13a44a481890132 0x9041c0851b02c2 0x138c272864d09ce)))) (q (q (q (w 0x108403a84dd04f2 0xf1a055c41b07be 0x25c408881a50af6 0x2ac48441118936) (w 0x126c01381110792 0x106c26c83df0842 0x90427183810726 0x139c25d85230b52)) (q (w 0x184c30b81570c9a 0x139424a81530a36 0x166c4fa40ab84f2 0x230446588c70a3e) (w 0x106c1e480ab119e 0x16a412083810726 0x148c309861702ae 0x139c32681530976))) (q (q (w 0x2ae13c84e309ca 0xc2431488f10ef5 0x126c63989491512 0x2b1c2c784d907c6) (w 0x1d6c2cc859b1aaa 0x26bc4d185f90ab2 0x20e429186130c2e 0xe0422789c90766)) (q (w 0x1e242858cfd141e 0x138c27284e70c9a 0x2ac28b842509d2 0x156437c411184f2) (w 0x22dc61188ab115e 0x16a44f888b31176 0x111c29186130c2e 0x9e427284e70222))))) (q (q (q (q (w 0x2ebc055c0ab084a 0x15541508cc48223 0x18a465285570686 0x1ddc2c382030222) (w 0x1e043c386d9139e 0x352c2cd863b0f16 0x321c5db83c909ba 0xe54532841b0a42)) (q (w 0x19344d8861d1636 0x139c4b585090316 0x269c1c0896d13e2 0x2ac13c84e309ca) (w 0x2b4130809e8223 0x2f0c67983e10b2e 0x139c2e4823907ba 0x290c271838113e2))) (q (q (w 0x13940888a5b13f2 0x9e405589a712da 0xb845a4841a82a7 0x1e3c53f85f10792) (w 0x18ec3c08737139e 0x55e2cd851f0c9a 0x18dc1db8bf50835 0x147c17e81570bee)) (q (w 0x2a743c541578b36 0x321c0ab89f902c2 0x54c6a58a43164e 0x25ac4f886111a8e) (w 0xe044b6850909ce 0x9e42728a5b09c6 0x28ac08880ab134e 0x352c5218b27190e)))) (q (q (q (w 0x139c4b5811102a6 0x2ae055896d04f2 0x24ca088c4d90839 0xa9449941538386) (w 0x67c0d38d4e82af 0xf1c0fd80428317 0x91403840438bce 0x20f2120c0b1016e)) (q (w 0x161a122c84d13aa 0x28ac44c42798b36 0x213a184c893112a 0x88455543b79456) (w 0x125614587a687c3 0x23fa25dc39f13a1 0x194446644bd8156 0x194c46545098cb2))) (q (q (w 0x59c3ce450b8ca2 0x1f43de452382e2 0x5bc62b87cc8af7 0x18ee0ba887a82df) (w 0x1f32326c1751141 0x5b43df465982da 0x5544c38afc8d03 0x5560558a9514ee)) (q (w 0x1a1605581c30d15 0x1a02284c509119d 0x34c4451468182ce 0x1af622a87188d17) (w 0x1be60ba81670fcd 0x45238cc2971619 0x2b8a39bc0dd020e 0xc34336475b8b5e)))))) (q (q (q (q (q (w 0x1dd613f835c8ecb 0x233a0bec42b02f9 0x14223bbc6570cba 0x23434245098a16) (w 0x1ed40e187a48a17 0x1df60d58d2c8ef7 0x146a3c3c1db1269 0x33fc2c24789897e)) (q (w 0x229a3c5c8891106 0x195c5b9468b8d16 0x22fc0e1884e8f1f 0x22fc285884e8f3b) (w 0x1efe683887a8a17 0x20563f8817b1145 0x211241cc1751149 0x2634525483b82ea))) (q (q (w 0x23ee2ba85e091e3 0x56247fc9bd110d 0x2ac0ae41598156 0x122e055848a82bb) (w 0x56a288c0ab0a21 0x2ac0af415b8156 0x144e055851282bf 0x1242247c0ab091d)) (q (w 0x2ac49744918156 0x1036055840c9213 0x102a207c0ab081d 0x2ac208440b8156) (w 0x24be05589408823 0x2aea49ac0ab1389 0x2ac53b49378156 0x25260558a749283)))) (q (q (q (w 0x2a1a481c0ab1205 0x2ac37b496b8156 0x25b60558be88def 0x1e4a354c0ab0d51) (w 0x2ac54a47938156 0x248e0558922931b 0x2b92327c0ab0c9d 0x2ac54d49a38156)) (q (w 0x26a60558abe934f 0x2dda01ac0ab0069 0x2ac48349ab8156 0x26be0558bea920f) (w 0x2b72487c0ab121d 0x2ac48249b18156 0x24460558910920b 0x2bc23c8c0ab0f21))) (q (q (w 0x2ac54c49bd8156 0x24660558918938b 0x31824e4c0ab159d 0x2ac47149cf8156) (w 0x1f6e05587da91c7 0x1e3227ac0ab09e9 0x2ac1ab478d8156 0x27460558b4e86af)) (q (w 0x32424bec0ab12f9 0x2ac2f749d58156 0x27760558cd28bdf 0x340a4fac0ab1a2d) (w 0x2ac24049f98156 0x280e0558a088903 0x349a0a7c0ab029d 0x2ac4dc4a098156))))) (q (q (q (q (w 0x28c60558d329373 0x1caa52dc0ab17fd 0x2ac086472b8156 0x77e05581de821b) (w 0x145253ac0ab19cd 0x9c13740ab8156 0x145615d82f5033a 0x123a53bc0271885)) (q (w 0x195c44c4a878e46 0x2a5632b88529513 0x179254bc6571185 0x14bc5074a998492) (w 0x22ee32b88ba9537 0x124254ec6571111 0xe24248497792ee 0xea61d48d529577))) (q (q (w 0x860158021078d 0x9b255fc02903c1 0x2b0e0f08bd50142 0x9aa263c4c70c6d) (w 0x572567c267197e 0x23f42894ad980fa 0x12b4258870291fb 0xd8c4a688f6895b)) (q (w 0x2d14470815a8963 0x24c2104add824a 0x2bc64d0851a95cb 0x103a57cc08d081d) (w 0x4940ad4997932e 0x2bfe37a836095fb 0x19bc0d182ff06b9 0x6ec0e082050416)))) (q (q (q (w 0x1bd4361825b04b2 0x45446d80b8961b 0x2cf648d86a89637 0x9c43c64b4582be) (w 0x2d3e10689a69693 0x2dce1dd83b514c9 0x33525bbc1d71239 0x26c0ce4baf83ae)) (q (w 0xaec61d4be999aa 0x2e8e09b8ba297d7 0x2e825fac1370331 0x16cc4804bff80be) (w 0x115c52549018b1e 0x309609289789847 0x231a61dc2ad12f1 0x2c3c3bb4c578a3e))) (q (q (w 0x131a630c95b1176 0x321e0d681f91a4a 0x165c05682611589 0x321c562c3dd1786) (w 0x111c4a18adb1502 0x318445d8611146e 0x2f3c4ad87770f1e 0x256c3bb878f1176)) (q (w 0x2b6e32b88689287 0x28e60058a3914d5 0xc7450b85f3098d 0x117424881890e3a) (w 0x2a743088a970712 0x2a5407f85731286 0x1e3c45d8a610c2a 0x256c630851b0eee))))))) (q (q (q (q (q (q (w 0x19ec3af44c79512 0x138408f832f0dca 0x28e458f8801098e 0x5842cb820319ca) (w 0x2d8c2718611146e 0x146c2b98239190e 0x2a5456d82ad1512 0x256c45d8a610c2a)) (q (w 0xcbe3bb878f18c2 0x7840118af5078d 0xd40e18926898f 0x184454b851b02c2) (w 0x9c43bb8c6112b6 0x24742c5832e8be7 0x3fc26385f304de 0x8e430a8c87152a))) (q (q (w 0x2a24530857316c6 0x22ec3088943153a 0x1ddc3c78c6112b6 0x2a02197c95b09d2) (w 0x1e3c4ad88bb179e 0x2b4050458b8eee 0x1b9c2b982390042 0x28dc2c5832f14c2)) (q (w 0x1e3c45d851b0c22 0x250c630895b0eee 0x256c45d878f0efe 0x340048c12815b) (w 0x1f44cb8ad8865f 0x1ddc30980ac8b17 0x2cc02c8c1c815b 0x198c6294059883e)))) (q (q (q (w 0x198c33088a28167 0x228424388448be7 0x198c44d886f113e 0x6bc0d980b2890f) (w 0xd2c05946e7836a 0x1dde0568bb90c96 0x184c3c7c4e7133d 0x1e3c0564801815a)) (q (w 0x22ee2ba87768f1f 0x8b454280050af9 0x249e331889e8afb 0x250e18f831d178d) (w 0x256e3ca84470dcd 0x21124cbc6631141 0x256251cc6631876 0x187c30a8487187e))) (q (q (w 0x7e42f3448785fa 0x2d744934a6b8aea 0x2a264ac8997041a 0x219254ac6631089) (w 0x139c2f94a97855a 0x18da56dc0ad153b 0x572535c57514d6 0x18da57ac92d18aa)) (q (w 0x1afa5aecc75063a 0x26c0334bcf8042 0x19e1ef8a8b070e 0x4944a88a2f0fbd) (w 0x25640ae8a390d32 0x30c44968c5500ea 0x1924676861511ba 0x6a431b831d05fa))))) (q (q (q (q (w 0x1cc2f3829d00ce 0x2cc40084f309de 0x2f9c2dd864314d6 0x110c3c78573179e) (w 0x256c05684e71496 0x2804514438795b6 0x19c1c384dd0832 0x131c14e831d0086)) (q (w 0x1cc53586370166 0x190c2d785e7179e 0x2f9c22185730b76 0x139c52584ef09e6) (w 0x18543088adb12b6 0x17ca021c0ad0f1e 0x2b2033cc7b099a 0x246c57a407389ce))) (q (q (w 0x249c28f85830e9e 0xf2403a85990c22 0xddc48a8a65132e 0x134c40083b506f2) (w 0x1784039899f0c2a 0x10c1e080670776 0xde41da80670e2e 0x292a021c04306ee)) (q (w 0x2a74056804312b6 0x11242f94043815a 0x121a033c0430896 0xa5c31b80350afa) (w 0x179c49e86490c86 0x15cc5f385bd0c22 0x10c0568a4b09d6 0x171c373899f00ce)))) (q (q (q (w 0xe1e4cf86130be6 0x6a43a4833912b1 0x137403a8097150a 0x1c5c48a8ae50792) (w 0x19241c08997076a 0x2b42cc85b90b5e 0x16f405982710dce 0xd44cf8cdb08f2)) (q (w 0x19c1c389a1052e 0x1782021c5f30086 0x17cc1c380430c62 0x2b42738067133e) (w 0x10c331887a8087 0xce63a885ac80cf 0x2e721c3c6631135 0x1b0c39c892b199e))) (q (q (w 0xd4544874f0e96 0x19c2f9829b052a 0x265c493851f064a 0x82435043bb84e2) (w 0x16140c881e90e7e 0x19dc29e8543155e 0x31542478721121a 0x18541dd80b30586)) (q (w 0xe1c2f985c70c3e 0xe2426989970a3e 0x13046768067124e 0x16ec24e83ab133e) (w 0x292c4e38b630b32 0x1b9c2f9899f015a 0x16bc1fa86c483d3 0x17cc05681e90cfe)))))) (q (q (q (q (q (w 0x18d43bb41e98dce 0x2b42d7893d11f6 0x22ea1ddc5f3133e 0x17cc4cf85e10c6a) (w 0xcec15086048783 0x161439f82030dfe 0x243433b8a17155e 0x315424787210e3a)) (q (w 0x187c24e86390586 0xe241c385f30b8e 0x18541d5806719da 0x265c4cf851f015a) (w 0x8b6610822c870f 0xe1c0598ad7052a 0x16ec2cc86150c92 0x17cc2dc84b70996))) (q (q (w 0x271c373899f015a 0x25641dd83c11496 0x17cc056892703d2 0x7a64cf86110dce) (w 0x7a21c3c6630f5d 0xcb20f4c6e711b6 0x1cc0f44237846e 0x7a60b68c7080e7)) (q (w 0x17821ddc0ff0b15 0x181c3178a0f0c86 0x31d416c86368783 0x179a16cc073015a) (w 0x292c37183f58ae6 0xd41c3829709d6 0x139c373808d00fa 0x123e3c78adb015a)))) (q (q (q (w 0x184c243822d0455 0x31d416c86370c92 0xa6c01a86110166 0x24f42e382970532) (w 0x13ac1c085730bce 0x1e3c27386e709de 0x8ae056807315b6 0x18dc1e3864315c1)) (q (w 0x179c14e89ed03f6 0x13bc27583810ae6 0x2b6c3c784e70dce 0x8b611580ad00e6) (w 0x8b416cc5bb16c5 0x1b9c27784eb0702 0x2b42738adb0f1e 0x9bc1f98760845b))) (q (q (w 0xea457a80210d2e 0x131c49386130a3e 0x16645ae86150c22 0xa541488b630166) (w 0x265c2f3822b045a 0x15cc2478043127a 0x1b9c27784eb0702 0x139c3c7807315b6)) (q (w 0xe241dd4021815a 0x184c54a892719da 0xe1c3c786150c22 0xe04010842508ae) (w 0x13cc27586e70df2 0x2b456d84e709de 0x10e1e484108043 0x2b401084e700cd))))) (q (q (q (q (w 0x19e25e8a488043 0x20f2039c07b02b5 0x2b663c886112fa 0x24d2059c9570659) (w 0x2f9c525422b8042 0xe1e3ca8a4a845b 0x1be431b82fd00cd 0x139c01084f30c86)) (q (w 0x36a1d4c5e704e2 0x8aa1ddc4d909ba 0x15cc1d4448780ea 0x8b63ca822d070e) (w 0x112c49684251209 0x292a1c3c021088e 0x111c2218387113a 0xd7a1d4c22d070f))) (q (q (w 0x12f450344438042 0x19a25bc021091f 0x241417e84251376 0x15cc43d87bf0c6e) (w 0x21fc0108a4b09ce 0x2412260c4f30752 0x21ec3df864315a6 0x13cc26083c10c5e)) (q (w 0xf061d4802110fe 0x13062eb84bd0eb1 0x1242263c28b06c1 0x8449144cd8e46) (w 0x162e07f89a88afb 0x26322dec1670fc5 0x65c2c445f38d56 0x843c646078326)))) (q (q (q (w 0x1034388864e8c5f 0x190e22585e48c6b 0xddc34cc88f14c1 0x1aae30c89548d43) (w 0x2c242a38ad51011 0x1b161118cab04ce 0x252a373cbd71061 0x179a01cc0390212)) (q (w 0x114405c46ff8ade 0x11f4073445180de 0xe8e01583a281cf 0x1e4223ec6770c9d) (w 0x99a38ec59b0ca6 0x1ca2390c26b157e 0x684501473f897a 0x48c65b47499056))) (q (q (w 0x1d3e010897c8e97 0xafa3b0c1a1126d 0x10dc289477781b2 0x133e26786bc8f1f) (w 0x8425e44f989f2 0x1efe5218c0e8d7b 0x2b5c12186ab0e41 0x88c3df81b10356)) (q (w 0x25fc02487490b8e 0x28744028b4c8d57 0x17dc4dc47bf8c6e 0x224c3c987390f7e) (w 0x25fc17e80210d56 0x1aae44c8843060e 0x127426885111115 0x25fc01081a10d56)))))))) (q (q (q (q (q (q (q (w 0x1ca442183050f96 0xe0c48746ab8d7a 0x2f0c2108893143a 0x21e421287ad0132) (w 0x222c5d885130f1e 0xc1c01087490342 0x139c35e87291086 0x68424746ab8d56)) (q (w 0x1aac0d08a068f7f 0x1aae01084bd0042 0x1812400c1db19a9 0x18e430888910a3e) (w 0xb8440c876f0612 0xd844bf830705fe 0x684403888d06be 0x160435585c71086))) (q (q (w 0x1e4c4ed87810dd6 0x18245cf43098042 0x12f418448058362 0x68431743098042) (w 0x124111826704e2 0xc2444986ab0372 0x105c2aa43098e92 0x192a355c26d0bce)) (q (w 0x27323a4c3471506 0x187c30e48198446 0x23ee0f68ad09177 0x9b42aa83b30745) (w 0xe8e2b781d30dfe 0x187c4bf80210f7d 0x2ee41ac85e28767 0x80c10c85850b32)))) (q (q (q (w 0x1efe62787ca86b3 0x178c18285b90c8a 0x1c84567835f03e6 0x210c0d083591702) (w 0x12f43758049111e 0x2254010864f0cee 0x176c3df43598612 0x2ee417e83050b72)) (q (w 0x9c465583630c12 0x147c25e86eb06b2 0x210c0d080491122 0x22540108893111e) (w 0xecc44b86110612 0xc2444a80491032 0xece29b8a1c86b3 0x187c2ab897f16ad))) (q (q (w 0x13741f746458b32 0x165c2ee8b81059e 0x23b23dfc2230b1e 0x187c0d0827112fe) (w 0x88c2c785990ca2 0x1efc2f348ed8092 0x23b458488090c8a 0x1245d682230b1e)) (q (w 0xff2322c309112a 0x24623dfc5e3190a 0x23b642181a104e2 0x25fc31486ef06bd) (w 0x68447687bf0aae 0x187c18488950092 0x226432288990ca2 0x1b9e0c186e6922b))))) (q (q (q (q (w 0x187c4bf84bd1225 0x23b41fe85571227 0x306432289150432 0x225402483b30ca2) (w 0xece1ac88990612 0xb8418046459176 0x24560d0878c9177 0x18d443c492784e2)) (q (w 0x165c21284150792 0x9ac5ed85e700ea 0xc2444a8721159e 0x2754173815c8c6b) (w 0x24344ed853f0be2 0x193c3c985571236 0xff448a851f0d52 0x18d411182191126))) (q (q (w 0x210c0d08021124e 0xd6418488950092 0x191444b83b31122 0x21e4223888a8c8b) (w 0x1c0c2128385120a 0x168c2d085e50ce6 0x14fc2c281bf0b32 0x155c48686770a7a)) (q (w 0x224c1fe851f0c9e 0x18d410182230432 0x21b4403888d0092 0xc2444a88430342) (w 0x842ff86011122 0x2d2444c85f9112e 0xd641d986450042 0x23b444b41bf8342)))) (q (q (q (w 0xb3c62383ee86b3 0x1b1430883591702 0x88c1848895146e 0x6fe02481bf0a42) (w 0x144c44586a11535 0x10941b086f30e5a 0x32ec49e82710042 0x1d245c588090ade)) (q (w 0x16bc0248a370342 0xd6618488950a42 0x292c371829d0eb5 0x9c42ab88ee853b) (w 0xa741c2c5e50bc2 0x2024304889712fe 0x17dc010888f0342 0x22542d7864b08f6))) (q (q (w 0x144c445429d8612 0x1bcc43c872d088e 0x1eb4212836119d2 0x6842b7829b127a) (w 0x9c40108a370a42 0x20241a3829c8767 0xecc65d429d8092 0x22540df882b053a)) (q (w 0x87c1018a370612 0xd66290804906b2 0x27ba1d9c307091d 0x210c18388990342) (w 0x14dc50e83591832 0x9c43b04359946e 0x241444545ff8bce 0x18d422986988c6b)))))) (q (q (q (q (q (w 0x109418488950342 0x87c0fe829c88a7 0x1244e68ccd127a 0x6fc1ac8309112a) (w 0x18d660c8912853b 0x3a43e580370065 0x251c17482ef060a 0x1eb45a880bb055e)) (q (w 0x22c03f827704e6 0x95c29f8075010a 0x1a141d081dd0586 0x15ac2b988090386) (w 0x18d444b85751332 0xc2444a88430aae 0x243435486d90d86 0x6fc41588790c9e))) (q (q (w 0x80c113821f0bfe 0x226418488950092 0x19020eec453053a 0x22641d0c4bd0f02) (w 0x179c1388afe8c8b 0x114c14e86448d33 0xd640ee858f0b32 0xffc2ed8c4e83bb)) (q (w 0x287214ec6091772 0x1d743d6807f12fa 0xbf418287cb053a 0x9c448c8067112e) (w 0xa7644a888f0342 0x15b41accd0d1011 0x16ec63188910dfe 0xa742f385e50aae)))) (q (q (q (w 0xc2444a88430092 0x193c486889308a6 0x6fc415887903ba 0x318c4cc8896853b) (w 0xc2442185570c6a 0x6fc327890d1056 0x224c354829d0d32 0xc2444a81a103ba)) (q (w 0x17fc44a41dd88a6 0xa7644c84530612 0xc1411684cb0f95 0x16e448c8067112e) (w 0x223c42181a1053a 0x179c13885e103ba 0x8b62298309112a 0x17dc60c8c8d0c95))) (q (q (w 0xd6214ec1a1070a 0x25fc14e86350b76 0x15bc2ab84530092 0x8b42b588970ada) (w 0x1e4a024c309112a 0xa764498c630e72 0x24342a0838314c9 0x155c14e81dd0c9e)) (q (w 0x224442181c3045a 0x6fc41584530092 0x3ec61a40498042 0x1efa0dfc15b02ba) (w 0x261439541dd95f6 0x266c4298851108a 0xd241a28b78845b 0x541048a10853b))))) (q (q (q (q (w 0x26a40ad832d009a 0x263436f89230cf6 0x127c25087028613 0xd6659e815a865b) (w 0x1e321c2c6551209 0x742229c0210516 0x2a1c49141d1852a 0x15f22b5c3890a83)) (q (w 0x8448345b98e46 0x17fe2fc87908bef 0xd7c14182870ec9 0xed41b9460986c2) (w 0x22fa31ac41f0842 0x59c1af46458a3e 0x2c4409c87268d33 0xf2a350c1d70f46))) (q (q (w 0x75c3d186a10442 0xd1c1a58d048797 0xf2e0e783cb0d43 0x147c06d845d1361) (w 0xfbc11088c50e4e 0x26c2362c8bf0686 0x147c48789a90912 0x47c19a8c0f118a)) (q (w 0x232c61681670d8a 0x8430a8a45112a 0xd1416d861b0fe2 0x6e44598c2b1a0a) (w 0x22fc1e581d7039e 0x90c62343cb83b2 0x1fc2362c3cb047e 0xbdc1a146ff82ce)))) (q (q (q (w 0xf2c11f86c505ef 0xf2c0eb87a28797 0x4b409887268797 0x75c34683ca8d8b) (w 0x1a360b8878c8797 0x99c0f982431a09 0x34dc17d474985aa 0x1d864ed8b608ebb)) (q (w 0x99c19887930db6 0x1e4a3b2c2a1131e 0x1ee23b0cb850ec2 0x1d9413882930d1a) (w 0x163c3b047658356 0x8641338243048e 0x28dc30a87651a0a 0xad415083cb0c32))) (q (q (w 0x9c403342478042 0xbec3a4875c8ec3 0x1bfa3a4c3cb048e 0xc641af8a63069a) (w 0x12f468286eb0ee6 0xbec17e802105aa 0x8641e5861b0c2a 0x34123aec2470e92)) (q (w 0x28223b2c3150632 0x1d943ea84a91882 0x1d2411182190eba 0x185430d88cb112a) (w 0xf2c12382fb05fa 0xf2e0b68934848f 0x9bc53b805b0e4d 0x59c4d444a9848e))))))) (q (q (q (q (q (q (w 0x75c36287f10042 0x3a41a1811f0952 0x24ba254c24717d6 0x9c43dc802102e2) (w 0x99c28a80750122 0x3a425482f504de 0x2ecc3f842f5848e 0x59c3ea88a30f72)) (q (w 0x1e340b6817502e2 0x22cc17c826d04e2 0xf2a254c2470042 0x1c9c08287d50042) (w 0x3a42548075004e 0x91e17a82470442 0x285c17ac0211319 0x12a60b889348797))) (q (q (w 0x162228ac167126d 0x59c3f7447d88fa 0x1d2618388668d8b 0x293a3aec02100cd) (w 0x1fca3b2ccb1099e 0x2a94354479182ce 0x1efe2fc85f08f5b 0x269a3e5c203135d)) (q (w 0x255c69f4807855a 0x194e32989229013 0xf02415c2951611 0x544195467f8cfe) (w 0x1bdc6368cd09087 0x19f415188431352 0xaaa151c0210d52 0x35c4f342ab87ba)))) (q (q (q (w 0x462421c00b026e 0x6045da48798076 0x23b61ee88dc911f 0x88c13581f11239) (w 0x23be521858e83e3 0x1202489c49d0c6d 0x2942240c30502da 0x245608981170786)) (q (w 0x1042493c12d028d 0x25dc053492f811a 0x236c4d0493581fe 0x251e5908792927b) (w 0x99c4a5c2910f2d 0x19624aac2b5156a 0x26d444f465982ea 0x256e13f8a4c92b3))) (q (q (w 0x25521fcc3f917bd 0x129445149778442 0xf6e1ed8592894b 0x228a4bec1751139) (w 0x163a217cb91085e 0x2bf43fa497f8446 0x1124664499790d2 0x144794999830a)) (q (w 0x266e404896a91e7 0x311a4cfc4470f29 0x6c45c549a1866a 0x15962b28b92936b) (w 0x17065f689b50b81 0x1a5604e839d0d29 0x14424dcc3771495 0x15d42f349bb8946))))) (q (q (q (q (w 0x27b604b86be8aeb 0x342a503c53319c9 0x13cc37c4a0984fe 0x20961a688249473) (w 0x8e2524c21f16e1 0x58c518423986f2 0x19863308c669463 0x26e23c7c65f0f1d)) (q (w 0x196c086437f86fe 0x26e60058ba2821b 0x1d923e1c00b0f85 0x19742594765830e) (w 0x197630a8ad68967 0x2a0249ecbfb1279 0x1e5452b4a4d8f2a 0xf5e2da83d6949f))) (q (q (w 0x2b722dac1930d69 0x14a447d46b582ce 0x1b3e32b86ce91f7 0x298a2dfc5c10b7d) (w 0x19544a045098a12 0x1cae328872a8b83 0x117a1d1c2950745 0x841b0445f86d6)) (q (w 0x2ae33180aa94a3 0x55247ac18111e9 0x195428941558cc6 0x237c3758a508cab) (w 0x187c086466382ba 0x17fe32885fe821b 0x29d21d0c6570741 0x88c48046578cbe)))) (q (q (q (w 0x23a6474815a8cbf 0xd2480c07b04fa 0x9244ff4a57811a 0xd2c1a38c2894c7) (w 0x23ee13988fa94d7 0x29a253ac0ff1575 0xe1468d4a6984e2 0xe240214a77920e)) (q (w 0x227c4ac89468087 0x7fe0ff8320928f 0x2a063e3831110cd 0x2a16003800b0141) (w 0x5cc543c42d1209 0x229447287849513 0x20f23c2c99d1146 0xc1c46547498e92))) (q (q (w 0xc1c53d499d909e 0x2a5608387f69517 0x221239bc4b90e6d 0x8439f4a9b811a) (w 0x2a7608380da8e7f 0x9ba4a5c2951295 0x34544424aa597d2 0x2afe07f884a9577)) (q (w 0x5f6288817d11f1 0x1e322bac2950ae9 0x8ec33648d391a6 0xd7c0f58641105a) (w 0x8cc2da48f986c2 0xcac194805115a3 0x4f61d8813c95a7 0x1c721d8c4cf14c1)))))) (q (q (q (q (q (w 0x32a4664471d8bf2 0x32c4267837295ab 0x3744934373978a 0x13ec6548be0899f) (w 0x21343a388c6924f 0x2b6e1c48c2e8e8f 0xb5e08d82d70229 0x19ec4208ab90f49)) (q (w 0x2b764d4892301fe 0x1e92572c20d0bdd 0x5c457f4af582e2 0x2bee0108a3b0f72) (w 0x146a590c27f0ba9 0x144259ecbbf1792 0xd841af8513027a 0x237c34886eb0e52))) (q (q (w 0x316c33643618d2e 0x2d3617f8303105e 0x2d5e10580850d09 0x160a5aec0f918d5) (w 0x14fa1f6c3e707da 0xfd25b8c1ef03ce 0x1a621fac3810b4a 0x147c4304a339466)) (q (w 0x2e6c4264b8190c6 0x241e25189069717 0x10b403e8d350d35 0x83448f469b95b2) (w 0x11e45b98380841b 0x2e6e01086a89723 0x10422b4c7450ad1 0x1ae410b4b9d8e26)))) (q (q (q (w 0x2e8e2748680973f 0x14524cac3c91329 0x80466b4bb584e2 0x2efe0b887b88403) (w 0x5c43cd87b30dcd 0x30041364bcf82da 0x2dde04e8b7697bf 0x19a5f0c4e90a45)) (q (w 0x32f450081350a46 0x9b4138802105fa 0x12c618884b097cf 0x2fa63e888c1113e) (w 0x231c3e984b11141 0x24b45e58be906ae 0x108c21284470792 0xbec084802f144a))) (q (q (w 0x840d682b5053e 0x9c466a82190406 0x2ddc30c809d04da 0xbea14fc1d70c2a) (w 0x2d542118337005e 0x12c60eb8cd5013a 0x161c1ab859b1185 0x17e441484a69797)) (q (w 0x1edc4648a9102e2 0x21cc40988c7117a 0x2e141c084711796 0xbec0198331072e) (w 0x185413882030042 0xc4403344718c32 0xd5c46087d118fa 0x289421285d71822))))) (q (q (q (q (w 0x1dcc33b84710212 0x12f432786f50eb2 0xa540fd82470d52 0x8414f832f03c6) (w 0x9c466a82190406 0x2ddc30c809d04da 0xf241e981d70c2a 0x2740eb8be70962)) (q (w 0x19c17e84b0853f 0xd5c0b880678792 0x843d988ab115e 0x9b41388cd50406) (w 0x2ddc30c809d03ae 0x684033835688e3 0x11c414f88911126 0x2ddc10182710c32))) (q (q (w 0x2740eb8cd504da 0x2f8449640678042 0x148c289429f8c5e 0x2a8409a87af084a) (w 0x14fa238cb551546 0x160c1278599156e 0x147c23883c906ae 0x9c451d827d0f6a)) (q (w 0x24342be872d053e 0xd430c864f0cee 0x2bfa14fc02100ce 0x1edc0b8827d84fa) (w 0xd401086a9053e 0x11c4469429f80ce 0x19ec396815b00f6 0x47c01a80210afa)))) (q (q (q (w 0xf745aa81350a46 0x292a033c067053e 0x112c2c68b270a66 0x18645e188ed146e) (w 0x292a14fc09707ba 0x5d44824471888a 0x8423884a7913a 0x2eba238c449084a)) (q (w 0x2c842c280350406 0x1a2c45188a112b2 0x2412258c6190042 0x129c2588b050df2) (w 0x193c3ac867708e2 0x112c2228449097a 0x11c614f8021084a 0x228c45089591659))) (q (q (w 0x80c33b8b530536 0xdc1ab80b70c9e 0x196444e88a1113e 0x4d45aa83c909d2) (w 0xa7c30c80970042 0xdc12040b782c2 0x2dc37c868109ca 0x11c404b816102ea)) (q (w 0x280c01a40b780ce 0x80c5e58b96894f 0x129c66a826d0526 0x29415082b516c2) (w 0x285c3278677012e 0x10ec0108619131a 0xf4c4e9829f016e 0x25c2388aa1072e))))))))) (q (q (q (q (q (q (q (q (w 0x1854002800700ce 0xbc17e803105f6 0xc3c1868a128877 0x23144658b0b06ae) (w 0x21d445888bf112a 0x293c67180588963 0x129c25840598f2a 0x12c64918723049a)) (q (w 0x335413683311709 0x58402c84b1006a 0xad421d84f30482 0x94017861505f6) (w 0x841c183970062 0xf4c4e9829f0026 0x25c23882fd1542 0x1084002800700ce))) (q (q (w 0x25c2388aa10792 0xd2017c00700ce 0x2dc2474031993e 0x1c002802f0042) (w 0xbc37c848e80b3 0x139c02c84f30042 0x5b43eb402f80b2 0x13040ba88e480b3)) (q (w 0x228a033c02104fe 0x19e03380b782ea 0x229a120c27d0d51 0x33c214fc8a309ea) (w 0x11e408a42b5862a 0x1b4058843f01ca 0x3941cb84d48877 0x75401c838b0066)))) (q (q (q (w 0x25f415a843b0012 0x25c01b861b0df2 0x42430a8161125a 0x75600284748073) (w 0x282a01cc0390cb1 0xf82067c0d3019e 0x99a15ac0050136 0xe2e0eb82190522)) (q (w 0x1cca1f0c1670fd5 0x1d9437c443b82ce 0x11c61f085230d02 0x1a0429187eb0761) (w 0x2ccc4c444758df2 0x6b452a44b187de 0xe0c03a89348983 0x12f4375835c89ab))) (q (q (w 0xc3418785a68e67 0x1e564de87f28b4f 0x1eda3d9cc830b1d 0x10944d948918516) (w 0x22ae30b82289127 0x234e463859b0741 0x5740ac807918d9 0x249e0c2892680f3)) (q (w 0x30ca49ac833194d 0x26ce11187b3188a 0x2982512cbd714c1 0x348a4a7c4e5129e) (w 0x223c5824a558556 0x1a4c09e4aa381ba 0x248c2e08385091e 0x74c14a86aa827b))))) (q (q (q (q (w 0x9c48e448f8ade 0x255c57e456f805a 0x10ac1c246939a7e 0x1d6e3ad8a4a8d57) (w 0x195c2158485081d 0x1c042558940881f 0xa0c21a84330346 0x12f437588290966)) (q (w 0x75c0ec810c8867 0x9b42a68420886b 0xe7404e84228967 0x12cc2f3454d87ba) (w 0xa458089688967 0xa64c789fb174a 0x30e24abc3951645 0x151c2c7496983b6))) (q (q (w 0x176c56745478bc6 0xaa423085f48bb7 0x1d443a986650dfa 0x7b42e585ad0eaa) (w 0xebc02780190476 0x1b0c5f7825d13a2 0x285c327890d0d52 0x147c23e83e9131a)) (q (w 0x11862fc87d68553 0x1e043ec86510c7d 0x1f5c3288461097a 0x118627386130fb2) (w 0x19461458171126d 0x19f45a18cc10651 0xca2354c2ad0db2 0x1bf61568b43049e)))) (q (q (q (w 0x1d4e3d2807d1081 0x26363dd807d110d 0x5ce3dd81731149 0x263e3ea80f3109d) (w 0x11232dc65b11ed 0x126c08c850d004a 0x1160778460804b 0x107a169c2d30579)) (q (w 0x2b8c47849fb888e 0x2c06153832a956f 0x1b42590c0ff0091 0x2744684045808a) (w 0xad460b46d1873a 0x1d455542b58c2e 0x22941b987ba91a3 0x58c0b481650fae))) (q (q (w 0x58e3f988b702c2 0x1d022c5c58b10a1 0x162a591c8010272 0x11fc4798741005e) (w 0x162e0108b23023e 0x28dc4878ba5118d 0x9bc4f581b90706 0x84460809b00c6)) (q (w 0x1b442c5889680c7 0x18e59180630e82 0x572135cb4904d5 0x121c135458b80ea) (w 0x5c45a4426b8042 0x1b4c04c87bb04ce 0x29c425c44878042 0x3bc44b87d70232)))))) (q (q (q (q (q (w 0x32c06c88b701fe 0x5ac08987d68da3 0x1b5c33d858b02c2 0x2cdc06586d105de) (w 0x1eec0f983430542 0x4dc0fa81b90132 0x331c369809d0e82 0x5ae24381cf10a2)) (q (w 0x185c13580ff112d 0x90c1a4872102c6 0x20dc15d8c1510a2 0x5ac09b8b110686) (w 0x327404e81a684d7 0xcfc60a82430cea 0x121e135816b106e 0x30541a2816300c5))) (q (q (w 0x9ac565816b0486 0x19d613580628b17 0xb4011811300b1 0x5840b18af70e82) (w 0x305416682d10cea 0x162c19d8aa502d6 0x18a0b5c26b090e 0x5ac14787bb02e2)) (q (w 0x18e13584871596 0x1eea0b5c27104cd 0x5ac62180950d1a 0x840038adf03ae) (w 0x9ae613816b867e 0x18c0b58b990e81 0x192432088ce82d7 0x1e040b5897f0b32)))) (q (q (q (w 0x841358a37097a 0x5ec5a48bd482d7 0x139c3f981cf114a 0x8445b891719de) (w 0x3040f68a1084d7 0x2fbc118878d003a 0x2de40b889dd121e 0x252c3cc87bb0372)) (q (w 0x28ac465869f12ee 0x17c413588cf0c02 0x1ce44ed87810bea 0x231c28f8793097a) (w 0x11c41b8b3f044a 0x22d443b82a102d6 0x230444388b71036 0xd0c0108a3700c6))) (q (q (w 0x7c45c78c1482d7 0x29a135c223106e 0x185c3c8889712ea 0x99c0dc81d910a2) (w 0x5ac60a82430692 0xd0c1508837067e 0xa3e13580750446 0xd0c542861915bd)) (q (w 0x2c24149826b067e 0x88c031828f02d6 0x9c40b888e884d7 0x18c03a8a851596) (w 0x1eec111826b023e 0x25460b428f8042 0x9ae135805b051e 0x29c17e82fb10a1))))) (q (q (q (q (w 0x2a8a147c02106be 0x16441c84fb0992 0x1bac33d828f0f22 0xd0c25e892304c6) (w 0x26e423680d9112e 0x2c09b8a8513ce 0x8413588b700ea 0x2540488740851f)) (q (w 0x121e27487f286bf 0x5963dd817302ca 0x23e20b9c021150d 0x4c1e688cf0cca) (w 0x8840cd847d09ce 0x23040b5851f0406 0x2ae408f80bd0c2e 0x1bac3c0867b114a))) (q (q (w 0x12f449189dd02e6 0x231c40d88b510ee 0x5943dd826b110e 0x5ce010828f06be) (w 0x2ae408f8bff19b9 0x9ac44389230cf6 0xa3c1af81650f76 0x2f1a0b2c02102e6)) (q (w 0xaec17d8319062a 0x3fc07888510fae 0x6fa0b9c0e9116e 0x37438187f302c6) (w 0x11cc46580db0ab6 0x17d42f885e908ba 0x150c29e82e70aae 0x21dc03a8383082e)))) (q (q (q (w 0x2743a0881b116a 0x3bc3eb80e90136 0x840b884c682c7 0x10f42348970851f) (w 0x106c14788cb0e2e 0x1eec13088b702c6 0x3bc3eb82b50132 0x276c39c861b10a2)) (q (w 0x19ec25e86eb0f26 0xfa42cc83c91246 0x11f432786770b0a 0x225c30b88c10a3e) (w 0x26c04e874102e6 0x9ac46382630432 0x840b280630406 0x147c23e83c9170e))) (q (q (w 0x186c15a86171182 0x80c4638173112e 0x1d0403182630432 0x9ac0b2809b013a) (w 0x2643dd84a90042 0x58e010807502ca 0x59601086ff0f19 0x5ce010808d06b1)) (q (w 0x1dd2135c1710f69 0x8ec2d5428f8042 0x5c40b6879a856b 0xd7e60888c486b3) (w 0x7ac15682ff15a5 0x12a61488c1a882f 0x8421688fd15b1 0x2460488a8e897b))))))) (q (q (q (q (q (q (w 0x201c15682550f59 0x841b144c78042 0xd76010835c86c7 0x144227dc02111ed) (w 0x8431545118042 0x18ae010862c8b17 0x18a2313c0210c4d 0x842ea46298042)) (q (w 0x174601085d08bab 0x18f22e9c0210ba5 0x84289462d8042 0x18f6010863e8a27) (w 0x28522ebc0210bad 0x844a0463f8042 0x19d6010876a8c83 0x1dc2346c0210ded))) (q (q (w 0x843c9469f8042 0x193e010864e8da3 0x26a236bc021134d 0x8441946f78042) (w 0x1dc60108a208ed7 0x26c23bac021121d 0x84482478d8042 0x1e4e01089c48f23)) (q (w 0x238a3ccc02118d1 0x841ab479b8042 0x1eb601089d086af 0x17ba419c02116d1) (w 0x8465645ef8042 0x141e0108506912f 0x3482471c02113e9 0x840a748e98042)))) (q (q (q (w 0x77e01081de829f 0x142a342c0210d09 0x8457f450b8042 0x23f60108b0c91ef) (w 0x1a62056c0210159 0x8435a46998042 0x201e01088068d6b 0x1822184c0210611)) (q (w 0x842b546098042 0x11f6010847c8ad7 0x2d12482c0211375 0x842a0490f8042) (w 0x248e0108a768a83 0x17ca4a0c021128d 0x8448045f38042 0x251e0108b3a9203))) (q (q (w 0x5f24b8c02115b9 0x845a7417d8042 0xd86010836092eb 0x1d1a47cc02111f1) (w 0x845ab47478042 0x1d86010876092ef 0x2b92120c0210481 0x8454449a78042)) (q (w 0x9f6010827c9353 0x24d2399c0210e65 0x8409e49358042 0x26c60108a32827b) (w 0xeca4ddc0211661 0x8421943b38042 0x241e01089068867 0x1f92010c0210551))))) (q (q (q (q (w 0x6ac4f242a989a6 0x1f961838c0a89a7 0x12da4e2c5f90c51 0xb243ae49d1860a) (w 0x2796156868c93bb 0x27d6327851f1935 0x2e6a508c8811106 0x1dd44304a158d86)) (q (w 0x15645f74a2190c6 0x27f603a89fc9467 0x218c4308c631079 0x213c18289e494ef) (w 0xab44ba4a878faa 0x136e26d849a92eb 0x2114544c49d0c81 0x12740bd8640951f))) (q (q (w 0x5ec2e04aa38fbe 0x2b76101847c954b 0x211256fc657109d 0x2c3a572caa309ce) (w 0x2a944224af79092 0x214c3ef849d15ee 0x11344274aa595ca 0x18b413885cb0b32)) (q (w 0x113626485570a2a 0x2a9442882c91205 0x113424e8ae510a6 0x19e43138aa3108a) (w 0x1dcc3c08aa510a2 0x1f7c57288530d7a 0x2b32226c49d1092 0x240c164844d1092)))) (q (q (q (w 0x2142481c49d0c3e 0x113442489031986 0x240c27e88529207 0x5d4547844d889a) (w 0x13ea226c44d108a 0xec43e244fb8e52 0x21140bc87a502ee 0x5e642487df02f6)) (q (w 0x5e44248bb31075 0xb5616a832082f3 0x193a0bcc17915e9 0x5b43e2483b8e22) (w 0x240e25b817982f2 0x2c5c12181b31561 0x1e442128b62951f 0xd403f874e9547))) (q (q (w 0x1ebc55b82710522 0x2a8c44f82d90dc6 0x292c32384eb0782 0x16ec0d984e7151e) (w 0x1f34182876080ff 0x236c26585110bd2 0x15cc277807f093a 0x6cc2dd84e71496)) (q (w 0x2c4a03fc6bd0e52 0x33e403f42d988ae 0x6cc525857305b2 0x184427984e70b76) (w 0x5ec273885a80ff 0xb663f08749096e 0x1e6c51a81531179 0x19f416c82ad0652)))))) (q (q (q (q (q (w 0x2a7c01a8b9b0db2 0xd2c16f8a371656 0x54e03f8b83069e 0x28d418386fd06b9) (w 0xca436c86f5006a 0x1aa21aec2ad0cfa 0x2e6c03f8b830486 0x115c09289d688af)) (q (w 0xb7c5cd814f06ba 0x1fc5c1834f0696 0xd3c1a582df05b2 0x163a16cc07f1706) (w 0x16ec2f1823f0a8a 0x2e0c12182d902a6 0x1ec3a7407f80fe 0x8fe36f82f482a7))) (q (q (w 0x1db43a288bb0c09 0xbfc18186a50ce6 0x6ac10c872085b3 0xd7634e8442869f) (w 0xc1c31486ef0885 0x1516394851288af 0x16ee1758c6f05d1 0x96a2f4c4c7121d)) (q (w 0x32dc33681bb04f6 0x139c51c427b829a 0xb3e16782bc8c8f 0x5e44208adf1089) (w 0x1aa618384428d4b 0x279a266c4cd0af9 0x261c17a46ef8eee 0x20841f08a7a8ec3)))) (q (q (q (w 0x13a40d981b5035e 0x18dc17e8b9b0dea 0xf8627385350a62 0x160c1e48517154d) (w 0x22cc457859b0a3e 0xfcc43f899f0b52 0x139c41082f50ad6 0x127426887cf01e6)) (q (w 0x3164024884907c2 0x6d430886130c2a 0x6cc0d783790a5e 0x26f445b40f386fa) (w 0x6cc0d7882101e6 0xd42079c4e7036a 0x192c0d981b509e6 0x24121a8c5330a6a))) (q (q (w 0x244a1bcc6a9129a 0xdf625b864105fa 0xd343f5817b0a62 0x227429985350c96) (w 0x12da1f0c35101e6 0xd343f5817b1a02 0x227429985350c96 0x6d40d7835101e6)) (q (w 0x1902268c3e10366 0xf84268861b1a86 0x192c1a687eb02f6 0x3cc44e85330a6a) (w 0x6cc0da81af06a2 0x14c429a837c86a3 0x27d21bec0f3113a 0x26f441043e18b36))))) (q (q (q (q (w 0x6d40d981af06a2 0x25f20d7c37d116e 0x432079c1af01e6 0x128c05541af83aa) (w 0xa2c2ea41b3860e 0xa040a941b5886e 0xd4607984f882a7 0x24c1bec17512c1)) (q (w 0x34c23b44d1925a 0x34ec46744778932 0x119c220811089f3 0x3cc5f8411181e6) (w 0x228c140820c8a2f 0x22843d7889f10b6 0x2e6c3c886c3108a 0xa060798926841b))) (q (q (w 0x18a431585f909f1 0xe0607983808a5f 0x12e2298c0f312c9 0x3cc52544b981e6) (w 0x14d607989b68a67 0x12d2220c0f30881 0x3cc50744b581e6 0x132607984c88b53)) (q (w 0x32007c0f3001d 0x3cc004400d81e6 0x172607985c88013 0x2c123e7c0f311b5) (w 0x3cc26547eb81e6 0xfee07983fa8997 0x1e5a410c0f31671 0x3cc58c479781e6)))) (q (q (q (w 0x113e079844e9093 0x169243fc0f313e1 0x3cc5c945a581e6 0x22be0798c2a913b) (w 0x13da3c1c0f30f05 0x3cc5d944f781e6 0x22de0798bc69167 0x260238bc0f30e2d)) (q (w 0x3cc52348bb81e6 0x23d607988f491b7 0x20c2489c0f314c1 0x3cc611483181e6) (w 0x250e0798942924f 0x2c6a371c0f30dc5 0x3cc197494d81e6 0x25960798b52865f))) (q (q (w 0x1b9a14ec0f30539 0x3cc31a46e781e6 0x1d9607987648c6b 0x10fa48ac0f31229) (w 0x3cc3bf443f81e6 0xaae07982aa8eff 0x159233fc0f30cfd 0x3cc4cc456581e6)) (q (w 0x2556079895492fb 0x2b521fac0f307e9 0x3cc4a5498181e6 0xdce07983729297) (w 0x2f7a3adc0f30eb5 0x3cc512499981e6 0x26de0798a54933f 0x2e424a7c0f3129d)))))))) (q (q (q (q (q (q (q (w 0x3cc1d849f181e6 0x283e0798cb88763 0x1cda512c0f31599 0x3cc52f473781e6) (w 0x134e269837481e7 0x296a523c69d1565 0x292e30b886d01fe 0x295653d841717c9)) (q (w 0x290252fc2710eb5 0x1332520c36b06da 0x29861b5836701fe 0x2986530861710d9) (w 0x1d721e5c3cb1481 0xa5c3d48a4182e2 0x25fc2ed85e704e2 0xb7c1e588550446))) (q (q (w 0x2152547ca61146e 0x20ec20543cb8796 0x25fc2ee802910d6 0x109451b836906ce) (w 0x298416f8a8f0796 0xf2e486864e8053 0xa441381c30a86 0x2984438836d06ce)) (q (w 0x209e3098a5a8053 0x1b4439c854305ca 0xdb41b3830710ee 0x16e442aca6110e2) (w 0x224c2c140298052 0x1c4433b853d0816 0xd9c368864f0e72 0x2984438836d06d2)))) (q (q (q (w 0xd8a205c02910e6 0x1bd438f885502fe 0x1ea42f182711736 0x1784223886f0896) (w 0x1b4439c853d0aae 0x19dc2c1859906ce 0xa4439836d0c9e 0x21ac1b48a6110e2)) (q (w 0xb9c41340298816 0x2ab42a185f510ee 0x1b4438f873913b6 0x21d41b5836d06ce) (w 0x1c8c52588710052 0x186441f40298afa 0x47c505417f8052 0xda6074847702b2))) (q (q (w 0x246c1b18a6902b9 0x186c41f440b8dea 0x188446b45b98052 0x1b4439187390916) (w 0x185443b857d0f1a 0x5fc43885b910da 0x20fc1b5836d06ce 0x2fd454940298052)) (q (w 0x32220bfc1d7044a 0x1b8c2f24367868a 0xdb61458a4086d7 0x122e0ad88e106c5) (w 0xcea2dcc24710c9 0x109c28945e1992e 0x103438784fa8c43 0x13ee1ee8534881b))))) (q (q (q (q (w 0x1d43fc8b4114ad 0x1c3e0468c4c8a6b 0x7c45c78837065d 0xa041ac41f18446) (w 0x11a407047118d02 0x11a62258b1c81c3 0x1220acc0b302b1 0xe6e1c1839b0d3e)) (q (w 0x8ec13f82770ea9 0x21fc04e85ce8d3f 0x5dc221471f9226 0x213c54588ca82ef) (w 0x267425b4755919a 0x1af437586610f53 0x22c04286648ff3 0x14465b40858052))) (q (q (w 0x122045c02902e6 0xeb431348278c2e 0x203a1d6c55f0a7a 0x157e0c8819719f6) (w 0x179a41fc67b0af9 0x147c56e4855852a 0x47c0f8486b9622 0x21b6053875f00ea)) (q (w 0x21be27389051145 0x31fa438c83b15f1 0x233437f815b12a6 0x20b41f885aa90e7) (w 0x1a4440b8873027e 0x29ec0f58697130e 0x1bac52887f1119a 0x21cc11d815b11be)))) (q (q (q (w 0x56c46f86eb14a2 0x19ec1288afc87e3 0x21942be81650bde 0x2bf2348c6ff0fe2) (w 0xa9c11981eb1436 0x17bc25b81650cf6 0x205c2be86f70f26 0x1bfc3f888651162)) (q (w 0x47c05d81658052 0x283234bc12f026e 0xde44274873848e 0x101c2fb48759196) (w 0x2db43c945418a82 0xbc448a487790ca 0x2cdc065818109e2 0x10ba178c0070016))) (q (q (w 0xbf45b389930306 0x22fc2be84b70e26 0x7645c64893910a 0x2cdc06581ab1126) (w 0x9ba0ecc0070016 0x76468281cf0f96 0x1ee45df8a8500fa 0x21dc27988cd05e2)) (q (w 0x225444288650542 0xc6c46541d9856e 0x23342788915137a 0x34fc3f884f30302) (w 0xbd45cd86df15f6 0x32c15081d9006a 0x2194003800b166e 0x1fc403e869283b3)))))) (q (q (q (q (q (w 0x5843dc888510ca 0x228c07f84bc856f 0x264c0b082b70306 0x213c44280070f72) (w 0x6044cd87f08307 0x1bfc4cd42b782c2 0xfc3f582f18fe2 0x32c15082b70226)) (q (w 0x3fc003800b166e 0x2cdc06582a10306 0x213c43280070016 0x76415e82cd035a) (w 0x139c4514183912a 0x228c252817c83b3 0x21944c78a86856f 0x232a18dc183112a))) (q (q (w 0x139c4668615137a 0x221435e8729056e 0x228a0c1c31b0306 0x127425c84b502fa) (w 0x143407787d482fb 0xbac0be849b074a 0x185c5388613133a 0x213c34b8885000e)) (q (w 0x1af4368872912a2 0x60c30d82bd059a 0x2c59b80cb0542 0x2d820bec0d9000e) (w 0x184c2cc82cf0c96 0x13841e485830c36 0xbd428f8677142e 0xa8430b88bf0c9e)))) (q (q (q (w 0x1a5c0be8a0b118a 0x4340ec418381b2 0x7664658b610c3a 0x57c5b881c7194d) (w 0x2acc161807505de 0x213c15e8aab01fe 0x22c440b81d90c2a 0x80c28f88950542)) (q (w 0x15f433d88650412 0xbd450b864f121a 0x342c01a86d112a2 0x13841e488bf06ae) (w 0x57e0148a0b118a 0xbbc20081c70cdd 0x76601480ff1566 0x1a5c06c800702bd))) (q (q (w 0x228c0ba887482bf 0x219417884e90c22 0x225430c884f01fe 0x60c0be82a102be) (w 0x5965b6816482bf 0x63a0c1c86b117d 0x24540a0835309ce 0x1d404c84810faa)) (q (w 0x213c56b86d303e6 0x13a445142b79a0a 0x233215ec6ff02ea 0x18440c142cd8fca) (w 0xcc432582cd1196 0x213c06582a1056e 0x231415c84e10792 0x29c415d8a0b0b7e))))) (q (q (q (q (w 0x2c59b8697057a 0x60e06c815f000e 0x1c8415bc6111195 0x8644da8243059a) (w 0xaf40c181ab14ba 0x60e0af82bb109e 0x56c115874b0fe1 0x20d448a89250282)) (q (w 0x18bc47c82fd0faa 0x205c05d84b70f32 0x1bac3c0882d1162 0x18ba166c0290d7a) (w 0x29c17782cf84a6 0x19ec368895101fe 0x184c3fc42eb8afa 0xd415e82eb112a))) (q (q (w 0xaec42782a10306 0xaf41d9418382be 0xaec30988cb109e 0x3fc11542eb82be) (w 0x213c3f282b685e3 0xaf44d98a37119a 0x213c1668ad6856f 0x2a6c17842cd806a)) (q (w 0x15f433d82cc8637 0x29c415c80cb056e 0xaf446689e70576 0x2cdc06c815f0306) (w 0xade34b80070016 0x88c166c31b0069 0xaec42782bd056e 0x364005818313ce)))) (q (q (q (w 0xbac44a815f0d2e 0xaec166884e856f 0x1fc4451817b112a 0x163c52188ca859b) (w 0x2624111864906f2 0x1fc4451817b059a 0x213c15b84f309ce 0x2c0c189e70576)) (q (w 0x22540af869701b2 0xaa4100417b85d6 0x129417e81190c6e 0x205428884b7093a) (w 0x80635e87291146 0xaa603a85171535 0x22fc30a884f0d0a 0x80c1f78611006a))) (q (q (w 0xade34b817b0686 0xbae3ba82e70921 0x1d44518175014d 0x2aec20d88210882) (w 0x11ac2fa82eb0706 0x2484270889508ba 0x19ec3918a170792 0x147c2be82f508fa)) (q (w 0x21cc4278611117e 0x80c00582b7118a 0xade34b817b0686 0xe545328445013d) (w 0x3502175c00b000e 0xffc3b385930cfa 0xbac28e83810bea 0x1174432800b1a46))))))) (q (q (q (q (q (w 0x1a5c26c882108d6 0x2c15d887285d7 0x100630a81de874b 0x1c0b284e91146) (w 0xe94240c6190176 0x2312252c6971416 0xd443282ad0f36 0x12d41758a0a896b)) (q (w 0xbae43282ad0d2e 0x1d425ac4d91041 0x1a5c25a44bd8d2e 0x185461688ca896b) (w 0x147c3c6816509e6 0xd8457e44d9917e 0x139c3f88b6d1146 0x23141ee8ac709e6))) (q (q (w 0x16e45df8a3709b2 0x205c05d8619048e 0x26425e845d1162 0x8aa1b0c029096a) (w 0x12d404c84bd177e 0x22541b0884f01fe 0x145c06b436188da 0x1a5c0058007013e)) (q (w 0x135453244b586c2 0x117406b84bd8a2e 0x291451e8ac681af 0x1c4398d5907ba) (w 0x135606c86970016 0x1a5c21f82bd01ad 0xd84236889508d6 0x35e25a84d5109e)))) (q (q (q (w 0x12d61b08ce10069 0xd44628a151255 0x135404f851689ab 0x1a5c00580071476) (w 0x35c4328361006a 0x158c3d644b5896a 0xa4327896713c6 0x120606b848089ab)) (q (w 0xab417586450be9 0xbd450b8481109e 0x21941b0845d118a 0x2db41f842eb81ae) (w 0x21241ca87eb0dfe 0x348c5328075146e 0x10fc17585810a2e 0x11ac1b080d7096a))) (q (q (w 0x129406bc6970016 0xab43cd886485d7 0x231401a82eb109e 0x219434b80d71416) (w 0x5d44be88a285d7 0xbbc00b822b177e 0x19b463686d112a2 0x205c4ce830305fe)) (q (w 0xa443282df1162 0x231410482ad13ca 0xcac19488651416 0x35c15680e9047e) (w 0x1b3a11fc8650d2e 0x57a1b0c0ef02da 0xc141b0415f85a6 0x8fc06d80dd0faa))))) (w 0x233416f815f10ca 0x57e34b80d709e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,168798166894700920821188868643951332343842),(18,4381532852081048213366829793575056),(20,67),(23,963884132261617799),(24,824255498362609710),(26,1425454),(28,1008920128266493985),(33,12323339328593024638990),(34,123705259122711),(36,14362787926),(43,6494024117452704669832),(44,136349643374625),(49,9150517408498885935224),(51,74962256289213454383177761),(57,1288055334098911249),(60,963203791195364248659031146513),(63,139104395567159),(66,14351922699557398528015),(69,963141228878316783730038145047),(71,1582191371073917348503010435743750),(72,61057211016662830317445259),(83,1288077325875019790),(85,4464621025927824343072),(86,747786514375157185341655736334),(89,157783878352922),(91,131956428636193),(100,534854176828936409132123234440),(103,129206509035667),(107,1080979922938388592),(112,64987621918987124745617555),(115,98966516703378),(121,15101272279),(129,118477903405421912725274630),(134,1035928528602734689),(136,8302003223101552771214),(149,195614475623089175148057739279),(157,102265051635847),(158,2535548817783202195615948969582618),(161,12684796050),(167,3959873562),(169,508963386433069073),(170,68727597703200),(171,1396182408629755942),(172,265735469906739222),(173,157232310468622),(174,157232310435854),(175,72543186966680118456352823),(177,1116995523670302840),(178,1080966175620202514),(181,74961887160650264221007992),(183,123155504037921),(185,43433863675930),(187,175925618778137),(188,12214255649),(189,1099010262487425136),(190,8855364999170418172016),(191,8670987630975894544551),(193,9003092085692297273456),(197,9298240006262598221958),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,14362001441),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(215,579425459257975626493840007265),(217,4464621025927757226016),(218,1657386792527863825),(219,194620672491619),(222,2089335797133173826439968242941962),(223,1012721392766761445256486690830),(228,2028374673607142817089751238328326),(229,10847144907794660253702),(230,10847144912192706764806),(232,1085463728806281351),(234,8634008573885799587975),(236,51509958133631061579194132508990128138),(238,76171219020335034714685615),(239,9150666050926625734753),(240,1035927981128999046),(244,1288077327485755417),(248,1058448728514576526),(249,101716571013289),(255,1117020813109149876),(256,338961783775459116242593070372182067036272),(262,39881586526914855458175290874932879392),(265,163425616307353245215308726278),(266,10994736874783114616842),(267,10994736881380184383498),(274,129207784300683),(276,14362820694),(277,2147663886),(278,76171477229706174433509408),(279,1053944578930204810),(283,1414190210337841178),(284,1121528813467541680),(288,3154378769),(290,94909310753744476157894682),(291,1080966727188471920),(293,138554573168781),(306,792729753094307879),(308,792729752825872427),(309,126453501706273),(316,13356005721448724906026),(317,3367566349224661081091790417276970943113256970),(318,238047421792273),(320,123709487816849),(326,2271877479334687806636249575604240),(327,175929444204591),(334,6973711529761297465501),(335,9298240000211928080416),(337,136123914096138964260731154650879536218118),(340,8855495585962928758799),(341,129207784562827),(345,11289668611578937106450),(346,277331515939561726011110653986),(347,9187577558970381000816),(350,16107044897),(351,100067639189650),(352,56221839838157080735432850),(356,136351656902713),(358,39881383663199297555030610620674367600),(359,25841140760591),(362,1116996623853338792),(363,7969808679346279465096),(364,4126125166683064166212123992908129399002726434),(366,2007229),(373,8855369502769709998192),(376,47832447057934),(378,416),(379,842273747042099354),(384,891425031574052344718489354278),(388,17780452848009533727281872568123080722),(393,614054529363309102598229131288),(397,72543149739887109530312736),(406,123314123386405015691821122),(407,810744151738220686),(412,14315231909132372639788),(423,8486344547104082747565),(424,139103321661585),(427,58830784905258),(428,10201727009),(429,623996742093032377856596467912),(430,11807033223039217827872),(431,9150666053128802877545),(433,175925618933792),(434,788221204657979531),(435,842272646657949843),(436,1288158699936997408),(437,1085497266796888209),(438,7583760401),(441,8301967174510170022033),(442,623996742093032377854448730280),(444,544988887064698912),(446,1008886590141939745),(447,2072789),(448,14228750536),(450,68725986951200),(451,139104395862223),(453,8892172917275381571719),(456,12027664488512367419398),(461,8523328116590300037175),(464,1024108),(465,72846304045474638944657577),(466,72544183095377992520720496),(467,1035947225669755014),(468,1139547611097399503),(470,113652235457531251960594505),(472,15100747921),(473,8120623136),(475,14020606459993775759414),(477,914328590958624915),(480,1139547611097399374),(485,359),(487,1486230763086635018),(488,1486246156249423882),(491,15772434637),(493,1062978718434410635),(496,563012083009773610),(501,9298244509318241714379),(502,1630361895557537869),(503,1058448728716075162),(505,3416427),(506,9187564032779678744752),(507,129207784546474),(508,111611974221965),(509,114912522731674),(510,9298244509318241452204),(512,1080990366688133217),(517,15975668589030485000214),(518,29319698112943136232964110),(519,826978101976098343806891646990),(520,1504245711217672206),(523,777458384895053158769477689390),(532,129208052473995),(535,1080987069696835665),(536,1010267275345448851108805279782),(537,20771641853318679663114797128268120081),(538,824254950284402785),(541,702641815480746017),(543,116562259992721),(544,123709286916303),(545,21475295264),(550,14564114486),(551,123709286916241),(552,72845344589573134576918664),(553,7583563793),(555,544999333566013472),(557,72846488503903778604712080),(559,247614305056154502556540813318),(560,123709487775768),(562,1522263958689046546),(564,1085485721588998279),(567,123709421150354),(568,13892812833),(570,10469253148),(571,1728663),(574,58830449360938),(579,136354542321692),(581,252227969559511054),(582,1540279456911474743),(583,8892371099300633370793),(584,1540278906820018198),(586,837748703111888945),(594,8855383025114068181104),(595,11677868064),(596,1085496714558021798),(598,123314123386405014953541657),(600,76170997447705630625464474),(601,72845455409661261185933454),(603,458784),(604,119311441690777),(605,1058472919917772935),(606,581894690244394338612301717536),(608,131953543487632),(611,2176963524517500731407),(612,123709622419609),(613,136903761952921),(614,47834259308566),(615,56826413324833400894414988),(616,8265073670418691309601),(617,623996742093032377855052742828),(618,2170465433432160323809056613744658),(619,74961702814824861019668632),(621,972895730300838038),(634,68727060422688),(635,1121520016166224029),(636,9298276029016866521177),(637,1139539912771100814),(639,1040445877025063113),(640,24830951459),(641,12987052816778052313120),(642,1288082823701569558),(643,3948067150369521066031),(644,931007081019907730490600063032),(645,72544035498868367010684970),(647,1085463728604979342),(648,193520556769312),(649,193520556703776),(650,8389001245),(651,129206509060238),(652,9187523507528649867425),(656,1917155),(657,10470162465),(658,175930249510960),(663,931007081019835672894481694776),(664,1139534414675706009),(665,2072776),(666,927821796849270799),(672,29319698144468330805903375),(674,226505905537056),(675,72846488553457116522037415),(678,1058464123825021063),(687,1612415116274950179),(690,8892344070006086434985),(691,13282160193960348811304),(692,15053083657681976754216),(693,463919145969901590),(695,1058448728514551943),(698,1121528812326477993),(701,1134986279256711183),(702,428),(703,1117024664621220008),(709,1693419988130136120),(712,584378731421040985658298343599),(714,1062978719843696715),(722,132505379938511),(723,63140865400600512946907182155287699490),(724,132506252378321),(725,277331515939561726010775109666),(726,13429788193594314162220),(730,262473513392659557448776220682),(731,1139539913509036205),(733,767611684168065468537604784168),(734,113260167282721),(735,8855504637148823773366),(736,68725987016736),(737,138554371817644),(738,1135039063399170220),(740,76171514199766512648708300),(743,936862535436583047),(744,1657386792527921232),(745,1657386792527921200),(746,1657386792527724592),(747,1657386792259289136),(749,72846525437937515333279914),(752,56524034390564292112203926),(756,265742617738952726),(759,3959767066),(761,7785300018),(763,53332220182560),(767,8389599340),(770,112443752373287389384572978),(771,199018785882147),(772,117277610963816736834715665),(774,136355885252788),(775,138554908508340),(784,1585320400450592800),(786,1085485721589465289),(787,1693419988130267224),(788,1693419988130267192),(789,1693419987324829752),(790,208915598835820),(791,393248),(794,119310971953294),(797,123159127375905),(798,25502392436),(799,1693419986251063352),(800,6510280736),(801,1085497266461343889),(803,2072609),(806,128657893703713),(807,424),(808,8389533713),(809,28723617905),(810,1585335794821365792),(811,508960090113040416),(812,15033630753),(813,12987052816778656350240),(814,1121499673859096746),(815,76170997623352613364146330),(816,175929444130848),(817,26390426730510),(818,14351864145614343323654),(819,8486466158039661658246),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,436897547668373521),(827,3481963),(828,1116992771535577142),(829,3514655),(830,3547451),(831,9335174030111171772494),(832,10470228001),(834,463901001343385614),(835,7261726632733512488302100442046562),(836,3481873),(837,9298240005718076661856),(838,30790016974870),(840,8855274910680699232282),(841,265739867953274894),(842,968387733096882311),(843,131951798411376),(844,21475295261),(845,31133418915283601339891729),(846,1117015865104793657),(847,37480722140563735369343010),(848,9335133469124001595504),(849,65289705903524282327285908),(850,8855446074959027961910),(851,1040445326933483655),(852,175929981067296),(853,563012082338488352),(854,3186983),(857,3186987),(858,265738768240222222),(859,1711436585998622827),(861,1139543212648317083),(862,413),(863,1085481323139809415),(864,65288783476248604570755222),(865,3547439),(866,128653330300961),(867,3186995),(870,3350835),(871,4611951761595419590678),(872,420),(873,96218677321870),(874,8633913996085943459883),(875,32438948806682),(876,3547447),(877,76473708756678421285077164),(878,3383611),(879,3416379),(880,132506923409578),(881,132505379938449),(883,132506251927705),(884,1035908187906162790),(887,70729761325768275297255562),(890,3547457),(891,2147696662),(892,15033663521),(893,3187043),(894,94912114086817258168262703),(895,131951865233441),(896,14942313105852063088706),(897,15052993570294320398402),(901,3318091),(903,8486430115488344629263),(904,123709487775777),(905,3514703),(906,3285329),(907,1085484072322023622),(908,1085494517279613073),(909,3318099),(910,68727597834347),(911,123708951093383),(912,8486322025807343861928),(913,3514711),(915,1080944184179867760),(917,563016480385073184),(918,3514721),(919,3285353),(921,458800),(922,67133518578305132504567109716080394274),(923,64987289796530653948436616),(924,3449191),(925,13208413748962376736809),(927,353),(928,1116972981198831736),(931,96723216208173269390852128),(932,1116994974383554617),(934,788222854663643278),(935,463901001410535438),(937,927841588460568591),(938,96723363845208144788455456),(939,1053922586415644778),(941,139104396075184),(942,3758489632),(943,1288077325875019802),(944,381),(945,136355885252787),(946,123708950913169),(949,175925417476121),(952,216198623455870990),(954,58830784872486),(955,116010692018355),(956,1040449725315760270),(957,8486322008206566809616),(958,9298244509318174343337),(959,16175079633),(961,1013423726149181585),(962,931005871798895180185370263648),(963,1040428282691068039),(964,1013428127618302105),(965,896344759624742151614636867626),(966,7785431122),(967,1585329197751205905),(968,6510215200),(969,3959832602),(970,136349911851036),(971,98968060395688),(972,21475287065),(973,58827831918639),(974,8855473083357954695207),(976,932356183070220359),(977,6936818045462168944774),(980,1117024661197946912),(982,26391433527334),(985,9298240006267967348906),(991,1666400589724794930),(992,5608467799828595679289),(993,76473192009125538680750227),(999,1777873),(1005,563012083009585200),(1006,2454461270237363581950908420382726),(1013,1638557),(1019,55616380669045303061651592),(1020,1117024661197414432),(1022,819735405792378934),(1024,1040445325121503367),(1026,9335174029561348718773),(1027,32439284351002),(1028,157783878418461),(1030,932356185352691847),(1032,1035945575999725773),(1036,9335137998015013806255),(1038,1012721393541574235948188811274),(1040,113813010727054),(1041,15089733922307694616582),(1042,139100771729565),(1043,15503638614),(1044,1441220608355901472),(1045,1085494515534741673),(1046,1711543788650274848),(1047,14315123789751940145186),(1048,15101132957),(1049,43433863675926),(1050,14905419600110645796898),(1051,102816485294234),(1052,136354475212833),(1053,335),(1055,287),(1057,1053955575053140115),(1066,1085495067505189033),(1068,8265105217604838694970),(1071,1058469621383159953),(1078,86446866914429972905386016),(1079,106394807259519102946566176),(1080,43985767284783),(1084,65289410679054060817121415),(1087,15101206735),(1095,65289410557456870878118033),(1096,1053921485226065969),(1099,1441182120080048145),(1102,1085495068646342832),(1109,15503671382),(1111,842273747646120104),(1113,123705595469969),(1115,98967590625448),(1117,1139528917453496519),(1128,8486322025257252208655),(1129,1117021358837923953),(1130,100949475365906288218857546),(1132,196819561537571),(1133,1013429227600077003),(1134,113813011112078),(1135,3383583),(1136,2629919),(1137,106394622638973023098249248),(1138,9150621011627119288416),(1139,1085497268072161425),(1140,1711506413510639702),(1141,819754099772031030),(1142,129206509445262),(1143,136905037275306),(1144,16980181180),(1145,1035945575932190859),(1146,8892118859784725340299),(1147,29058531360),(1148,117279825469335656152186912),(1149,277330306866150144393750110242),(1150,71946493676244855658828510660783128590),(1151,1135043459364593742),(1152,25840670949393),(1153,12214272054),(1154,1585333595798167584),(1155,544988887064903712),(1156,124523824041332732282142752),(1157,8855473062466563088465),(1158,3481959),(1159,1745010702),(1160,544999334170386520),(1161,1843400),(1163,139100771664029),(1164,66524144861216),(1165,3547423),(1166,1058448728514674830),(1167,11142297321521979711530),(1168,118211057508499),(1169,9298122867039265226784),(1170,14942159963120948363279),(1171,139104395862161),(1172,114363101986887),(1174,15033565217),(1175,1504245711217672239),(1176,1013423728900579470),(1177,1396182408629731366),(1178,435578046347533668746836626380672511188998),(1179,8389001248),(1180,2629947),(1181,4612122900030594367530),(1182,16175014064),(1183,1139543212648317130),(1184,8634112177562647789606),(1185,1121498023584948377),(1186,1139513522008596634),(1187,1711436585663029293),(1188,265739867550523406),(1189,1085466478256726191),(1190,435803256506617749804300730504),(1191,136905372737696),(1192,3449143),(1194,72844680538322124993282214),(1195,1085494517682487497),(1196,1053968771675086944),(1197,13577366650333239574575),(1198,123155839418464),(1199,1134987379708313724),(1200,1008886590141939808),(1201,1288114711418036256),(1202,842273747042107549),(1203,3481903),(1204,8671010148973494280327),(1205,1288061931168702486),(1206,68727597858924),(1207,3383607),(1208,7600878292671192629274),(1209,767614100285683728870908674075),(1210,481917599413035034),(1211,3800385095994014294027),(1212,3209985700644520198170),(1213,1085463728873414798),(1215,1062978719843836079),(1216,1121520013012082833),(1217,1396148323769171990),(1218,9150593984536427307062),(1219,3416445),(1220,1058449279075868826),(1221,14315123807345938333762),(1222,1117005966950203407),(1224,172627285434394),(1225,455612715245090992391564951686),(1226,1630433370859987042),(1227,86447494099214436525146126),(1228,74962293209700666021634190),(1229,265739867953274902),(1230,1117024661197946937),(1231,132506251952281),(1232,851283145722814619),(1233,8296332496021207130562548075782162),(1234,113259898847265),(1235,58827831894042),(1236,6510206993),(1237,827016490278240978391219650574),(1238,13208413754460270542886),(1239,68723436568618),(1240,265743167159246874),(1241,9298240006267967332527),(1242,1139513522277163178),(1243,1058470171139063982),(1244,1053955575052951699),(1245,265738769112760346),(1246,1024121),(1247,467997858884264306003884032134),(1248,9150670557827942449320),(1249,1035930179346415643),(1250,1693422187489067064),(1251,132505715417264),(1252,66526963695648),(1253,8892380109248801398926),(1254,1139543212648317098),(1255,563012083009732650),(1256,3691249689),(1257,1040445877024571527),(1258,3288653839),(1259,1116992773615460380),(1260,596758434119240261596547211430),(1261,3449203),(1262,1116992773346951200),(1263,8634044613675988443274),(1264,968389381894357081),(1265,11142315338119445266446),(1266,32439351566358),(1267,1053957775351300234),(1268,25502392441),(1269,932356186829086859),(1270,1085481323139833991),(1271,68727261823008),(1272,129207180583116),(1273,1053941280395296874),(1274,59380809392170),(1275,3039543),(1276,6509953053),(1277,1085491219147604110),(1278,113812741693455),(1279,1135037413930401964),(1280,102816753819802),(1281,7583686688),(1282,118211325395022),(1283,130304208887976),(1284,8855491099951259574315),(1285,129206710821018),(1286,8633918497494601515146),(1287,1121520016233693344),(1288,8634112167667311427626),(1289,2170465435547780508135207559380998),(1291,3416435),(1292,1117005969499996217),(1294,8053899350),(1295,1117021357562339383),(1296,8634112156669644849190),(1297,828762947891413043),(1298,123709622034585),(1299,1666400589724663858),(1300,8633913992245169733770),(1301,208915598811243),(1302,13208332681418425950255),(1303,1396148323836420118),(1304,1288077326143430681),(1305,13208413754460539248678),(1306,9150639005139001606187),(1307,1884387),(1308,16980377633),(1309,131951059410991),(1311,16710811702),(1313,2040035),(1314,1859767),(1315,767597786022712930382746411058),(1316,1085496717980688557),(1318,1135039612953886928),(1319,9150670557827942711496),(1320,21475229728),(1321,968388282987135177),(1322,6491148537296048777568947217481760),(1324,10551929466763845304337),(1326,846779546028318867),(1327,139104396075057),(1329,1135037413930401981),(1330,129206576603334),(1331,1914056233065988110),(1333,1139535512979595432),(1334,134702859387036),(1335,819734300642893839),(1337,1288077324331466777),(1338,12618036865013211848759),(1339,886435798775119776134115835951),(1340,3209985700644520198158),(1341,175930249510944),(1342,916185040805901156987932467227),(1343,13356005721448725102666),(1344,1116994972370288697),(1345,134702725243050),(1346,113259563843727),(1347,8855256894083166593046),(1348,14563418144),(1349,1441220608355917856),(1350,13577312604388730871887),(1352,13577348635934797389872),(1354,64986551913254707258335368),(1355,1080966172666945587),(1356,1085481872090595501),(1357,1080977167783157775),(1358,64987511238522682488291475),(1359,76473708761182573218447534),(1360,114363102478471),(1363,8486466158589753508040),(1364,13577312604388260962351),(1365,8486322025257252274310),(1366,13208413754460270772294),(1367,7302553858654636807934968194465862),(1369,1396163716999209010),(1370,1085468127255675049),(1372,1288072926284955665),(1373,8855473096552094556231),(1374,63476206430597398605807754),(1375,1035927976699158551),(1376,487304290122605574901487157182466651111458),(1377,569514684466392652439331405958),(1378,71032730767543314557501601),(1380,9298240006267967471818),(1381,792729753094414482),(1383,8597218666330316988586),(1384,262473513392673069347169959946),(1385,6368939089060275454118814315561000),(1388,1288072926284922897),(1389,108203325476540737525571663),(1392,132506990485703),(1393,132506990485680),(1395,1378133375638200343),(1396,139104395698352),(1397,132506923581645),(1398,1085481322938507406),(1399,932341891634348177),(1400,1085491219214500000),(1401,842273197286178962),(1405,1950190589711351855),(1406,1288061931168702478),(1408,172627285418010),(1409,9298244509318174605513),(1411,247605539200129040543652315146),(1412,1040428282691272873),(1413,188022327394323),(1416,103366643761299),(1418,106394622638955428831830048),(1423,8670987639222433071242),(1424,117659958435863),(1426,134702389682322),(1427,1135039063265132751),(1428,12212194965348715659298),(1429,9335169526511208620205),(1431,1139513522210095258),(1434,1135011021960126620),(1435,98416425255046),(1438,9150666052578712027296),(1439,842273197621723275),(1440,788210208669253766),(1441,1396148323836420134),(1443,138554573168812),(1445,129207784562858),(1446,7870322672225898957079418149060642),(1448,29922832695026112912244742),(1450,117661301424274),(1452,8486511180284925698087),(1453,9298244509316563935374),(1454,11437373171306787553299),(1455,117661637238923),(1458,113259361722383),(1459,12322888959833724805134),(1461,927843788289327131),(1462,1080966175620202523),(1463,1008892084880891931),(1464,1612345298024603689),(1465,129207180583113),(1466,12322934001327489499150),(1469,6936818046562150334610),(1470,56826413423925238221193362),(1471,842269349062525062),(1472,1053968769124950074),(1476,102816753819818),(1477,1053968768856514614),(1478,6862977020473640075402),(1479,842269349196808334),(1482,9298001285247925452954),(1484,8634004066435935133834),(1485,432),(1486,1932087675817869326),(1487,14905446625006609326090),(1488,117661301694603),(1489,15100739617),(1490,1058470170803527855),(1491,1053969871657287846),(1492,792729753027223687),(1493,96768768532615),(1494,1085496717980590253),(1496,1585329197751590944),(1498,11879292957),(1499,9298244509318174744777),(1500,1139547610761617589),(1501,1139544862318485692),(1502,932341891634348167),(1503,131951059927073),(1504,13355929156955920621615),(1505,129206576603278),(1506,1013423729169260689),(1508,1117024664621293736),(1510,1117015867252736089),(1511,1085491215791685665),(1512,139104864895004),(1513,8634085150470546735193),(1516,128104850071694),(1517,9298280541963685331113),(1518,8855364996965891448886),(1520,15100674081),(1521,927841582420713487),(1522,175930249445408),(1527,1612347497450889254),(1529,21542969465),(1531,96768767614991),(1532,59487841451501625295229686656497401895),(1534,9298194954321929101383),(1537,14094123083),(1538,1135035757280157795),(1539,9298276032309361516649),(1540,936862535235526801),(1541,68727597367328),(1542,76473450479738993033724076),(1543,9298240006267967209642),(1546,1116991675178483832),(1551,62871780364736984255660168),(1554,26296313544650701335167005),(1558,1135039055613829232),(1560,111063292403859),(1562,15089733908563463725062),(1563,75264229273503114548084790),(1566,1053955572838252627),(1567,846779546699481258),(1568,76473708756678421285118124),(1570,9298240006267967250602),(1571,842269899086971035),(1572,8671005660219488985288),(1573,927840490828922958),(1574,8486430115490425069607),(1576,132505043869835),(1578,117659959230487),(1579,1117021358502240355),(1580,1035926881885814886),(1582,9150620988537844391975),(1583,1085495067438088337),(1585,13208350699117684908079),(1586,1396163716999208998),(1590,14351864159359312551942),(1592,10551929466763308433433),(1593,968367938397724810),(1595,1008919572671488015),(1598,126454038577185),(1599,25502392428),(1600,1139539910891790493),(1605,129206576603151),(1607,1058460275534323857),(1609,12483747926),(1610,1040445877024596103),(1616,932345739992227975),(1617,129206576603271),(1626,1035951623716331725),(1627,14351864157160289263626),(1637,503638508511075218679651362702857299361826),(1638,1139543212648169648),(1639,108202661326189092844003375),(1644,100949106403997718168084494),(1645,1121528812259319953),(1646,8634040110076361064586),(1647,824254950418817166),(1653,1116992772810154000),(1658,1085481323140030609),(1659,8264983604474263158880),(1660,123155772473377),(1661,13208332681419566997542),(1663,8855491110951476633678),(1666,1080962878159519856),(1668,9298244509318241558704),(1670,16980181173),(1671,9150593984536695742522),(1672,837755302261776400),(1673,1116976278525370391),(1676,708163969013839111175342243872),(1678,9298240005716868702286),(1684,9298212957725321977899),(1685,12281905238),(1687,8855139796093801996316),(1692,842273747645841542),(1694,15052930516600733884422),(1695,172627285393437),(1696,172634801659954),(1698,9150666047630171045977),(1700,8633913992243559088167),(1704,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232c6a28c2d0b15 0x80c4688afc847f 0xb4e2be86d70cf6 0x266a1b0c86f1195) (w 0xb4c30b889501fe 0x1fc443282ad05be 0x1c0af86ff16da 0x1294427415f85d6)) (q (w 0x12da0afc0d702be 0xadc4ce42d3857a 0xe9419e82dd05a6 0x57c34b80d71416) (w 0x18441ab88be856f 0x11ec306833f0406 0xadc0c182b905ba 0x13841e48a0b118a))) (q (q (w 0x35e34b80d702be 0x183c27984e70599 0xae40bd80d708f6 0x11ec309876282bf) (w 0x57c4c489e68307 0x35c06c817b0306 0x1a5c19e86970016 0xd0c101850a82bf)) (q (w 0x221434b86170c36 0xd845ca418381ae 0x213c3ea861501ba 0x60c44a80ff18e2) (w 0x20cc07480db05b6 0x19ec35e872902be 0x1a5c06b88850afa 0x2af401a40db857a)))) (q (q (q (w 0x1a5c06b800b01b6 0x213c37f80a681b7 0xc7c512823e8307 0x6043fb811505fa) (w 0xf40d581ad06a6 0x21bc10088ca847f 0xd4437f82dd0a66 0x34c003823f069a)) (q (w 0x1af43b98729019a 0x7a43ea8b9b15f6 0x22541f7803502be 0x15f433d80db08da) (w 0x7a634b80d7110a 0x1c4df83450305 0x11b444a80d302be 0x1a5c2be867b01b6))) (q (q (w 0x60e06b80351536 0x60c682821f0685 0x7a634b83ef03d2 0x8060d883491729) (w 0x10242d182330b0d 0x8ac56c81eb051a 0x1bfc528824d14f6 0x341416183450306)) (q (w 0x205c35088cd0402 0x1af4375815f1162 0x231432786770cf6 0xe9442780ff0922) (w 0x11b444a845d03d2 0x22142be872301b6 0x1d320c1c69701ae 0xd403a87b903a6))))) (q (q (q (q (w 0x221418d822b15b2 0x80607f857d0cf6 0xd3411f87990fa9 0x60c10086ff177e) (w 0x213c07f84911576 0x11740af81e9074a 0x11b444a80cd01a6 0x1af43b986eb01b6)) (q (w 0x1a5c06b857d0e46 0x36c16e817a81b7 0x35c0be40db82be 0x147c462415f81b6) (w 0x2ec274816482f7 0x109c3c8417d81b6 0x1504338832d0307 0x1bdc11581290112))) (q (q (w 0x2ec0ba81e98052 0x228c44288b1102e 0x36c43280d702fa 0x1412100c89501fe) (w 0x1864200421f9012 0x5f44518201109e 0x80630d817d800e 0x213c3ea80ef150d)) (q (w 0x2a7406e8164847f 0x1a5c05d8201047e 0x11b40af80db10ca 0x2384053415f82fa) (w 0xa450941658d52 0x806014866a82fb 0x19ba001c0290005 0xa4338423f8052)))) (q (q (q (w 0xb36014881c856f 0x262a169c0290e01 0xa438142dd8052 0xc6e014866485d7) (w 0x268a1b0c0290cd1 0xa441143a58052 0x84e014821287e3 0x30d20dec0290379)) (q (w 0xa449244018052 0x12060148cb6884f 0x4aa252c02918d9 0xa4256412b8052) (w 0x12d601488fc895b 0xa8a184c0290611 0xa40df42a38052 0xcb6014832c837f))) (q (q (w 0x169a047c029011d 0xa449a44d98052 0x4f6014813c8a0b 0x8203cc02900f1) (w 0xa421940218052 0xa6014827a8867 0x197a13dc09b0e4d 0x23cc5aa450d8b6e)) (q (w 0x14761ef800b08fe 0x24b42b1cbcf0a45 0x186428e8c928b17 0x147430d8b5e8a3b) (w 0x164e138862e8a3b 0x1a022d3c1250bdd 0x58437c852306e6 0x14740308aaa86e7)))))) (q (q (q (q (q (w 0x26c00283df0ef2 0x110c1458cea80c3 0x2e6c37a85b98c5e 0xf7c03088208c1b) (w 0xd9441040618136 0x18433389eb0aa6 0x1861ef80050136 0x213c422878f0f49)) (q (w 0xd961ef88208137 0x23244268a8b118d 0x183e4de88c68aa7 0xd94005800509a1) (w 0x13461b2809317c2 0xf7c270800b08dd 0xf7c489887f14a6 0x1094579820c88df))) (q (q (w 0x24c00587170836 0x28dc155846700ba 0x134423783df0c2e 0x1474030803506ca) (w 0x24e1ef84e1092e 0x29c21288df0a89 0x24c5aa420d897a 0xaaa049c3df0016)) (q (w 0x1dd43da4365946e 0x19ec03987b70ef6 0x27ec67c83830afa 0x14741ef8c510846) (w 0x24c02d8133023e 0x11be030803506ca 0x11f4386859d079d 0x1b5441e82b71782)))) (q (q (q (w 0x1fec5c5884d109e 0xbd41f980ff01ee 0x19f408f8244897b 0x147404981391736) (w 0x916030803506ca 0xadc2ad8d3d0ee9 0x21843ff8a770386 0x218a268c97510ca)) (q (w 0x91407a84d1029e 0x1ce40ad8015097a 0x15f436886f70cf6 0xd408f80470806) (w 0x4e41b2846f00c2 0x24a122c51d0126 0xabc17744bd91e6 0x21c0e184d10a8b))) (q (q (w 0x17a4487886110c6 0x1b4439c8b9b0db2 0x9d458080288ab7 0x2b440988ad10c6) (w 0x3d407d814d09a2 0x1ce425e847f0ab6 0x2e6c36886c30cfa 0x11bc12281790dfe)) (q (w 0x1474023840306ca 0x4cc08f8061006a 0x216a014c0930272 0x1f843d381690892) (w 0x47c48784c700f6 0xd4099841f0272 0x1240bc80ff00c2 0x16c1ef80290ef2))))) (q (q (q (q (w 0x20f2023c51d0126 0x2b601a86d50bde 0x2b40a6c0ff0ded 0x11c09c811f00c2) (w 0xf7c01487790092 0x11e28e809300b6 0xaaa056c83f02b5 0xa421180470a9e)) (q (w 0xa61ef809300b6 0x207c45c83091191 0x16e0ba88a6808f 0x2d9a049c3cb17dd) (w 0x10b4052857b1076 0x150411541699132 0x9d60dc8774848b 0x1ccc138827f0061))) (q (q (w 0xd9604a850e8063 0x12da1e5cc4504cd 0xbf4004831906b2 0x29ec3de4319812a) (w 0x26ac18a836d06b2 0x17142c683c90632 0x1d40eb83cb0436 0x1af43758229012a)) (q (w 0xbf404e857d0e26 0x186c51b83d709ce 0xca424a421b8c32 0x26ac27485230c5e) (w 0x1714101858d0792 0xa840d884e7181e 0x1d410d82fb0582 0x19f41148a3707ae)))) (q (q (q (w 0x18642be87131736 0x27401381d70c36 0x2d5210dc007012a 0x47c3e887c90086) (w 0x246c115815b01e2 0xd642be87131736 0x56a021c0070dce 0xc6620883891386)) (q (w 0xc6442b8afd0fc5 0x4ec5aa83c90633 0x246c38980430a46 0x8a40038b9b0afa) (w 0xcac17e8a228087 0x10c10d413b8886 0x25404e86190c36 0x1784004404380ea))) (q (q (w 0x75c1c58ab512aa 0x139c52289b28013 0x10c11180270012 0xb040fc832e8013) (w 0xc4284402784da 0x186c018c6bd0ee6 0xbf418a831709ce 0x1c0028b8d004e)) (q (w 0x26bc3ec404383ae 0x24da10dca810622 0xc410d88cf00b2 0x186c15083b109ce) (w 0x80c02182fb0c2a 0x9c260827104de 0x1c48e8005171a 0xc60eb800904da))))))) (q (q (q (q (q (q (w 0x135c1e183b50065 0xb4443c40438a36 0x75c18a84c905f6 0x10c0b0862e8437) (w 0x13943bf89130436 0x9c01886150c36 0x1448e8b8d000e 0x75c004826d04e2)) (q (w 0xe24585812a804f 0x242c9826c8063 0x9c0848ba303ae 0x9e5b686908013) (w 0x14e45e0863d0b59 0xb7418686030c52 0x30c18d81bd0ea2 0x1af43c0879b134e))) (q (q (w 0x19b2021c64f0cee 0x144195421b8902 0xb8c37b42c18652 0x1342da43158f26) (w 0xcae18d866c862f 0x47618f84cb0239 0x27d218fc0e90935 0x4f431740218042)) (q (w 0xe245ce857c827b 0x18438f872686db 0x2a5c427406182be 0x264449c86a88717) (w 0xf0e3b582b2876b 0x24b2081c3610205 0xdc16b43cb8526 0x26f441c43d78216)))) (q (q (q (w 0x11b40978a0a87bf 0x12564f287a688df 0x1fd225ec3610e09 0x120448744c18f2a) (w 0x6ec0e0866d094a 0x96412d820b040a 0xd2105cb9b0d86 0x184c0ff44c79452)) (q (w 0xe641eb811b078e 0x1fac01b84c30c36 0x196437c892d0216 0x3cc28d41ff82c2) (w 0x227a079c16103fe 0x5d442d41ff82ea 0x24b44188522878f 0x1a021dfc0f3077e))) (q (q (w 0xefc01b86590502 0x45427480e68503 0x1c4408584bf05ae 0x39e140800702c2) (w 0x7e45d480670069 0x109430d86130642 0x1b8c30b811b07ae 0x584085811501ca)) (q (w 0x24b437c86590502 0x3cc3e780f301ce 0xd54105803480cf 0x18f44f280910596) (w 0x1e040a581490406 0xab435e8793135e 0xf1c37c880b1136 0x19c1be8175125a))))) (q (q (q (q (w 0x24430d81788123 0x1be4033837d0266 0x1fac25c888e8123 0x13c4048810701ba) (w 0x24649686f90cb2 0x244072c4f300b5 0x39437c40918df2 0x9c43ed82bc81cf)) (q (w 0x2c405784250dc6 0x13b43268381007e 0x1ac1f1805f07b2 0x24b437c865902c2) (w 0x1fac01f8736815f 0x584057837d09e2 0x24b437c865900ce 0x13a4048c09101ce))) (q (q (w 0x1a041d88522815f 0x24604880af01e7 0x233a057c43f083d 0x57c393410b91a6) (w 0x4ce0b384c0822b 0x1e220a4c0990069 0xa5c01a420b82c2 0x38c1a281468503)) (q (w 0x8744b28b7c81c7 0xd24267837d0262 0x5840d881ab00da 0x1be432c809100ce) (w 0x186c5be406d925a 0x6ae0b0809101c6 0x18b210ec29b08a1 0xf6c2cc82cb8ec2)))) (q (q (q (w 0xc862fc871d0c9a 0x2dc19086131071 0x3432c803d043a 0x58437c892d00da) (w 0x4741ef421d80b6 0x24b432c803d02c2 0xd3402d821d0286 0x38c006800b0356)) (q (w 0x24432c86f90262 0x39208ec06d02c2 0x2dc21286f90fb6 0x193405882710536) (w 0x474113805d00ae 0x4c4071800d007a 0x1be432c809102c2 0x2532006c06d125a))) (q (q (w 0x3c01e8a9503f2 0x4b408380dd01c6 0x19c0b0800d06fa 0x24b437c86590122) (w 0xae4070400d80da 0x223c01e8381001e 0x1cdc096810701ba 0x1ac037837d0972)) (q (w 0x1be4496806d001a 0x24403381610cb2 0x340878710801b 0xf41058460807b) (w 0x1154489403d801a 0x345f0800d007a 0xf60b88cea801b 0x2d3410282e10651)))))) (q (q (q (q (q (w 0xbfc25a80850cda 0x15e36183550606 0x176100870907a1 0xbba033c08907e1) (w 0x8ac36c80751a92 0x643ba406b9736 0xdbc1e7406d802e 0x144029847c80df)) (q (w 0x3dc24283a4810b 0x2de14880348123 0xd2070c2190069 0x13cc3f340e3971e) (w 0x43e4368034820f 0x189a08ec1f10069 0x2140ad413191f6 0x15ac320887a8287))) (q (q (w 0x2204122889e8357 0x15d401a41ab8356 0x7e65d2803483e3 0x72e0e5823f0d61) (w 0x1b02105c417145d 0xc6c3044219863a 0x1bd448d815d01fa 0x196c09381290e62)) (q (w 0x1d4c3d2842d0cea 0x87642087fb108e 0x1902113c12d06cd 0x260a18ec86710b2) (w 0x2ec46a2432181fe 0x29643da434d8c82 0x1d4c66c43679096 0x1ec40f4436f8f4a)))) (q (q (q (w 0xd9c1b780ff0d36 0x19ec38987390abe 0x25c42be86d1024e 0x82e105862e86df) (w 0x216c422837d81fe 0x1b6417a86df1136 0xa441a743a59736 0xd3e18d873c8523)) (q (w 0x23da1dfc2410f55 0xf5e5cd80351476 0x1b7c35e86eb14a9 0xf6e27a83d985ea) (w 0xf7e0c9819104b9 0xdaa1f1c9850d49 0x63c4c9436b852e 0x261410e8850887f))) (q (q (w 0x1eea10ec229107a 0x221a228c8671292 0xcb222acbb1120a 0x20a441740918122) (w 0x974504825a890b 0x5de1888176896b 0x159c2fd84570399 0xd843a282eb0d5e)) (q (w 0xd8613b801b056e 0x8fc1e8801d125d 0x97419387350e16 0xf464c88850864f) (w 0x221c4208a8b1111 0x18ec37385bc88af 0x10dc48444b9934a 0x8fc36544378516))))) (q (q (q (q (w 0x14a429585d28993 0x9ee04e827a899f 0x4a40938361064d 0xf7c115857d0e26) (w 0x9cc13b8b9b0d86 0xc9e281818302e6 0xc2c33984ad0a21 0xa9c18983618c42)) (q (w 0x222445c8326895b 0x29444de86bd0e52 0x24da193cb9b0dea 0x200c44484a5090a) (w 0x1216046808710fa 0xc9c268c9bd114d 0xc9e5cd86f5090a 0x1e9c42d89a910ad))) (q (q (w 0x1a744d48cea89af 0x9c430c875d1432 0x116e27785af08b6 0x1884341823500d1) (w 0x1cb424083290152 0x1bcc09486dd0d12 0x114433186eb0de2 0xab421686b517ca)) (q (w 0x21443dd898d119e 0x246442940699036 0x1a603480a9926e 0x1a603480a9110d) (w 0x19ec284c48100f1 0x105c17f86e50cda 0x1ae2143c2870506 0x3ec10ac215047e)))) (q (q (q (w 0x49c14386cf1276 0xab414184510252 0x21443dd898d119e 0x16ea143c8b51036) (w 0x1146358873513ee 0xab41838a791155 0x185c10e451b90a6 0xc1c4f7421d8c32)) (q (w 0xa1c28d85f9043a 0x186426b845b00d2 0x544367421d8b02 0x1d4c2bd8307076a) (w 0x116c0348287043a 0x1a62c0861909ae 0x21f442083d91111 0x135c30c858100d2))) (q (q (w 0x1a74605406988b6 0x1eea10ec8a5114e 0x285c19342878482 0xefc193c17305ea) (w 0x116c10e8069050e 0x171c2c0853709ae 0x239c29940698c32 0x1d2425b421d8b5e)) (q (w 0xf6222dc619077f 0x214446788b50b02 0x1b0c0458b4c89af 0x2e6c25b89af05ca) (w 0x233c15684d71066 0x22d440d888710a2 0xa3411d82ca85cb 0x20a45f28a7b03d6)))))))) (q (q (q (q (q (q (q (w 0x1fec42985f917e6 0x2acc45542cb908e 0xab41b186eb12de 0x8fc22844d7860e) (w 0xca400d81e50466 0x25bc36e8933145e 0x4a409386a90dd6 0xc1c15685810a6e)) (q (w 0x135c1da88b9103e 0xc9c16583071816 0x116c10e82e50b02 0x171c30c8069014a) (w 0x27bc44440a58a6e 0x8740528a1911fe 0x219a034c61900d2 0x215c42d842b1392))) (q (q (w 0x79603480a590ca 0x9fc33e8417096d 0x2144465862f1736 0x13cc5b6421d916a) (w 0xb2c4bc88aa8597 0xb2e1c5884f133a 0xb2c172c42b0f21 0x22aa165c0690c32)) (q (w 0x221c30c88410366 0x6ce03482cb110a 0x214446583db119d 0x302c46642cb916a) (w 0xc9e2c082cb133a 0x188c3fd84d910a5 0x12ac3c084b7060e 0xc9c32b86bd095e)))) (q (q (q (w 0x1a42c086190596 0x2102165c1b303ca 0x2224501861907b2 0x6cc165888510fa) (w 0x1a60f280690b02 0x1bac30c86a91089 0x1a603488a50d7a 0x6ce0e6805104b9)) (q (w 0x1ca41f886210659 0x91435e86f70112 0x1fac3f941cd8456 0xab411480ff043e) (w 0x219c42888a50c2e 0x1a41ee89570c32 0x1cac1bc885283cb 0x185c11485330946))) (q (q (w 0x1a41ee89570c32 0x3fc36741e583ca 0x185c2998229114e 0x79442d88450d3a) (w 0x186403483dd12ae 0x1d422e820c83cb 0x1fac09788ed09c2 0x8a407f821f0fe6)) (q (w 0x129c35387410c2e 0x214445288cb055a 0x83601483dd10ce 0x8a410fc73f1209) (w 0x25743f342458c2e 0x8a407f8c250d9e 0x211434e82ad0c2e 0x794106824510b6))))) (q (q (q (q (w 0x21a2034c0690c32 0x344a0f2c4e7137a 0x221c14388330762 0x2634349420d8452) (w 0x244c27487190fe6 0x1fd409283b4850f 0x261c4f4886910a6 0x22741388a510dda)) (q (w 0x138c27484e70ada 0xa1c01a42cb9226 0x219c428820d055a 0x186403486170596) (w 0x87610e8866841b 0x19ec2da808315f9 0x17bc1428289061a 0x213c05489030afa))) (q (q (w 0x4941da8173108e 0xed442042878982 0x139c2608287024a 0x83410e81e509d2) (w 0x79603485810c32 0x13fa106c9571225 0x7941ee891310fe 0x3fc4f2406980d2)) (q (w 0x18640bc81e58d3a 0x5d400683c70342 0x106a143c069043b 0x1252165c395088a) (w 0x3ca193c179007a 0x1a4143837989d2 0x241422a88ca80d3 0x5d427984d0850f)))) (q (q (q (w 0x34fa1dac8390df2 0x219c42887f3055a 0x111635488528857 0x1442228c30f0519) (w 0x188428182eb0956 0x1156104832885d7 0x4a400b83030546 0xc843af80a71566)) (q (w 0x254433e86170452 0x1b445cd82ad0cf6 0x231c30c88510afa 0x1a445a881b10ce) (w 0x1256354883c88b7 0x8a412281e51089 0x1bd430c84950c2e 0x79610e845b1736))) (q (q (w 0x1bac09283150d31 0x3ec0ae421d8d7a 0x6446a88816848b 0x8ac03386f6862b) (w 0xf7c252882e80cf 0x1bda22dc15b14a2 0x1af4375815d090a 0x244a242c57d0cf6)) (q (w 0x79427384a3976e 0x139c0f244a780d2 0x1aa438e885289af 0x154c274842b09ff) (w 0x1bac33e84d70eaa 0x1a425386bd1736 0xc22253c61903ca 0x211c3fd82c5017e)))))) (q (q (q (q (q (w 0x49410e8d3f12d6 0x12dc31789d703d6 0x2e6c33e857d0cf6 0x2674183810a89af) (w 0x27941d887c68217 0x139c0bc810b064e 0x68407f817102da 0x128c30c8179001a)) (q (w 0x1a40f284a709ce 0x1f4216840c8217 0xd9430d87a71a1e 0x216c41e810d086a) (w 0x266203ec85710ce 0x1c4c18c80750b26 0xf24085857d0cf6 0x186c11485af0b1a))) (q (q (w 0x13cc0858a37153e 0xc6627987de83cb 0xf2403e81e50b4e 0x2a7c4e6858d0406) (w 0x1f60858a370b5e 0x216c41e861b0639 0x140c0e2804283cb 0x1fcc3f4827313c6)) (q (w 0x60c1ef862f0fde 0x2344e181250252 0x1dcc394810b02e6 0x10e5cd86c30d7a) (w 0xc9e4418b6b134d 0xc9c0b9804316dd 0x49410f87f28087 0x103610f88c6864f)))) (q (q (q (w 0x144c28f83ed0659 0x1ca445a88c10c82 0x14514442d8d7a 0x1034216810d086a) (w 0x3dc03a8083056e 0xc9c37b815b01fa 0x1ce42be867b0abe 0xc9e30d82290da2)) (q (w 0x43421a81090275 0xc9c4438b6b1a32 0x15f433d86bd0dd6 0xbd41f98b9b0cfa) (w 0xc9e30d82290216 0x18bc57e89d50a85 0x227c43d87e70712 0x186c114832712b2))) (q (q (w 0x19ec2e38043006a 0x79436887390afa 0xc9e279810b00fa 0x169c1198ab908a1) (w 0x27e409286991602 0x1af437587df0086 0x2e6c33e857d0cf6 0x21444238841108a)) (q (w 0x79419384f30ff6 0x10aa021c5c700fa 0x1af437582df0d52 0x10c2798b9b0cfa) (w 0x28dc1ee893e8087 0x293a03ec0430216 0x11a44f68aa7132a 0xd412087a70896))))) (q (q (q (q (w 0x218c433810d03aa 0xc9e312853283cb 0x1bd41f981e50929 0x216c5c08b9b05ea) (w 0x1f4021810b10ce 0x1036134803483cb 0x166455a85931381 0x11f42c18203146a)) (q (w 0x4945e8442d918e 0xe0c0378aae88a3 0x804211873d0e12 0x3dc03a804f0636) (w 0x114437b815b01fa 0x171c1e483270452 0x19ec40d88b50806 0x1be36887390afa))) (q (q (w 0x10b4100c4f30855 0xbd433e83f300de 0x2304463851f1736 0x27b4299406f8216) (w 0x75401a82410f6e 0x29f2215c84d021a 0x11345c5849b08ba 0x1d40ae80e90c36)) (q (w 0xdfc2d288bb0842 0x1b444ed857d0cf6 0x5dc1588102885b 0x11f410883191a7e) (w 0x56c00a861b1716 0x1bac23f842d0dee 0x19f42be867b0d7a 0x8a20bbc6071736)))) (q (q (q (w 0x1ca40bb8211920a 0x8420bbc42b0d7a 0x1ca40bb83c9064e 0x1bac1f986a90d7a) (w 0x1bc08586bd05ea 0x5de021807d03ca 0x10fa108c125020d 0x3c17980df09e6)) (q (w 0x258451486d312f6 0xa459581d5045e 0x37c4d3803481bf 0x186c1148a730f9a) (w 0x1d437b80e91142 0x42c2be867b02b6 0x9c4132803481bf 0x24644ba8b43045e))) (q (q (w 0x37c422869d00fe 0x2544108815b00ea 0x22842be86d10cf6 0x794014806f02ee) (w 0x56a021c04300fa 0x2c54465406f8106 0x2f4203ec6bd0e52 0xf742cb82030b4e)) (q (w 0x28dc43388a500fa 0x29602180a481bf 0x17443d38425191d 0x166435e8759086e) (w 0x2944db83dd0b1a 0x28dc43288610ab2 0x296085804301be 0x213a0bbc76b0205))))))) (q (q (q (q (q (q (w 0xd3430d81e58d52 0x1af439486eb110a 0x186c1438228845f 0x1bac354884a84cb) (w 0x1aa442042878d7a 0x37c11782651762 0x1af439486eb0086 0x23b4299422f8216)) (q (w 0x241a179c0d704f6 0x186c6518229084a 0x47c28b4319821a 0x1ed44038099064f) (w 0x13cc697434d9096 0x17442128bc30132 0x10dc18c834d0ab2 0x166410185a705e6))) (q (q (w 0x26dc1ee858d0b2e 0x29435e8759045e 0x42c02180df146e 0x1bdc074813a814b) (w 0xe244d681b90422 0x1bac44f861b0452 0x1b4439c885b0d7a 0xd7443d8b9b0cfa)) (q (w 0x1bac02188a301be 0x37e08580a50d7a 0x165c10185a7020d 0x29442d80df07ba) (w 0x992052c10b146e 0x37e02186bd0e52 0x1ca4083cbb11081 0x1f43d483b30d7a)))) (q (q (q (w 0x219206fc04301be 0x13cc013413b9406 0x77c0ea80351406 0x19f410040278216) (w 0x2746a441d59736 0x213c39380351686 0x254406b87f9133a 0x272206bc0290da2)) (q (w 0x1fe401a4201884a 0x2ab41c182011812 0x1af421b87a51716 0x42c3688739050e) (w 0xefc0ea80d70766 0x10c05280df004e 0x16241388268804f 0x101c20480350bae))) (q (q (w 0x1af43ac887b1406 0x280c26340d780ea 0x6e403a80d70052 0x2ab451988e502b6) (w 0x229444f88a30422 0x9c4ac88a110b6 0xbd433d873907e6 0x10c052857d0da2)) (q (w 0xecc41e40278216 0x10e433831d0c36 0x186c0dc8cfb0451 0x73464940a585f6) (w 0x221c40d88b501d2 0x17c43008ad281af 0x276c39c80a50542 0x2965cd867d0da2))))) (q (q (q (q (w 0x2b4c2f582b50c59 0x26bc1018ab481bf 0x37c16182a7182a 0x9345d680d7014a) (w 0x1e042e38581146e 0x206c45a8b9b0cfa 0x1ca444386211182 0x1bac53d81eb05fa)) (q (w 0xc4a052c9370d7a 0x9cc1b080d7905a 0x24dc0f580a5006a 0x206c467888714f6) (w 0x1e0439486eb116a 0x19ca052c2df0d7a 0x18b41f8830f046e 0x17e41758a7b1052))) (q (q (w 0x37e454880f1186 0x186c1b281690f79 0x5da0b4c10d086a 0x4a4093845b06da) (w 0x12140b9808d0792 0x207c0b48035163e 0x15f433d8a371172 0x37c00282df0d86)) (q (w 0x2e6c33e810d0026 0x1af437587290f02 0x37e35e878113d2 0x37c44488ff0c79) (w 0x29635e8781014a 0x26bc419808b105d 0x24dc15683d905fe 0x206c467885114f6)))) (q (q (q (w 0x22e35e86eb116a 0x18b43fd830f0569 0x2a2c3108a7b1052 0x22c05484450bf2) (w 0x171c02180a508ae 0x1af43c087290dd6 0x10e0858581004e 0x22e45289e9114d)) (q (w 0x9c35e87810086 0x2962cc83a08087 0x2a646783dd0b1a 0x18b206fc4a50cd9) (w 0x16342cc84450bf2 0x28dc05483dd0632 0x42c35e87810dd6 0x9c35e87810116))) (q (q (w 0x261c63f40438086 0x1364314408b8dda 0x1dcc3c084ab095e 0x15642fc86bd1222) (w 0x219c432886910c2 0x2c9c44440a98ffe 0x233435e87291762 0x32840ef4177946e)) (q (w 0xd4428827100fa 0x232c27a83db126e 0x2a40bb8155116a 0x10c2c080270216) (w 0x1f626888a48087 0x10e2021c0270086 0x17fc3c885a10866 0x1b3438a82eb0c5e)))))) (q (q (q (q (q (w 0x1aa415941778d92 0xeb42f880c702ee 0x1dcc39c89db1052 0x1b442e386f50e5a) (w 0x17e42be878d0d7a 0x21845c080a91736 0x1ffc433886310d2 0x5a444440a990ba)) (q (w 0x16b2063c8c3035e 0x1294317875104e6 0x112c550416982e6 0xfa41e481691112) (w 0x9045e0847d0f7a 0x4c06380351a52 0x147c40f85c7021a 0xbd41f988c31192))) (q (q (w 0x233c5cd86f5088a 0x42c01380430152 0x251c25685f0818f 0x16120bbc81b116a) (w 0xc4a0d7c2090b46 0x22d40bb83610c02 0x3b403c41779036 0x19b41468309094a)) (q (w 0x2ec31e86010626 0x22d41268ca10e82 0xb7c0f582711036 0xa9c0de84d483ab) (w 0x269c3cd8129024e 0x206c45a8035146a 0xa40ea4201918e 0x276c16f8177110e)))) (q (q (q (w 0x24dc25b81eb0da2 0x19b4284828c82ef 0x21441e882ff0252 0x6bc100824d02ee) (w 0x1e0433e83f303d6 0x24dc25b867b0e5a 0x1af428f8b9b05ea 0x206c46088c70afa)) (q (w 0x2a406385c7116a 0x55408580270086 0x186c27c40c7818e 0xdc084803282ef) (w 0xc4444487d9012e 0x4340bb862b0cae 0x278201bcc07119e 0x2ac29780e908ba))) (q (q (w 0xab4183868d0bea 0x6e41c1803710a6 0x10dc5198aad0f7a 0x2324466851f180e) (w 0x1af43b988c3119e 0xde36889db0e72 0x1e044638a2b1195 0x31c01b81550d7a)) (q (w 0x10c013810b0152 0x1612013c02700fa 0x233a01bc2090476 0x1f42021c02709ce) (w 0x18ba03ec7ed0dce 0x139c013409794be 0x8fc03b815a8153 0x1e407680eb0a0a))))) (q (q (q (q (w 0x1e60d1866d051a 0x169c128804d15a1 0x1f6437387f5132e 0x18bc1868311061e) (w 0x21a42be867b096e 0x10c2c080a91172 0xac402340ab804e 0x1b9c3fa81251a7e)) (q (w 0xc34188830f0fb2 0x21a45cd867d096e 0x10c01380ab0152 0x169c18b8afc808f) (w 0x852055c57d0cf6 0x8cc02680150562 0x2bf469f819304a2 0x15f433d85a712d6))) (q (q (w 0x1302063cb9b0cfa 0x31c3ec87bd1166 0x12dc31783110516 0x21a402180270b02) (w 0x3b602380a9119a 0x4261f6859d0ba1 0xc3418782850391 0x12dc31786a91406)) (q (w 0x147c5198aad003e 0x207c46680ed1192 0x1ce405488c31172 0x42c35e86d10dd6) (w 0x121a021c0470086 0x26f44338937018e 0x11e02180270b02 0x1e60f5830b00f1)))) (q (q (q (w 0xb7c0928b010625 0x1f5c37384d70fe6 0xdc100824d00f2 0x19ec375867d07e6) (w 0x2e6c17a84b703d6 0x24dc2be86bd0a3e 0x206c4608867118e 0x10c013810b116a)) (q (w 0x10c4de80470b8e 0x22442f8886806f 0x29cc07885050456 0x206c45a861b0452) (w 0x7ac35e86eb10ce 0x214406b8035096e 0x13d445a858107b2 0x1e0437586510f76))) (q (q (w 0xa1425b81eb0d7a 0x234c4658867126e 0x26f446586530cf6 0x9e0218037004e) (w 0x1e4c05f82a70611 0x9c420640378dee 0x11e2d284208087 0xf8a03cc07d113d)) (q (w 0xdac01a407d8ebe 0x25604a80348153 0x111c5ad835b13f5 0x109c41a862e81af) (w 0x3b635e86eb1052 0x10441f3805300b9 0x3c607e805d96ce 0x556296852b0c59))))))))) (q (q (q (q (q (q (q (q (w 0x1a3411580c30255 0x5de03a85168257 0x7563af80a7023e 0x21a2100c7650b15) (w 0x8263d387c706a2 0x31f2108c3b5004d 0x856079826b0f06 0x9e01383790421)) (q (w 0x846181828906c5 0x172117c0890489 0x1844013405d8e26 0x8ee30a8026846f) (w 0x2734606823d0eb5 0x2ce059815a847b 0x8aa122c32d0c81 0x9962be8713081e))) (q (q (w 0x3f41f888b10489 0x60c115815b04ca 0x912132c57d0cf6 0xadc17288b10306) (w 0x2c2c13280890106 0x2262be87230712 0x24ba132c4f316d5 0x4ac37b42698792)) (q (w 0xa1e4938ccc8257 0x1334041862108bd 0x3fc053822f0942 0x215c41e86410712) (w 0x1ca442e87ff10c2 0xac62be867b0d7a 0x1dbc0f485270c09 0x2acc033812705fe)))) (q (q (q (w 0x19ec15680ff0ebe 0x1b444ed89510afa 0xe245fc877480cf 0x19c425884d1716) (w 0x157c1b78297050e 0x18e436887390c3e 0xa5e54483c083d3 0x60c5e080fd02d1)) (q (w 0x8f44268b8b1066 0x157c0f48067006a 0x184c11482b1052e 0x1ce42e3861f0c72) (w 0x28dc17a83f30da2 0x5a6013823b046e 0x7a645683d91191 0x3fc03381550399))) (q (q (w 0xada033c6bd0f02 0x2c2c07e83f100de 0xe2431081cd065a 0x19c42588470c82) (w 0x19ec35e87290abe 0x1b4439c857d0e46 0x6e4626804280df 0xc8449b89af00ea)) (q (w 0x210444482ad014e 0x184c11482b100de 0x1b4433d895102d2 0x9c30f82370afa) (w 0x184c01340438476 0x1e745a68b4282ab 0x5cc13f84a51162 0x1b0c36889510c5e))))) (q (q (q (q (w 0x15f433d822f1736 0x21043fd808882d3 0x19c13240899096 0x2243af83210322) (w 0x25440aa82290562 0x8dc2be86d10cf6 0x10c11d80270c3e 0x204c4e7881e8113)) (q (w 0x2420cbc193032e 0x1a945ee81cd0c42 0x2104423883d0ff6 0x15f438986bd0e52) (w 0xbfc11980de8123 0x29ec4d7814f0606 0x205c45888cd0c5e 0x19ec11786bd0dd6))) (q (q (w 0x23a0e6c2ad0afa 0x3134025812708a6 0x1d7c4018885002e 0x2440378321014e) (w 0x254430982290562 0x8dc2be86d10cf6 0x8ec013861f0086 0x79c0c881ca80df)) (q (w 0xab4517812705de 0x8ac4fe85f68123 0x33435141278736 0xb2c5058a6502de) (w 0x1fac097839516e6 0x33606783dd02c2 0x17d42f8847308c9 0x4be1e48356819f)))) (q (q (q (w 0x71c11580191359 0x66368873901f6 0x5be4198c4d05dd 0x71e0b989b71081) (w 0x26622580990965 0x25441158bf705dd 0x26dc0b741cb8da2 0x11fc51f41e7806a)) (q (w 0x74134858c84cb 0xbac2ff83f10b32 0x8a4166824484d3 0x60c134885104ca) (w 0x26dc4208be31066 0x1ca43fd88470252 0x28dc11e88530d7a 0xd42be87130cf6))) (q (q (w 0x71e01a8a37038e 0x23a067c2e7019d 0xa403582af0f1e 0x93435e87290ffe) (w 0x8ac0368b81010a 0x23e201886110c6 0x3ec07a84bd0721 0xf84010423d81fe)) (q (w 0xabc152817c848b 0x254411582ef010e 0xe3c0be42658da2 0x157415782a5048a) (w 0x70c53b82ef1442 0x20f443087ff10ba 0x1b4439c895110c6 0x8cc11f8b9e848b)))))) (q (q (q (q (q (w 0x544342874f00a2 0x2dd2134c0f501f6 0x20e041815b00a6 0x21043ef812502e5) (w 0x2dac56c8d10852f 0xac62be867b0dee 0x106a15ac5cd18fd 0x28b42ab838307d6)) (q (w 0xb365c08a7710c2 0x14cc2d78ae114c9 0x300c23e42e5870e 0x1b444ed85f508ba) (w 0xc262cc859485e7 0x111c48985731499 0x73e0e78034861f 0xd2111c2230069))) (q (q (w 0x27401a41d783ae 0x76e0ed8034813b 0xd204fc24d013d 0x9b401a426784ce) (w 0xa5614a803484db 0xd2137c26f0069 0x98c01a42218442 0x28e12680a284c7)) (q (w 0xd2130c2610069 0xa4c01a41d383a6 0x97e12f80348527 0xd2188c6d30069) (w 0x2aac01a43139396 0xc665a08034862f 0xd218ecb3f0069 0x2cac01a434d9612)))) (q (q (q (w 0xd86565803486b7 0xd20f9c1f30069 0x2f1401a436b923a 0xe1e5d5803486df) (w 0xd21c7c80d0069 0x2f6401a439b983e 0xeb664080348743 0xd21d9ca5d0069)) (q (w 0x337c01a43b5988e 0xf462c88034877f 0xd21edc24d136d 0x1e8c01a43e7956a) (w 0xfb612689be87d7 0xd2112c2250069 0x93450643f191ea 0x10363c38034880f))) (q (q (w 0xd2207cacf0069 0xcbc01a44119586 0x10ae4c48034865f 0xd21f7c3ef0069) (w 0x9343e1442d8a1a 0xa7614e80348867 0xd2123c2470069 0x16dc01a443992fe)) (q (w 0x114640c8034888b 0xd21d1c3a30069 0x77401a44578e42 0x116e577803483bb) (w 0xd222fc24d1085 0x20ac01a41d183a2 0x1216400803488e7 0xd2243c9a10069))))) (q (q (q (q (w 0x1a5401a449592aa 0x12b64a58034894f 0xd2247c48f0069 0x26cc01a44af8a1e) (w 0x12c62588034897b 0xd2268cbbd0069 0x176c01a44d58ade 0x13664b4803489af)) (q (w 0xd20b5c16b0069 0x18c01a416382c6 0x12ce259803480c7 0xd2254c4a90069) (w 0x10d401a44f58a9a 0x14165bf8034886b 0xd2148c2910069 0x5fc01a440b8816))) (q (q (w 0x142642a803482ff 0xd21b9c3730069 0x9341eb406180c2 0x1ae035803487af) (w 0xd21e5c3cb0069 0x2401a436586ca 0x23e04780348013 0xd20e3c24d038d)) (q (w 0x9ec01a40998132 0x72e0e5803484f7 0xd20f3c24d03cd 0x340d040359812) (w 0x936138826c8343 0xf6a02bcb5d00ad 0x112c5e1450d946e 0x14460dc826e8a1f)))) (q (q (q (w 0x752289c00d0c39 0xb7c0248b9b1236 0x7560ea80488a37 0x184c28d451d85be) (w 0xe92297c0270a37 0xb7c0aa80490112 0xe9651c852f0b02 0x9c1d28a4307b5)) (q (w 0x14b429385f08a5f 0x1506080831a8a5b 0x25dc309804916ba 0xe2c5a182ef169a) (w 0x22fc432879d110a 0xb7c50188171162 0x14bc5cd86d90d86 0x332a1c5c027074a))) (q (q (w 0x23522a6c329040a 0x216c42b8aa90612 0xbbc2a0866c8613 0xab45ae82050a5a) (w 0xa3c18182ff0612 0x247c02681930406 0x9fc51b81c30e9e 0xc0c17f854c8613)) (q (w 0x203c45482ad051e 0x187c2c0830910c2 0xc260d08639004e 0x221402bc0571685) (w 0x205c45888650f3a 0x1d6437582df0612 0x19f436c86c30d7a 0x276c2be87131736))))))) (q (q (q (q (q (q (w 0xe2c0d083a50da2 0x37a184c4e70a5e 0xc843af80170322 0x184c024438b814e) (w 0xbbc00a831a874b 0x19b40e1874f16ba 0xca40c982051996 0xa3c18182ff0582)) (q (w 0xab429681a104fe 0x216c28d806e840b 0x184c28e451b804e 0x14b41ec88a700de) (w 0x2e6c368891b13b6 0xab418480270b02 0x1434037451b8a36 0xa7e28d8309053e))) (q (q (w 0x26bc10180a50b1d 0xc241e382ad00b6 0x2602052c29f146e 0x28dc5934185830a) (w 0xc6c47c429f8612 0x12c018851b8242 0x184c02480a70ebe 0x1e0414f8857045e)) (q (w 0x1af433d87230dd6 0x218443488650ca6 0xc2416f87ff10ba 0x13a43fa4031804e) (w 0x276c29683d9043a 0x160401882ad0da2 0x13da018c0a50612 0x113c291404b82c2)))) (q (q (q (w 0x139450784e909c6 0x9c052829f82c2 0x2212018c031014b 0x1434501881702d2) (w 0xc6018813b05be 0x4040b4c2c10635 0x2d3417782c196ba 0xc605280308613)) (q (w 0xa423784f512bd 0xb7c10e87f503aa 0x283a052cb9b1236 0x31fa0eaccb510fe) (w 0xf74434858d0b32 0x1af43c0803105ca 0x19fc05242e5946e 0x16041ec840315d6))) (q (q (w 0xab42968031146e 0xf6c01386d113b6 0x12ba052ca3705ca 0xf442f242e58292) (w 0xf462d8843d07aa 0xe3e2c685dd071d 0x24b404cc2810131 0xb7c01880a50a1a)) (q (w 0x244c5628238814b 0x111c1e88a0f03e2 0xc40528027146e 0x10c42d40a58a1a) (w 0x7c66a089cc8087 0x222440f8067114d 0x7c4309804907b2 0x1b4433e89db0a5a))))) (q (q (q (q (w 0x187c2c082df1736 0x9c02182ad146e 0xdb2033c031014a 0x80c2cb83c90296) (w 0xa1c02d89af029e 0x24b431d82ad0502 0x19c0d081ff078e 0x19e51b80a50062)) (q (w 0x1af437587990fb1 0x12407f81e68297 0x9c5cd86d90c26 0x10c0f3c2ad05be) (w 0x19c0188a37014a 0x15a11cc17503e3 0x202c44d887b16b2 0x7c40d0823910b6))) (q (q (w 0x2e6c33e86d905be 0x215a02bc0a500ce 0x1f1a033c861199e 0x2b643d383b113a2) (w 0x1245cd891b01fe 0x29416f88570c26 0xdf2052c02700ae 0x14b45cd867d0db2)) (q (w 0x12436889db055a 0x9c2c080a50c26 0x28dc0f341f185be 0x253a052c1f1014a) (w 0xc402b80a502c2 0x15e0348031804e 0x1492034c3dd16a9 0x1bd436c867d0dfa)))) (q (q (q (w 0x79e1ee820c814b 0x70608081c105dd 0x15a0f8c27f0ba5 0x216a018c0310c22) (w 0x8361e3805780de 0x1aa025c04b06e5 0x23c3af406b81fe 0x246c432885b01fe)) (q (w 0x184c02480311736 0x1aa047c2df004e 0x23c156806b8062 0x9c30980490052) (w 0x194137408f85be 0x47c0dc800b16aa 0x1d7c190806b00ea 0x83415680ff0456))) (q (q (w 0xb7c3098049011e 0x9c5cd86d91236 0x147c0d786048017 0x24417f87690546) (w 0x1d7c55984a50252 0x1b6448d80ff014e 0x14b417a83f31736 0x19636889db055a)) (q (w 0x6440ec8129029d 0x6845cd86d90642 0xfcc0d7806b855a 0x17d423185f105ea) (w 0xab436889db0a3e 0x7fc1e380e70342 0x2e018800b0c9a 0x22844628bb11105)))))) (q (q (q (q (q (w 0x2a047c6bd0e52 0xa1458340e789ce 0x15425b862f05fe 0x39c43483e114fe) (w 0x2e0443188650422 0x1af4375885d10c2 0x15601882f507e6 0x1fb20bdc17b117d)) (q (w 0x122106c21d09d2 0x1804230821d8716 0xb7c0a589d1035e 0xfcc5cd86d91236) (w 0x276c2f8852d05ea 0x8720a5c2ad0da2 0x18bc17f8613050a 0xb7c1d884b70b72))) (q (q (w 0x14b45cd86d91236 0x84436889db055a 0x8440a586bd0dd6 0x52e28f86bd0dd6) (w 0x7ac00980df029d 0x45453d81af0c02 0x52c40b88cd0c5e 0x1bac106851f0be2)) (q (w 0x2c17a83f30d7a 0x1b444ed82ad0a5a 0xc407381e90052 0x184c59040df80aa) (w 0xc8400b80648297 0x8443098049014e 0x1af437582df032e 0x7a45cd86d91236)))) (q (q (q (w 0x73444240658c3e 0x154018802700ca 0x9a02ac0df01ce 0x26043db404b8096) (w 0x1960b086c502e2 0x2e02a83790015 0x280c46240558276 0x1e6a06fc0310016)) (q (w 0x1e6c06f40e7855a 0x1560058055055a 0x5f42fa82c70f19 0x40407c8d510912) (w 0x9140e18a2d0aba 0x2e0453b886310ca 0x1b0c16f885d10c2 0x1b444ed87391736))) (q (q (w 0xa3a07cc00b0062 0x1bac4628205060e 0x2e6c33e86d90d7a 0x2c01886d113b6) (w 0x1540d080f90c72 0x1540d080f901ce 0x107442b40558016 0xf24204842500ea)) (q (w 0x29fc4ad84b50706 0x219443481c3145a 0x1d644308b8110c6 0x1ce45cd86c30d7a) (w 0xc417a83f30da2 0x68207cc0550016 0x37c05281c30612 0x39c40988c9117a))))) (q (q (q (q (w 0x15407c82ad0a5a 0x1b6433e89db0016 0xc45cd86d10d86 0x4a400b80908017) (w 0xc8407f80a70ebe 0x246085800a80ab 0x2e04886110015 0xea2048c1930629)) (q (w 0x15c00580271512 0x9cc48f405790b6 0xb6425b40df840e 0x19f420b862e81f3) (w 0x276c156852d1736 0x40602b84b70da2 0x19f428f845505b1 0xab429687391736))) (q (q (w 0xea2085c6d113b6 0x1540248089098a 0x246c16f889f0fa2 0x12dc1828b9b0db2) (w 0x226005802700ae 0x6443b6872f0601 0x22428f810b0c0a 0x12dc17f83030202)) (q (w 0x1ce430f86390b8e 0x9c00586d113b6 0x9c3088057055a 0x70c19083a48113) (w 0x4065cd86d905be 0x404094c79b1179 0x2d740b44101855a 0x184c16080488277)))) (q (q (q (w 0x39c1778813169a 0x1b6436182df0386 0xab42968b9b0cfa 0x4020a7c6d113b6) (w 0x22401380570062 0x18ba02bc0270c22 0xc1416c82090506 0x21745c08861096e)) (q (w 0x2c2e380310ffe 0x1ce402b861f0c72 0x15e01386d113b6 0x1540c8810b0415) (w 0x1b6448d832101fe 0xab42968b9b0cfa 0x184c02486d113b6 0x12dc00585c705be))) (q (q (w 0x18e4013861f00ae 0x1540a7812880ab 0xc402b82ad096e 0x28e40138611004e) (w 0x1dc0a1405589ce 0x24da02bcb9b1236 0x12423181d90506 0xb7c2f885f50c26)) (q (w 0x1b444ed8b9b0db2 0x1b41a7407780ae 0xb8c170815d0602 0x15c25b8077055e) (w 0x10c04c87a7112e 0x1af437585c705be 0x1b4439c8b9b1236 0x1ffc00580270c3e)))))))) (q (q (q (q (q (q (w 0x21840188b8110c6 0x230a021c05510d2 0x115a044c81f0216 0x26bc138820317b6) (w 0x22625b8089126e 0xb7c02182ad03d2 0xc402a800b0b8e 0x2b02021c0270c3e)) (q (w 0x12dc17f81018606 0x2e0443081c301be 0x171c3ff885d10c6 0x1ce45cd86c30016) (w 0x292085c0310da2 0x2324094c8bd029e 0x187c021810b01ce 0xc402a8b9b004e))) (q (q (w 0x1aa085c3c70087 0x6bc2f885f508c6 0x68402d81ff0a3e 0x1b444ed80430c9a) (w 0xc402a82f507e6 0xc3a021c10b055a 0x10c013803100aa 0xb8c03b406b8016)) (q (w 0x1ac1d887a70562 0x12dc18287c70dce 0x1ffc0058043004e 0x21840188b8110c6) (w 0x222035c05510d2 0x171c16f80270c3e 0x1ac15681e90016 0x9a03bc03100aa)))) (q (q (q (w 0x584021800b129e 0x4a42a9407780ee 0xb7c03580e71192 0x1545cd86bd0dd6) (w 0xb32035c0770062 0xb7c5c08067088e 0x1b4439c800b0086 0x68403b803100aa)) (q (w 0x4ec5a6400b80d6 0x232445e80a50386 0x14b40e080e71026 0x1ac0d0800b055a) (w 0x1b6433e89db00ee 0x1545cd86d10d86 0x20442e4400b8062 0xa0457840318b4a))) (q (q (w 0x1844005404388b2 0xdfc057400b804e 0x16640da87a50292 0x213c59383dd0b1a) (w 0x2c42286bd0eb2 0x1560138615146e 0x24c2c185cb0c5d 0x131c46e81b90792)) (q (w 0x26a033c2f507e6 0x13ac1c080670292 0x2c426884f09de 0x2e2c014857d0e5a) (w 0x19e02a800b1096 0x214a035cb71006d 0x213442780671456 0x15400586bd0f02))))) (q (q (q (q (w 0x5e202ac2370476 0x2c02a80678476 0x1de30c817880ab 0x2c41e80c70c5d) (w 0xa2416280aa8113 0x18bc3c984b70466 0x222052c1250b4e 0x13a43ef80898b02)) (q (w 0x8ec055c00b00aa 0xf741b78be0815f 0x14f2057c055015e 0xf241c185830b96) (w 0x1e941b781491262 0x18bc39c83f30516 0x212c28f86d105ea 0x154005884f109a))) (q (q (w 0x154025823b015e 0x18bc14480368097 0x2c42387fb107a 0x13a43ef884f024a) (w 0x2ac426883d00aa 0x1dc02586190016 0x199a01bc04b0016 0x28dc1ee8bc3071e)) (q (w 0x18da025c03702aa 0x11ec17e8c490bb2 0x22c1fa8a7b06ee 0x2d2c2c682610b32) (w 0x214c025861307ba 0x9c20183d10cfe 0x2c2268a37006e 0x2ca2025c0270c22)))) (q (q (q (w 0xca42d083cf054e 0x1560d789f50b12 0x2f6c02a820308ad 0xfcc5f281eb04e2) (w 0x1bac42989030cfa 0xf045cd82f500ae 0x20f42268b8b0d7a 0x212c42688470ff6)) (q (w 0x2643d280270016 0x12c00580370806 0x2c033823b046e 0x14c427e8680806f) (w 0x5e4501404b82c2 0x1560058037109e 0x20f401b8611038d 0x1de013800b02f2))) (q (q (w 0x1e9449b82710c85 0xf042cc824110a6 0x5e4201844d13ea 0xdc36a80271096) (w 0x18440058077109a 0x5e40444077804e 0x1dc42284e90fbe 0xc2c19540898016)) (q (w 0x9dc043808101d6 0x2cc0ac89b104e6 0x1f1404486d51376 0x49448087a50eca) (w 0x1dc42284e90fbe 0x1fec423817900aa 0xde01b800b107a 0x14cc47682cb013d)))))) (q (q (q (w 0xda02ac02907ba 0x45201bc0270c2a 0x280c42740778052 0x2112045c00b0113) (w 0x8ec01b800b00de 0x222467f896c80df 0x193c4868adb11fe 0x243428f806a8157)) (q (w 0x1bac05281250d32 0x212c35e87df0c9e 0x20f43fd884709d2 0x1bc01386150016) (w 0x2c30a884e80d7 0x1854045802700d6 0x19c0138611004e 0x32c0a340678016))) (q (q (w 0x2ae4146406b81aa 0x246c11981eb058a 0x169c25b862f0f26 0x21043ef81251736) (w 0x2c41e87fb108e 0x185403385c7006e 0x9c03780670dce 0x2c14b883c8117)) (w 0x185403386e7006e 0xde013808b00de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,1058469619772219438),(5,1523767),(6,1761313),(7,98967590600851),(8,657604719695413264),(12,4464621029224144437255),(16,2515283741154743727621145616498722),(18,4381532852081048213366829793575056),(19,2031802),(20,1695883),(23,963884132261617799),(24,623997044324487281514292871375),(26,936862535235280942),(27,12483502112),(28,1008920128266493985),(30,1116992772810154017),(33,1085491215993020462),(34,123705259122711),(35,1085484072321990798),(36,14362787926),(37,139103322103841),(42,9335110974216950825007),(43,481939038346027019),(44,136349643374625),(45,138553498501153),(46,583942155996578168060292146327339778818054),(48,1080987619519496238),(49,9150517408498549981230),(50,1121524965176066081),(52,1058463574069035154),(53,6936782004019558244492),(54,58830784421895),(55,15033909280),(57,1288055334098911249),(59,131955287965808),(60,8892366527523834789912),(62,47524931481171374669591497641027698714),(63,139104395567159),(65,100955857984391787460165643),(66,58830448975883),(68,1080963969751310368),(71,8855491120852517077024),(72,166042362306595),(73,58830852251686),(74,79724190687278),(75,139104396075040),(76,1085481321864765486),(77,106394327572149129712156704),(78,113809051148334),(79,648596970684858415),(81,927820147581829167),(83,1288077325875019790),(84,1085497266796634158),(85,41875712499088504228768605128285282391),(86,2147696654),(91,132503030833198),(100,534854176828936409132123234440),(102,71032915307041644348596257),(103,916177786918888017844827774994),(107,623996742093032377857737351310),(109,131953945895024),(111,11142315362309238022189),(112,102815948431406),(113,842268248410013742),(114,123155839418401),(118,309521583516948913875557957647),(120,454634856566621551944209795503268194041870),(121,15100772385),(124,4126125166683064166212123992908128298752819232),(128,3991996744684384869592982976155753736374108194),(129,212942008510136900825406062598),(131,106393073004362996807811104),(132,111234531356220838533414989),(134,1035928528602734689),(135,86446866914381592246206496),(136,8302003223101552771214),(142,1058448727105191982),(147,571990866776062484439521034262),(149,195612057697757548485915410454),(151,111607611711530),(152,511804786775564539324742125436405281054754),(153,138555109376033),(158,37782621648639761320222746),(164,113809185431598),(165,136901411921943),(166,47832447057946),(169,508963386433069073),(170,1761466),(171,1396182408629755942),(173,157232310468622),(174,157232310435854),(175,16107331696),(177,1116995521522630702),(178,544983387358887950),(181,74961887160647514367918126),(183,6288116491816483679071804720414742),(185,43433863675930),(187,129206509060111),(188,12214255649),(189,1080992568865325155),(190,264949393471234821048244518918),(191,8670987630975894478894),(193,53331616178208),(194,136904298438801),(197,9298240006262598221958),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,704545),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(212,99515601338502),(213,69521499696976107013406742),(217,50184320121860138040179832348880232454),(219,194620672491619),(222,255045873156951779398740230154),(223,123623216840922668328001550),(228,2028374673607142817089751238328326),(229,6493501639416145510422),(231,100616656707630),(232,1085460428459401262),(233,127004935774254),(234,9187514500331073036448),(235,100616522227758),(237,127004801294382),(238,76171219020335034714685486),(239,9150666050926625734753),(240,1035927981128999046),(242,11806997171148361170976),(243,1085496718316544207),(248,1657386792527921199),(249,101716235460654),(252,1058470170803527726),(255,126458870415393),(256,1085491219147202593),(264,1441214006856851488),(265,17531121683048928624328710),(266,1035951623245709345),(267,10994736881380184383498),(268,75263602079690012673384598),(269,247604632505755320172889169930),(271,66526963752992),(272,102815813951534),(273,129205167022126),(274,129207784005678),(275,102816485187731),(276,14362820694),(277,2147663886),(278,76171477229706174433509408),(279,1288072927828508679),(286,23576710133417695477161994),(287,1823976541990764550),(288,3154378769),(291,1080966727187955758),(293,138554573168781),(294,91268994965550),(303,97318256042030),(304,97318255845422),(305,94019452526638),(306,2170465432223050018738192322396182),(307,96768433111086),(308,262474420308425731350481559575),(309,126453501706273),(310,96768164479022),(311,93469629595694),(314,91816402411590),(316,13356005721448724906026),(317,8855369480777396781102),(318,238047421792273),(320,132503030603822),(326,2271877479334687806636249575604240),(327,175929444204591),(328,8892366574258851520558),(329,97318121644078),(330,132503030800430),(334,6973711529760827613230),(335,16711950369),(340,8855495585962928758799),(341,129207784562827),(345,11289668611578937106450),(346,1711436585461489713),(347,1841990940500246534),(350,16107044897),(351,100067639189650),(356,136351656902713),(357,1040445326933696657),(359,25841140760591),(361,1824012830304206920),(362,1116996623853338792),(363,7969808679346279465096),(364,4126125166683064166212123992908129399002726434),(366,1747451636638908488),(370,1085481320791023662),(373,123323420653510604347793440),(376,47832447057934),(377,693613173064220714),(378,416),(379,842273747042099354),(384,891425031574052344718489354278),(391,9298280541963685732559),(392,93469830922286),(393,8892380109248801128494),(395,8486322022506594091054),(396,657603620183785518),(397,1751918947952836614),(398,842273196212314158),(399,972895731106496535),(403,129206508961819),(405,247603725516224686323537100806),(406,15052993577442018517068),(407,810742502202130478),(412,14315231909132372639788),(422,1040428282355720238),(423,1625818158386462726),(424,139103321661585),(427,58830784905258),(428,10201727009),(429,9335169526511208603694),(430,11807033223039217827872),(431,9150666053128802877545),(432,792727003308638254),(433,175925618933792),(434,1085458779393286190),(435,708171222421128775677394935840),(436,1288158699936997408),(437,1058448727910498350),(438,463918595677175822),(441,113809922834465),(442,623996742093032377854448730280),(444,1843233),(447,2072789),(448,14228750536),(450,68725986951200),(451,96767157788718),(456,12027664488512367419398),(461,62871780364720491245666350),(464,128104447197230),(465,72846304045474638944608302),(466,16711598166),(467,1035947225669755014),(468,1139547611097399503),(470,1139539910891642926),(472,15100747921),(473,846779545893888046),(474,842269898751303726),(475,14020606459993775759414),(477,914328590958624915),(479,824251650273296430),(480,1139547611097399374),(481,792374110107909430037184716818),(485,1008903634651824161),(491,131951059394592),(495,166029410197518),(496,563012083009773610),(497,74962256262186367517638710),(499,1085468126920122414),(501,6936818045460759494702),(502,467997858884264295008499187759),(503,1058448728715903022),(504,8892037792791872495662),(505,3416427),(506,9187564032779678744752),(507,129207784546474),(508,111611974221965),(509,114912522731674),(510,9298244509318241452204),(512,1841990941238583302),(515,8633918497493259206703),(517,15975627996160028049430),(518,1040428280677720110),(519,8597218666330316947502),(520,569514684466392648589430013998),(531,1823983689890152463),(532,129208052473995),(533,1058449279075696686),(534,8670987630975223283758),(535,1080987069696835665),(536,1010267275345448851108805279782),(537,76473192009125537338515503),(538,824250549150687278),(539,15200662114420499152913),(540,1062978719843835950),(541,702641815480746017),(543,4543715363933071692003986176606342),(544,123709286916303),(545,21475295264),(546,1139539913509019694),(550,14564114486),(552,9335137998015013806126),(553,7583563793),(557,932341891030196270),(559,1053955575052918831),(562,1522263958689046546),(564,1085485721588998279),(568,13892812833),(569,1085494515199189038),(570,10469253148),(571,1728663),(574,58830449360938),(576,1751930493898776586),(578,1040445324785672238),(579,851283145722650670),(581,252227969559511054),(582,1540279456911474743),(583,8892371099300633321518),(584,1540278906820018198),(586,72844680538322124657705006),(593,1135039612953878753),(595,968387733096554542),(596,1085496714423746606),(598,1085466478256726062),(600,76170997447703980284264494),(601,72845455409661261185663022),(603,458784),(604,132504976212001),(605,1058472919917772935),(606,9298240006267967332398),(608,138555109376028),(612,1382623778508455942),(613,136903761952921),(614,47834259308566),(615,202317723639856),(616,932341891030114350),(617,623996742093032377855052742828),(618,1058448726903808046),(619,72846525437937515333238830),(620,8671010148971480932398),(621,972895730300838038),(636,9298276029016866521177),(637,1139539912771100814),(639,96723363547905143809597472),(640,24830951459),(641,12987052816778052313120),(642,842267148361449518),(643,3948067150369521066031),(644,1085495067505139758),(645,72544035498868367010684970),(647,1085496716705276046),(648,93468018196519),(649,136354878373921),(650,8389001245),(651,129206509060238),(652,9187523507528649867425),(653,63144820480371906718824661082932592646),(656,1917155),(657,10470162465),(665,2072776),(666,927821796849270799),(674,1396146123604934675),(675,72846488553457116522037415),(689,132506251821089),(690,8892344070006086434985),(692,15053083657681976754216),(701,1134986279256711183),(702,428),(703,1117024664621220008),(709,16174415905),(713,1450016),(722,132505379938511),(724,132506252378321),(725,277331515939561726010775109666),(734,113260167282721),(735,8855504637148823773366),(736,68725987016736),(737,138554371817644),(743,936862535436583047),(746,1657386792527724592),(761,7785300018),(763,53332220182560),(767,8389599340),(771,199018785882147),(774,1116992772810612768),(775,136355146342506),(787,1693419988130267224),(788,1693419988130267192),(791,393248),(794,119310971953294),(797,123159127375905),(799,1693419986251063352),(800,6510280736),(801,1085497266461343889),(803,2072609),(806,128657893703713),(807,424),(810,1585335794821365792),(811,508960090113040416),(812,15033630753),(814,1121499673859096746),(816,175929444130848),(819,8486466158039661658246),(822,14315123789751604543522),(825,15089887040847405711394),(827,3481963),(828,1116992771535577142),(829,3514655),(834,463901001343385614),(835,7261726632733512488302100442046562),(837,9298240005718076661856),(838,30790016974870),(846,1117015865104793657),(847,37480722140563735369343010),(852,175929981067296),(853,563012082338488352),(854,3186983),(857,3186987),(859,1711436585998622827),(861,1139543212648317083),(862,413),(863,1085481323139809415),(865,3547439),(867,3186995),(872,420),(876,3547447),(877,76473708756678421285077164),(880,132506923409578),(881,132505379938449),(884,1035908187906162790),(887,70729761325768275297255562),(890,3547457),(891,2147696662),(892,15033663521),(893,3187043),(895,131951865233441),(903,8486430115488344629263),(905,3514703),(909,3318099),(910,68727597834347),(913,3514711),(915,1080944184179867760),(918,3514721),(921,458800),(924,3449191),(925,13208413748962376736809),(928,1116972981198831736),(931,96723216208173269390852128),(935,463901001410535438),(939,1053922586415644778),(941,139104396075184),(942,3758489632),(943,1288077325875019802),(946,123708950913169),(952,216198623455870990),(954,58830784872486),(955,116010692018355),(957,8486322008206566809616),(958,9298244509318174343337),(962,931005871798895180185370263648),(965,896344759624742151614636867626),(966,7785431122),(967,1585329197751205905),(968,6510215200),(970,136349911851036),(971,98968060395688),(974,8855473083357954695207),(976,932356183070220359),(980,1117024661197946912),(982,26391433527334),(985,9298240006267967348906),(991,1666400589724794930),(992,5608467799828595679289),(1006,2454461270237363581950908420382726),(1013,1638557),(1020,1117024661197414432),(1022,819735405792378934),(1026,9335174029561348718773),(1032,1035945575999725773),(1040,113813010727054),(1042,139100771729565),(1043,15503638614),(1044,1441220608355901472),(1046,1711543788650274848),(1047,14315123789751940145186),(1049,43433863675926),(1050,14905419600110645796898),(1051,102816485294234),(1052,136354475212833),(1080,43985767284783),(1084,65289410679054060817121415),(1087,15101206735),(1095,65289410557456870878118033),(1096,1053921485226065969),(1111,842273747646120104),(1113,123705595469969),(1115,98967590625448),(1117,1139528917453496519),(1132,196819561537571),(1133,1013429227600077003),(1134,113813011112078),(1136,2629919),(1137,106394622638973023098249248),(1138,9150621011627119288416),(1140,1711506413510639702),(1141,819754099772031030),(1143,136905037275306),(1144,16980181180),(1147,29058531360),(1151,1135043459364593742),(1154,1585333595798167584),(1157,8855473062466563088465),(1158,3481959),(1159,1745010702),(1161,1843400),(1163,139100771664029),(1164,66524144861216),(1165,3547423),(1167,11142297321521979711530),(1168,118211057508499),(1169,9298122867039265226784),(1172,114363101986887),(1174,15033565217),(1175,1504245711217672239),(1176,1013423728900579470),(1177,1396182408629731366),(1179,8389001248),(1182,16175014064),(1184,8634112177562647789606),(1185,1121498023584948377),(1186,1139513522008596634),(1191,136905372737696),(1192,3449143),(1196,1053968771675086944),(1199,1134987379708313724),(1200,1008886590141939808),(1201,1288114711418036256),(1202,842273747042107549),(1203,3481903),(1208,7600878292671192629274),(1209,767614100285683728870908674075),(1218,9150593984536427307062),(1219,3416445),(1222,1117005966950203407),(1230,1117024661197946937),(1231,132506251952281),(1236,6510206993),(1242,1139513522277163178),(1244,1053955575052951699),(1246,1024121),(1250,1693422187489067064),(1251,132505715417264),(1254,1139543212648317098),(1257,1040445877024571527),(1259,1116992773615460380),(1260,596758434119240261596547211430),(1261,3449203),(1262,1116992773346951200),(1263,8634044613675988443274),(1267,1053957775351300234),(1268,25502392441),(1272,129207180583116),(1273,1053941280395296874),(1274,59380809392170),(1279,1135037413930401964),(1280,102816753819802),(1281,7583686688),(1282,118211325395022),(1283,130304208887976),(1285,129206710821018),(1288,8634112167667311427626),(1291,3416435),(1292,1117005969499996217),(1294,8053899350),(1295,1117021357562339383),(1299,1666400589724663858),(1301,208915598811243),(1302,13208332681418425950255),(1304,1288077326143430681),(1305,13208413754460539248678),(1307,1884387),(1308,16980377633),(1313,2040035),(1315,767597786022712930382746411058),(1316,1085496717980688557),(1318,1135039612953886928),(1320,21475229728),(1329,1135037413930401981),(1331,1914056233065988110),(1333,1139535512979595432),(1334,134702859387036),(1335,819734300642893839),(1338,12618036865013211848759),(1341,175930249510944),(1343,13356005721448725102666),(1345,134702725243050),(1346,113259563843727),(1350,13577312604388730871887),(1352,13577348635934797389872),(1356,1085481872090595501),(1357,1080977167783157775),(1363,8486466158589753508040),(1366,13208413754460270772294),(1367,7302553858654636807934968194465862),(1372,1288072926284955665),(1373,8855473096552094556231),(1375,1035927976699158551),(1380,9298240006267967471818),(1389,108203325476540737525571663),(1392,132506990485703),(1393,132506990485680),(1395,1378133375638200343),(1396,139104395698352),(1397,132506923581645),(1398,1085481322938507406),(1401,842273197286178962),(1409,9298244509318174605513),(1416,103366643761299),(1418,106394622638955428831830048),(1426,134702389682322),(1427,1135039063265132751),(1431,1139513522210095258),(1434,1135011021960126620),(1435,98416425255046),(1438,9150666052578712027296),(1443,138554573168812),(1445,129207784562858),(1448,29922832695026112912244742),(1450,117661301424274),(1452,8486511180284925698087),(1458,113259361722383),(1464,1612345298024603689),(1469,6936818046562150334610),(1470,56826413423925238221193362),(1476,102816753819818),(1477,1053968768856514614),(1482,9298001285247925452954),(1484,8634004066435935133834),(1485,432),(1488,117661301694603),(1489,15100739617),(1491,1053969871657287846),(1496,1585329197751590944),(1498,11879292957),(1500,1139547610761617589),(1501,1139544862318485692),(1508,1117024664621293736),(1510,1117015867252736089),(1513,8634085150470546735193),(1517,9298280541963685331113),(1521,927841582420713487),(1534,9298194954321929101383),(1538,1135035757280157795),(1539,9298276032309361516649),(1546,1116991675178483832),(1558,1135039055613829232),(1560,111063292403859),(1563,75264229273503114548084790),(1566,1053955572838252627),(1567,846779546699481258),(1568,76473708756678421285118124),(1573,927840490828922958),(1574,8486430115490425069607),(1578,117659959230487),(1579,1117021358502240355),(1580,1035926881885814886),(1582,9150620988537844391975),(1583,1085495067438088337),(1585,13208350699117684908079),(1586,1396163716999208998),(1592,10551929466763308433433),(1593,968367938397724810),(1595,1008919572671488015),(1598,126454038577185),(1605,129206576603151),(1610,1040445877024596103),(1626,1035951623716331725),(1645,1121528812259319953),(1646,8634040110076361064586),(1658,1085481323140030609),(1659,8264983604474263158880),(1668,9298244509318241558704),(1670,16980181173),(1678,9298240005716868702286),(1685,12281905238),(1692,842273747645841542),(1704,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a43ef8a310f89 0x246c30a800b107a 0xdc01382291736 0x5e201bc15500de) (w 0xdc013800b0c2a 0x9e08689608017 0x222201bc30d0d3d 0x1dd2033c87b0b82)) (q (w 0x1be46188c917fa 0x1a72045c3250015 0x110c4ce8a191762 0x29635e86eb0e52) (w 0x165c48b83dd0df2 0x2c1118a37097a 0x9c437c862e815f 0xcec1a18487026a))) (q (q (w 0x10ba059c00b0446 0x1d6445785d50526 0x9c412386bd0166 0x166413383dd0016) (w 0x5fc25e8597088a 0x2bc1118a370872 0x28dc0fc40af8016 0x2bca059c00b07ba)) (q (w 0x2c42063c00b09ba 0x31e00580c70c92 0x28dc21c84bd0b2e 0x2bc30a800b0446) (w 0x242c1ab87b6815f 0x109420d80350792 0xdfc45d87910f1e 0xd630e86bd0e52)))) (q (q (q (w 0x35642786a91195 0x6429e81090fb9 0x228447289590f0a 0x2114452889f1136) (w 0xe041d587a9006a 0x187423f84ef06fe 0x243435e87730eb2 0x80c201864f0cee)) (q (w 0x286425b4019815e 0x39e5d88880806b 0x292075c6eb06b9 0x144200cca390032) (w 0x21343d28a330292 0x267418384371096 0x1af4375844301d6 0x18c37c864f121a))) (q (q (w 0xc340e440a58016 0x18bc25b86a90512 0x1af4375852b0b3e 0x42454680348213) (w 0x28cc55688d9003e 0x243435e87590ab2 0x2c54073851f0c9e 0x3ac06a86bd0e52)) (q (w 0x1be404786bd0dd6 0x245c052800b122e 0x6600580af0032 0x108c490809d0335) (w 0x11f455683c90706 0x80c327890d0a3e 0x233a00fc00b0442 0x271201ac8c107c2))))) (q (q (q (q (w 0x231c464835f143e 0x29635e8773109a 0xd400f86b71185 0x35410186bd0f02) (w 0x1af4375861d014a 0x2ec43c5401f8a26 0x19dc35e87290a3e 0x1aac44040eb8c9e)) (q (w 0x3ae07588c30213 0xe1423e8405037d 0x2214466817b05d6 0x3ac42788171162) (w 0x2e6c48d86bd0e52 0x42e01a88ca81d7 0x28cc09582e705e5 0x222446183070a3e))) (q (q (w 0x22c327890d10a6 0x45635e87810d6e 0x4540bd8c2d0f19 0x4d44f3845d0a02) (w 0x1b444ed80eb0982 0x3ae00580a50216 0x45644f868b13e9 0x18ec0ff8adb0579)) (q (w 0x42c08a80eb0342 0x80c110801f014a 0x7e005864f121a 0x29435e86eb09fd) (w 0x2bc00f806301d7 0x2c00c861d001a 0x1bac30e800d01aa 0x2b6c0ff401f8d7a)))) (q (q (q (w 0x243407581a10c76 0x233a06ac0a50c9e 0x20e444388a50d56 0xaf435440d581aa) (w 0x7c06a884f1196 0x2bc35e86eb0032 0x47c03a88208033 0xf24429875f014e)) (q (w 0x7e024835707c2 0x222206ac3e10211 0x35435e87291762 0xd0c18e86ee81ab) (w 0x72a075c00b106e 0x63c19e82930542 0x10431b80c914da 0x190424e8bd31286))) (q (q (w 0x21343af80ff023e 0x184c0248b9b1236 0x38445b85790df2 0x29c04d40418016) (w 0x26e46e80750292 0x19cc00b82ff18c9 0x29c320832d0802 0x1fb42ce859f0ebe)) (q (w 0x161c303884b1152 0x2e6c36c891b06ae 0x5e024864f0cee 0x5c04dc3c90135) (w 0x2e6c48d86bd0e52 0x208200bc6f90092 0xd5c08f80c98792 0x36c45f875f04f6)))))) (q (q (q (q (q (w 0x246c0208017109e 0x12427582031736 0x78c27986f90a66 0x13bc2df8bb9116e) (w 0x38400c80af0c26 0x26c1ab40178016 0x1be400b889f1142 0x184c02484f30a66)) (q (w 0x2e6c48d86bd0e52 0x5e1018019015e 0x232431782b50709 0x10635e8781118a) (w 0x166c03a80c90b0d 0x7c42588c3014e 0x193c33b8b9b1236 0x4bc5aa409b8092))) (q (q (w 0x32600580db117e 0x80c09a86130136 0x2afc37b41098016 0x12404d801f023e) (w 0x80c5cd891b0c26 0x214009851a803f 0x5ec39387f1027a 0x36c40b88b1119a)) (q (w 0x1af43c086eb003e 0x10400581090442 0x7e00b8019015e 0x16a020c1151141) (w 0xaf432681ff07c2 0x2bc00b8041003e 0xae400540178406 0x36e1a3800a803f)))) (q (q (q (w 0x2a08ac3450015 0x4e400541258446 0x4ae09b800a8253 0x2a097c1350015) (w 0xccc0054135866e 0x4b6096800a826f 0x2a09cc33b0015 0xd04005413b867e)) (q (w 0x51e19e800a8287 0x85a0a7c3430015 0x22c15941558116 0x386070800a82b3) (w 0x2a0b4c2210015 0xcc400541978576 0x6d61a5800a835f 0x2a0dfc3490015))) (q (q (w 0x2a0c00541c1866a 0x72618e800a838f 0x2a0e5c08b0425 0x2dec00541cd96fa) (w 0x7a60458ae683b3 0x2a102c36b0015 0x2ee400540e381c6 0x82e48b800a8413)) (q (w 0x2a106ca010015 0x22bc00542139712 0x876618800a842f 0x2a110c3ad0015) (w 0xecc0054223965e 0x8ce1da800a8453 0x2a11bccf70015 0xfb4005423987d6))))) (q (q (q (q (w 0x9165d0800a8477 0x2a13dcb950015 0x30fc0054283880e 0xa26215800a850f) (w 0x2a145c3ef0015 0x26e40054297885a 0xa9e4b2800a8547 0x2a156c4330015)) (q (w 0x91c005429d853a 0xac621c800a848f 0x2a159c4510015 0x117c00541dd83ba) (w 0xae617b800a856b 0x2a15dc65d0015 0x209400542c18b7e 0xb36535800a858f))) (q (q (w 0x2a170c4870015 0x2bcc00542e3892a 0x7e60fc800a85cf 0x2a175ca490015) (w 0x12f400542f7936a 0xc2e258800a8613 0x2a017c02f0015 0x1364005431589aa)) (q (w 0x5ae0b5800a863b 0x2a190c8370015 0x18c005416382c6 0xc96282800a80c7) (w 0x2a148c2910015 0x34e4005417f82fe 0x89e113800a8653 0x2a196c9210015)))) (q (q (q (w 0x43c005411d823a 0x2e4a2800a821f 0x9a2198c08b0785 0x2bc047408b8116) (w 0xbfc3ae408f802e 0x210440185cd0346 0x127c5d8879105a6 0x184c02486410942)) (q (w 0x167c10488b703c6 0x27d42cc852b0b3a 0x39c10186bd0e52 0x23c07086bd0e52) (w 0x322073c0170032 0x213c309804912c6 0x9a61018b9b1236 0xe2408f8c3d0921))) (q (q (w 0x184c024875f01fe 0x39c422889f10f6 0x1c8c5cd891b04d2 0x5a400c80af0afa) (w 0xa32073c08f002e 0x29ec41689a90606 0x23344fa85a314a2 0x205c4588885117e)) (q (w 0x1e0437580d5109e 0x23c07380410d7a 0x5e00b8203015e 0x1be40ff83e101c9) (w 0x80c00b82bd0c9a 0xc441974017815e 0x213c22987a48083 0x1d40a480a7011f))))))) (q (q (q (q (q (q (w 0x13bc16082090082 0x2e6c48d86130092 0x1d7c08340d585ee 0x2e6c48d86bd0e52) (w 0x3045c585f481cb 0xe92073c0f5017e 0x354075811f01ca 0xe92072c20b0df2)) (q (w 0x246c42281078ebe 0x41c42742099736 0x2e6c48d820901ca 0x1be406a80eb023e) (w 0x38c02040d58416 0x47c03a80e58642 0x2132083c75f014e 0x1240838853076e))) (q (q (w 0x246c35e87810c26 0x6400b80d51736 0x1aac4414209815e 0x28ac02d420b9192) (w 0x35410482bd0c9a 0x1af43c08019002e 0x9e44674017815e 0x19dc10f8019918e)) (q (w 0x195c03340d58c9e 0x214c09e87de80cf 0xba09ec7fb108e 0x11dc17d42098c36) (w 0xf2425b84e105fa 0x25644a0847d0372 0xca409588a111ca 0x91c104832503be)))) (q (q (q (w 0x3372134c1690406 0x1c0b482798c36 0x310417d428d83be 0xb0407486f68583) (w 0xa3408f81350382 0x7060ef81d701c2 0x82c27c86b70069 0x1e040e0861b00ce)) (q (w 0x19e10182470d7a 0x70656d861b1115 0x193c48688a1113e 0x9a403388a510f6) (w 0x19e00b8247015e 0xca4013812b029d 0x82e01480630412 0x56a134c27106c5))) (q (q (w 0x2e6c48d828d80ea 0x75c13c811f04de 0xb060ef8005000e 0x227c43d81c11141) (w 0x193c48682c1114a 0x5c033820b048e 0x19e00b8615015e 0x706163871d00b5)) (q (w 0xb0641c86f9048e 0xbcc31d82030415 0xb04150851f15b6 0x4bc32682471072) (w 0x684327890d0df2 0x2bc00b806703fe 0x2ba200bc0170c2a 0x2be0078067852a))))) (q (q (q (q (w 0xe7421084250f21 0x12da160c09d0c3a 0x19c45b42c78d3a 0x15dc3f5406781b6) (w 0x45445b829503ba 0xa440a38067024a 0x4942c9837485a7 0xc440d683528623)) (q (w 0xa440a3806705a6 0xc7c37b42d3802e 0x119c21285f7093a 0x129c1ce83810842) (w 0x27435f861d013a 0x136a188c2c7002e 0x18741cc8387138e 0x5a4095819b1a1a))) (q (q (w 0x130c16b431f802e 0x27740c78c730076 0xee0b482710502 0x4ac0cd8d0d063e) (w 0x5c30e812f02d2 0x74614681d085af 0x5c14882d7116e 0x4ac0cd8b9b1236)) (q (w 0x74216bc11f02d2 0x56a0e8cb9b1236 0x9c41408919131a 0xb5c0e8813d06ea) (w 0x2e6c48d80170522 0x5a4095819b0622 0xb1c092811f025e 0x20441c0413d85a6)))) (q (q (q (w 0x74604e85a50d7e 0x126c20c84130965 0x279c256861d127a 0x2cdc06c801f043a) (w 0x4d40b48017064a 0xb1e092813d035e 0x256417942c18582 0x25405a42d39142)) (q (w 0x1e440c688e3084a 0x1264038803b10f2 0x13cc2778d0d0926 0xafc16881af03b2) (w 0x5a40038cdd13ce 0x49435e8729026a 0x1c662b88c08077 0x1c42fc8c051185))) (q (q (w 0x17cc4ed85f50076 0xb044f3845d0da2 0x5c14882c705a6 0xa840b481250406) (w 0xb8201dc13d026a 0x2d609c814f0b26 0xd4c0a281410171 0x1b8c276830a8173)) (q (w 0x3c13381f50172 0xb9c1908a85095a 0x238a05cc11d0512 0x1af424e8729004a) (w 0x2ae43d740258c82 0x2e6c012891b10f6 0xa5418a82d10c3a 0x67415f82870502)))))) (q (q (q (q (q (w 0x4ac09b823309be 0x165c05a80b9023e 0xa4451b82b3044a 0x96059803b002e) (w 0x142205ac2cd1399 0x104270840f082a 0x53c06c84ad001e 0xa4417380eb0642)) (q (w 0x1d4183848a826f 0xa54138804111d6 0x4f62c982328083 0x5c01d8025026e) (w 0xee05c828a804b 0x2cc37c812f0442 0x50600b8291024a 0xea012c5130049))) (q (q (w 0x2384087403b824a 0x84c31b844d14a2 0x4940248353038e 0x132c62a81aa821f) (w 0x4e45928637093a 0x8cc138810f050e 0x135c01d812f0256 0x1b8447781410566)) (q (w 0x12414881250166 0x9400b8a430c26 0x9841d384208077 0x11e41fa81d10b4a) (w 0x43e30984ef0752 0x45c0a0c9231281 0x45e08a82db031e 0xb4416981191245)))) (q (q (q (w 0x8c08b81470542 0x9b40dc81e1005a 0xfec2ab8633082a 0x17942f188b7084a) (w 0x264309829117b6 0x27fc2c981370406 0xc41bb837b08f2 0x184c1488137021e)) (q (w 0xb600b80250076 0x8c0c7811b0281 0x155c31886330372 0x178c1c384d1084a) (w 0x27fc2c980990bca 0x66c0e8837b06fe 0x5c01d86130522 0x4ac0978029004a))) (q (q (w 0x24b4016813d005a 0x2ba011c0170132 0xc60a3802d8446 0x15cc05483ff0701) (w 0x1c5ed81dd0822 0x279c06c846b0062 0xa4430981c919ba 0x9400b85930063)) (q (w 0xd92054c03b0046 0x21043fe838904ea 0x1bdc3af8abf109a 0x2be5cd891b12e2) (w 0x2a408f81290256 0x9400b86130092 0xc2054c03b0046 0x1be4496812f0502))))) (q (q (q (q (w 0x9401d80230152 0x28dc0bf4023802e 0x96092828b05c6 0x6a418a81d705f5) (w 0x4e405a83530426 0x4ac11980b7042e 0xf9c15380250252 0xca40164025824a)) (q (w 0x82c0cd80e10472 0xb601482090c2a 0x7a402b80fd0991 0x1ebc445822b096e) (w 0x202c450895905a6 0x9b403a8163021a 0xee30a820905ca 0x80c01d81cf06e9))) (q (q (w 0x66c30d802d0176 0x82410580e10052 0x8c00b8615004a 0xa740a483be805b) (w 0x8e401686f9125a 0x18ba016c0230412 0xb41388281125a 0x87466e402d802e)) (q (w 0x13bc0b4806707ca 0x15e15c82668077 0x18541ad861b0076 0x73c17d40a9804a) (w 0xa8c05ac37509a6 0x5a430d8cdd032e 0x2a430a802501c2 0x25643df88a6822f)))) (q (q (q (w 0x53c13384350542 0x276c054811702d6 0x164c01286150da2 0x16c2fc878c822f) (w 0x147c4f380a908ba 0x24b40ff83f10502 0x20e432686590df2 0x9430a802d022e)) (q (w 0x9b200bc023002e 0xd8419281d7051a 0x246c09786f9023e 0x8c00b812b1736) (w 0x9e01387408047 0x4bc37c85930045 0x13fc0f24017802e 0x212c1f088528047))) (q (q (w 0x8ac07f808e805b 0x8f439e8aae8153 0x347450841178902 0x46e28f86868233) (w 0x4e600781b50451 0x8aa0a0c00719b9 0x108424d807501d2 0x236c43f89130726)) (q (w 0x187400b846d065a 0x524306416b864a 0x4dc173831702be 0x10820b5c0b302d6) (w 0x27430e839d10fe 0xc920b5c01702d6 0x15920bfc12513be 0x139c2718b470526)))))))) (q (q (q (q (q (q (q (w 0xac414b800f0142 0xb9c190811d07ee 0x18740e4817f01d6 0x5fe0b58a37002e) (w 0x80c05280230215 0x5c27386bd0dd6 0x5fc00382e7024a 0x98412f80328047)) (q (w 0x170c5268ae3078a 0x125c01185a91226 0x119c27380e10932 0x7240928cdd13ce) (w 0x5ac0bf800705ce 0x173c1c04023802e 0x6bc36d40338882 0xdd40fb826c8217))) (q (q (w 0x524054416b87fa 0xb442740a980ea 0x44424d402d909a 0x11402484bf073a) (w 0x19ec37b80e90ebe 0x139c01681118afa 0x5c0958325013a 0x4941018023023e)) (q (w 0x2741ce84208293 0x636095832482ff 0x524223861d02fe 0x1ed20a4c023002e) (w 0x15ec3dc87b707c2 0x1bdc55c80450762 0x4642be867b02b6 0x29420bfc4e7005a)))) (q (q (q (w 0x1d40b5818f84e2 0x19ec35e86eb02b6 0xf34195416b8afa 0x5fc273816a833b) (w 0x384101811f002e 0x52609281490046 0x28dc0d5c4dd0b2d 0x71e2738016836b)) (q (w 0x212c4268a33109d 0xc5c13781110372 0x15f433d815b00ea 0x6a20e7c64f121a) (w 0xa4406b8041013a 0x5c0318233039e 0x6d40958129023e 0x35e0e380230292))) (q (q (w 0x2134429871d109d 0x8d409f41cf90a2 0x540bf804d0396 0x5c0ad86f701ce) (w 0x19ec35e868f023e 0x35c36889db0afa 0x71c2608149036a 0x5aa00ac023025e)) (q (w 0x6d40e380150522 0x560a48023023e 0x8e0fd81f504cd 0x3152026c1250355) (w 0x35e4b886f70762 0x12209fc049023e 0x144c00a40d781ae 0x32438e8034802b))))) (q (q (q (q (w 0x10c2b14035801a 0x4bc079404382c2 0xac406383088293 0xca063c1250b2e) (w 0x184c65a832509c6 0x224428a4033802e 0x57c04d87ef1192 0xb405380750066)) (q (w 0x1242be867b0406 0x28dc063861309ce 0xce00b83b109d2 0x19ec0198107011d) (w 0xec430980490afa 0x2322019c015002e 0x26c1cd87ef176a 0xfe448980610772))) (q (q (w 0x139c22481851262 0x5c51b80c70c26 0x39410180e31042 0x1f4c182836280c3) (w 0x62408488c51122 0x394101802d00c2 0x15f433d815d00ea 0x139c0ea8b9b0dea)) (q (w 0xcc62a8a37018e 0xce00a80170c26 0x184c0248a7506cd 0xec4273802d0232) (w 0x11742be87230cf6 0x3ac10181c913ce 0x18600b8a37018e 0x2ff41c48a2b1179)))) (q (q (q (w 0x12466e849102be 0x261c03080450c26 0x139c08c802d05ea 0x279c22e80eb0406) (w 0x31c0e4857d0e46 0x5c00a8033146e 0xc3c08781368067 0x11600b80150166)) (q (w 0x49414589cd0171 0x1860228291146e 0x83428c85731225 0xa5406c88b7028e) (w 0x4dc01889e719ba 0x253c309804500c2 0x540e480330522 0x2740884031802e))) (q (q (w 0x47c1018325005a 0x2cc27380310256 0x164c1b04033802e 0xce018812b0066) (w 0xc40198613027d 0xc3a019c017002a 0x184c02480af09ce 0x4ac0948033009a)) (q (w 0x5c00a8031023e 0x5c00a829f146e 0xa2c2148328802b 0x5400b8009023a) (w 0xd443e0848a8063 0x9c421d8615182a 0x69418c818b0142 0x8cc29a81a70352)))))) (q (q (q (q (q (w 0x24097812b0252 0x2cc0928015002e 0x540128031023e 0x9627480168013) (w 0xbec13183bb1041 0xa4194814f064a 0x82411c82db041a 0x1d41364031802a)) (q (w 0xc407482f902ba 0x9ec3178271002a 0x15f433d801709ce 0x5410480290652) (w 0x13a42384025804a 0x52012c017004a 0x186c00a40318c2a 0x1bc515860e8067))) (q (q (w 0xbf417d81b911d2 0x1af43c08247096e 0xc9415183290066 0xde40e3801502d2) (w 0x5040048025002e 0x24012803302d2 0x337402f80e4808b 0x1140a7819716aa)) (q (w 0x5400480250066 0xbea022c0150c2a 0x97c14a832f041a 0x34c0cb80b504c2) (w 0x5401989e719ba 0x1140e3816901c2 0x15a004c009004a 0xa9c09d814f166a)))) (q (q (q (w 0x11400483e709ce 0x260188015002e 0xbec17e826904d9 0x56c37b807501d2) (w 0x4ac19281d70292 0x2409a811f002e 0x2e6c37a857d0cf6 0x524004813d002a)) (q (w 0x1ba2004c009002e 0x9b200ac12b0252 0x6200bc1d3031e 0x22dc11181cf0d52) (w 0x2a441083c9002e 0x2e6c32786f50cee 0x185c02480e10406 0x20e200bc28b0012))) (q (q (w 0x5c32686f90382 0x6200bc28b02be 0x19dc41083070792 0x12432780a9096e) (w 0xa2c0e780090c2e 0x80c00b815f09ce 0xc62748372804b 0x92019c16708e9)) (q (w 0x15fa00bc01706f2 0x10842aa83bd0742 0x960ed839f013a 0x242908017064a) (w 0x1d412640178516 0x15f433d80a70c5e 0x13630b8cdc808b 0x5c02bc1690012))))) (q (q (q (q (w 0x1141f1405f8516 0x22dc0e986170092 0x5c07080090446 0x20c117832a808b) (w 0xbfc14288b51036 0x1a7450c899d03d6 0x73c25b862f0d52 0x15f4389867b008a)) (q (w 0xa2c00b8b9b0dea 0x672022c05f0176 0x22d440d8019045e 0x286450f82ff050a) (w 0x84425b862f0d52 0x19ec10184e7039e 0x19dc5cd86f50afa 0x2ec14580170c9e))) (q (q (w 0x5e02f804502be 0x6602d86b70579 0x193437c88390016 0x1e0400b83790516) (w 0x2e9a005c14f0d7a 0x2744e981ad1792 0xc9415f81db073e 0x42a00bc1250012)) (q (w 0x2c00b801f024a 0x291c422404581c2 0x57c1e480d480bf 0x2e6c36c805f043a) (w 0x49430b80490406 0xe542b88ba680c3 0x11403081251226 0x38400f88b703a6)))) (q (q (q (w 0x2c15081af002e 0x5a402680458012 0x1145cc8009024a 0x116092800b02d2) (w 0x13649683cb08b5 0x132030c11306b1 0x7c45b81d30062 0x5e0708009002e)) (q (w 0x6632680191071 0x494006816919b9 0x49402280171732 0x2a1200bc00b02d2) (w 0x4e41a682931416 0xc843bb811d0012 0xc6005801705ce 0x11619087771415))) (q (q (w 0x3c121855104cd 0xc2417383210512 0xc600480170062 0x28401882930699) (w 0x7241738007008a 0x5c0058009023a 0x12405480e48063 0x11600b80090c2e)) (q (w 0x13617b83210f2d 0xc4022801701d5 0x3c0df81328063 0x13409d832105ce) (w 0x11601880170016 0xa4c06580d100c1 0xd340f98023057e 0xc40b08045035a))))))) (q (q (q (q (q (q (w 0x2e00b800b0012 0x2742aa83130841 0x58a00bc1db073e 0x152c136807502ca) (w 0xc609280239a12 0x27642ef85490841 0x97c41083d314c6 0x116092800904c2)) (q (w 0xc602480310459 0x111c2728a630bc9 0x148430b80450062 0x51c004800b024a) (w 0x2424788b70446 0x38400581250a42 0x22dc00b8325003e 0x3840058009091e))) (q (q (w 0x1df2018c1250a42 0x49402b4045852a 0x12342058724809b 0xa0421f82c9179a) (w 0x8b407f802304be 0x22dc16d811505aa 0x1240708125008a 0x1c151846d0946)) (q (w 0x279c033845d009a 0x5a4070800b0012 0x8e0a381250062 0x2c00486170075) (w 0xee018812501c2 0x11445b801f0099 0x2401880230076 0x7e09280e10016)))) (q (q (q (w 0xe8c1928227116d 0x24b41408099081a 0x7c00680430df2 0x2409280e10a42) (w 0x16cc2a3401f8016 0xc843cb84ad0952 0x2400584730516 0x2dc54c4023803e)) (q (w 0xee00f814e8063 0x1e5c27084150061 0x4ec19080e50eee 0x2c01d847301d6) (w 0x2e011801f0012 0x2c00480250319 0x1f200fc1250a42 0x1242be867b01ae))) (q (q (w 0x47c00480238c2e 0x1be200fc00b003e 0x4bc01940258096 0x12200fc00b003e) (w 0x5c1b2803192e2 0x4ac19281db0c2e 0x1484005811f0012 0xc9200bc01f024a)) (q (w 0x24b40968281081a 0x7c00b80430df2 0x7e200bc00b0012 0xf740958129033e) (w 0x12200fc009090a 0x121430b87fd029a 0x2409581290046 0x8e00b800b023e))))) (q (q (q (q (w 0x8cc0d481a70081 0x121408f812b0252 0x8c00580630012 0x185c0184033802e) (w 0x2c08f82330502 0xcc00480170046 0x257c38e87568047 0x4ac09486ff004a)) (q (w 0x7c0048485025e 0x2c011801700c6 0x4ac0948198803f 0x3fc4878075040a) (w 0x240978523063a 0x5e40d0800b023e 0x4a429a40258046 0x47c07f890f0256))) (q (q (w 0x7f459e40318342 0xac04a8ba7125a 0x1c0ed836104de 0x2400f80250062) (w 0x5e40b080170016 0x10c496401f8046 0xa040968360804b 0x7c02180250df2)) (q (w 0x186400b800b0046 0x2600486110012 0x2e09581290351 0x5e46081530f75) (w 0x230c4648c0718c5 0x1fe4004401f90a6 0x1e744ce8c648047 0x2432387f8804b)))) (q (q (q (w 0x354438782588057 0x142c442403184fe 0x2c9c32789670062 0xc61018009146e) (w 0x2940648035003d 0x1fe4006864f121a 0xac10180310012 0x8ac045815a8067)) (q (w 0xf41a8869c806b 0x240ba828f0592 0x50a01dc6bd0dd6 0x1ecc12581cd00d6) (w 0x28dc0b384c10b1e 0x1d9400b403d82c2 0x8540048a9100b2 0x166c0f888e504fe))) (q (q (w 0x5d435e87590012 0x141c0558886802f 0x230418387328083 0x29400f80170082) (w 0x5e4012827f007a 0x24344a880230342 0xcc015864f0da2 0x280c00440178012)) (q (w 0x19ec1548034803f 0x22fc42788170afa 0x8e2c0801f0012 0x259c48680df01f1) (w 0x231417a864f142e 0x213c45f802302f6 0x18e400f88171162 0xae00b861f0012)))))) (q (q (q (q (q (w 0xce15282ff05d1 0x160401a8b271535 0x40425b403d902e 0x1060bd88c501be) (w 0x24344a88033007a 0x193c368867b12ce 0x213c45f879d0afa 0xac50188171162)) (q (w 0x5c30f8009146e 0xf6101814e8057 0x1dec5ac81850fd9 0xf2021c0090386) (w 0x10c1778d510542 0x3fc0ba816702e2 0x193c4b381790342 0xaf400486d112a2))) (q (q (w 0x5f4032864c808b 0x96c18182af010e 0x31940198d5105de 0x59c0b884cf0086) (w 0x2407f827f02ea 0x1af43ac81790342 0x1b444a8864f12ce 0x5c022802a8087)) (q (w 0x3172015c097002f 0x2435e86eb0d52 0x24cc1578426808b 0x204c46388ad106a) (w 0x8421188028097 0x11f41c185290792 0x12c28f87750126 0x1a1448f8075011a)))) (q (q (q (w 0x2544019864f12ce 0x14a40be404b8da2 0x39c07d82770126 0x19ec115874f006a) (w 0x254401989db0afa 0x18ba026c1930da2 0x12e025804d04a2 0x3ec0be842704b9)) (q (w 0x78c17682af106a 0x316418389331232 0x203c45488c1117a 0x1fc02280330096) (w 0x254432789670c72 0x110a022c0090da2 0x11f41f4862f006e 0x1af4375863913ea))) (q (q (w 0x15e12788f6806f 0x17f436483310be1 0x1660be80030206 0x2104073801d0712) (w 0x9c41288c5f0456 0x1b444ed86bd0dd6 0x83c3fd827d0f4a 0x15842ab8543109a)) (q (w 0x2e6c42380570a7e 0x212c327890d1716 0x2144426803711ee 0x1143fd884b1716) (w 0xac01bc0091736 0x336c441402b802e 0x1e7a022c7b713e6 0x842cc88030c86))))) (q (q (q (q (w 0x318c3ba89f50a52 0x23403d8271008a 0x1860e18685123e 0x318c06f852905b1) (w 0x944022875d0a3e 0x64c026808d00f6 0x187c2e381c300c2 0x276c327890d12ce)) (q (w 0x52c41940458da2 0x9f43da8cdb1102 0x18e403f804518b2 0xc6c19c40459736) (w 0x27d423e81c507d2 0x136327896704ba 0x1dd4180838d069d 0x9dc139804d049e))) (q (q (w 0x23431780bd010a 0x21341e081731066 0x1fec425844d1716 0x187c31c85c7008a) (w 0xac04b864f121a 0x2f8a015c0170012 0x20ba022c0750a2e 0xcc17680810902)) (q (w 0x22e41838919006a 0x15f433d88cf103e 0x1860e186d112a2 0x15f433d83df0069) (w 0xbb201ac64f12ce 0xcc48c882f0902 0x254450c887d1006 0x18e040808d0da2)))) (q (q (q (w 0xd403a81c30a2e 0x221a032c0090b02 0x1d404680650a2e 0x1962c08009006a) (w 0x194033c6a91181 0x1aa2032c6bd0dd6 0x282c50c406b8dd6 0x14ec0298629125e)) (q (w 0x214442381bd0a72 0x974028815480fb 0x17c422e807d00ff 0x1acc36381590be6) (w 0x23dc05e8273105e 0x1fec2c0822b02b6 0x1c4c33d8b9b108e 0x259c35e87730afa))) (q (q (w 0x11436889db0c9e 0x1af4375882900fb 0x212c42988510cf2 0x196015800900ca) (w 0x83c103821b04c9 0x147c3ba873b0042 0x243440f88b91192 0x25440e181570c9e)) (q (w 0x14a40d140838da2 0x147c631823f0e76 0x39c07d820f040e 0x8ac1ef8685006a) (w 0x276c327890d12ce 0x1b444a881c302ae 0x83c15b84308117 0x1a1407380fb03da))))))))) (q (q (q (q (q (q (q (q (w 0x1b444ed822b0e9e 0x193c48681c30a7e 0x3b42948628811f 0x1af43b980e7060e) (w 0x22c2fc86d113b6 0x25622589288117 0xbb417481950115 0x1b444a88083060e)) (q (w 0x2bb444340838386 0x1eec1c18075011a 0x231c1208a2d011e 0x171c041881b00e2) (w 0x2302041c64f121a 0x2435e808300d6 0x168c027832a80d7 0x1a144fa847d00da))) (q (q (w 0x1b64de8850809f 0x5c032806b10a6 0x52c17740658056 0x2436889510386) (w 0xe440f78c648117 0x28b429f8301075e 0x13341d240978386 0x149c417862e8133)) (q (w 0xc6c3a18707012e 0x187c2e38427056e 0xd40468081010e 0x22c15282af0b02) (w 0x1b444a8864f121a 0x26e04581950012 0x15f433d80a70749 0x220466d87b4813b)))) (q (q (q (w 0x274050c08d00f6 0xbac004809b18b2 0x26e51b801700ca 0xf7c01a851f011d) (w 0x262047c64f12ce 0x147c2f687b7012a 0xadc3a18707012e 0x22c0ca82af084e)) (q (w 0x243430f85c70296 0x1d436889510c9e 0x1ec040808d010e 0x5f4027408b8012) (w 0xbbc06182c516e2 0xebc08b86f705da 0x200c28f8c630eea 0x22c441888910fa))) (q (q (w 0x23c043808d0102 0x243430f85c70386 0x2436889510c9e 0x187c0538a1c809f) (w 0x22e027857d0cf6 0x17941248a070575 0x1ed462c844b0532 0x23403d80a11102)) (q (w 0x26c004804f0116 0x22e00b80650056 0x109422c86551089 0x2e6c47b82710bce) (w 0x9043d2857d0e5a 0x2562e382eb186e 0x18042f881e90885 0x1bac4238231037a))))) (q (q (q (q (w 0x1b2436889db0d7a 0xe3fd81c50006 0x23ac5ed827111ed 0x7b415b85688137) (w 0x24c12d801d075e 0xc04d40938eea 0x56c07380850126 0x1fec30f85c70456)) (q (w 0x15f433d8b9b10a6 0x1b444ed864f12ce 0xe4268b8b1096 0x2f8c537844b0235) (w 0x2134001809b80ea 0x214c327890d012a 0xac032808b1096 0xe00b8a370012))) (q (q (w 0x12e2015c03d0d09 0x2641c1858b15da 0x1d0c38380970bda 0x2340408427056e) (w 0x187c0158075010e 0x65415082af0a26 0x1b44486895105de 0x171c00481c30c9e)) (q (w 0xc0d0817901fe 0x5b403c402b802e 0xac01ec17502ce 0xc82001c003002e) (w 0xebc11e40178406 0x205c45880408057 0x70c3fc861f1406 0x193c48689670586)))) (q (q (q (w 0x10450188be8083 0xc00480230112 0x1060e187ac8047 0x33a032ca670c9d) (w 0x94c11580a701ea 0x276c2be867b0e36 0x12042a240798da2 0x1e412e8081084e)) (q (w 0x193c368896712a2 0x20d441786fb036e 0xc16180090c5e 0x5c454880f0b02) (w 0x5dc01a40798006 0x22600480790b02 0x109c24082af02dd 0x200c43e8835105e))) (q (q (w 0xc161862f0112 0x20404686d112a2 0x242c08079006a 0x22607a854480f3) (w 0x1faa00bc0170081 0x122020c3f506ee 0x104420861306da 0x48c02987df15d6)) (q (w 0x211c51b8009037a 0x56c05e807f1096 0x15f433d85810456 0x114004864f12ce) (w 0x9c441782730d66 0x8c00182c30c5e 0x2403c88470ff6 0x24161807c8083)))))) (q (q (q (q (q (w 0xc02088530cf2 0x11a020c0791096 0x23c403a8be315c2 0x80c138860b04b2) (w 0x27342d7875b1776 0x193c4b3804101b6 0xc51b800900f2 0x6ec10d40418046)) (q (w 0x96c1158207041e 0x116327896700ca 0x13143f681810431 0x120402487d10246) (w 0x29c0ad80e901de 0x203c2be867b0456 0x94c0448426808f 0x20bc3da804700a7))) (q (q (w 0x1ac3178241106a 0x254401180030586 0x22a440780090da2 0x18d41e040798082) (w 0x1f448c88c080fb 0x1ec44087b50896 0xb0c0228075011a 0x19a022c8a9101e)) (q (w 0x20bc3da8053008e 0x1e40228241106a 0xb0c40788a9117a 0x1af437580230006) (w 0x2402086d112a2 0x14fc2ab83fc808b 0x20413b827316a2 0x6c4044808f010e)))) (q (q (q (w 0x193c48685c70586 0x9c40e186d112a2 0xc035861f0c5e 0x2402280410046) (w 0x23449e83c0808f 0x171c004861f011e 0x18e4317804b04e2 0x8c02281c3008e)) (q (w 0x6f2022c0090082 0x8ac107820701ce 0x193c4b3806504b6 0x26a023c6d113b6) (w 0x14e426864f121a 0x187c04982730379 0x211c3fd85c70586 0x11c073808500da))) (q (q (w 0x214c029822b02b6 0x259c2be867b0586 0x211c36889db0c9e 0x14e4268b8b1096) (w 0xe0c2c480570ee9 0x112c20f84210792 0x11c03a8be314de 0x193c33b8b9b0586)) (q (w 0x21345c5884b108e 0x6f400e8542808f 0x56c0738085047e 0x24342be867b0456) (w 0x15e36889db0c9e 0x94c12880210a85 0x11c139883500ae 0x2e2c42680530c72))))) (q (q (q (q (w 0x1143fd88471096 0x8c020864f121a 0x8e00182c30012 0x5e400480170079) (w 0x3192020c0030046 0x1b444a8804586aa 0x684004803d0386 0x106020802302f2)) (q (w 0x10400180310641 0x1e52018c0230c8e 0x59c63e80431166 0x7fc461826b117e) (w 0x10e01180410062 0xc011801702f1 0x68200bc0430012 0x1b444a88179008a))) (q (q (w 0x5e402181c3002e 0x9200bc0090046 0x5c06d88050076 0x10401886d112a2) (w 0xc01181a102f2 0x47c05640038012 0x143c3da40178006 0x220400b807500f6)) (q (w 0xc08f800902e6 0x1ec407687ba802f 0x184287807b0f3e 0x160401a80750296) (w 0x8e00486f701ea 0x21f440180ed1409 0x3d402480231112 0x5c01a86f701fe)))) (q (q (q (w 0xc08f800902e6 0x322c0ad40178b02 0x21043d2867b0896 0x5c0b982410afa) (w 0x5e001811f0012 0x2c9c011c6611535 0xc08f8a3702b6 0x1af4375857d0cf6)) (q (w 0x1aea00bc009002e 0x13ec0244025946e 0x56c03a86f701fe 0xc08f857d0cf6) (w 0x198445f4031802e 0x56c0188022806b 0x15f435e867b0dd6 0xc08f8009004a))) (q (q (w 0x7c4274023802e 0xc00b80250063 0xac29f40178046 0x243440b817b145a) (w 0x1dd2011c1c30c9e 0x220c4018c630056 0x1ed42348014804b 0x1bac00ac881006a)) (q (w 0x2403981730d7a 0xae08f857d0cf6 0x124015804f0105 0x47c2be867b0ebe) (w 0xd60018009002e 0xd4011ca030045 0x1d7c04080490056 0x47c0b986f702b6))))))) (q (q (q (q (q (q (w 0x5c2be867b0006 0x54004402b8012 0x860108774802b 0x1edc225807d0095) (w 0x1e7a01ac1c30c72 0xebc210823d0896 0xd463187750706 0xd60e1864f121a)) (q (w 0x8a012c1c30049 0x20400a8025006a 0x5cc0ad804900ea 0x47c3af86f700e6) (w 0x2e6c48d86bd0dd6 0xac00486d10e72 0x2a00ac0170006 0xdc2108d0d072e))) (q (q (w 0x280c42783a90896 0x210403987a5089a 0x47c0ad807502e6 0x245cd891b0006) (w 0x150a011c015002e 0x9442ea83c90f42 0xb42cd8a7f04aa 0x1ce435e8759109e)) (q (w 0x2e2c17a83f30da2 0x214c03a884d1096 0x942258686804b 0x1e9442080750046) (w 0x212c039817302b6 0x246c39c80151716 0x5c08f8b9b0da2 0x209a00ac0090006)))) (q (q (q (w 0x5e5cd891b0ebe 0x2400a86110ff1 0x5f441a82568047 0xcc1838303116a) (w 0x109c167802585da 0x2e6c36c86c3010e 0xae0a880090c22 0x48434684f313ad)) (q (w 0x18440a8802b0186 0x6540c889728057 0x2400b802b0326 0xae5cd86d90d86) (w 0x221c03182531231 0x94c176402d811a 0xac0a88747143e 0x1bac36c8611002e))) (q (q (w 0x5400486bd1736 0x8ac07f88268057 0xae00a802b0067 0x139c01ac9051089) (w 0x1af4394861110a2 0xde00a86170092 0x12ec02a402b8056 0xb401980148077)) (q (w 0x184400a402d8012 0x185c00a402d805a 0xbc403a803a8087 0xb400a802b0012) (w 0xae01b80430092 0xcc03a8327002d 0x3252019c015005a 0xde3dd87410896))))) (q (q (q (q (w 0x3fc27c8127114d 0x87c450403b8092 0x94c49b4043918e 0xdc05d823f004a) (w 0xabc07640258052 0x9410f889b00be 0x20841e480430c0e 0x1b0c36c83f3023e)) (q (w 0x1d45cd82f5002e 0x8ac03d80870102 0x2430b804901fe 0x128c30886170076) (w 0xb4019802b0046 0x140c0984017802a 0x214433c89851052 0x1bd43b986170c22))) (q (q (w 0x2e6c35e862f0e5a 0x214c3fd85370afa 0x21142e380091082 0x61c12087a4804b) (w 0x185c62a8025133e 0xc400488411066 0x960158017002a 0x79c30b86110459)) (q (w 0x214401a8048805b 0x184435e87290946 0x9430b8023005a 0x5600a802b002e) (w 0x186c00a40178c32 0x9618684428047 0x3c2015c6150029 0x8ac0ad8abb01ee)))) (q (q (q (w 0x2a6c4428895117e 0x1c4c36180911406 0x242be8b9b0cf6 0xb600b80230b02) (w 0xb7418684ab0c7d 0x214009831b0cda 0x140c30c817b03be 0x1dcc1398277017a)) (q (w 0x60c11581730e5a 0x232c2be86bd0c5e 0x221445188c50056 0x7c45888171536) (w 0x4e0168009002a 0x1f5430d8c711129 0x2332016c00906a2 0x1854465802d137a))) (q (q (w 0x22142be83d70cf6 0x2400a8013003e 0x13412780928027 0xf7c05e851f010a) (w 0x3c2016cb9b0d86 0x1ab40d940318712 0x9dc41a882f047e 0x55412e403387be)) (q (w 0x1acc000801b006b 0x9cc05e882f0066 0x3140618a268003 0x276c37b822b01da) (w 0x3042f9401b8da2 0x9c43b84033817e 0x244e6875b0406 0x3f407b805c806f)))))) (q (q (q (q (q (w 0xe2441981730afa 0x230c40f861b1132 0x2451b808d006e 0x85c11140378b02) (w 0x2d943b8403b9896 0x80c138803b0536 0x22244e686bb0eb6 0x4c00a82eb006e)) (q (w 0xde0048017146e 0x230447b82730059 0x2340b98833118e 0x1413c402d9736) (w 0x5cc08f82ad021a 0x5f41c68774800b 0x9cc13b804d037a 0x256447b8085004a))) (q (q (w 0x1444d88a1113e 0x1b0c04683df0dea 0x20cc0b980bd1736 0x242e384e7005a) (w 0x1bc1c68058800b 0x214026824f0eea 0x23dc28f827304ee 0x1446188b91192)) (q (w 0x5cc1ef80bd005a 0x171c16f808d1066 0x276c5cd86c30dea 0x5f2002c0090da2) (w 0xa8400e85f10bfa 0x80c127814f0eea 0x2141398277009a 0x56c47b811f017a)))) (q (q (q (w 0x15f433d8b9b0456 0x7628f86d113b6 0x18bc12882530041 0x200c4438883003a) (w 0xdc002888110fa 0x2400985c7002a 0x2002c02b002e 0x22a446088f71052)) (q (w 0x636183df0dea 0x34ac00ec0bd0061 0x1c4c004808d0b02 0x436183df0afa) (w 0x1604046883302e6 0x8600482df1736 0x11941b885ab0bfd 0x1c6c3638159144e))) (q (q (w 0x9cc13b8835105e 0x20a436183df11ee 0x186c44640258dea 0x1c4c16f801d004a) (w 0xf7c36889db0afa 0x2f45cd86c3011a 0xd200ec83302e6 0x9cc41781bd0d66)) (q (w 0xb636183df11ee 0x5cc000801d0041 0x171c16f808d1066 0x62c080091736) (w 0x17c424185390c4d 0x9412e8159144e 0xb441780510d8e 0x15f433d815b11ee))))) (q (q (q (q (w 0x276c35e87730d86 0x2e6c37a88290da2 0xcc076801b0066 0x200c44388ff0036) (w 0x1604000888110fa 0x18e400485c705be 0x17c40f484b68003 0x6f411f86010d96)) (q (w 0x2141398093038a 0x231c460807111ee 0xf7c36889db116a 0x2f45cd86c3011a) (w 0x6e4de883302e6 0x400d89bd110d 0x240158017000a 0x600985c7002a))) (q (q (w 0x2401483290505 0x400f8076800b 0x4e00a80010412 0x8ec5538cf5001d) (w 0x27c095821d0896 0xda45a586670336 0xbc175800907ba 0x28dc009861b0556)) (q (w 0x400b857d0cf6 0xec4191400f802a 0x9c074801105f6 0x1bdc0398199034a) (w 0xca408f812b0016 0x19ec0048029000a 0x3c011802f0afa 0xac0008015002e)))) (q (q (q (w 0x20e2005c6470003 0xde402d861113d2 0x400586bd0f02 0x31940c28a18801f) (w 0x23463b8c4d0b7a 0x2e6c48786d916ca 0x6840bc80ff02ea 0xc08f80090002)) (q (w 0xad2007c619001e 0xf245aa84f11592 0x18ec097808d06da 0x68400681ff0df2) (w 0x2c0798011946e 0x13a4004800f0002 0x3c000800b0022 0x51405840118012))) (q (q (w 0x1c10e803f0146 0xf245aa82450fd6 0x4bc438836d084a 0x340b086f90cb2) (w 0x1e04681a10712 0x24003899f1745 0x162c007803d02c2 0x1e00080110972)) (q (w 0x1be2004c2cb0fd5 0x1e0400c400f8fd6 0x241ee86110d7a 0x1be4005892d000e) (w 0xe400240098002 0x2451b8003164e 0x1c00086f9025e 0x407980038016)))))))) (q (q (q (w 0x1a2001c00309d2 0x4bc000800d019a 0x24581800e8013 0x1c2c5844b0016) (w 0x2600086f90006 0x2437c812f0081 0x223a005c0030002 0x3c4f8810501ba)) (q (w 0x34408800500d2 0x20e408682370896 0xc2c586590c2a 0x2c01c86f90012) (w 0x2e8a002c001000e 0xc00080050402 0xe 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h30 h31 h32 h55 h57 h59 h61 h79 h95 h96 h97 h109 h110 h111 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3986,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1012 82),(R u98 Z1950 98),(R u57 Z2972 57)⟩,⟨⟨(R u15 Z314 15),Z4108,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1192,Z2172,Z3359⟩,⟨Z532,Z1398,(R u63 Z2388 63),Z3639⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R (R Z2009 u111 111) u119 119),Z3085⟩,⟨⟨(R Z348 u79 79),Z4136,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1235,Z2228,Z3488⟩,⟨(R u15 Z619 15),(R Z1442 u96 96),Z2511,Z3721⟩,⟨(R u18 Z890 18),(R Z1793 u97 97),Z2761,Z3899⟩⟩,⟨⟨⟨Z187,Z4038,Z187,Z187⟩,(R u82 Z1109 82),Z2042,(R (R (R Z3201 u30 30) u46 46) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1286 u121 121),Z2257,Z3540⟩,⟨(R u110 Z713 110),(R Z1498 u125 125),(R (R Z2619 u55 55) u59 59),Z3797⟩,⟨Z934,(R u98 Z1839 98),Z2802,Z3921⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4059,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1158,(R u57 Z2074 57),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z489,Z1343,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3593⟩,⟨Z777,(R u32 (R (R Z1630 u30 30) u31 31) 32),Z2656,Z3833⟩,⟨Z967,Z1894,(R (R Z2906 u119 119) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z1971,Z3004⟩,⟨⟨(R u15 Z318 15),Z4113,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1200 32),Z2185,Z3395⟩,⟨Z546,Z1404,(R u63 (R u15 Z2401 15) 63),Z3665⟩,⟨(R (R Z824 u79 79) u96 96),Z1763,(R (R Z2726 u55 55) u61 61),Z3877⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,Z2016,(R Z3093 u59 59)⟩,⟨⟨Z377,Z4141,Z377,Z377⟩,(R u57 Z1245 57),Z2233,Z3495⟩,⟨(R u15 Z632 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨(R u82 Z903 82),(R Z1798 u97 97),Z2768,Z3904⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4043,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1120 82),Z2046,(R u110 Z3223 110)⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1302 18),Z2262,Z3559⟩,⟨(R u15 Z725 15),Z1534,(R u123 Z2628 123),Z3803⟩,⟨Z938,Z1852,Z2871,Z3928⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4064,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1178 u119 119),Z2094,Z3319⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),(R u110 (R u109 Z2359 109) 110),Z3613⟩,⟨(R u15 Z781 15),(R u34 (R u1 Z1666 1) 34),Z2673,Z3842⟩,⟨(R u18 Z974 18),(R u34 Z1911 34),(R Z2911 u128 128),Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4006,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1043,(R Z1984 u55 55),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z329,Z4118,Z329,Z329⟩,Z1212,(R Z2196 u59 59),Z3452⟩,⟨Z596,(R u32 Z1413 32),(R Z2458 u46 46),Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),Z1768,(R Z2749 u119 119),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z2025,(R u123 Z3105 123)⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,(R u57 Z1254 57),Z2241,Z3505⟩,⟨Z652,Z1478,(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2782,Z3910⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4048,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2053,(R u63 Z3265 63)⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2268,Z3574⟩,⟨(R u15 Z735 15),(R Z1547 u96 96),(R u123 Z2635 123),Z3810⟩,⟨Z949,(R Z1877 u45 45),(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4091,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,Z2117,Z3327⟩,⟨(R u15 Z519 15),(R u123 Z1371 123),(R u110 (R u109 Z2364 109) 110),Z3617⟩,⟨(R u32 (R u15 Z785 15) 32),(R u34 Z1723 34),Z2683,Z3854⟩,⟨(R u82 Z997 82),(R u34 Z1924 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4010,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,Z1997,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z336,Z4123,Z336,Z336⟩,Z1224,(R u123 Z2212 123),Z3463⟩,⟨Z615,Z1428,(R u110 Z2474 110),Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,Z2753,Z3886⟩⟩,⟨⟨⟨Z175,Z4032,Z175,Z175⟩,(R u18 Z1088 18),Z2034,Z3177⟩,⟨⟨Z405,Z4151,Z405,Z405⟩,Z1267,Z2253,Z3524⟩,⟨(R u109 Z664 109),(R Z1494 u95 95),Z2598,Z3787⟩,⟨Z917,(R u98 Z1829 98),Z2793,Z3914⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1153 u31 31) u55 55),Z2057,(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),(R u110 (R u109 Z2307 109) 110),Z3579⟩,⟨(R (R u15 Z747 15) u31 31),(R u32 Z1625 32),Z2652,Z3826⟩,⟨Z961,(R u109 Z1887 109),Z2897,Z3939⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4103,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1188,(R u110 (R u98 Z2154 98) 110),Z3335⟩,⟨Z528,(R u123 Z1387 123),(R u110 Z2369 110),Z3632⟩,⟨(R u32 Z791 32),(R u98 Z1737 98),Z2693,Z3861⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),(R u57 Z2966 57),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3993,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z1958,Z2981⟩,⟨⟨(R u15 Z315 15),Z4109,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1196 32),Z2174,Z3372⟩,⟨Z536,(R u32 Z1399 32),(R u63 Z2390 63),Z3641⟩,⟨Z816,Z1746,(R (R Z2721 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1064,(R (R Z2010 u111 111) u119 119),Z3087⟩,⟨⟨(R Z352 u79 79),Z4137,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1236,Z2229,Z3489⟩,⟨(R u15 Z620 15),(R Z1446 u96 96),(R (R Z2538 u97 97) u121 121),Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1794 u97 97),Z2762,Z3900⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4039,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1113 82),Z2043,(R u110 Z3220 110)⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,Z2258,Z3543⟩,⟨(R u110 Z716 110),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z935,(R u98 Z1840 98),Z2804,Z3922⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4060,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,(R u57 Z2080 57),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z497,Z1344,(R u110 (R u109 Z2356 109) 110),Z3594⟩,⟨(R u15 Z778 15),(R u32 (R Z1631 u31 31) 32),Z2664,Z3835⟩,⟨Z970,(R u109 Z1898 109),(R (R Z2907 u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3999,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R Z1979 u55 55),Z3010⟩,⟨⟨Z319,Z4115,Z319,Z319⟩,(R u32 Z1202 32),(R Z2191 u59 59),Z3424⟩,⟨Z547,(R u32 Z1406 32),(R u63 (R u15 Z2402 15) 63),Z3668⟩,⟨(R Z825 u79 79),Z1764,Z2736,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1071,Z2019,(R Z3094 u59 59)⟩,⟨⟨Z384,Z4142,Z384,Z384⟩,Z1247,Z2235,Z3496⟩,⟨(R Z643 u45 45),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨(R u82 Z906 82),Z1799,Z2776,Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),Z2047,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1303 18),Z2265,Z3560⟩,⟨(R u15 Z726 15),Z1535,(R u123 Z2629 123),Z3805⟩,⟨Z940,Z1855,Z2872,Z3929⟩⟩,⟨⟨⟨Z275,Z4079,Z275,Z275⟩,(R (R Z1179 u95 95) u119 119),(R u109 Z2097 109),Z3321⟩,⟨(R u15 Z513 15),(R (R Z1364 u31 31) u59 59),(R u110 (R u109 Z2361 109) 110),Z3614⟩,⟨(R u15 Z782 15),(R u34 (R u1 Z1668 1) 34),Z2678,Z3843⟩,⟨(R u18 Z981 18),(R u34 Z1912 34),(R u57 Z2921 57),Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,Z4007,Z88,Z88⟩,Z1044,Z1985,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z330,Z4119,Z330,Z330⟩,Z1214,(R u123 Z2199 123),Z3456⟩,⟨Z612,Z1418,(R Z2459 u46 46),Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),Z1777,(R (R Z2750 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u18 Z1077 18),Z2026,(R u123 Z3106 123)⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,Z1256,Z2242,Z3517⟩,⟨(R u109 Z653 109),Z1479,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2783,Z3911⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4049,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1135,Z2054,(R u63 Z3266 63)⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2269,Z3575⟩,⟨(R u15 Z737 15),(R Z1552 u96 96),(R u123 Z2640 123),Z3813⟩,⟨Z950,(R u109 Z1880 109),(R Z2881 u55 55),Z3935⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4093,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1184 32),(R u34 Z2125 34),Z3328⟩,⟨Z522,(R u123 Z1376 123),(R u110 (R u109 Z2365 109) 110),Z3618⟩,⟨(R u15 Z786 15),(R u34 (R Z1729 u2 2) 34),Z2690,Z3858⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4013,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z342,Z4133,Z342,Z342⟩,Z1227,(R Z2218 u111 111),Z3464⟩,⟨Z616,Z1430,(R (R Z2486 u111 111) u128 128),Z3704⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,Z2755,Z3895⟩⟩,⟨⟨⟨Z176,Z4033,Z176,Z176⟩,(R u18 Z1089 18),Z2039,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,Z1273,Z2254,Z3536⟩,⟨(R Z665 u79 79),(R (R Z1495 u95 95) u125 125),Z2610,Z3789⟩,⟨Z922,(R u98 Z1836 98),Z2794,Z3916⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),Z2059,(R u63 Z3270 63)⟩,⟨Z455,(R u82 Z1331 82),(R u110 (R u109 Z2309 109) 110),Z3582⟩,⟨(R (R u15 Z748 15) u31 31),(R u32 (R (R Z1627 u30 30) u31 31) 32),Z2653,Z3827⟩,⟨Z962,Z1888,Z2898,Z3942⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4105,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1189,(R u110 (R u98 Z2160 98) 110),Z3337⟩,⟨(R u15 Z529 15),(R Z1388 u95 95),(R u110 Z2370 110),Z3633⟩,⟨(R u32 Z793 32),(R u98 Z1739 98),Z2695,Z3864⟩,⟨(R u82 Z1008 82),(R u110 (R u98 Z1942 98) 110),(R u57 Z2968 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,Z1962,Z2991⟩,⟨⟨Z316,Z4110,Z316,Z316⟩,(R u32 Z1197 32),Z2179,Z3385⟩,⟨Z541,(R u32 Z1400 32),(R u63 (R u15 Z2392 15) 63),Z3644⟩,⟨Z818,Z1752,(R (R Z2722 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1065,Z2011,Z3091⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R u57 Z1239 57),Z2230,Z3491⟩,⟨(R u15 Z621 15),Z1447,(R (R Z2539 u97 97) u121 121),Z3724⟩,⟨(R u82 Z901 82),(R Z1795 u97 97),Z2763,Z3901⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4041,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1114 82),Z2044,Z3221⟩,⟨⟨(R u1 Z424 1),Z4158,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),Z2259,Z3546⟩,⟨(R u110 Z717 110),Z1532,(R u123 Z2622 123),Z3800⟩,⟨Z936,(R u98 Z1841 98),Z2805,Z3923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4061,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),(R Z2086 u45 45),Z3317⟩,⟨Z498,Z1349,(R u110 (R u109 Z2357 109) 110),Z3595⟩,⟨(R u15 Z779 15),(R u32 (R Z1632 u30 30) 32),Z2665,Z3837⟩,⟨(R u18 Z971 18),(R Z1901 u97 97),(R (R Z2909 u119 119) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,(R Z1982 u55 55),(R Z3015 u121 121)⟩,⟨⟨(R u15 Z320 15),Z4116,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1205,(R Z2193 u59 59),Z3445⟩,⟨Z548,(R u32 Z1407 32),Z2435,Z3670⟩,⟨(R (R Z826 u79 79) u96 96),Z1765,(R (R Z2747 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1072,Z2020,(R Z3096 u59 59)⟩,⟨⟨Z387,Z4143,Z387,Z387⟩,(R u57 Z1248 57),Z2236,Z3498⟩,⟨Z650,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),Z2779,Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4045,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,Z2051,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1316 82),Z2266,Z3561⟩,⟨(R u15 Z729 15),Z1536,Z2630,Z3806⟩,⟨Z941,Z1868,Z2875,Z3931⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,(R (R Z1180 u95 95) u119 119),(R u109 Z2103 109),Z3323⟩,⟨(R u15 Z517 15),(R (R Z1366 u31 31) u59 59),(R u110 (R u109 Z2362 109) 110),Z3615⟩,⟨(R u32 (R u15 Z783 15) 32),(R u34 (R u1 Z1669 1) 34),Z2679,Z3847⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R u57 Z2932 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,Z1988,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z332,Z4120,Z332,Z332⟩,Z1215,(R u123 Z2204 123),Z3460⟩,⟨Z613,Z1423,Z2460,Z3692⟩,⟨(R u18 (R u1 Z838 1) 18),Z1778,(R Z2751 u125 125),Z3884⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4029,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1082 18),Z2029,Z3111⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,Z1262,Z2250,Z3521⟩,⟨(R u109 Z654 109),Z1481,(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2787,Z3912⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4051,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1141,Z2055,(R u63 Z3267 63)⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2270,Z3577⟩,⟨(R u15 Z739 15),(R u32 Z1623 32),(R Z2643 u119 119),Z3817⟩,⟨Z951,Z1881,(R Z2883 u55 55),Z3936⟩⟩,⟨⟨⟨Z300,Z4095,Z300,Z300⟩,Z1186,(R u34 Z2132 34),Z3331⟩,⟨(R u15 Z524 15),Z1381,(R u110 Z2367 110),Z3619⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1735 98),Z2691,Z3859⟩,⟨(R u82 Z999 82),(R u110 (R u98 Z1936 98) 110),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4014,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,(R Z2006 u111 111),(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨Z345,Z4134,Z345,Z345⟩,(R Z1229 u96 96),Z2223,Z3465⟩,⟨Z617,Z1436,Z2488,Z3718⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,Z2756,Z3896⟩⟩,⟨⟨⟨Z184,Z4034,Z184,Z184⟩,(R u82 Z1103 82),Z2040,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1283 u121 121),Z2255,Z3538⟩,⟨(R (R Z694 u30 30) u46 46),(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3793⟩,⟨Z924,(R u98 Z1837 98),Z2795,Z3917⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4057,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),Z2064,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z486,(R u82 Z1332 82),(R u110 (R u109 Z2311 109) 110),Z3589⟩,⟨(R (R u15 Z749 15) u31 31),(R u32 (R (R Z1628 u30 30) u31 31) 32),Z2654,Z3829⟩,⟨Z965,(R u109 Z1892 109),Z2901,Z3943⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4106,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1190 32),(R u110 (R u98 Z2161 98) 110),Z3339⟩,⟨(R u15 Z530 15),Z1394,(R u110 Z2371 110),Z3635⟩,⟨(R u32 Z796 32),(R u98 Z1740 98),Z2697,Z3866⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),(R u57 Z2969 57),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z1965,Z3003⟩,⟨⟨(R u15 Z317 15),Z4112,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1199 32),Z2181,Z3392⟩,⟨Z542,(R u32 Z1401 32),(R u63 Z2399 63),Z3651⟩,⟨Z821,Z1754,(R (R Z2724 u55 55) u61 61),Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z2013,(R Z3092 u59 59)⟩,⟨⟨Z376,Z4140,Z376,Z376⟩,(R u57 Z1242 57),Z2231,Z3493⟩,⟨(R u15 Z630 15),Z1464,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u82 Z902 82),(R Z1796 u97 97),Z2767,Z3902⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,(R u82 Z1115 82),Z2045,(R u110 Z3222 110)⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2261,Z3553⟩,⟨Z718,Z1533,Z2624,Z3801⟩,⟨Z937,Z1850,Z2859,Z3924⟩⟩,⟨⟨⟨Z244,Z4063,Z244,Z244⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2091 109),Z3318⟩,⟨(R Z510 u66 66),Z1355,(R u110 (R u109 Z2358 109) 110),Z3596⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 (R u1 Z1663 1) 34),Z2670,Z3841⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R Z1983 u55 55),(R Z3016 u121 121)⟩,⟨⟨Z323,Z4117,Z323,Z323⟩,Z1211,(R Z2195 u59 59),Z3451⟩,⟨Z565,(R u32 Z1412 32),Z2453,Z3680⟩,⟨(R (R Z827 u79 79) u96 96),Z1766,(R (R Z2748 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1074,Z2021,(R u123 Z3099 123)⟩,⟨⟨Z400,Z4144,Z400,Z400⟩,(R u57 Z1251 57),Z2240,Z3500⟩,⟨(R u109 Z651 109),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z2781,Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,Z2052,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1319 82),Z2267,Z3572⟩,⟨(R u15 Z731 15),Z1546,(R u123 Z2634 123),Z3809⟩,⟨Z948,(R Z1874 u45 45),Z2878,Z3933⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2114 u97 97) u121 121),Z3325⟩,⟨(R u15 Z518 15),(R (R Z1367 u31 31) u59 59),(R u110 (R u109 Z2363 109) 110),Z3616⟩,⟨(R u15 Z784 15),(R u34 Z1719 34),Z2680,Z3849⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4009,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,Z1991,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z333,Z4122,Z333,Z333⟩,Z1218,(R u123 Z2210 123),Z3462⟩,⟨Z614,Z1424,(R u110 Z2472 110),Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),Z1779,(R (R Z2752 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨Z172,Z4030,Z172,Z172⟩,(R u18 Z1083 18),Z2031,(R Z3123 u128 128)⟩,⟨⟨Z404,Z4150,Z404,Z404⟩,Z1264,Z2252,Z3522⟩,⟨(R u109 Z663 109),Z1490,Z2594,Z3784⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2788,Z3913⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4053,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1151 u31 31) u55 55),Z2056,(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2273,Z3578⟩,⟨(R (R u15 Z745 15) u31 31),(R u32 Z1624 32),Z2647,Z3823⟩,⟨Z960,(R u109 Z1886 109),(R Z2884 u55 55),Z3938⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4099,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1187 32),(R u110 (R u98 Z2148 98) 110),Z3333⟩,⟨(R u15 Z525 15),(R u123 Z1382 123),(R u110 Z2368 110),Z3620⟩,⟨(R u32 Z789 32),(R u98 Z1736 98),Z2692,Z3860⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z2965,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨(R Z347 u79 79),Z4135,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1234 u96 96),Z2224,Z3467⟩,⟨Z618,Z1440,(R u57 Z2499 57),Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,Z2757,Z3898⟩⟩,⟨⟨⟨Z185,Z4036,Z185,Z185⟩,(R u82 Z1107 82),Z2041,(R (R (R Z3200 u30 30) u46 46) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4154,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1285 u121 121),Z2256,Z3539⟩,⟨(R (R Z695 u30 30) u46 46),(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z926,(R u98 Z1838 98),Z2800,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4058,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1156,(R u57 Z2067 57),(R u63 Z3272 63)⟩,⟨Z488,Z1341,(R u109 Z2320 109),Z3591⟩,⟨(R (R u15 Z750 15) u31 31),(R u32 (R (R Z1629 u30 30) u31 31) 32),Z2655,Z3830⟩,⟨Z966,(R u109 Z1893 109),Z2904,Z3944⟩⟩,⟨⟨⟨Z310,Z4107,Z310,Z310⟩,(R u32 Z1191 32),Z2170,Z3341⟩,⟨(R u15 Z531 15),(R u32 Z1395 32),(R u110 Z2381 110),Z3637⟩,⟨(R u32 Z797 32),(R u98 Z1742 98),Z2699,Z3868⟩,⟨(R u82 Z1011 82),(R u110 (R u98 Z1948 98) 110),(R u57 Z2971 57),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
