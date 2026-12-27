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
private def s2500204 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126455514972206) (lf 90119) (lf 90119)) (lf 58827831894059) (lf 114363102445710) (lf 66528305946681)) (node (node (lf 3154239499) (lf 15705350250) (lf 3154239499) (lf 3154239499)) (lf 97318524493969) (lf 14430134423) (lf 3162411)) (node (lf 5838921751) (lf 101717107875993) (lf 7181492323) (lf 3342691)) (node (lf 123705863905425) (lf 127008023109831) (lf 68727060930637) (lf 128652524994576))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 8633913990596238000266) (lf 114912858316945) (lf 1056863)) (node (node (lf 927820697673220230) (lf 138555109113976) (lf 927820697673220230) (lf 927820697673220230)) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3359031)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 1612345848116297766) (lf 3309933)) (node (lf 1417379) (lf 15638012103) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 5839167571) (lf 3260675)) (node (lf 1812127763) (lf 12416622741) (lf 1728715) (lf 3178821)) (node (lf 12550627475) (lf 11658900732827557789724) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 56628540137479) (lf 15772278987) (lf 1085497268139327664) (lf 138548935098396))) (node (node (node (lf 13624270987) (lf 15369683030) (lf 13624270987) (lf 13624270987)) (lf 3288719405) (lf 2007253) (lf 3244315)) (node (lf 86321931657363) (lf 12282388647) (lf 15101173917) (lf 3260753)) (node (lf 270365) (lf 1876173) (lf 1630362445917274154) (lf 3506559)) (node (lf 3825606697) (lf 15906480269) (lf 139104933028021) (lf 15704342563)))) (node (node (node (node (lf 1335431) (lf 138550143057966) (lf 1335431) (lf 1335431)) (lf 90068884478223274941366282) (lf 53331750412361) (lf 13872528070710125068344)) (node (node (lf 5301723143) (lf 16644874360) (lf 5301723143) (lf 5301723143)) (lf 132503030800529) (lf 66526426882133) (lf 3359023)) (node (lf 118207768879239) (lf 1116994424494424216) (lf 827491) (lf 3178857)) (node (lf 123156108083344) (lf 963883583378350214) (lf 110016824881924623227781164) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (lf 7315234859) (lf 132506252353743) (lf 8658067553)) (node (lf 82209907429036952849055752) (lf 819754100241744018) (lf 123709622509721) (lf 3522871)) (node (lf 1946378251) (lf 483357) (lf 128108608413863) (lf 3408241)) (node (lf 1876137) (lf 15638143177) (lf 62129454063665) (lf 100066027552796))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 1360113478899417102) (lf 14430150867) (lf 3416479)) (node (lf 5570256915) (lf 1499191) (lf 1843413) (lf 3293509)) (node (lf 720662262378037388) (lf 3825606689) (lf 132506789404841) (lf 3187075)) (node (lf 96218610196615) (lf 1053955576194228362) (lf 203417436569682) (lf 12215148598))) (node (node (node (lf 7453250302387237781643) (lf 136353804124246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688745) (lf 48934106587207) (lf 3440927)) (node (lf 99516339658901) (lf 3825655861) (lf 794719) (lf 3408215)) (node (lf 6509830169) (lf 56630151028807) (lf 129758144512202) (lf 9663963152)) (node (lf 7046897705) (lf 43435743043599) (lf 1117027413064843444) (lf 16643981347)))) (node (node (node (node (lf 89070240874630) (lf 117659958689846) (lf 89070240874630) (lf 89070240874630)) (lf 129205167038635) (lf 62128917192781) (lf 16712016057)) (node (node (lf 96216999387275) (lf 131956831289446) (lf 96216999387275) (lf 96216999387275)) (lf 32439284441139) (lf 66526426882121) (lf 3506479)) (node (lf 84628054252200188107210760) (lf 3959775259) (lf 1876195) (lf 3342697)) (node (lf 811043) (lf 1646665) (lf 139104127639757) (lf 102264782405656))) (node (node (node (lf 13355901063) (lf 128655343566906) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 123709085556881) (lf 1056889)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 136904298930389) (lf 3277117)) (node (lf 3959644179) (lf 3959791645) (lf 66528037642343) (lf 3391859)) (node (lf 1026919682631073954) (lf 1663051) (lf 13577380161131920359472) (lf 117658213859356))) (node (node (node (lf 5033287691) (lf 15369617486) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 117661972979858) (lf 3547567)) (node (lf 14161191059) (lf 30239992635415) (lf 2072789) (lf 3293511)) (node (lf 1288047087359016974) (lf 680003) (lf 132506789159081) (lf 3416479)) (node (lf 127005875364007) (lf 7315529805) (lf 2007157) (lf 13825761358))) (node (node (node (lf 918828891648401546) (lf 126458870415456) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702993) (lf 47834326425623) (lf 3178789)) (node (lf 1677910035) (lf 8120639543) (lf 1843297) (lf 3318163)) (node (lf 2214830105) (lf 56630151012359) (lf 129207784521898) (lf 102264245534736)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 2039991) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 129205167022219) (lf 62128917192721) (lf 8389566573)) (node (node (lf 113811198713999) (lf 136355146301546) (lf 113811198713999) (lf 113811198713999)) (lf 32439284424723) (lf 66526426865689) (lf 3162419)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 1892455) (lf 3457387)) (node (lf 1859747) (lf 7047094345) (lf 132507057627309) (lf 15369175064))) (node (node (node (lf 84122371432583) (lf 13825065027) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 132505178546321) (lf 3162371)) (node (lf 7674638256168252850312) (lf 958517) (lf 123709622395033) (lf 3473729)) (node (lf 10537361555) (lf 1024053) (lf 66527500754985) (lf 3309941)) (node (lf 56628540153895) (lf 12175328511995280900106) (lf 132506990739664) (lf 126454307012636))) (node (node (node (lf 11476770955) (lf 136353267253326) (lf 11476770955) (lf 11476770955)) (lf 96768768688270) (lf 7852466261) (lf 3375377)) (node (lf 12013756563) (lf 1396146124410372118) (lf 2072733) (lf 3342667)) (node (lf 1288081172219478030) (lf 1679561) (lf 1925227) (lf 3383707)) (node (lf 1384489) (lf 1712333) (lf 8389566549) (lf 15033720928))) (node (node (node (lf 1140973579) (lf 138553498501216) (lf 1140973579) (lf 1140973579)) (lf 7583703057) (lf 12617996332616565440534) (lf 3309861)) (node (lf 5838659603) (lf 8120639529) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 6509830161) (lf 118211393167559) (lf 62129722712109) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 136354878636214) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128654538260526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026554891) (lf 113813011087502) (lf 66527500640313)) (node (node (lf 5301723147) (lf 16107044965) (lf 5301723147) (lf 5301723147)) (lf 132503030849705) (lf 972895731106496662) (lf 3244331)) (node (lf 47832446984199) (lf 136901614280857) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 88521156264080) (lf 118211393151111) (lf 68727060930605) (lf 131951059927056))) (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 123709085573321) (lf 25636634718)) (node (lf 1187857) (lf 102816619602099) (lf 119311441764505) (lf 3408183)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 1612345848116068390) (lf 3342701)) (node (lf 1482915) (lf 14564335817) (lf 62129722695761) (lf 138548666662936))) (node (node (node (lf 110512261243017) (lf 15704342595) (lf 110512261243017) (lf 110512261243017)) (lf 26941189316623) (lf 5704933395) (lf 3293443)) (node (lf 3422740499) (lf 16443187381) (lf 1728667) (lf 3195205)) (node (lf 12550627467) (lf 466993) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 88859811084653856798556166) (lf 13893197963) (lf 7852548147) (lf 11677319203))) (node (node (node (lf 11476885643) (lf 126458199326806) (lf 11476885643) (lf 11476885643)) (lf 62125695688749) (lf 1745045) (lf 3293467)) (node (lf 99516071190675) (lf 12282388631) (lf 16980385949) (lf 3162451)) (node (lf 6509830173) (lf 1876181) (lf 1630361895557480490) (lf 3539327)) (node (lf 3288670217) (lf 1695823) (lf 136905641074869) (lf 15704809578)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 90068884532266470469812234) (lf 62128917192783) (lf 13872528070709319761976)) (node (node (lf 43433863536647) (lf 16912449637) (lf 43433863536647) (lf 43433863536647)) (lf 797232803100295312) (lf 53332287348809) (lf 3408175)) (node (lf 963870385950048390) (lf 1531963) (lf 860261) (lf 3211625)) (node (lf 319523) (lf 1035941177416278150) (lf 139104396091627) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 401453) (lf 123709085573265) (lf 1056893)) (node (lf 79724190736521) (lf 1482805) (lf 136903762043081) (lf 3309881)) (node (lf 3959660571) (lf 1024059) (lf 15503777959) (lf 3457393)) (node (lf 1482925) (lf 14564270217) (lf 13577380161132188991568) (lf 102265050841116))) (node (node (node (lf 1812045835) (lf 117661569302606) (lf 1812045835) (lf 1812045835)) (lf 1360113478899384334) (lf 118211795902611) (lf 3449251)) (node (lf 5570453523) (lf 31339772796967) (lf 1843405) (lf 3342661)) (node (lf 2214780943) (lf 1441222253261226016) (lf 128108608430249) (lf 3219847)) (node (lf 127005338443943) (lf 5436448843) (lf 203417436569650) (lf 12482723875))) (node (node (node (lf 86321394720907) (lf 138552827412566) (lf 86321394720907) (lf 86321394720907)) (lf 3288719377) (lf 48934106587159) (lf 3473695)) (node (lf 117108525703317) (lf 66524279136309) (lf 6376054863) (lf 3424599)) (node (lf 270353) (lf 56630687899719) (lf 129758144512170) (lf 10939924496)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 1135041811574325428) (lf 16644333688)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 53331750395921) (lf 136905641238745)) (node (node (lf 113809185431691) (lf 136354877866086) (lf 113809185431691) (lf 113809185431691)) (lf 3691421747) (lf 66526426882073) (lf 3522863)) (node (lf 84122774184073) (lf 32439015923739) (lf 1908965) (lf 3359083)) (node (lf 1368227) (lf 5973286983) (lf 139104127639725) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (lf 11611234445) (lf 132505178579089) (lf 8657969249)) (node (lf 7674566190327676371080) (lf 466997) (lf 123709622493337) (lf 3350935)) (node (lf 3959644171) (lf 8389091373) (lf 62129454243913) (lf 3424627)) (node (lf 1368103) (lf 58829174317131) (lf 132507057856689) (lf 123155772080156))) (node (node (node (lf 2885902347) (lf 126457662455886) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 1744981) (lf 3383707)) (node (lf 10403111059) (lf 1396146674501828646) (lf 1745053) (lf 3342663)) (node (lf 1288081172622163990) (lf 811075) (lf 9150666052579048063144) (lf 3441021)) (node (lf 127005338427527) (lf 14027432139) (lf 8389599349) (lf 14362001443))) (node (node (node (lf 918828892453707914) (lf 128657893703776) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703085) (lf 12617996333166656897094) (lf 3195173)) (node (lf 3691192343) (lf 66524279136297) (lf 53332287299617) (lf 3375457)) (node (lf 2214830097) (lf 56630687883271) (lf 1941613) (lf 9664225296)) (node (lf 11879653513) (lf 114912858300615) (lf 1892567) (lf 102266258800686)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 6862972516324592599178) (lf 101553901283135817486237712) (lf 1711438235534524524)) (node (node (lf 113811198697611) (lf 138554169589866) (lf 113811198697611) (lf 113811198697611)) (lf 3959873587) (lf 66526963769417) (lf 3277107)) (node (lf 7969714099905612644488) (lf 12550815914) (lf 57731273482279) (lf 3539307)) (node (lf 368681) (lf 7047159881) (lf 8855504637150434525356) (lf 126454038577176))) (node (node (node (lf 92919001325703) (lf 14362001475) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 132506252353681) (lf 3187075)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 136904298930329) (lf 3506497)) (node (lf 102814874558603) (lf 368669) (lf 66528037642313) (lf 3342709)) (node (lf 30239724199943) (lf 13893214411) (lf 132506990739632) (lf 128653330300956))) (node (node (node (lf 13624254603) (lf 138552290541646) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 1745107) (lf 3457297)) (node (lf 14161240211) (lf 12416639155) (lf 16980386005) (lf 3359055)) (node (lf 1318945) (lf 1745097) (lf 58830516477995) (lf 3408255)) (node (lf 3288670247) (lf 15906513101) (lf 8389566517) (lf 1876003))) (node (node (node (lf 3154255887) (lf 15435874405) (lf 3154255887) (lf 3154255887)) (lf 91882494582086001678942224) (lf 14564384979) (lf 3326245)) (node (lf 47832446984211) (lf 8120639513) (lf 15101272273) (lf 3539297)) (node (lf 88521223381137) (lf 127007486189767) (lf 68726792478797) (lf 9664503824)) (node (lf 1400875) (lf 114363102478534) (lf 2039929) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 131953073193006) (lf 1138823) (lf 1138823)) (lf 58827831861259) (lf 1712209) (lf 13872528070710125199448)) (node (node (lf 43433863536651) (lf 16108003440) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849681) (lf 1777753) (lf 3260715)) (node (lf 118207768879251) (lf 136901614182553) (lf 126459139874978) (lf 3424615)) (node (lf 123156108116120) (lf 127007486173319) (lf 110016382146554406048989228) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 113262180548666) (lf 11208302727) (lf 11208302727)) (lf 3288703019) (lf 132505178595529) (lf 8658067577)) (node (lf 82209907429028706310520840) (lf 102816485367955) (lf 123709622509769) (lf 3424567)) (node (lf 1269787) (lf 483381) (lf 1612345298024710182) (lf 3285391)) (node (lf 1417385) (lf 15638077641) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 756688309946753158) (lf 16107044931) (lf 756688309946753158) (lf 756688309946753158)) (lf 25841409253391) (lf 5839151123) (lf 3326211)) (node (lf 5570224147) (lf 16443154581) (lf 1663131) (lf 3227973)) (node (lf 1286173) (lf 466977) (lf 136905372803303) (lf 3449251)) (node (lf 88859811120682653817520134) (lf 129206509461643) (lf 7852417075) (lf 11678277678))) (node (node (node (lf 13624369291) (lf 128657222615126) (lf 13624369291) (lf 13624369291)) (lf 3288719401) (lf 16443416725) (lf 3359007)) (node (lf 117108257235091) (lf 828762948696850582) (lf 6510338135) (lf 3277139)) (node (lf 2214797329) (lf 125358554317000) (lf 130307900334251) (lf 83572547584016)) (node (lf 7046832169) (lf 44535523139599) (lf 139104664330421) (lf 16107044899)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 102816082665643) (lf 53331750412305) (lf 16712114409)) (node (node (lf 5301985295) (lf 16913309820) (lf 5301985295) (lf 5301985295)) (lf 1080961228892078224) (lf 66526963769431) (lf 3440943)) (node (lf 1253401) (lf 3959840811) (lf 893029) (lf 3260777)) (node (lf 352291) (lf 1035945575462789254) (lf 132507057873101) (lf 95667712540696))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 132505178595473) (lf 8658034801)) (node (lf 88520417992841) (lf 3825639475) (lf 119311441666201) (lf 3506491)) (node (lf 32437539397651) (lf 3959857181) (lf 1044962122311188646) (lf 3482023)) (node (lf 1876141) (lf 15638012041) (lf 13577380161132188991536) (lf 10469531676))) (node (node (node (lf 1812062219) (lf 123159127523406) (lf 1812062219) (lf 1812062219)) (lf 1360112928808026126) (lf 14295916691) (lf 3482023)) (node (lf 10134659219) (lf 31339772796951) (lf 2072801) (lf 3162439)) (node (lf 1812127759) (lf 581699) (lf 136905372803273) (lf 3375485)) (node (lf 100616656707719) (lf 7315497035) (lf 203417436438578) (lf 12483584058))) (node (node (node (lf 95118293082253) (lf 15033213024) (lf 95118293082253) (lf 95118293082253)) (lf 7583703087) (lf 48934106488855) (lf 3490079)) (node (lf 954862087519248530) (lf 3825655849) (lf 778327) (lf 3473751)) (node (lf 6509830161) (lf 56630687948871) (lf 1062978719843958954) (lf 95667175669776)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 2040039) (lf 16912449571)))) (node (node (node (node (lf 1006706695) (lf 12214640694) (lf 1006706695) (lf 1006706695)) (lf 129205167055019) (lf 62128917192777) (lf 1121530463204868280)) (node (node (lf 96216999387271) (lf 138553901154406) (lf 96216999387271) (lf 96216999387271)) (lf 3959857203) (lf 66526963769429) (lf 3211569)) (node (lf 101715094462613) (lf 1414162721943142426) (lf 1941733) (lf 3391851)) (node (lf 1400995) (lf 7047028807) (lf 139104396091597) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 132506252353737) (lf 1056881)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 136903762026649) (lf 3375425)) (node (lf 10404224881745549475850) (lf 8389091357) (lf 62129454243881) (lf 3195253)) (node (lf 30239724216359) (lf 58829174300683) (lf 132507057660081) (lf 10469810204))) (node (node (node (lf 5033385995) (lf 128656685744206) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 5973385299) (lf 3326217)) (node (lf 12013723795) (lf 1396146674501828630) (lf 2072781) (lf 3244363)) (node (lf 1288081172622163982) (lf 696397) (lf 9150634525732254580904) (lf 3539325)) (node (lf 8486322024707362447522) (lf 1679563) (lf 8121131093) (lf 14362632278))) (node (node (node (lf 918828892453732493) (lf 131956428636256) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288670225) (lf 12617996333166656897046) (lf 3227941)) (node (lf 5838675991) (lf 66524279136281) (lf 12987084341976450662432) (lf 3440993)) (node (lf 6509830173) (lf 98530627489893313900199942) (lf 68727060930667) (lf 113259361976336)) (node (lf 15637815465) (lf 114912858300559) (lf 1892535) (lf 11677491246)))) (node (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 8633913991695816810658) (lf 123709085573325) (lf 16980549869)) (node (node (lf 113811198697607) (lf 136355548954736) (lf 113811198697607) (lf 113811198697607)) (lf 3691405331) (lf 66526963769369) (lf 3309875)) (node (lf 7969822190145161576596) (lf 12550815898) (lf 56631493189671) (lf 3178861)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 9298226494919463764140) (lf 128653061865496))) (node (node (node (lf 110511187370119) (lf 15033172035) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 8265082710607389065360) (lf 3195139)) (node (lf 1204243) (lf 12148170901) (lf 136903761928345) (lf 3522881)) (node (lf 10537361547) (lf 1024045) (lf 66528037642281) (lf 3252619)) (node (lf 56628540203047) (lf 129206509478091) (lf 132506990543024) (lf 131951865233436))) (node (node (node (lf 10403045515) (lf 123159664394326) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 1777877) (lf 3490065)) (node (lf 14161436819) (lf 12416639143) (lf 15101239453) (lf 3457359)) (node (lf 2214830105) (lf 1876169) (lf 1630362445917470794) (lf 3441023)) (node (lf 3825541159) (lf 1941709) (lf 112434676557187076642734132) (lf 15435874339))) (node (node (node (lf 5301739535) (lf 15436914790) (lf 5301739535) (lf 5301739535)) (lf 97318524526737) (lf 14564384967) (lf 3162407)) (node (lf 3691175943) (lf 94300641405253634983526424) (lf 123709555343520) (lf 3162467)) (node (lf 123705863938201) (lf 113812943986823) (lf 68726792478765) (lf 15369109520)) (node (lf 58827026571307) (lf 936862535504150670) (lf 66528306077785) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 90067113590792198824411146) (lf 53331750412365) (lf 13872528070710125199416)) (node (node (lf 3154239495) (lf 16643981413) (lf 3154239495) (lf 3154239495)) (lf 132503030833297) (lf 53332287348821) (lf 3309867)) (node (lf 100615582834823) (lf 1116994424628740264) (lf 128658163130530) (lf 3457383)) (node (lf 123156108116112) (lf 1035945575865450695) (lf 110016824868412175078228012) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 117660227125306) (lf 13355786375) (lf 13355786375)) (lf 368683) (lf 114912858284177) (lf 8658067569)) (node (lf 82209907429036952849072140) (lf 102816619585683) (lf 136904298930391) (lf 3473719)) (node (lf 1946378259) (lf 483373) (lf 15638257831) (lf 3375473)) (node (lf 1482921) (lf 14027399305) (lf 62129722499121) (lf 95667980976156))) (node (node (node (lf 900812294115631238) (lf 16643981379) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899417126) (lf 12470386349580669698066) (lf 3350935)) (node (lf 3422773267) (lf 1098979476296319124) (lf 14094516378) (lf 3260741)) (node (lf 2214830107) (lf 401441) (lf 132506789404873) (lf 3539321)) (node (lf 100617059377319) (lf 15772246155) (lf 6644457523) (lf 12214255651))) (node (node (node (lf 13624500363) (lf 131955757547606) (lf 13624500363) (lf 13624500363)) (lf 26941189333009) (lf 1761367) (lf 3408159)) (node (lf 117110136283283) (lf 1515577) (lf 6510338127) (lf 3293523)) (node (lf 270361) (lf 1630279) (lf 130307900137643) (lf 85771570872336)) (node (lf 3825541129) (lf 44535523106831) (lf 1135043461982748884) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 113261912113206) (lf 1335443) (lf 1335443)) (lf 102815948431499) (lf 62127843434513) (lf 16712016089)) (node (node (lf 81605370723237347941498886) (lf 128658296356966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1466419) (lf 53332287348761) (lf 3457327)) (node (lf 84628054252200188107210772) (lf 3959840795) (lf 958565) (lf 3309929)) (node (lf 417827) (lf 1035945575865442438) (lf 132507057873069) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 892973) (lf 132506252353741) (lf 8658034785)) (node (lf 97317584773263) (lf 434227) (lf 136903762043033) (lf 3522875)) (node (lf 32437539397643) (lf 8389091381) (lf 1908841) (lf 3359091)) (node (lf 1876149) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 113260167282716))) (node (node (node (lf 2885804043) (lf 13825253454) (lf 2885804043) (lf 2885804043)) (lf 97318524510375) (lf 14430134419) (lf 3514795)) (node (lf 10403094675) (lf 31339772698647) (lf 1843357) (lf 3211591)) (node (lf 6375563287) (lf 614467) (lf 136905372803241) (lf 3391869)) (node (lf 100617059360903) (lf 5167996941) (lf 203416228479026) (lf 13825064995))) (node (node (node (lf 112710479126669) (lf 15369764960) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688721) (lf 52232641470535) (lf 3522847)) (node (lf 1237015) (lf 3825655833) (lf 778319) (lf 3490135)) (node (lf 794657) (lf 47834057990151) (lf 129758144315562) (lf 100065222246416)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 2040023) (lf 16912769148)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 129204361715851) (lf 53331750363153) (lf 2072701)) (node (node (lf 113809185431687) (lf 131957099724906) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 53332287332377) (lf 3244337)) (node (lf 88520954929289) (lf 102816351084699) (lf 2007269) (lf 3441003)) (node (lf 1466531) (lf 5973352521) (lf 139104396091565) (lf 123155503644696))) (node (node (node (lf 9740205152083657170950) (lf 138550948364346) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879686285) (lf 123709085524113) (lf 1056865)) (node (lf 7674638256168252850316) (lf 434197) (lf 136904298930377) (lf 3440961)) (node (lf 102814874558611) (lf 434205) (lf 66527500755017) (lf 3277173)) (node (lf 56628003282983) (lf 12175202411205714526218) (lf 132506789224625) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 131955220676686) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 7852433491) (lf 3244303)) (node (lf 14161207443) (lf 1396146674501730326) (lf 1679517) (lf 3293515)) (node (lf 1288081172622131214) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 3359103)) (node (lf 8486322021408760414342) (lf 15906480331) (lf 8121131061) (lf 15033172003))) (node (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 7583703081) (lf 12617996333166656798742) (lf 3260709)) (node (lf 3691175955) (lf 8120639541) (lf 12987084341976450596896) (lf 3490145)) (node (lf 6509830169) (lf 98531217785703672605851654) (lf 62129722712141) (lf 117657408552976)) (node (lf 15637881001) (lf 114912858267791) (lf 1761463) (lf 113261375242286)))) (node (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 8633859947400709554314) (lf 132505178595533) (lf 16980541676)) (node (node (lf 783705509597364358) (lf 138554572243056) (lf 783705509597364358) (lf 783705509597364358)) (lf 3959840787) (lf 123709622509781) (lf 3326259)) (node (lf 7969822186296669536392) (lf 12550750362) (lf 1612345848116297798) (lf 3244397)) (node (lf 1384611) (lf 14564270279) (lf 9298240007367613317292) (lf 131951596797976))) (node (node (node (lf 92919001391241) (lf 1876035) (lf 92919001391241) (lf 92919001391241)) (lf 26941189349415) (lf 1728595) (lf 3227907)) (node (lf 1812111379) (lf 16443154611) (lf 9150593986187843240136) (lf 3547567)) (node (lf 12550643867) (lf 1024029) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 56628003266567) (lf 15772262603) (lf 132506722107568) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 14362124374) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 16443449557) (lf 3490073)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 16980385997) (lf 3490127)) (node (lf 2214830097) (lf 1745101) (lf 1630362445917470762) (lf 3473791)) (node (lf 7046766631) (lf 1679501) (lf 139104933028053) (lf 15436374118))) (node (node (node (lf 43433863553039) (lf 15704342629) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849709) (lf 14430134471) (lf 3309863)) (node (lf 5838659591) (lf 101717107974297) (lf 1859683) (lf 3309923)) (node (lf 123705863938193) (lf 118210990497927) (lf 59930564993069) (lf 126453501706256)) (node (lf 58827831877675) (lf 114363102478478) (lf 66528306077753) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e3bc826f0ff5 0xfaa452c50d0b0d 0x147a453c40b09ce 0x1482454c34d06a6) (w 0xd92455c18b0322 0xe741ff48ad8746 0x1d6438148af8806 0x22c63ac86648e07)) (q (w 0x1d1434648b38d6a 0x21c42988876916b 0x21d424e879e916f 0x194435e48b9913a) (w 0x1aea45dc34b0d7b 0x22f6336834b0c9e 0x1adc45fc7450e85 0x230e1a586071183))) (q (q (w 0xd92462c2790695 0x1d6434448c7895a 0x1d0c3a286f48d13 0x232e30484f91193) (w 0x5bc466c4e909f1 0x23462988604919f 0x55c469c8b10de5 0x194c3ab862291ab)) (q (w 0x23663ac873e91af 0x1d0e32587430c11 0x1bcc46dc7590ead 0x237e27c88dd8c46) (w 0x234428f87030e7d 0x10643bf47038a62 0x193438348e19122 0x1cfa472c52511c7)))) (q (q (q (w 0x239e31188db91b6 0x1a82474c73f0c0d 0x85418d48d991b2 0xf4e1e988ac91d7) (w 0x1d6439348ed8802 0x188c2d887578eae 0x1084213836491df 0x23ce328866e91e3)) (q (w 0x161c33a873d0e3d 0x197637c865c8b0f 0x91a47ac21504b9 0x7ec18f48f7837a) (w 0x1a26344872691f3 0x188a47dc26d0695 0x19443b148fd8ec2 0x19aa337c66f0c46))) (q (q (w 0x1ef247fc68f0e5a 0xd9c20049018652 0x23b647684029207 0x1de2482c2010491) (w 0x16c2483c16f02d6 0xd2c27c89098c06 0x242e35a86f30e4e 0xb4a34cc7490d31)) (q (w 0x107c1b2490d85e2 0x187a1c5c39d0716 0x162c2dc490f846a 0x244e2c585689223) (w 0x4248ac42909f9 0xc0408c49178faa 0x1bde37c86f69233 0x1cb436e46bb8d76))))) (q (q (q (q (w 0x246e21a84fc8dbb 0x1a4436fc6f90dbd 0x247632586a48d23 0x42469c8d309ed) (w 0x20a248fc139027a 0x18ac43c49218c6e 0x249626c88789247 0x42493c7ef0021)) (q (w 0x1f3400849298fb2 0xd5c32386ca8f9b 0x108c1b2492b8cf6 0x1d7431144238996) (w 0x137c26d83648ebb 0x128e25188c689bf 0x92c463c64d0d1d 0x13b4435492d8d72))) (q (q (w 0x1a863ac86a0925f 0x204c30488d905ad 0x1a8435a48d990ee 0x14342ae493185ae) (w 0x1d1437549338a12 0x19a249ac6690dd7 0x34c0854937923a 0x1f263e480109273)) (q (w 0x1a3c49dc72d0ebd 0x24f6125868f8c46 0x21a2349c6510d25 0xd9249fc81105e2) (w 0xa6c16c494189aa 0x2044246881e9287 0x1d443a749459026 0x193e327866c928f)))) (q (q (q (w 0x19b640982f110ed 0x1f5643087d50361 0x187a4a4c6c106ad 0x6c24a5c5150a2e) (w 0x19ea3f7c88d0fde 0x1732323c19d0c8e 0x95233dc6490e62 0x161c0ce494d842a)) (q (w 0x1b6e3ac86da8b0f 0x19aa4a7c93702a1 0x151443149518dba 0x18cc43b495390ce) (w 0x18c443b49558c5a 0x22d435249578c6e 0xfec1ea8364916b 0x256e27787f692b3))) (q (q (w 0x257619583290f81 0x257e41783290f71 0x25863d3833f1011 0x258e3dd833f1135) (w 0x21624b2c5310a45 0x22f40ab496789de 0x1f163e28010917b 0x21723e8c7d10021)) (q (w 0x21c24b4c4ed09d2 0x1404439496b89d2 0x21ba4b7c4e912db 0x13a43ec497189d2) (w 0x26c109825892e7 0x92c47f815692eb 0xe2e1c585be91ff 0x16f42dd83a50aa9)))))) (q (q (q (q (q (w 0x20bc09587b892ef 0x1d8637c876092f3 0x2272337c66f02ad 0x25564aa88750c5e) (w 0x25ee1d183a90b7d 0x201a395c64d0e55 0x167a4bec7f9091a 0x1c4a4bfc51507b6)) (q (w 0x260639f87598eb2 0xd2a4c1c3850801 0x24b41a5498584d6 0x120a496c62104d6) (w 0x16b24c3c367087e 0x1d1439946898d12 0xf6c11a859c9313 0x1fec2df85bb04aa))) (q (q (w 0x22dc0d981bd10ea 0x1a8c30382d30a5e 0x1cc432986490e7e 0x21bc31085cb0e5e) (w 0x174c43988710a02 0x120a397c87710f2 0x17c058498b890a 0xf6c2ce405980b2)) (q (w 0x6a40fb85bf0b76 0x6940d58306931b 0x131c1ea83c8931f 0x264e0f8828a9323) (w 0x120a496c1bd1259 0x131c1dd83f90946 0x1a8a4cac44f020a 0xb4c4cbc7310ea2)))) (q (q (q (w 0x120a4ccc29b0b96 0x1cfc305499b88ba 0x267e2028400933b 0xc724d0c5150b39) (w 0x251c3a049a38576 0x6f412d87fa934b 0x22d416949a78366 0x22d412649a9849a)) (q (w 0xa6c10089a8916b 0x173c23785249353 0x192432687310e0e 0x11be16986a30d4e) (w 0x19c4326c7490c71 0x80c4d5c19d0006 0x14bc30349ad83fa 0x1de40af892c935f))) (q (q (w 0x21343d98929012e 0x174277813f0282 0x1dc4d48829063a 0x1754304492d851e) (w 0x24b6274892c9363 0x24b649684e910e5 0x14042f7846f10b9 0x97c43985190e5e)) (q (w 0x1a94325868d0496 0x11be03b892d05a6 0x11ba397c3f50b7d 0x35418e446f89d2) (w 0x3cc46c84850906 0x2654263879707f2 0x174c16486210282 0x13bc42685ef10ee))))) (q (q (q (q (w 0x1d44398492d889e 0x24b44cc88289367 0x213404e809b1252 0x1fec43b84ef0ba6) (w 0x17bc4b784e910f2 0x11be237896912e2 0xb52496c44f1321 0x20a24cbc5cb132e)) (q (w 0x265c147829b063a 0x25c44ca879701e6 0x21e42f788770ba6 0x213404d809d1252) (w 0x25bc27487fb09de 0x265623781bd12d2 0x5043d983351051 0x26c4948995123e))) (q (q (w 0x1fec277884d013a 0x6f44b984e910f2 0x17cc4b5446f88de 0xd2a237c46f12d2) (w 0x804126491f84be 0x261635a8984932b 0x13a440985f712d1 0x1e5a237c46f132f)) (q (w 0x17bc336499985ea 0x11be23789690bee 0x21a21d5c3ab008d 0x218a4dac8930be6) (w 0x26d44dbc5ed0bde 0x26e61788898936b 0xa237c4e908dd 0xe3231cc63b0c72)))) (q (q (q (w 0x251c394463b873a 0x26ee01884008e53 0xffa4dec5d30b99 0x88231dc4030c76) (w 0x1d4434549bf8462 0x270e12e87fa9383 0x26fe12e89bf04b5 0x9724e2c29b05a9)) (q (w 0x26fe4df8193032a 0x271e17782f10f41 0x201a0eac19303a9 0x158a4e4c8350402) (w 0x1ccc325871711f2 0xec418e828f0b96 0x15d443a49cb898e 0xd9438b84250aba))) (q (q (w 0x1ccc1d883bb0c96 0x11242e484030802 0x21dc2e9843f08fe 0x266430447338bde) (w 0x1fea4ccc4850946 0xbc0a8825d00f6 0x6cc4e149cd81de 0xbd40a888d900f6)) (q (w 0x1214251879701e6 0x204c31089cd0906 0xe0c2f788770bee 0xb5a0a8c4ef109a) (w 0x97417a87fb037a 0x3bc084802f0f2e 0x1cfc35289990906 0x199433486530c96))))))) (q (q (q (q (q (q (w 0x10b43bc815f02a2 0x15740fd857510ea 0x17dc40986210ac6 0x10042f788770ba6) (w 0x21341c184030762 0x247c4d3415189de 0x1e5c17a815d05ae 0x266424180ef0212)) (q (w 0x192435a873f0d46 0x54438987150ca6 0x24a41c184030776 0x50409f81430f66) (w 0x204c31089cb024a 0x17bc43b85d30bee 0x546277884d0e66 0x20a2329c3bb0805))) (q (q (w 0x21e443981510656 0x25ac4b7897108de 0x54627489690be6 0x167c237c42506c9) (w 0x11fc22483dd07f6 0x34c0084665898e 0xa6c18a47138052 0x23660de824c8e67)) (q (w 0x1ccc328c6510d5d 0x17bc42c46af8eaa 0x269e17888589333 0x14124e1c1bd0a49) (w 0x15c24e5c1990a22 0x21da4e6c06300ca 0x186a4e7c5ef0ba6 0x24a40a088290d5e)))) (q (q (q (w 0x273c09286210706 0x27342fb881310f2 0x15a42b9857103f6 0x272c277884d0782) (w 0x5444b485f309d2 0xd94224899a8d5f 0x1c4c1ed897f084a 0x8d4357840307f6)) (q (w 0x27341e085710ad2 0x17cc27789cb109a 0x21bc3ec815112d2 0x8d433246af89d2) (w 0x272c1e085710ad2 0x247c2df46658be6 0xe9421e4713880a 0x213221ec5bb0b7a))) (q (q (w 0x1abc33287d989de 0x546274815110de 0x199602f80610ae1 0xd2a0a8c15112d1) (w 0x162c2b546af85e2 0x228c0fd887512ff 0x192c346824b049a 0x1fec0de82d30d4a)) (q (w 0x13a43ec468d82a2 0x9624cdc3c10fb3 0x13a43cb49cf842a 0x17bc274866c93a3) (w 0x265e4cb82c912d2 0x14124e9c29b0b9d 0x66428249d58bda 0x276635a834a93af))))) (q (q (q (q (w 0x9224edc4d11281 0x18843fd88a30d12 0x50422784c68d13 0x25c10d80111147) (w 0xd924eec05f0132 0x15a41bc859109a2 0x1f642f989d70806 0x266c0a8896912e2)) (q (w 0x13a4346881293bf 0x27410d831d051e 0x131c22789dd0022 0x1f644b98077132e) (w 0x15c402f896b0bee 0x275c2b4859313be 0x266c4b485f312e2 0x22dc344468d82a2))) (q (q (w 0x25c04e84e910ea 0x7ec2f787d900ee 0x162c2b989df0ae2 0x17cc4b889d70ad2) (w 0x1a260a8899b12d2 0x120a4cbc9730021 0xd941bc83fb0746 0x113c06984d113bb)) (q (w 0x16443468689132e 0x275c2b8856900be 0x25a44b887d90be6 0x1a260a8899b13be) (w 0x1a360d585e9121d 0x131c0a084d10442 0x243c22f85e89337 0x34c11084830356)))) (q (q (q (w 0x117e22785ef0282 0x120c4bd859b0c3d 0xc7406a82a50bd2 0x1a34110821f04a2) (w 0xfe422f84d106ca 0x1a240a8899b0776 0x17bc3ec897312e2 0xc7a22fc969089e)) (q (w 0x265c22f890f8282 0x3cc4a782d488bf 0x414241494f85ea 0x4ac4a7499b8946) (w 0x1b8c3a48670929f 0xa6c4a749d7833a 0x21dc41487b302ba 0x6f44d4494f9026))) (q (q (w 0x253e274894e9353 0xfe422f899b13a2 0x17dc3ec89710776 0x113c26c80770bde) (w 0x117e0a8899712d2 0x34c26884d513b9 0x265c227845f098e 0x1f644b8896902a2)) (q (w 0x134426a88ac88bf 0xbd44d449dd87f6 0x6ac10f831e9353 0x13644a7831d0552) (w 0x25cc3448151098a 0x27444b485ef0bee 0x5444ee83bb0946 0xe0c003807712e2)))))) (q (q (q (q (q (w 0x1f6422f809d12d2 0x20a44d487fa929f 0x13a4439881310ee 0x23644e087309353) (w 0x1fec14d82010b9e 0x13a443988131052 0xbac4d649dd92de 0xb64169826701ee)) (q (w 0x1a2c35188d90496 0x6f42e787310c92 0xa3c261831c84cf 0x21dc3fd877904ce) (w 0x20f443688731026 0x25bc2f784e90fae 0x10fc4ee80970026 0xa41c1894f0906))) (q (q (w 0x1dc3ec845f013a 0x25a42fb85f312d6 0x1a3410f42678d12 0x10fc18f89dc85d7) (w 0x17c04d8061098e 0x1a2403b826700ba 0x17cc4b585f70fb2 0x1304201406192d2)) (q (w 0x13a43fd426788fe 0x13a403d877888bf 0x1a2e26284028c93 0x266c2418109132d) (w 0x25a41dd83f30946 0x265a398c7d912e2 0x131c20181410706 0x236603087d912d2)))) (q (q (q (w 0x131418f84d105d5 0x18413385ef11b2 0x25a44b889730fb2 0x131a46cc1510d12) (w 0x99c46c81430786 0x236603087d912d2 0x253e201837913b5 0x19244d4496f8786)) (q (w 0x1004398842713a2 0x17bc268836506f2 0x117c2fb868912de 0xeec46c85f312d6) (w 0x25a44b88061129e 0x1c6222fc7d902a2 0x99c22f46498e5a 0x99e4b487d900c2))) (q (q (w 0x75a22fc1eb04b1 0x96412e81eb005e 0x1c6615f85e883d7 0x166c110831d0c3e) (w 0x109424181eb0d1a 0xd941bc840107a6 0xeec26084d1098a 0x17bc2fb89730d12)) (q (w 0x1f64030896f0be6 0x99c0a8896912e2 0x25c43ec8061129e 0x972030c15112d2) (w 0x1d4438a415180c6 0x1002133c6a303d7 0x14044da43d3884a 0x1a362a385b88d13))))) (q (q (q (q (w 0xb4a38ac9c10e29 0x1572325c64b0d4a 0x15cc2dc46a58ae6 0x1f6612f85be8e63) (w 0x1b8e36087490dc5 0x108a46cc5d310b5 0xf0426349698992 0x231631088c492d7)) (q (w 0x9b4402826b0f05 0xeec1b24971847a 0x16ba4b9c49f094a 0x1d1438249978aea) (w 0x1d161c084028e0b 0xd924d4c4cb06c9 0xcc1fe49c188ba 0xde41fd49d18056))) (q (q (w 0x16f40fa855493bb 0x12941b249df8b72 0x12dc1b2449f893e 0x130424f848293c3) (w 0x132c24f49e387aa 0x279e26489a893cb 0x9224f4c3c107f5 0x1e2c00849eb918e)) (q (w 0xc32686c08f17 0xa644d5464d86ae 0x67c00842918522 0x1b0621a8364833f) (w 0x131a495c92b0339 0x1ec3b749ed88a2 0x27c61ea84c693df 0x27ce27680f502a5)))) (q (q (q (w 0x236e31188db0c11 0x237427a49f58ba6 0x14162f9850493ef 0x27e616a893702ad) (w 0x15722cec3dd0b39 0x12cc1b249fb8aea 0x12c44f044b38972 0x10be21786c093c3)) (q (w 0x16fc2dc82390b39 0x27f615f831a8d83 0x27fe3b2815f0f11 0xffa22fc45f04b9) (w 0xb52500c06500ba 0x102c2d54937926e 0x281620484f89407 0x11dc31187610ddd))) (q (q (w 0x281e3ad86228ec3 0x188c3a787510eb5 0x1b2c1ab474f8c36 0x188c49d87068d97) (w 0x1c1e40285310a3e 0x1d82377c6f90ddd 0x19443b147518202 0x1aa23adc623062a)) (q (w 0xb543b186a98d7e 0x5dc4fb46bf8c46 0xffc01683fa8ec3 0xb62504c4291277) (w 0x24ec1c64a0b8d52 0x239c4684a0d87f6 0x283e080815291cf 0x147a3abc7570c45)))))))) (q (q (q (q (q (q (q (w 0x1b141ab4a118a62 0x16ac394861a8d8b 0x1b2636483568e53 0x147c29281df0a85) (w 0x1b8e37183569427 0xb5250ac143098d 0x1c1c4004a178202 0x286629785ba8e0f)) (q (w 0x552453c36d114d 0xbbc1a54a1b80fa 0x179e28b85e6943b 0x17aa2f4c5170bd1) (w 0x66428345eb8a2e 0xaa60cb82a88a0f 0x87210dc1950435 0x654110421d832a))) (q (q (w 0x87e0ca821e8443 0x166a0ebc19303ad 0x144c2a9459b8a2a 0x155e28985568aa7) (w 0x15522cfc5150b3d 0x6644ea45558a26 0x1c6628b871893ab 0x8220ccc1990a09)) (q (w 0x18b44684209831a 0x14fe285853e8a0b 0xee2468c637119d 0xd3c1db43b9869e) (w 0x82e0c6820a876f 0x150a2a0c50b0a81 0x143c2ee45438a16 0xa860c782a08bbb)))) (q (q (q (w 0x16122c4c50d0b11 0xd4422345858a1a 0x81e0c68206888f 0x70a0e2c18b0389) (w 0xd341bb41c38316 0xdd61a6837486ef 0x1c0a281c1910a05 0x6344d647038c5a)) (q (w 0xbae0ca82ea935b 0xa485c6311215 0x191400146438c86 0x18f631e80028c8b) (w 0xa31fc63f0005 0x19c40ce40038c82 0x19c6339819c8c83 0x672339c6750339))) (q (q (w 0x19e40ce46758cee 0x19de3618356833b 0x188a1abc6c706ad 0x1d7c31146798ec6) (w 0x196e396865a8c47 0x1bf232fc6f90cbd 0x1d2436646c38e92 0x19f63a4867c8d8f)) (q (w 0x1cd2340c7490d01 0x1d2c31e46cd8e96 0x19c63a586708c7b 0x18fa33bc74b0ced) (w 0x1cf4339463f8e7a 0x1b1639e86c48ce7 0x1b82342c7250d09 0x1c9438646e18e4a))))) (q (q (q (q (w 0xe39280028df3 0xd5a33ac7250ce9 0x1bc433143578e4a 0x1b4637886d08cc7) (w 0x1b9a36bc6f10dad 0x1bc432146e78de2 0x1b2637886c88c87 0x1a7a32ac6b30ca9)) (q (w 0x1acc322469f8d66 0x64e0c980108c8b 0x420d1c1a30021 0x65c0084195832a) (w 0x6860d08010832f 0x42359c7df0021 0x1fac00846f18fce 0x1c363f180108dfb))) (q (q (w 0x6c2008c76b0021 0x340d840098012 0x3e00781b0801b 0x6c628483530a05) (w 0x283a281c5110a0d 0x13b43a8450789da 0x124424486c88e4b 0x1cb61b383fa8913)) (q (w 0x8e40d285550b7d 0x1cf64ef87359342 0x1cfc2d683430c0d 0x1d2631188d70e56) (w 0x1d2e0068009032d 0x1d4629b85391255 0xc723afc063043d 0x235c35a40db81b6)))) (q (q (q (w 0x1dae1b383fc8ec7 0x28323abc7570b5d 0x25440aa47df8776 0x8e44d047e387e2) (w 0x188a3f3c5b90b7e 0x200c40289fb0c92 0x283e19e86468fd7 0x87a3b1c7630695)) (q (w 0x23043054a1f80be 0x15d43ab48c18696 0x23f432781528eaf 0x288e11a859e9443) (w 0x64a512c5690ae2 0x17442e44a278056 0x28ae364870e9453 0x28b6338870b0a7d))) (q (q (w 0x1404282898113f5 0xf0420149818ba6 0x266c08487c4945f 0x160c2c0892a9463) (w 0x28d61e08a249467 0xc7251bc1250a0d 0x28ee0928a39851e 0x13da51ec0890c99)) (q (w 0x29062058a3f82de 0x181a521c6470e45 0x291629e85b103c2 0x672523c5750c35) (w 0x8bc2c24a4983b6 0x1c7c2c24a4b8c36 0x1cc629787308b0b 0x29361d0839d0b71)))))) (q (q (q (q (q (w 0x293e2de83a50b75 0xdbc23b801707e1 0x29461eb83c886df 0x111a529c2cd0541) (w 0x29562e585c90196 0x295e2c683bf0ad1 0x27da52cc6470e21 0x1c845254a5b82de)) (q (w 0x101c51f4a4b8d92 0x1fd43fe85591496 0x174c2d084950936 0x15ec3718a549497) (w 0x186c52588030a02 0x23f44c489470dee 0x17cc400875d140e 0x126c3fa87fd0ba6))) (q (q (w 0x296c4be8495091a 0x28c424146e3900e 0x13043ff89db149a 0x272c2b483bf078e) (w 0x1572518c58b0be6 0x292e32083b30afe 0x158c2bf804f040d 0x101c1d983ed0aba)) (q (w 0xa6c372868506ae 0x1fd43fe85cb14aa 0x1a1652589488767 0x1f1414e80490c71) (w 0x3bc08281090d7e 0xc8a372c7c30fea 0x1fcc02482eb0986 0xa3c14e829b0c72)))) (q (q (q (w 0x120c21f84490b9e 0xdc40dc86850dca 0x175c28f852106ce 0x1fc41d985fd0c02) (w 0x17cc40085010bee 0x1c144c481eb0dbe 0x200c3ae8a0711fa 0x1fd43fe87ff1462)) (q (w 0x123424d84850f86 0x12743c6897d092a 0x1b8c404880714b6 0x23f437b8a4085d7) (w 0x291a175c2eb100a 0x4fc18e43b38ba6 0x1b8e20285b88d0b 0x54a372c0830c99))) (q (q (w 0xea4488478d91a6 0x4ec18f47f38746 0x2582518c21911a7 0x37406d4961899e) (w 0xbac4b087fa81b7 0xd642a387e69483 0x1fec2668a40948f 0x33407642eb85d6)) (q (w 0x1cea066c1210246 0x134c1b24a418c8e 0xf7451144d389ae 0x13da511c5690ae2) (w 0x17b417548dd91ba 0x295614f85cc9497 0x11e252ec2e70695 0xd9252fc44501f2))))) (q (q (q (q (w 0x101c3724a618a9a 0xfac1f884410812 0xdb41b78a5f08e6 0x12ac250836486df) (w 0x12f425a83648943 0x121c0418a3c896b 0xdb452f836f07e2 0x22b21b7c4070812)) (q (w 0x19ba204c45d07b2 0xdbc23b83e509e6 0x1fc43fc810106da 0x1fd43fe85f10bde) (w 0x1d7437582eb0f86 0x292c40086230dba 0xbae47e86f7147e 0x1fea1b7c58d0b71))) (q (q (w 0x36415442eb85d6 0xbaa06cc31b063e 0x1a0410344f392c2 0x26242e446e58c82) (w 0x133427948ad8eba 0x132c4f042eb85d6 0x28f601f812089e7 0xdba525c2310515)) (q (w 0xa1c2e0436f885e 0x2996079815294c7 0x187a1ecc3d906c9 0xec43964a678b2e) (w 0x1fec2428a5a8e5b 0xfec1cf8a0c94d3 0x131c092815494d7 0xd9c03b8473087e)))) (q (q (q (w 0x86a536c3fb07fe 0x19c434a4a6f846a 0x272c2b4469584f6 0x173c15885dc94e3) (w 0x16a41a54a738b92 0x1bcc35a84f714eb 0x55a53bc2e711ae 0xf045114a7988d6)) (q (w 0x131c06e831c94f7 0x1f1410d8a7d8282 0x8d41ff893b00be 0x29fe1e085710ad2) (w 0x101446b86f3147d 0xbac3fb8a7f147f 0x29fe3fd87ff13aa 0x29dc53c8a290c29))) (q (q (w 0x1d744c486eb14da 0xffc03b867911e6 0x29ca514c2eb0fee 0x147c1ab84690e6e) (w 0x13dc27a85a3090e 0x5bc514851e86af 0x28341fd83670742 0x1fe440082eb0fee)) (q (w 0xd5a234c75d0e0a 0x15dc4ed839102de 0xec43f5855d1012 0x1ff43ff880508d2) (w 0x14043fc85fb0fea 0x7ac3ae89890e0a 0x200446b86f3140e 0x5d452e43579006))))))) (q (q (q (q (q (q (w 0x187412f87a70c2a 0x29341c587e709b2 0x24ec1ac835b0a9a 0xe2e3ff8a0d07f6) (w 0x6742ed82930b95 0x114c404857b0d92 0xd944ed81b906d6 0x14bc2a685210a3e)) (q (w 0x158c2b982290b72 0xe2c1d883bb0aba 0x1fd43fe87ff06ae 0x1fe417587f70f86) (w 0x1d744c487050a02 0x19e435e8a0703d6 0x29fc51f88031002 0x17b42f885ef0fe2))) (q (q (w 0xffa1abc7fb14d2 0xf142b8836b80be 0x86c45187c48717 0x15c411a838b1276) (w 0x37a1c5c3c10ad2 0x232427a40df81ca 0x1b3c208867681cb 0x11a633b86ce878b)) (q (w 0xf1627b83c506e9 0x191a1c5c4050715 0x13da3e2c27304ee 0x235c379816f0716) (w 0x1ffc0cc82eb0fee 0x5bc1e2438b8ff6 0x1c1c29885210042 0xbac3fa87fd100a)))) (q (q (q (w 0x235c379850108ce 0x125424d875d0e0a 0xf162f9880114b6 0x1c1e29c81b90a41) (w 0x1fae29082cb0c0d 0x180c0b7871309ed 0x1ad42e587eb0a5e 0x1c141e2873f0de6)) (q (w 0x235c3ae898914b6 0x1fc42f988010a02 0x2943b646038bee 0xfec201842d00ee) (w 0xec41e583cf044a 0x15fc01b855d0abe 0x1b4c33b86710caa 0xd9c01083750d9e))) (q (q (w 0x175c2fe851f0a42 0x12741e287070c06 0x7ac52d849b092a 0x1d7450386590e0a) (w 0xe2c401850111ae 0x17dc2f987f11002 0x1f0c3fa87fd08ce 0x201c3fd82eb0fee)) (q (w 0x4040ab403786ae 0xdc4be8a5a814b 0xffa01bc7fb06ae 0xf544e042eb8762) (w 0xe2e1eb85b886af 0x1f9a1e2c41f08dd 0x11be1b284250a9a 0x18e22bfc42513b9))))) (q (q (q (q (w 0x2702301c641018e 0xf5c39a46558fe6 0xe2e1c587e68cb3 0xa8232cc65913bd) (w 0xa3c2e746778d36 0x147c29787e68e27 0x10041ff83670776 0x1db61c284028e6b)) (q (w 0x18123e1c2050ac5 0x17442e647eb8e7e 0x1fc608084748b9b 0x182a3f9c35f0b35) (w 0x22fc35a84f914ea 0x23f43ae88d70dee 0x1fde1be840089f3 0xdc2668961006d))) (q (q (w 0x1ff635482d6806f 0x20223ffc637006d 0x1ffc3fd862b099a 0x7ec2af4037806e) (w 0x1ffe33686068ff7 0x200632086810415 0x207a401c213063d 0x854191480985f6)) (q (w 0x14ec29e8a329193 0x25f62e9881e92c3 0x270609881330c89 0x28a613082650c81) (w 0x28fe27084dd06c9 0x297613082650339 0x205c007800d0f91 0x1d5645d875494d3)))) (q (q (q (w 0x29a2536c13f063d 0x25412d4a698012 0x29d6142825894e7 0x96a53bc215063d) (w 0x100a53cc5270b6e 0x75c12e4a7f8136 0x11744d44a8188be 0x12c41b789e09353)) (q (w 0x12c6142825a86df 0x12ca534c81714d1 0x26412d4a8389c2 0x9b429888c0950b) (w 0x2a1e29581d69183 0xd92544c1ef03ad 0x1002545c4d506f6 0xfea546c383012e))) (q (q (w 0xafc1544a8f884a 0x69413f8976857f 0x2a4e4fd88789523 0xd2a462c6bd1189) (w 0x3540cb49319262 0x131c22d83d881ab 0x181a54ac39d07b3 0x89c4d54a97917e)) (q (w 0x6540c9825c9533 0x24c617789309537 0x15a254ec29b05a5 0x1582537c57114de) (w 0x13643d847158e2a 0x2a541ff4a9f8652 0x6dc4d54a958806 0x272c2b64aa1837e)))))) (q (q (q (q (q (w 0x2a8e34086408adb 0x11a61a6846906e9 0x91a552c52f0a41 0x9b450e4aa78d26) (w 0xd4c28489aa9553 0xc8c19587cc9557 0x2ab606a8195124e 0x1142557c1fb00d1)) (q (w 0x285650a845b88b6 0x21c2558c45b098d 0xdf41e94ab3837a 0x1f9c1d0840087a7) (w 0x14042af4ab5884a 0x2ae61d0838c956f 0x172a1c6c39f0719 0x15342dc4abb8a02))) (q (q (w 0x15ac1eb8570957b 0x23403d877487af 0x256e4ad8036957f 0x16c2560c36d07dd) (w 0x234337440f881e 0x2ace55988129587 0x2b1643c833f0f65 0x2b1e412812b0f5d)) (q (w 0x2b26419812b0f79 0x15aa565c12b0f65 0x4044fc458f8b1e 0x2b3e31a889e959b) (w 0x280a568c40b07d9 0x190c3434a038c66 0x1745134207840e 0xc72513c25904aa)))) (q (q (q (w 0xaa418c4ad38552 0x2b5e109819495ab 0xc7c56cc90f144d 0x2b7623085e895b7) (w 0x14c454b4adf8c3e 0xf6c4d04a978ea6 0x18221edc5bb0b7e 0x165c54840e581ca)) (q (w 0x164e2c9856a9523 0x16fa570c2bb0635 0x9f43a54ae3885e 0x2642572c8810f02) (w 0x268c5694ae781ba 0x2bae280881895d3 0x166a576c07f0edd 0x65c1914aef87ba))) (q (q (w 0xc66152831895e3 0x15c2579c0d71321 0x140c2964af5842a 0x2bbe577861e95ef) (w 0xd9257cc1c914e5 0x96a218c431086e 0x186a57dc029005e 0x102c27b4afd8c4e)) (q (w 0x2c0629885ac95ff 0x10408d4b0384da 0xab40618a52960b 0xd6c2178a4694a7) (w 0x1b1e3638640960f 0x1d82584c5e10c3d 0x1d8627880610c6e 0xd92585c58b0c3d))))) (q (q (q (q (w 0x97c45d4b0d8872 0x2c3e1d485569177 0xffa588c2010abd 0x2641ff4b138782) (w 0x18dc4914b158856 0x18dc17787629247 0x2394311417782ee 0xe942ab48e58a02)) (q (w 0x12342498796962f 0x1e8424788769633 0x12743ca4b1b9632 0x15344f34b1d90ba) (w 0x2c862fb8916963f 0x2c8e439848f0f39 0x2c9612d805f04a9 0x2c9e1ac84b31235))) (q (q (w 0x2ca60fa81ef04b5 0xf6a55ac3591569 0x5745324b2b8a9e 0x2cb624f84fc94cb) (w 0x203a597c0e90245 0xc0c5974b31811a 0x14444ea4b33896a 0x666288819893ab)) (q (w 0x2a1a2cec5150b39 0x2c6458e4a878066 0x265e31389969633 0x2af23a5c00f0e95) (w 0x13b43f84b1d884a 0x2a460d68a908fe3 0x297a50dc4ef1435 0x13b40524a5f89da)))) (q (q (q (w 0x2aae0c88aaa814b 0x2c0a57fc63315fd 0x6341034b038c5a 0x2cae0d28b2a840f) (w 0x2cca473c62d11cd 0x18944fa4b33835e 0x1ca6313872893eb 0x29123efc3590fbd)) (q (w 0x14345194a458c5a 0x258628589609467 0x1d42550c18b1541 0x18943a447518a16) (w 0x2b462738ad08e93 0xeca57fc4e715fd 0x18d455443b38c5a 0x230631a88c09553))) (q (q (w 0x23a59ac2350b35 0x2b8a047c63f0cae 0xcfc41b4657850a 0x2ce62808520966f) (w 0x2a2259dc3c11529 0x882294c0330a52 0x2cf612a8b25046a 0x96a1acc3591341)) (q (w 0x16ea59fc0770366 0x147c0d9852f167a 0x144c28a85ba967b 0x216c1b688949683) (w 0x7440e389769687 0xd661ac855483a3 0x131a2aac0670c75 0x140444d4b458762))))))))) (q (q (q (q (q (q (q (q (w 0x225429888a0968f 0x2d2e04c84009693 0x15ac2b480670435 0x2d3652c85408437) (w 0x167a4ddc09d1375 0x22622cfc56b07ae 0x2a6a5a7c88f0a62 0x3c37e4b51801e)) (q (w 0x2d4e4448009001a 0x21aa5aac3c31529 0xf840394b578ba6 0x299e56e8a6687c3) (w 0x2b7644485d31119 0x3c37e85d3124d 0x2d6656e8009001a 0x1d2a5adc90f0df9))) (q (q (w 0x174c44f4b5d8546 0x15c11386e496bf 0x19d43584057831a 0x2d862808a108d63) (w 0x1db25b1c5310c0d 0x49c322476d813a 0x25412e4b658252 0x1f163e286ca96cf)) (q (w 0x3625b4c43f1321 0x1fcc2f44b6b95c2 0xb0c3f9caef15be 0x8e456f42c395de) (w 0xd641ed4b6d8fe6 0x2dbe15187f286b3 0x28cc4b084910c09 0x13b43ca4b718c4a)))) (q (q (q (w 0x2dd6267878896e7 0x35419a831d0f21 0x278c26283c30052 0x133c3c483fb0802) (w 0x2dcc1bc84cd0f46 0x132c3cc84c906ca 0x1843cc896900c2 0x278c277879293c7)) (q (w 0x34007878a93c7 0x1e2e3cc80090f32 0x3c00680090e19 0x240ca470d9102) (w 0x6f44074799801e 0x1c544824b7390a6 0x12d430a47158402 0x2c4413382d296ef))) (q (q (w 0x99e14d8501037a 0x150c1e684571455 0x173c2e5839503ca 0x91c29085250ac6) (w 0x231c280820104ce 0x26cc353864911c6 0x6f414d82d30d46 0x404079879484cf)) (q (w 0x202c100881a8d47 0x28ae31788dc8d4f 0x3400780091251 0x2dee31788de96f3) (w 0x14015822104b1 0x1e3c07a881096fb 0x5a43bc46a38d46 0x21bc5bc4b7f82ca))))) (q (q (q (q (w 0x3c00486b296f3 0xfb25c0c87d001a 0x19e2348c2490d22 0x6f44494aa7954e) (w 0x23446a4b83903e 0x13bc3f148d595fe 0x2e1608082d68fc7 0x92c123804f1531)) (q (w 0x164e1088592970f 0xb623f1c36d0fc5 0xad40ce42998532 0x65215ac50f03ba) (w 0x255a5c4c1050212 0x21325c5c9230bc2 0x23447f4b8d811a 0x2e461cd853e971f))) (q (q (w 0x2e4e135807b1179 0x241440d81bd111d 0x18c444e4b958496 0x59c3cd4b978c6a) (w 0x1d8e17887629733 0x283a5cdc1c904b5 0x8545364a0f8672 0x2e7e027820a973b)) (q (w 0x92a5d0c3c70ae1 0x28125cfc247173e 0x640e24a058936 0xc725d1c2470492) (w 0x740e14ba5854a 0x2ea609b8916974f 0x2e8a5d5c0771625 0x2c4a5d1c6410cfa)))) (q (q (q (w 0xbe45194bad8132 0x2ec604b8982975f 0x70a175c07705d5 0x157a5d9c6410cfa) (w 0x275c2234bb58c92 0x2ede0e7825a93af 0xffa5dcc3c11275 0x18e25ddc0930786)) (q (w 0x19cc2c24bbd8266 0xa0c13f87d48b0b 0x2f061958826977f 0xefe2c683bf0add) (w 0x10c22b7c42b09f9 0x12cc27e8bc389ba 0x1ddc3d884b389c2 0x5bc0b5816110ba))) (q (q (w 0x59c3ca886102b6 0x103e13c840e978b 0x94a20ec41d0fbd 0x3f431c42538366) (w 0x95e0fd8256978f 0x2f261d683a70b7d 0x1f125e5c0e10215 0x293c4ed47c58822)) (q (w 0x2f3e0158a88979b 0x19022eec4570bb9 0x13340304bd18cfa 0x2f562a68ae297a7) (w 0x2f044358a9f104d 0x2f0620c85ae953f 0x2d8a198c3310c81 0x60427e4bd78c5a)))))) (q (q (q (q (q (w 0x14941ca854297b3 0xf741b24bdb8a42 0x10ba5eec5bd12f6 0x22fc4d74bdf8992) (w 0x9340a682d8935f 0x2ef60988bbc97c3 0x6ec0da8be38c82 0x1d6c1978be10666)) (q (w 0xcbe33c86a90d26 0x246a199c0f7178d 0x278427e491b93c2 0x278627089e0978f) (w 0x17742e74be589fa 0x1cec0d885dd8b96 0x2f9e32086470d86 0x6740d885d70b95))) (q (q (w 0x115c4eb46ff8dfe 0x21c040864293af 0x16b41cc854097d3 0x1506115822f0b5e) (w 0x2f725f5c58b0b79 0x10a42df4bdd88ba 0x19940318a9497db 0x153c3ea4bef8ae2)) (q (w 0x16fc2cc8a6097e3 0x10cc58645998b7a 0x1f522ccc59914c3 0x952586c289050e) (w 0x1a32592cb250442 0x290c2c4468d8872 0x2fce1e685889487 0x23ba5fac3b107f9)))) (q (q (q (w 0x7ac2b148ef8a62 0x2f6a5fbc501140e 0x2fee3238bf98e22 0x15825fecbe914b9) (w 0x10bc5f242eb85d6 0xe9c08d44dd89ba 0x300617887a897ff 0x1aba601c07d0149)) (q (w 0x84c4694c0584d6 0x28ee51d82d491a7 0x198631f86610269 0x153c40e4c07818e) (w 0xd4423c4c0994d2 0x96c01b4c0b869a 0x97c03b81b30486 0x303e1e8861a981b))) (q (q (w 0xbb413ac2750695 0x40449b85069823 0xd063588340926f 0x270a358c09b08bd) (w 0xba43204c1386da 0x20c0448660982b 0x2d9e10a8b66982f 0x29260cc09d04b9)) (q (w 0x123444e4c1b80ee 0x307627b84f50832 0x16fa4c2c8d71309 0x307e216854f0512) (w 0x3086106827d04b1 0x1e3a611c06f06c9 0x55a404c9c71012 0x309e07a8c25811a))))) (q (q (q (q (w 0x1e0a3ccc00d0f31 0x6f449e4c2980f6 0xa1c144874a927b 0x30b620588de9857) (w 0x30be3c282f10edd 0x2946033856714a1 0x1196067846501d9 0x30c63de833f113d)) (q (w 0x30ce57f86bb11f5 0x2ca61ac63710b9 0x108625a842100de 0xc7a1bbc39306ed) (w 0x4ec5d44c37841e 0x30e647d8c309753 0x46261dcb5d0639 0x272444c4c3d81d2))) (q (q (w 0x28f61808a3c9393 0x1d9a347c68f0499 0x3a408e4c3f8652 0x18c413687629883) (w 0x4ec09b89289887 0x22d645a82d8988b 0x1d9a623c40b0ead 0x1492624c17502f2)) (q (w 0x15d442b4c4b86da 0x30043df4c4d90aa 0x269e4d3880e9803 0x313e53482f116a5) (w 0x34004800f0de1 0x314e0ba87ae98a3 0x1f9444188451255 0x1936220864c98ab)))) (q (q (q (w 0x1e6262bc5750e51 0x6f459c4c598462 0x20cc5b1883498b7 0x80444b4c5d905e) (w 0x1fc3bb4c5f9066 0x318e0af87b298c3 0x31963b8812b0ecd 0x2242628c88518a1)) (q (w 0x127442c4c6786da 0x12743b24c698f26 0x13dc634840d0f0a 0x123c435449d89ea) (w 0x102c45c4c6b8f46 0x13c427a84f718d2 0x5b40b4876498db 0x31be626885a82d3))) (q (q (w 0x86a638c3c114dd 0x11842f5421b8b16 0x31d64fa889e98e7 0x31de41b82011135) (w 0x104420a84970d95 0x17dc2f88868892f 0x31d663a889c98f3 0xf6a4cec8d71339)) (q (w 0x4e437e4c7b8a92 0x225c5af8aba98fb 0x320620c899698ff 0x2272641c5750e9d) (w 0x1ef25e0c7851782 0x2192642c7670832 0x123c3d84b239646 0x8ec1f0448f8f12))))))) (q (q (q (q (q (q (w 0xb1616284648477 0x2c1a15ac18b0569 0x13ac56043e186ba 0x103e31a840e88cb) (w 0x23ea560c4ef171d 0x139c50248fb8c6a 0x2c063168b00940b 0x2d324bbcb4112ed)) (q (w 0x6ac5334b078a16 0x1b960c686e494cf 0x1612566c4ed1599 0xd6c5ea45858a1a) (w 0x12ce0bd84b2969b 0x2e4a275c4eb184d 0x14345214b8f82d6 0x232e31788ca9487))) (q (q (w 0x2352274c4e90f19 0x66c2a044e789ce 0xa460c782908337 0x30ca2a0c1ad0b31) (w 0x13bc56145998c6e 0x13962728c1c8f1b 0x2c9a46ac4c5063d 0x18bc5024ac386ba)) (q (w 0x2c9e3188c04940b 0x1d5a3b1c6310ec5 0x2d045ee47578c4e 0x150614385409727) (w 0x22425eac40d08c9 0x26425eec89d18fe 0x8d43cc445b88b6 0x30760d789da980b)))) (q (q (q (w 0x87a613c5d115dd 0x15d44394c338462 0x321e36e846498ff 0x1d9a16dc2db0635) (w 0x5964ff815d02ca 0x65a4ffcc0b1075 0x12344144c0b854e 0xc33b4827904e)) (q (w 0xd661ac89768cef 0x1de2023cbc9008d 0x21aa4bbcc4918c6 0x2e025e4c879091a) (w 0x31445ac86070a62 0x11a62ea84689893 0xeda631c6d306e9 0xffa644c6730daa))) (q (q (w 0x2bf22b6c56d04a2 0x12345bc4c8b9466 0x21d2646c7d516a6 0x323e44e8867091a) (w 0x2392648c8271069 0x26fa649c3670366 0x8343cc4c958366 0x22642ba8bc0992f)) (q (w 0x23025e0c89d1142 0x9b41234c9985f6 0x3276202876a9937 0x181a64fc5f7191d) (w 0xce42988749175e 0x1f4c41d886316ae 0x235c39f85f71792 0x126c24a848d09e2))))) (q (q (q (q (w 0x13c62788a5b193e 0x12343a4c5f7153d 0xc7c1078c3a94b7 0x25061bc8940975f) (w 0xc7410c820f16dd 0x652278c4f1063e 0x2dbe18f831d054e 0x50459044f189e2)) (q (w 0x27dc24684f10286 0x50437844f182de 0x296c4fb4c3b8286 0x13c60b784f114b7) (w 0x327e070817b0231 0xc8a10bc2171741 0x2c825d0c215054e 0x462590c9f7091a))) (q (q (w 0x2aba08ec11d0756 0x27ec2af80930762 0x15d4623850110b2 0x28c45e0889900d6) (w 0xcfc39381eb0f7e 0x224c45088d7140e 0x29021d5c89d04da 0x14042af85dd0af2)) (q (w 0xa3c0fd82191132 0x23ec18e831f0566 0x281c35a81eb1366 0x76444387e911ae) (w 0x22241d58617175e 0x2dbc44e88071126 0x201e19588a08757 0x20d419484d90f7d)))) (q (q (q (w 0x290641a88071463 0x21621d5c4f10756 0x200c1d54aaf95fe 0x26c5aa4baf96de) (w 0x2d5627883ab1112 0x2f0646b86f315fd 0x235c3798b55155d 0x26fa5aac4f1113a)) (q (w 0x2c4c20088991926 0x139420287850132 0x224c46b86f311ba 0x2ebc4348b550756) (w 0x2f0442c43ab89e2 0x17dc278889d0756 0x1efa272c1430757 0x20d409e8b558652))) (q (q (w 0x13961d584f109ca 0x13c427281410df9 0x2d5441a4baf8756 0x1bf45d7813916ab) (w 0x5bc1d584f109ca 0x63c0c885ce8757 0xdae033836a89cb 0x13c65d0821515e1)) (q (w 0x86a13ac2f904e9 0x71c12a4af194ce 0x2c50a4ba18506 0x2dba5d7c067142b) (w 0x2ebc18f4bc19006 0x2dbe52d85f716de 0x2c82623c3c507f5 0x2c865b781410286)))))) (q (q (q (q (q (w 0x18ea45dc8bb0df5 0x296a5b7c06500ba 0x13142b44a5b9642 0x5bc52d4b218b16) (w 0x324e216840094b7 0x2eea326c4450c99 0xe144e54bbb885a 0x141e08a2f14de)) (q (w 0x133c19f87b09943 0x1842768bd3125e 0x73c04e89be89db 0x2f4e2778850925f) (w 0x1e4a651c4ef10a5 0x236455d4ca582ce 0x32a62778856994f 0x96c12e81f1192d))) (q (q (w 0x32ae2fb84ec992f 0x216a59bcb370f55 0x257459b4cad89de 0x2cde153831c92bb) (w 0x27ec3ac874d15f9 0x11423acc5010aea 0x1141d744518992 0x32be277885495fb)) (q (w 0x14044c0872d0e05 0xe2a381c88115ba 0x1cf232cc6590a26 0x16e2396c7e70a26) (w 0x209239ec5130a2a 0x13bc3ba498189de 0x32ac277880e9963 0x326a659c2f109df)))) (q (q (q (w 0x1c0c4444cb5837a 0x25cc43e8885111a 0x1c0e2f98061090a 0x20844be87591031) (w 0x1d66655881d1036 0x259a50ac3c31429 0x32ce6598cb78bde 0x186c2b9891f0b79)) (q (w 0x1d1c3a086bd128e 0x1884360852f0c0e 0xeca48fccad17a6 0x328c48f8ca9152e) (w 0x32b431085d30be6 0x13f40ad8caf099a 0x1842658bd3093e 0x186a48fccb3196e))) (q (q (w 0x16e412f85730eaa 0x56c3aac6210b7e 0x1d1c07787fc952f 0x14bc1d086070906) (w 0x13bc31081bd152e 0x260254bc06109fa 0xb544e2828f11d6 0x120c3a380ef0d52)) (q (w 0x1d5429783a10c0e 0x13bc3108a9712b6 0x174c03084fd02b6 0x181c29787548743) (w 0x15cc30d8753117e 0x18841d084c10ad2 0x13f40ad84c906ca 0x174c2658bd3093e))))) (q (q (q (q (w 0xe8603084cd195a 0x1cca24fccb509dd 0x8544c089c5029e 0x15ac0fd849f12b6) (w 0x19444a3861b0ae6 0x1d1c3a086930d52 0xe8465485310c0e 0x174c0cc85f31946)) (q (w 0x133465684ef0c42 0x32dc0308cb3123e 0xe8639e89e4829f 0x278c4ac82f5102d) (w 0x18425484a508fa 0x4144f1449f9956 0xa417882fb0f92 0x100426083c30906))) (q (q (w 0xd9465583790afe 0x18426484cb0e7a 0xbc42fd87588c37 0xd941bc83fb0762) (w 0x133451a85f30992 0x1d060cc80610996 0x6bc0d481ad189d 0x17ec24f861b0e82)) (q (w 0x53c03084c91956 0x12944448364893f 0x4144e344a5894e 0xf0c24180290dfa) (w 0xde41fd84010982 0x17bc40f888906ca 0x132c655849f094a 0x127e0a780610992)))) (q (q (q (w 0x28d423e870307f5 0x129c1d085f31396 0x53c03084cb099a 0x11f618f895c8743) (w 0x2bc2de8359046a 0x18426784cd0306 0x12944cd8aac894b 0x13142f985ef09fa)) (q (w 0x13344f4838b0aa2 0x130424184010052 0x15fc1e183a106f2 0x1324265873d06ca) (w 0xeca252c14f00c2 0x22244408c49134a 0x6a40d68885111a 0x87c23e44a7835e))) (q (q (w 0x2b41d78553034a 0x13f426781830132 0x188426684a706ca 0x131403084c90996) (w 0x2b61fd83c30802 0x45c0cf8553075d 0xa405684831336 0x13041e184010906)) (q (w 0x13241b2837907f6 0x127c0cc8a35094e 0x17cc2528621099a 0xe840a784fd0bde) (w 0x1d1a056c0610996 0x59417a8607118a 0xf1c2418b8913c6 0x32bc511856b0982)))))))) (q (q (q (q (q (q (q (w 0x14c439485730aea 0x17cc4b38ca30ba6 0xe7465881990bde 0x10bc1b284311952) (w 0x18845e984ef195a 0x133c26484cb099a 0x18405684fb080a 0x22042988c56822f)) (q (w 0x22344448add10fa 0x17cc51a8969110a 0x45c21481990bde 0x101403084cb099a) (w 0xff2030c4ed015a 0x6f448640ad8982 0x53e149890c822f 0x45e40e81171121))) (q (q (w 0x16fc1d781f30089 0x2e411b8072808b 0x45c40241658166 0x1ea419a880a822f) (w 0x8de2ba85608333 0xbd63d8833f10d5 0x235a1d0c385145d 0x5843b343c780c2)) (q (w 0x1f43c3447d82d6 0x5a45bf8796893f 0x12960b7884c82d3 0x1e5a253c16f10e5) (w 0x59c3c444ed82ce 0x1840de868e89df 0x13be0b084ee89f7 0x103a2a8cc7f10e9)))) (q (q (q (w 0x10dc5ec440f8a62 0x5bc0b087b28aa7 0x384082811a8c37 0x1a3e2c58a4e8c43) (w 0x2282381c1b30069 0x13ea394c62b0c62 0x6f43b74741811a 0x69463d47538efe)) (q (w 0x1d660e98a728eab 0x157a402c4a909f9 0x231642d8855189a 0x2b3a2a8c55110f1) (w 0x97c56d48d78c56 0x22440de881c91d7 0x22443a0881c923f 0x23ae475834a8e83))) (q (q (w 0x21da4accc531099 0x5bc409495b82de 0x26064a589da92cf 0x39246cc8d910b1) (w 0x1840a940e580c2 0x55e030815682a7 0x13d2239c06108e5 0x1840aa44f580c2)) (q (w 0x566030815882ab 0x11da27bc06109ed 0x18423c447780c2 0x11d6030847488f3) (w 0xfb2485c0611215 0x1841f743ed80c2 0xfae03083ea87df 0x19ba1f8c06107e1))))) (q (q (q (q (w 0x18447f466f80c2 0x22f603088bc91ff 0x27da4d2c06113f1 0x1844fa49c780c2) (w 0x1afe03086be93c7 0x19e246dc06111b5 0x1843ae467980c2 0x27d60308a068ebb)) (q (w 0x188a47ec06111f9 0x1843ad462380c2 0x27de0308a208eb7 0x237a01bc061006d) (w 0x18447248df80c2 0x22b603088ac91cb 0x5da465c0611195 0x18446e417780c2))) (q (q (w 0x239e03088e691bb 0x1a424fcc06114c9 0x1843a7469180c2 0x1d8e03087628e9f) (w 0x28aa503c06116f5 0x1843ab4a2180c2 0xcbe030832e8eaf 0x2a9a515c06117ed)) (q (w 0x18449e4a6580c2 0x29ce0308c0c927b 0x127254bc061171d 0x184636449d80c2) (w 0x2ab60308c42954f 0x320a567c06118e9 0x1844ce4add80c2 0x27fe03089fe933b)))) (q (q (q (w 0x261252dc06114b5 0x1841d5498580c2 0x2dee0308c2c8757 0x23ba27cc06109f1) (w 0x18461248ef80c2 0x65c014825c80c3 0x23fa5bfc2a705be 0x1bbc23b48ff837a)) (q (w 0x2f4e315886a971f 0x22525ecc62b1041 0x18ac4464bf78c56 0x3036315885a911b) (w 0x11e249ac93508f1 0xe3c57e4c2586da 0xb401183ae871f 0x2bf647981568047))) (q (q (w 0x1852616c02b03ad 0x2f3c12c436f86de 0x23fc4314bcf84aa 0x1ec3bb48ff9022) (w 0x312610687d49887 0x2332626c07d02ad 0x100235dc34b0d76 0x2e4c27e4c538126)) (q (w 0x104437984f698af 0x25464a883ee98db 0x91a63ac12b02a9 0x77454c4c7b83ba) (w 0x9240608053003a 0x1a4c0ab81550496 0x229254cc2b311e6 0x2c1a452c2010656)))))) (q (q (q (q (q (w 0x31ec5d14b0783d2 0x1af454c834a9747 0x43c05f81529533 0x298405940bf81e2) (w 0x233a078c11301d6 0x18bc24688fd0dee 0x31fe20480ba8227 0x23cc33c4c838236)) (q (w 0x1d6a0acc1591947 0xe7c4f44ca98402 0x76c5074cab8746 0x73c47a4cad8696) (w 0x32c60e78c18995f 0x32ce60c809b032d 0x64a579c14115e5 0x10e44ed4cb78282))) (q (q (w 0x32ee09589369973 0xfaa65ec29b126d 0x140444c4cbf880a 0x223427987289983) (w 0x31cc1b744f39246 0x292a639c1a703e2 0x2c4c2b880af04a2 0x1b046398a4b8782)) (q (w 0x272c214891517da 0x235c279888d0bda 0x223458f89230e52 0x2456491872911ae) (w 0x27b2315c62b106d 0xdba4e6c00b139a 0x1ba418189b30b9a 0xdb421f84790306)))) (q (q (q (w 0x245460685ed17ee 0x17c45ec81010a9a 0x1ca446b888d13ce 0x2f4c49184f309fa) (w 0x1ab432785068307 0x60c2638125062a 0x30144e68a6f0cae 0x272c0ad857103f6)) (q (w 0x31cc55e84c90bda 0x2f4c27e854d169a 0x17c45ec862b0536 0x13cc491888d13ce) (w 0xeba0c1c72911ae 0xc560eb8025150e 0x56c01b81bd1581 0x248c2f68bf709fa))) (q (q (w 0x173612f872909e6 0x97447a85670305 0x2f6408083150b9a 0x2af45a685f118e6) (w 0x30345e989e70a9a 0x248c44685ed122a 0x133c39488d709e6 0x2c7c36041839246)) (q (w 0x1ca446b8923111a 0x8c05780a08acf 0x279c332854d169a 0x17b44e585670306) (w 0x1ca446b888d09fa 0x2f7c48a84f31246 0x286491888d11ae 0x2be006800916a1))))) (q (q (q (q (w 0x60e03e89511899 0x28639485ef0141 0xffc05a805b0475 0x13ce31b8b7880b7) (w 0x159e31b863510e9 0x21c443982671025 0x99e31b886d107a 0x6bc0d481ad09e5)) (q (w 0x18ae30f80a08b9b 0x17bc32bc4cd12ad 0x195c05046658142 0x287c00285548caf) (w 0x18dc4384555843e 0xc1418187988d5b 0x1cf421485cc8e53 0x235e31b8872911b))) (q (q (w 0x245631b8cbd1025 0x17c41338b6b1241 0x16fa133c2e70bf6 0x1ab2491c54f03e2) (w 0x248446b8201156e 0x273631b881292a3 0x159a4f6c29b1065 0x2a1e0508a6f899a)) (q (w 0x248e2a789230c29 0x2ade48386a302ad 0x2b065c583030c29 0x1a258fc02307a5) (w 0xf0c500836b0136 0x24744e287a880d3 0x55c48a86690256 0x241c35180771242)))) (q (q (q (w 0x30d42f888af14fa 0x68c30a830305ce 0x1d42df828b00d2 0x13cc33284d909aa) (w 0x2c742cb861d1246 0x109432b854d163e 0x223405084cd13b6 0x268c4df436b950e)) (q (w 0x1a41b584c507f2 0xc541458303008a 0x1d4491861509e6 0x18742c585bf163e) (w 0x2c74212854d0b2e 0x13344ed84d509b2 0x17c42f68a87111a 0x159a022c0a10cae))) (q (q (w 0x282034cb97096e 0x23cc55b4075899a 0x1ab4280855d0e36 0xec403b85730bda) (w 0xd6c47689e911ae 0x12f4332839f06ba 0x16e403a89570be2 0x1141d480690746)) (q (w 0xd741cf8069188e 0x276a022c04506b6 0x29bc0508045111a 0x9c20040458142) (w 0x10b4215856680d3 0x1554133436b808a 0x18741428615006e 0x15042f685bf1222))))))) (q (q (q (q (q (q (w 0x276c268854d163a 0x255c1b580450142 0x17bc2b385a10b9a 0xc6449043a392ae) (w 0x25c50f81a30e2a 0x314c1d884c500ee 0x235c1cf8c4711da 0x15cc2ca858b06ca)) (q (w 0x13cc12f85cd0142 0x255c60f845d0a82 0xe8c5c98285006e 0x1162b3804506d6) (w 0xe8c022860f0b71 0x13341b589570ace 0x18dc42640458142 0x1c742c44319808a))) (q (q (w 0xe8e31b886c86d7 0x1c144828c1315d9 0x254438d87170d26 0x159c1448283006e) (w 0x1ab4280830b0632 0x19c225bc25f11ae 0x62c0ef870b03fe 0x147c2928a130abe)) (q (w 0x11dc37688e30c92 0x12dc27982ab0d46 0x159c2d085fb0be2 0x12f446b85010746) (w 0x30d418c86ad06da 0x12141c889570956 0x25ec55e85730b2e 0x159c4ab80a113b6)))) (q (q (q (w 0xf5453841df8b9a 0x2840ef86550b16 0x18aa0efc5cd0ace 0x162c48881ff8c26) (w 0xf562b389570142 0x159c4ab81ff0b71 0xc6c14785dc83ff 0x157c38581fb0d9a)) (q (w 0x238c32489b31426 0x1a8c23b86ed0dd2 0x17ec24286170556 0xdb41d185670b42) (w 0x17c41c88319186a 0x235c4ab85010142 0x12ae5d7821e8747 0xe8c27980d90506))) (q (q (w 0x12d42cb85730be2 0x2842b385950942 0x276c4bd85cd12ae 0x77c49083d503fe) (w 0x17342b380a10d5a 0x1de20efc9570bda 0x10240ef41ff8c6e 0x60a03ac0750b9a)) (q (w 0x18742dc41838202 0x77e2ef860d085e 0x29841d1c54d0b7d 0x7fc14284d113b6) (w 0x1734046807d006e 0x195c54380a1099a 0x99c255821c87ab 0x13cc5c586150bde))))) (q (q (q (q (w 0xa1c14480370bda 0x16fc48885a1050a 0x135426883650a9a 0x2a1c32b84cd0b9a) (w 0x293210ec0a100ea 0x7cc30a83af0c3a 0x15342df828b1326 0x173426a84d106ca)) (q (w 0x1d45438657099a 0x2af2133c21d0142 0xd9413384a18b2e 0x195c2e684d509a2) (w 0x99e05084cd150e 0x199c12e81eb0ff5 0x14041c78ab70046 0x17b418a86ad0bde))) (q (q (w 0x13cc2b98ac10be2 0x99c141827f157a 0x244446b85bf043a 0xd942a683d5008a) (w 0x2a1c2e684d509a2 0x284266865700ea 0x30d41b681828047 0x17b42f789cd0d5a)) (q (w 0x10e40ff86570be2 0x186c1b28023080a 0x135426c84d10b9a 0x8e0508a87099a) (w 0x28401184cd0631 0x1161e389d88047 0x202a03ac07b02a9 0x2865ca882f127a)))) (q (q (q (w 0x276a0c1c0230cdd 0x1cf44ed41ff963a 0x18541738044843b 0x8c26c861d0c36) (w 0x15342df825f099a 0x7fe39e81ff043a 0x10b4483840511b9 0x276a10ec0230852)) (q (w 0x10a4212821d10de 0x1eca133c1ff043b 0xc6641483158652 0xb9c20287d90089) (w 0x21344ac861511ba 0x8c4ed84cd0a9a 0xe3e26c826710a2 0x256430e86e311b9))) (q (q (w 0xe3c0ef860d109a 0x99c011885109b2 0x3cc0b3893083bf 0xf561478a16871f) (w 0x10962d883c70e4d 0x188c022872b1211 0x12de37784788957 0x27da25ec02311f9)) (q (w 0x5843d744f38202 0x155613680448a83 0x158a2b3c67b13e9 0x188a2e6c18d0322) (w 0x16f22efc3ed0dba 0x1c445c8460d885a 0x2d5c50789e30c0e 0x8c3e9885f10d6)))))) (q (q (q (q (q (w 0x184e43089e68c1f 0x2e9230ecc4302a9 0x28fa315c9171752 0x41c48c46579586) (w 0x4fc54f403b8076 0x219c58680ba8ccb 0xccc17686408ce3 0x1ab655688668cf7)) (q (w 0x1b2a366c8610965 0x126c24a85d3181e 0xd0432384f509ee 0x251c37982af0456) (w 0x269445e86671162 0xc14077886902ae 0x217c091811b05ce 0x20445e2883b0fa6))) (q (q (w 0x8c0ec81450616 0x1ab2333c077153e 0x1fe443486ad94c2 0x24418281f10176) (w 0x42c0cf812100d6 0x3ac4088bc510c2 0x217401f866701c2 0x308a048c17b0d9a)) (q (w 0x21a435680bb075e 0x48418281f103ee 0x254014802d0ff2 0x218433380eb0122) (w 0x21740bd8811178a 0x13d2048c03f0d9a 0x16fa333ca990df6 0x3ac25f46ad8a92)))) (q (q (q (w 0xea60fb83a90232 0x10ce03784330175 0x182c0778afd0e8d 0x10242df852f0752) (w 0x10cc25a8869127e 0x1b340bd8bc510c2 0x121403b8023007e 0x2f1427c43a98122)) (q (w 0x1bc25a8869127e 0x8c366885d10c2 0xea44338091090a 0xfc0bd886118fe) (w 0x199c3fc43a98122 0x12141d4825f0502 0x1f4c42f80770122 0x1b3442e8bc51076))) (q (q (w 0x24fc27c40918046 0x2cc03784b510d2 0x2f1443088cd080a 0xfc366885d02f6) (w 0x212a1d4c0910046 0x23ec046893f0842 0xea437d86bd1532 0x218441d87d310be)) (q (w 0x8c01f817b178a 0xa043fc825f0122 0x10865698a9e8753 0xea4219c12301c2) (w 0xfc0d3817b03e2 0xb9c21943a98cca 0x7e2219cbc511f6 0xe740e48035022a))))) (q (q (q (q (w 0x3841b2819f074a 0x13e4434411581d6 0x45409182e7060a 0x2f144308433006e) (w 0x1bec35e8023034e 0x1bc204840511a2 0xea405c80b100d6 0x1b3442e817b10c2)) (q (w 0x2c60488665007e 0xda08ac8610811 0x7b40778061192e 0x23cc08a81230236) (w 0x2344075884b0df6 0x2e42028a61085a 0x21840588867161a 0x1b3442e817b178a))) (q (q (w 0x24454f803f034e 0x134157860280c3 0x55c16a82d70032 0x13a437d88f30d52) (w 0x2c61a5822b09ee 0xb5c00c804d180d 0x1a840ab815305aa 0x101405886b51162)) (q (w 0xb9c0f880ef0172 0x1f4c42f81230236 0xc2c4088bc51076 0x1b3442e817b028a) (w 0x2a7c011803f03b2 0x18603084850122 0x38433281a70841 0x12144e3406180c2)))) (q (q (q (w 0x2a7c5e289a3165e 0x1b3442e831d0552 0x1c54f817b0046 0x3122048c6650072) (w 0x244469831f0c56 0x24654f80610cca 0x245a058c2e70b31 0x1b40a480e1186e)) (q (w 0x4560bd8665153e 0x102427a88bb0171 0x1ac31540b9890a 0x19943ea80e90292) (w 0x45454f806102f6 0x1b44d187d4822b 0x1840bd86650292 0x24fc05c41c9953e))) (q (q (w 0x21a431781c9165e 0xf7c03687d51666 0x21745e288610292 0x5ec366866500c2) (w 0x212a0e4c1150072 0x3c4478886709ce 0x3a43ea806d0166 0x218407781c901d6)) (q (w 0x1fe4030885d178a 0xe40bd86cd0122 0x2c442540f1822a 0x2984478812110ce) (w 0x1f5403680b30812 0x2f1443080eb01d2 0x18bc05c40b182f6 0xf7c17384b510d2)))))))))) (q (q (q (q (w 0x2c40a481190236 0x218408a803901e2 0x1fe4030885d178a 0x5ec36680910cca) (w 0x9ec0de860e8123 0x1b2434b86170822 0x76c0ce86730682 0x12541a582d70456)) (q (w 0x24fc27a84f70936 0xaac599802310d2 0xf7c03680ab0faa 0x247435a86f30292) (w 0x19a445880e1117e 0xa40ab8ba90216 0x20ec3e9885f01de 0xc2c40880a3178a))) (q (q (w 0x1b3442e817b028a 0x24403b8a9f00c2 0x7942e983408053 0x22fc1a5860b0456) (w 0x39437d86f50d7a 0xb9c434802309ea 0x4641558b33090a 0x1b405587d50236)) (q (w 0x1f4c42f814907be 0x5ec0a2830b178a 0x2a7c03086cd10ba 0x19c2014c0290122) (w 0x219a055c4050816 0x97c13680bb14c2 0x2ac27b86fb1532 0x25404b87f91096)))) (q (q (q (w 0x20ec3e9885f0072 0x2ae03b8bc510c2 0x2ac48b805f15a9 0x3a43ea806d0046) (w 0x199401480eb01c2 0x1b3442e80610122 0x3b2014ca9f02f6 0xa43ca406188c6)) (q (w 0x2ae01683888123 0x952058c6490c45 0xe3a05cc259185a 0xf1c37940bb84da) (w 0xcec19b867a81db 0x3c613689f7008a 0x9b43198bc50089 0xf0445789da8217))) (q (q (w 0x49c4d6411590c2 0x4544328a6501e2 0x1f4c42f833f10d6 0x6f41368bc51076) (w 0x1ec408582ed05d2 0x6f405d87950052 0x310c31980771022 0x23442580870102)) (w 0xf18ff2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,129),(20,7896026205001801146454),(27,1425454),(29,6752269527285920596103),(34,70372502667296),(35,8892123369431062618246),(43,30225912763214154577567784),(44,6494024117452704669832),(45,586846450401634976841080094856),(48,98966516703378),(52,936862531477119111),(58,1288055334098911249),(71,1582191371073917348503010435743750),(72,7896026205001263792152),(80,6125867125761287662362824324538382),(82,1288077325875019790),(85,963883583378350223),(86,950373884477620366),(87,8412526041763293757582),(88,2973824),(92,8486322025807343861928),(93,4722875419867262271513),(95,86448526675474819022266387),(102,534854176828936409132123234440),(106,98416425255046),(108,102816552485034),(109,14161502355),(111,64383048328715367900954771),(114,38690090862204860297052192),(118,2891904),(120,529893349358911124324450222095),(137,66526963753040),(139,767595368392434672892147269682),(142,455612715245090992391564951686),(167,1396182408629755942),(168,788221204657979531),(169,157232310468630),(170,157232310468622),(171,157232310435854),(172,70370489188366),(178,515044717463179285298995609736),(180,123155504037921),(187,53330005327897),(193,2147663886),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,837769596719046710),(205,111234457636805685535359021),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(216,194620672491619),(225,10847144907794660253702),(226,10847144912192706764806),(232,614091105974070521880817033383),(234,1035927981531660455),(235,1035927981128999046),(239,1139547611097399374),(245,3416427),(255,9335174030109896736975),(259,163425616307353245215308726278),(260,10994736874783114616842),(261,10994736881380184383498),(267,129207784300683),(269,76473450479738993033724076),(270,139104395862223),(271,1053937981860438154),(272,1053944578930204810),(283,13356005721448724906026),(285,130302598029450),(297,792729753094307879),(299,792729752825872427),(307,1139547611097399503),(314,11806492734449621663761),(328,2028404386284037923462673126735878),(332,11437247068317056942099),(336,11289668611578937106450),(340,100067639189650),(346,1819518574713471015),(351,134702389682322),(353,9335169525961721323692),(354,134700644655253),(365,102816753836202),(373,109415461452963107158966287),(378,138552827674710),(394,123155772080187),(396,123157785837664),(407,21270183481367067735327128900281384994),(408,117269494117174739858636829),(409,14351864157160289263626),(416,307039355028321197827222159388),(427,125358889853128),(428,623996742093032377854448730280),(437,14315231909132372639788),(439,616567892931504986278508372152),(442,12027664488512367419398),(443,12027736552154121953286),(453,9298244509318241714379),(454,1035947225669755014),(464,1058472919917772935),(465,1121528812326690992),(469,74962256289190918019350625),(473,1711436585998622827),(475,1486230763086635018),(476,1486246156249423882),(479,132506923409578),(482,1085492868750647503),(483,3383424),(489,1085481323139809415),(490,1396214296614469687),(491,129207784546474),(492,1026935627563204762),(493,9298244509318241452204),(496,9298244509318174744777),(501,1504246261309063238),(502,1504246261309063182),(503,1504246261309030414),(504,1504245711217672206),(516,15302598865),(519,13577348635934461648913),(526,1035951623716331725),(529,1026944424327389391),(530,576522881690370096),(535,1085492869623087313),(536,1026944424327389329),(542,72846488503903778604712080),(547,1522263958689046546),(552,123709421150354),(557,8634040110076361064586),(559,96218677321870),(562,12322888959833724805134),(564,2454461270237363581950908420382726),(567,623997044324487280414646984908),(569,1540279456911474758),(570,1540279456911474710),(571,1540279456911376406),(572,1540278906820018198),(574,10470162465),(580,122408203798455938494070850),(583,7895909108658951888924),(587,1010193227901060130431339872281),(590,871584748658467005222938746912),(591,1134986279256711183),(592,9335174030109359808685),(593,1026940026482163865),(594,123159127375905),(595,128657893703713),(597,38690090848689662831493152),(600,1085463728604979342),(601,1026944420635943057),(602,1121521666105114777),(603,1932092074401251350),(606,428),(617,15302459549),(622,9187564041576979366045),(623,139103523578056),(626,24830951459),(629,10551929466763308433433),(630,123155503644705),(631,10470228001),(632,71031291808897980798419078),(633,576508584750481434),(634,1585337444088872992),(635,1585337444088807456),(636,38690090848694061414940704),(637,4722830383870988599310),(641,1917155),(642,13872496542763753201752),(643,1288077325875019802),(660,128106460790951),(671,13282160193960348811304),(672,113260167282721),(673,13282196226605859799080),(680,9298240005718076661856),(681,1013428676904296593),(682,576522878468874272),(683,1117024664621220008),(691,70376529477682),(694,584378731421040985658298343599),(695,1013428677307007121),(703,1085485721589465289),(706,277331515939561726010775109666),(707,2515288693821595256373964144181282),(708,13429788193594314162220),(711,1085496717980573866),(713,1139539913509134509),(717,1080994218401956012),(718,138554371817644),(719,9298240006267967209642),(742,199018785882147),(750,112443752373287389384572978),(751,576504738070741006),(755,138555110105300),(756,136355885252788),(757,138554908508340),(774,1085497266461343889),(777,123709421060182),(781,15033663521),(782,86446091957475162175307802),(784,65289927079803932852248712),(785,3473536),(789,64684431246904081698046038),(796,14351864145614343323654),(797,8486466158039661658246),(798,14499438098204019736582),(799,14647012050793696149510),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,3481963),(805,1896046233139953702),(806,2028456387020017684960776139390982),(807,3514655),(808,3547451),(809,113813212414094),(810,9335137998015148269772),(811,8892357587948841181337),(812,623996742093032377856596467912),(813,3481873),(814,3514641),(815,3514649),(816,163425615864559321056148537350),(817,3318043),(822,1117015865104793657),(823,70370891841550),(826,14794739135668052885538),(827,1338782651207984607975840436797446),(828,3539072),(830,3186983),(832,3186987),(834,12550815901),(836,65977879126102),(837,113812742299790),(838,1085497268072161425),(839,1139543212648112304),(840,24181431311148993462222862),(841,3547439),(842,2271877479334687806636249575604240),(844,3186995),(847,3350835),(848,3383607),(849,117659959230487),(850,1630433364417462346),(851,8633913996085943459883),(852,3547447),(854,1085494517749383337),(855,11806492734450561318944),(856,932341341543014539),(857,1035908187906162790),(861,38689205292379184675815456),(862,3547457),(863,576491542320398358),(864,9298244509318241878224),(865,3187043),(866,14647165200672710262850),(867,12064621012759039246370),(868,14942313105852063088706),(869,15052993570294320398402),(872,3318087),(875,3318091),(877,3383631),(878,3481935),(879,3514703),(880,3285329),(882,247605539200129040543652315146),(883,3318099),(885,3449175),(887,3514711),(888,1080944184179867760),(891,3514721),(892,3285353),(894,1116972981198831736),(895,67133518578305132504567109716080394274),(897,7305586271207541497895),(898,3449191),(899,13208413748962376736809),(902,1053941280395296874),(905,203421664428114),(908,136355885252787),(914,576509136654090295),(916,9187505471138766872729),(918,623996742093032377856596476104),(919,8892375592454631850127),(920,132505110683753),(921,1414162722278686746),(922,7261726632733512488302100442046562),(926,16175112400),(928,594280738806801738289658585130),(929,15532735037343984713784),(930,1040449725315760270),(932,12483747926),(933,1026919683100868776),(935,70377133736044),(936,2454431560583041301546289728946210),(937,8486322008206566809616),(938,9298244509318174343337),(939,563012083009585200),(940,1040428282691068039),(941,576493191252230170),(942,3440768),(943,1053937981860438171),(944,6510280729),(945,66524144861216),(949,936862535503691847),(950,1040445326933483655),(965,810742502202212376),(966,576504186167099414),(972,1026919682631098536),(993,13355924648406880313355),(994,18777373921608059924081185396179214370),(996,819735405792378934),(998,837749804301860922),(1000,927821796849270862),(1002,963869287847886934),(1007,1035945575999725773),(1009,31133049944370581350858766),(1011,9298244509318241714380),(1013,15200693644017212915800),(1015,1135006073687965820),(1016,1540279456911474743),(1017,9335169525961721282732),(1019,936862535436583047),(1022,1950089428668301334),(1023,7626800096939074717809861051875424),(1024,2150183023526277184971203076702218),(1025,102816082509963),(1026,1013428127618302105),(1027,138555109081147),(1028,136351656902713),(1043,8265105217604838694970),(1105,118211057508499),(1106,110016271317445334008168491),(1107,100949475365906288218857546),(1108,196819561537603),(1109,196819561537571),(1110,70376529608786),(1111,113813011112078),(1112,3383583),(1113,2629919),(1114,16624574905800796888285198),(1115,9150621011627119288416),(1116,9150666047626010296409),(1119,3449209),(1120,36574175471422334782791712),(1121,38690090862208706440200224),(1122,896344759624742151614636867626),(1123,3481903),(1124,1058448728716075162),(1125,36574286124865180886564896),(1126,12987084341976047943712),(1127,1585337444088873040),(1129,102816082534539),(1130,13624631466),(1132,1135043459364593742),(1133,576527280542253112),(1134,70375254392864),(1135,576514084523606048),(1136,8855473062466563088465),(1137,3481959),(1138,576519583088295974),(1139,544999334170386520),(1140,15200693644017212915768),(1141,96720965439677303217389600),(1143,4722911480553876881456),(1144,1026937277300465809),(1145,3547423),(1146,1058448728514674830),(1147,11142297321521979711530),(1148,12550619179),(1149,1441214006924009504),(1150,3506304),(1151,4665484102185996188910452897660942),(1152,131951865233467),(1153,114363101986887),(1154,11142315338119512449038),(1155,15033565217),(1157,124523824041332732282142752),(1158,1396182408629731366),(1159,12550750355),(1160,1139543212648366288),(1161,1139543212648317130),(1163,963850593868234838),(1165,75264524628598617919791264),(1166,3449143),(1167,8855473083357954695207),(1169,9187577559522083471529),(1170,123155839418464),(1171,1134987379708313724),(1172,1008886590141939808),(1173,2028448957264014187371642338213922),(1174,8634044613675988443274),(1175,70729798237272470224715911),(1177,199018786103370),(1178,1292580927314640918),(1179,3209985700644520198170),(1180,963870386218524806),(1181,114363102478471),(1182,4722830383871055749134),(1183,1117010367546572857),(1184,9335079440223802351815),(1185,1396148323769171990),(1186,9150593984536427307062),(1188,14315123807345938333762),(1189,2072805),(1190,1058448728581857446),(1191,9335079440223466766478),(1193,9187528005075795230806),(1194,136355549806721),(1197,136354475212833),(1198,16912957596),(1199,126456320720998),(1200,2535600816102142132265419658395682),(1201,138554169852010),(1202,13208413754460270542886),(1203,123157516566561),(1204,125359426773199),(1205,129206710821018),(1206,1053965465020031072),(1207,9335079440223466274955),(1208,131951059410991),(1209,8412728726839155613899),(1210,932347939015483531),(1211,123155772473377),(1212,1035930179346415643),(1213,132505715417264),(1214,1116992771535577142),(1215,1139543212648317098),(1216,2072776),(1217,1040445877024571527),(1218,576491541783379985),(1219,972895727079022663),(1220,3449203),(1221,968389381894357081),(1222,76171219020309195453202601),(1223,136351858475181),(1224,1053957775351300234),(1226,11142315338119445266446),(1227,13577366650333239574576),(1228,118211325395022),(1229,68916704763853643288092819),(1230,576527279736946744),(1231,113812742193233),(1232,1135037413930401964),(1233,102816753819802),(1235,1117005969499996217),(1236,125359426838728),(1237,2028404384168011861222355525255174),(1238,2170465435547780508135207559380998),(1239,15533207919153485086776),(1240,13872528070708245995576),(1241,3416435),(1242,8053899350),(1243,16710942806),(1244,1117021357562339383),(1245,936862533691826311),(1246,1666400589724663858),(1247,8633913992245169733770),(1248,15089733922307694616582),(1249,13208332681418425950255),(1250,1396148323836420118),(1251,70375254458400),(1252,9150639005139001606187),(1253,1884387),(1255,1058448728581857422),(1256,936862535503896711),(1257,1666385743700254775),(1258,2040035),(1259,2373289537630070031098943830769682),(1261,16980410568),(1262,968388282987135177),(1263,74962293209726508034818248),(1264,1121521666642092189),(1265,68727597629496),(1266,125359426838743),(1267,15302664392),(1268,129206576603334),(1269,1914056233065988110),(1270,1080966172666945587),(1271,819734300642893839),(1272,14094540954),(1273,1288077324331466777),(1274,3408000),(1275,70370891874326),(1276,1288059731944095769),(1277,13356005721448725102666),(1278,134702725243050),(1279,188030850195478),(1281,13577312604388730871887),(1282,12987052816778052313120),(1283,544988887132012576),(1284,1085491219147604103),(1285,1950088878576943126),(1286,8486466158589753508040),(1287,1842040973782482978),(1288,13208413754460270772294),(1289,7302553858654636807934968194465862),(1290,117661637238923),(1291,1396163716999209010),(1292,132506990280809),(1293,1288072926284955665),(1294,11806492698166207709209),(1296,66526963695648),(1297,1135039063265132746),(1298,9298240006267967471818),(1299,792729753094414482),(1300,14315123789751940145186),(1301,576519583088328746),(1302,2271889873848535090615370251567138),(1303,129206509420686),(1304,139104865435768),(1305,2535581007851665260734022372622370),(1306,9298240006267967496396),(1307,1288114711418036256),(1308,12550619187),(1309,11437823529620257071126),(1310,65288746528717261354746001),(1311,125359426699421),(1312,16644522104),(1313,307042983687456028022492430370),(1314,113652604392412726822567977),(1315,9298244509318174605513),(1316,122105197364106410166902818),(1317,71032730767543314557501601),(1318,132506990485703),(1319,132506990485680),(1320,130305953980587),(1321,1378133375638200343),(1322,1666395639304904723),(1323,132506923581645),(1324,13318999609771288756258),(1325,824232407678787681),(1326,14905419600110645796898),(1327,188022327394323),(1328,1085492868750647441),(1329,8892393620597372199057),(1330,576487143736950822),(1331,139104865886381),(1332,819754099772031030),(1333,8486479672687237652682),(1334,12550750365),(1337,3288653839),(1338,1085463728873414798),(1339,129205167055002),(1340,8892380109248801398926),(1341,1135039063265132751),(1342,13557522579),(1343,932356186829086859),(1344,8486322025257252274310),(1345,1026944424662507673),(1346,932341891634348177),(1348,1049465169229701254),(1349,9335092958169510043847),(1350,968388282986668167),(1351,1085481323207401670),(1352,9335169526511208620205),(1353,896344759033901351275193958474),(1354,1026934528051200142),(1355,576491541783298065),(1356,8782600301256811027701615930114062),(1357,788210208669253766),(1358,1396148323836420134),(1359,14362820694),(1360,2089335797133173826439968242941962),(1361,11031603344631304355874),(1362,1612416766616289318),(1363,871584749913088801013112774688),(1364,11806425144171730042905),(1365,29922832695026112912244742),(1366,544997681010171936),(1367,106394622638955428831830048),(1368,117661301424274),(1369,8486511180284925698087),(1370,9298244509316563935374),(1372,1049465171377447046),(1373,1666395640982986802),(1374,1121528814205796553),(1375,113259361722383),(1377,1085491218744606873),(1378,138553498763360),(1379,927843788289327131),(1380,1080966175620202523),(1381,1008892084880891931),(1382,3209985700644520198158),(1383,9298276037806114144312),(1384,12322934001327489499150),(1386,6899902037667010003090),(1387,842269349062525062),(1388,842269899086971035),(1389,102816149790890),(1390,576529479565713515),(1391,139104865845428),(1392,102816753819818),(1393,8892375604000980631728),(1394,4746529559774594979481672800354320),(1395,8634004066435935133834),(1396,842274847358926994),(1397,1035927977034801206),(1399,1139544862251368620),(1400,76473708761182573218447534),(1401,8634004070833780318346),(1402,1058470170803527855),(1403,1053969871657287846),(1404,792729753027223687),(1405,96768768532615),(1407,1585329197751590944),(1408,13577348635934797389872),(1409,13577348635934797389871),(1410,65289410570967669760229521),(1411,297137347494716231541116469282),(1412,139104932954293),(1413,139104597450987),(1414,8892294512816187121750),(1415,1117024664621359272),(1416,13355929156955920621615),(1417,129206576603278),(1418,1013423729169260689),(1419,1117024664621293736),(1420,1008923974476701785),(1421,1117015863091470423),(1424,1139543212648317083),(1425,8634085150470546735193),(1426,8633913992795529773222),(1427,11806461172968749006865),(1428,128104850071694),(1429,9298280541963685331113),(1430,8412728725739174199456),(1432,927841582420713487),(1434,1080994218401956011),(1435,102816619380883),(1436,1612347497450889254),(1437,1058471270650429582),(1438,59487841451501625295229686656497401895),(1439,96768767614991),(1440,16175112368),(1441,9298194954321929101383),(1442,14094123083),(1443,1135035757280157795),(1444,9298276032309361516649),(1445,936862535235526801),(1446,9187564041576979701936),(1447,9150639029324163661929),(1449,1116991675178483832),(1450,136351925371000),(1451,1135024761962668118),(1452,9298276004824792498293),(1453,9150427327158006366328),(1454,8412557571359201657000),(1455,1135039055613829232),(1456,13208413754460539248710),(1457,113643749955257346237980728),(1458,15089733908563463725062),(1459,8670811983992216232071),(1460,1053955572838252627),(1461,102816753828010),(1462,9335169525961721282737),(1463,8486466158036507517062),(1464,4192710258614144095408718211193115768867061794),(1465,8486430115490425069607),(1466,123705258901528),(1467,75264635327079107953885337),(1469,4722875442959758254112),(1470,70729023428980979902242951),(1471,56524034381555443589898378),(1472,1035926881885814886),(1473,9150620988537844391975),(1474,1396163716999208998),(1475,411077715929208769426107760378294489464838),(1476,968367938397724810),(1478,1008919572671488015),(1479,1932092624492609558),(1481,132505715474608),(1484,126454038577185),(1485,792729753027199111),(1486,129205167055005),(1487,747805852612901954708832616486),(1488,1085468127255675049),(1489,411078048925822023393198867443441444667426),(1491,10847144907794660253719),(1493,129206576603151),(1494,1058460275534323857),(1496,1040445877024596103),(1497,2069053383298060412922936460328966),(1498,1914089222441812010),(1499,824255500577259655),(1500,129206576603271),(1501,132505043869835),(1502,14351864159359312551942),(1503,8892294512816187367510),(1504,842273747377537158),(1505,1026944424125636753),(1506,14362001441),(1507,9187505493131415617696),(1508,9298167937122211668057),(1509,64684246671374755394920582),(1510,1139543212715442352),(1511,8597218666330316988586),(1512,10884029392041627942946),(1514,100949106403997718168084494),(1515,13872496542763753201720),(1517,891425031574052344718489354278),(1518,916151800548483178192161341490),(1520,767614100285683728870908674075),(1521,2028404386283927211470834052063238),(1522,9187505493131415257245),(1523,503638508511075218679651362702857299361826),(1524,14942159963120948363279),(1525,1139543212648169648),(1526,1085495068646301872),(1527,8670996659617236861067),(1528,75264524651110567131840598),(1529,13429788193594314154028),(1530,936862535235256395),(1532,1010267275345448851108805279782),(1533,487304290122605574901487157182466651111458),(1534,247607957051781782249547120655),(1535,65289705903524282327285908),(1536,1116992773615460380),(1537,10551929466763845304337),(1538,1067478468093370536),(1540,75264229273503114548084790),(1541,842273747645841542),(1544,11806492698165737947153),(1545,108202661326189092844003375),(1546,117269494108169190139822114),(1547,195614475623089175148057739279),(1548,932341341542989959),(1549,1288108114348269600),(1550,16980181173),(1551,1121528812259319953),(1552,842269349196734606),(1554,12618036865013211848726),(1555,1139542662824951925),(1556,1080943082922696719),(1557,8892357563211104788625),(1559,1116992772810154000),(1560,138554572505200),(1561,1053939631262097546),(1564,792357796324418884868403224608),(1565,1080966725309087856),(1566,55617266144289887205113992),(1567,85771571126288),(1568,65288783476248604570755222),(1569,963849490866233359),(1570,8264983604474263158880),(1571,8892357580805170086086),(1573,13208332681419566997542),(1574,1288072926284922897),(1575,9150404814659709632569),(1576,1080962878159519856),(1578,594245071879327059109264850984),(1579,1085491219214500000),(1580,1026919682966642856),(1581,13208350699117684908079),(1582,7626800101776549144912080545464376),(1583,8855491099955487432747),(1584,7895855029178331422735),(1585,15052930516600733884422),(1586,837755302261776400),(1587,8855473044873370263623),(1588,9150512885652569923662),(1589,9298122867041077305433),(1590,15200693639617891115040),(1591,9298240005716868702286),(1592,8670987641971212140682),(1594,1288061931168702478),(1595,9298212957725321977899),(1596,12281905238),(1597,11142090152090762821673),(1598,9150292210922848043128),(1600,111225787599529899735777297),(1601,4624825192889087474409777593942152),(1602,8855139796093801996316),(1603,15680196381248863199246),(1604,2028434101983653380217992707850250),(1605,63140865388220204789723465664258441250),(1606,74961665921321318558793817),(1607,9150666047630171045977),(1608,9150593984536695742522),(1609,1085481322938507406),(1610,8633913992243559088167),(1611,68915671633582329186009230),(1612,36574175471422334178689049),(1613,1360149213027319846),(1614,932356183070220359),(1615,55616380669045303061651592),(1616,8670902062032614441095),(1617,2351232),(1618,113259898847265),(1619,916151798998420677817390448690),(1620,4722848400468722704410),(1621,129207180583113),(1622,8296297848208914210847673874137120),(1623,8670811988390866698375),(1624,932345739925078151),(1625,62568515887658852229988495),(1626,11142342383907002245162),(1627,842264949942206598),(1628,1139543212178415761),(1629,26296313544650701335167005),(1631,1504317179809054790),(1632,1117021358502240355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2302085c49709ed 0x121425d8869127e 0x1e54215818109fa 0x310c04680bb1096) (w 0x2f14078885d0046 0x2ee3fc8811037a 0x2044011826d1279 0x2f9205dc0bb0ff2)) (q (w 0x8c49e40f182fa 0x1ec41778090822b 0x20445e2833f008a 0x72606e82a88123) (w 0x20445e28aad1369 0x1e5205dc0bb0ff2 0x106427b41ed82ee 0x9ee25c855283f3))) (q (q (w 0x18d42aa430589be 0xe3e10a88ea8713 0x167a1d4c023078d 0x6ac06c43df93aa) (w 0x168410a83df0843 0xf7e49f8a9f0176 0x18544da86891549 0x10cc2e88adc8867)) (q (w 0xf7c432875d0e0a 0xbc449f82e70046 0x21721efc86b1022 0xf7c24284bb09ea) (w 0x1e5449f8023178a 0xea4379881105de 0x26d41b388e487bf 0x264589840110ca)))) (q (q (q (w 0x7e442584050eee 0x2f1442e8aff09ee 0x204417880230176 0xf7c26683a90de6) (w 0x1d74157864a87bf 0xd2c11582770682 0x217c0a283c70d6a 0x185c1858bc50fa6)) (q (w 0x28ac3ac88628867 0x245c0aa833300a2 0x2f1441d87d30282 0xc6c03181fb024a) (w 0xb4c16b828f063a 0x1d7447e891d0c9e 0x9e443286410eee 0x8ac19b825f04ee))) (q (q (w 0x217c35a834b071e 0x10cc3d88bc50fa6 0x204405d802307be 0x10ce01183c7153e) (w 0x1a8a231c1d31831 0x1ec43bb82d70052 0x19e419f82790d52 0xf7c219886b008a)) (q (w 0xf7e4088bc50046 0x10ce430830505e9 0x2bbc43185d11575 0x125e2ac81a50bda) (w 0x1cdc57782230ce9 0x185c2e585dd0ba2 0x12ee2fd86888973 0xb2c02285a709ed))))) (q (q (q (q (w 0x8342af87d5092e 0x20445e280d903f6 0x19241ef80bb0b42 0x2a7c3ae89890c46) (w 0x178457744978046 0x12ec24b44e78356 0x125e2d0855909ce 0x67436484111441)) (q (w 0x9cc24a849b066e 0x24fc3b184f904ee 0x20ec3e9885f10d2 0x12ee0118811178a) (w 0x12ea085c10b0ec1 0x1afa24bc6f3092e 0x12ee1a082af0d46 0xbbc0bb827704e6))) (q (q (w 0x125c3d880290f2a 0xc2c40887d310be 0x5de30b8023153e 0x2f140bb81f90eed) (w 0x32020bbc6f30046 0x32b4085449784f2 0x1ddc014879505de 0x5dc43582f5092e)) (q (w 0x2f1441d87d310be 0x1ad401183df1022 0x4d2085c7270de6 0xb544fb80c7009a) (w 0x67433186a302ae 0x1e54177833f0672 0x20445e287d310be 0x23f43278a9f0616)))) (q (q (q (w 0x9dc01186790d52 0xa417a413584e6 0x1e5409a8a1c82ef 0x8c4088bc502ee) (w 0x1ec209ac86b0d6a 0xcfc202879501e2 0xd2c4cb893f05de 0x21ac09a877704f2)) (q (w 0x8c4308811178a 0x42c42e87270d6a 0xb2c34484b881e3 0x30441a5876305d2) (w 0x2f143e9885f04f2 0x15641ef85a11022 0x8c3ae89890d6a 0xa4219413581e2))) (q (q (w 0x5de40882ef0f2a 0x27e2219c8610609 0x2a7c40886a31476 0x10cc25d84330f2a) (w 0x5dc022827704e6 0x3c430b81350eee 0x193c354810b10ba 0x1f4c42f88fd0cf2)) (q (w 0x2a7c1858811178a 0x3c601183c70046 0x69c0d58b670519 0x243c06c805d122e) (w 0x95447a85a114ee 0xf7c0d98a9f042a 0x2ee05d80f110ca 0x3c65e2812502a9)))))) (q (q (q (q (q (w 0x96c2df83f70a59 0x2efc2a481cb0217 0x2f143b141358faa 0xf7e4fe861e82ef) (w 0x25fa0bbc1771021 0x17ec2fc43f7842a 0x137c2a38bec8867 0x1db40a08916892f)) (q (w 0x268c2628a9f12ea 0x2ec433898f026a 0x39c16344b9953e 0x165c09a82a50bca) (w 0x245c2df85bb078a 0x25d443081d30a4e 0x174458c874281cf 0x3c416381190cd2))) (q (q (w 0x61c18e8939019e 0x69c31582a5008e 0x1dc04e8135122e 0x95412d8a85041a) (w 0x25d449f84b901ce 0x2a7c05d88670bf6 0x2ec4338861092e 0x11e011817704be)) (q (w 0x137c26d854715c5 0x39e0f28a2c819f 0x170c3648a491219 0x15cc46e855f080e) (w 0x181c24a85d10c3e 0x217450280e7133a 0x1f4c42f82ab019e 0x97c43388611076)))) (q (q (q (w 0x1aa439f86f30a32 0x8ac31186490cf2 0x2aa067cbc5078e 0x1ab412d852d073a) (w 0x1f52055c5490396 0x7ec10680ab019e 0x212c1e386b511d6 0x21944088bc5008e)) (q (w 0x2a7c05d886707ee 0x24fc011817704be 0x15cc5e640478bf6 0x192447581fb0abe) (w 0x14041e386230d6a 0x97c49f804710c6 0x2f142fd802302ee 0x219c1fb886510c2))) (q (q (w 0x16ea023ca9f0176 0x157c2b98b0917e2 0x1e52055c1fb041a 0x2ac56d40cf96ee) (w 0x8c3118649153e 0x33a055c0bb10ce 0xb9c17785950b66 0x2efc1a585e11612)) (q (w 0xf1c35a80ab04be 0x20445e288630a02 0x219c011886510c2 0x11c43485ed0176) (w 0x2ec4338a9f07ee 0x2ae28c89b4808f 0xcfc53b813f0f61 0x97c3b140cf953e))))) (q (q (q (q (w 0x2b6c078c811178a 0x5f432b4135953e 0x24fc1e388e882ef 0xb1e297817d8bf6) (w 0x4d410680f107b6 0x2ac3128b57019e 0x21ac05d8867153e 0x33e21980ab808e)) (q (w 0x185442e84b503d9 0x2b844fe85b306de 0x97c43083d70ad6 0xb2c5ed4135977e) (w 0x283c2e5871103db 0x114471898905da 0x219428086230eba 0x218c5e287d310be))) (q (q (w 0xdbc10a813486df 0xe76434886704be 0xfd41d885df1095 0x16fc03b8571080a) (w 0x2e45e782591656 0x55a12cc0bb10ce 0x14842e58a7305a2 0x14bc47988e31312)) (q (w 0x140433c86230eba 0x83443283db06de 0x8c1ce8259042a 0x219c54f8811178a) (w 0x218c023886b0176 0x33e06788690156 0x2374425842910b9 0x191c365840506d2)))) (q (q (q (w 0x15cc2be857b0b7a 0x147c290855f0372 0x188c29788e30c92 0x83443283db0a02) (w 0x2a7c12c81fb042a 0x2f1441d87d310be 0x218c05d88671022 0x21a401185d90bb6)) (q (w 0x157a12cc86b0ba6 0x140431186490c32 0x218c0fd821510ca 0x157402b855e86d3) (w 0x11432482ed0c32 0x4d443285010c46 0x8c12c825f06d2 0x33c2e985db10d2))) (q (q (w 0x11c43580ab10c6 0xc2c4088bc510be 0x8f405d8867153e 0x2b6c0788868808f) (w 0x140c10a89cb0bda 0x362023ca9f008e 0x162c54f805787be 0x2ae05d88670a06)) (q (w 0x276c530828b0d1d 0x97c29788c2819f 0x33c078c5bd0b72 0x1f542f08869127e) (w 0x17440118861178a 0x219c2c5861f08c2 0x17b456f40cf8176 0x140c4e581a70b16))))))) (q (q (q (q (q (q (w 0x2ec4338047019e 0x140c54f80ab0422 0x29c02586608157 0x196c07e80f70c3a) (w 0x1ad435c8a971162 0x1ddc1358b271886 0x21744658b190052 0xc2c5e2883b0fa6)) (q (w 0x8c02387f9153e 0x2ac5ab881105e2 0x26143bb40298f62 0xa2025cbc50876) (w 0x219c202804b067e 0x21ac02387f90176 0x2ac40882f10046 0x3c42b280d88053))) (q (q (w 0x2f141788b570052 0x219c05580230a06 0x26d454f88110176 0x1ada025c9cb0a32) (w 0xa459385bf135e 0x2754434893f16ae 0x20445e287770516 0x2ec43380470ff2)) (q (w 0x6ac0d380230156 0x8c163404b8096 0x16fc12f8090814f 0x21a45ab8029014e) (w 0x2ac43580bb10ce 0x272c2f6804b0046 0x12e46e885c8053 0x2f1402584350c25)))) (q (q (q (w 0x12e20280bb10ce 0x244410881f5019d 0x219c54f897f17d6 0x29e02380290176) (w 0x5f2055cc610491 0xe401a40cf96ae 0xb6417780ef0f2a 0x2f414e891705a6)) (q (w 0x99413087771556 0x1dc042808b00fe 0x75415582470a42 0x1f540de84fb070e) (w 0x153c4a985450a9a 0x204429780cf10d2 0x1aa434980bb10ce 0x212c31188e30cf2))) (q (q (w 0x2aa09ac0470ff2 0x4d42df825f0122 0x2a7c0fd82190422 0x29c43580bb10ce) (w 0x11c3fc86790d26 0xb4a055c04b1096 0x1aa43a785c30686 0x318449e41358cf2)) (q (w 0x6f429081350122 0x14bc067886912a6 0x188c47180bb1022 0x4d643580470ff2) (w 0x2443bb807f1531 0x4d40bec5bf04be 0x2f1441d87d310be 0x1fe433c80a710d6))))) (q (q (q (q (w 0x219c025884b008e 0x2ac2b585730176 0x16cc5bb40298052 0x29e2f08b0907ba) (w 0x1ddc03f893d1369 0xbbc3ca80a7161a 0x1d8c022886905ce 0x219c4308bc504be)) (q (w 0x2ae60e87d4814f 0x316c43186ad0a8e 0x16fc2de852f0b2e 0x2ec4338811014e) (w 0x188c47188650096 0x11c3fc884b0052 0x316c4a98868814f 0x2ec408852f019e))) (q (q (w 0x11c31188e30ff2 0x19e4053886b02fa 0x217c425802910ca 0x219c5e2883b0fa6) (w 0x12c02387f90176 0x248c2f68a6a8053 0x21a414581a70bd6 0x20445e287630122)) (q (w 0x16e411c8029008e 0x2ec43385bf04be 0xe2c1af886b0096 0x12c05d88670fce) (w 0x12d43ca40a78ab2 0x11443482ef03fe 0x2f1405385950ec6 0x16e401488611022)))) (q (q (q (w 0x2ec43385bf04be 0xb3c47f40a78096 0x1a045cf85ed1886 0xcf419c82ed0c82) (w 0x1f4c42f80450122 0x1fe41858811178a 0x21ac54f85bf04be 0x1a4c05d88671222)) (q (w 0x12c05388650cf2 0x1d8c4344091808e 0x97c4088bc50122 0x12c05d88670b7e) (w 0x174430f8b568123 0x2aa053cbc501e2 0x24fc05380cf0b2e 0x151c2a4852f0096))) (q (q (w 0x219c048854510d2 0xf1c39f40a78176 0x316c382875c8157 0xd9c4f440bb90ca) (w 0xa431188e30a46 0x6f4048852f0176 0x12c05388631022 0xa601180470ff2)) (q (w 0x5540ab80fd16c9 0xc743af831a808f 0x2461e583b68097 0x29e243848b0d95) (w 0x237205dcca302a9 0xa0c5cd40cf8c52 0x4d65c788fc81e3 0x1bbc25e417d86da)))))) (q (q (q (q (q (w 0x7fe01188de83ab 0x5411582b71355 0xd2c05f810f03c6 0x1d3a00ac1570222) (w 0xe7c1ab40bf8ba6 0x2242087c3ff0802 0x5843de41118a02 0x966170832283c7)) (q (w 0x73c61d81cf1781 0x97402e8bc08517 0xade10980050516 0x2f72163c2db05c9) (w 0x1d743f982db9312 0x1d72170c28f129a 0x1f8a16dcb6d05b6 0x4941d8885702d6))) (q (q (w 0x29dc2b88077013a 0x224416d88f5042a 0xb8414087831396 0xb6a170c28f034a) (w 0x83412a82390ad6 0x17dc43382e118a2 0xa2c2fa89cb0be2 0xa9c37882a3051e)) (q (w 0x11211cc023056e 0x8e416342b784be 0xc0462842c78516 0xb0c56742db85fe) (w 0x83416d879f0926 0x227443382c7042a 0xb9417385f10bee 0x5211cc28b0472)))) (q (q (q (w 0x13432f864f0d6a 0x19bc47e83c713ee 0x220c3f2884502ce 0x1745bf40158046) (w 0xc6c18f82df04ba 0xbec00a428b8472 0x1bc4083879f0926 0xb8c18e886701a6)) (q (w 0x84c44e80ef0bee 0x562f8828b0472 0x26cc11cc02313e9 0x2c605885628517) (w 0x20d2163c1610f75 0x8c02242db85e2 0x15bc13d89a885bf 0xb8e505867885c3))) (q (q (w 0x23f2180c29b0eb5 0x19540ef43238c4e 0xc9c5f1815486d3 0x23cc07e82e905da) (w 0x8c33c866f008a 0xccc192864086df 0x1afc5de8c14870f 0x8c148838713ee)) (q (w 0xbb404180890523 0x1ad41a5836f064e 0x2fba1b7c023078e 0x36c4c843878782) (w 0x47a1cec00b0282 0x5ec582439f807a 0x2fac0fa891087af 0xf7e1e088ae87bb))))) (q (q (q (q (w 0x18521fbc9d50ad5 0x4dc0a44433890a 0x124e04683f0886b 0x2c242f0859116ed) (w 0x24d405244978606 0x10245c944b98202 0x136e13f874a8977 0x137e1518ba104aa)) (q (w 0x21c2274c16f09d9 0x9b44cb44ed92da 0x2d4119821e8a47 0x151613688568a4f) (w 0x15aa2a3c16f10dd 0x23cc0a94553842a 0x15961cc8b068aab 0x2dba2b5c5ed103d))) (q (q (w 0x12342824591800a 0x2cd4210859a8b2b 0x2741c186528b33 0x167e1ad89da8b37) (w 0x16fa2e8c48d09e9 0x4241cf454f8a9e 0x2d401c81848bb3 0x25c1e940b5816e)) (q (w 0x180e24688988bbf 0x317a307c5151809 0x136430d461384da 0x846108858e8c57) (w 0x7e22c7c35d1699 0xd8c2cf41f98c66 0x167e3178a5a86c7 0x2bca31ac63318d9)))) (q (q (q (w 0x604170464b8016 0x9d6318827485c3 0x12ea318c5f101b1 0x1cf436044bb9682) (w 0x195639e89de8ca7 0x39a072c62f01c9 0x2f1430e40e78a16 0x125e0d784968c3b)) (q (w 0x271a313c62715b9 0x18b4477462f8c52 0x19361a8864c8caf 0x229227cc63709f1) (w 0x18a427b46378452 0x2fe31280be8cb7 0x292312c63316f5 0xda026c661009a))) (q (q (w 0x2745cd4633811a 0x198e0808c248cbf 0x199646f80cf18d5 0x23720fbc1f7060d) (w 0x1ffa0b6c16d081a 0x255443a8877116e 0xb6e16d880a8ccf 0x19a640e82f11139)) (q (w 0x327a338c0ed154d 0x128c3104673820a 0x21646348c988c43 0x19ee42988570f26) (w 0x3b2344c08d10ad 0xa0c26d40ed8046 0x1a5e659825c89b7 0x1ab62b4860f0ae1)))))))) (q (q (q (q (q (q (q (w 0x206235bcc6710ad 0xa0c2a746b98202 0x1b0613d89e68a9f 0xd5a366cbc317c9) (w 0x9ee58a856f04f6 0x2cb21abc0e10869 0x30fa21ac4e11786 0x1abc44c44e180fa)) (q (w 0xdb45b0456f9036 0x484160811a8d5f 0x1b8e19487ae8583 0x193c4078a1b0edd) (w 0x1ba64fb88fd0202 0x1ee2376c16b0edd 0x1bd63de87bf11ce 0x13f237dc26d0b5d))) (q (q (w 0xa62385cb0f162e 0xf442ae429981f6 0x77429047158796 0xf141d1471783d2) (w 0x18a43a743a386ca 0x20c4280882e8c53 0x1cae575881a8e37 0x19aa3a1c48d11bd)) (q (w 0x3134206807d190e 0x1d1e10088f68cd7 0x150a3a5c0230cf1 0x1b7c1f8474f8e22) (w 0x1d86343820a8ebf 0x1a923bbc4cf09dd 0x5ac3c146a58762 0x1d943be81768f2b)))) (q (q (q (w 0x96a3e9c16702d6 0x27465741d183a2 0x1f8e267847c8fb3 0x268c09f847d0089) (w 0x97c01182e7192e 0xbec35d47e784b6 0x1e6c44988710d77 0x1e7435d88728ff3)) (q (w 0x2c6c3fc8a2b1132 0x101421483b1120e 0x41c01889bb0806 0x69c151828d05ca) (w 0x306410681fb0046 0x17d404e825b04be 0xa360e785f10fb2 0x100c18b803105c9))) (q (q (w 0x73c60c809d1562 0x28ac2ba88948d77 0xce45b847f98ac2 0x223c44d8b010ba6) (w 0x1fe442187e11132 0xdf45b6836508a6 0x97c0fd8023006a 0x1123fdc5f50be2)) (q (w 0x224c3cd8b9905f6 0x10142d88b4f1456 0x19243fd81071376 0xf1c31187270e7e) (w 0x76414181f3002a 0x7ec011828d015e 0x96c12f8c19041a 0x17c43ec85f5013a))))) (q (q (q (q (w 0x1aec1d883bb039e 0x7ce04e81cf0fce 0xec402282e70d75 0x2204515816b051b) (w 0x7ec011877d10fa 0x73c12d825f1832 0x1aee3ec85f5013a 0x21945e2828d1455)) (q (w 0x17d435d81f310c6 0x96c3ec81fb04be 0x8c04e81cf1832 0xf341178c8883e7) (w 0xcec3dc428d8a1a 0x157c28485011746 0x1440c581dd051a 0x19e4349824914ca))) (q (q (w 0x1aee15986230c92 0xedc3bf83cf0151 0x1b6438b81e70122 0x143c2228645135a) (w 0xc6c14785cb0b9e 0x6340fd855b0406 0x26cc31188e30d76 0xd3c02282b313ea)) (q (w 0x2a603d8a988123 0x1c4a048c47d0121 0x7ec4d6831b088a 0x238c2808a2b0e2e) (w 0x79e4fa89b30c46 0x187403a87730efe 0x24449980450566 0x49409f861d08fa)))) (q (q (q (w 0x2e8a048c6230c92 0x310c286835303ce 0x9242b080b10446 0xacc18f81fb043e) (w 0x1a4c01b82c9008a 0x188c32485cd0cf2 0x1f8c483421f8046 0x24455883b1043e)) (q (w 0x197400980230592 0xdc2fa84bd0c9e 0x13da048c3e303e6 0x4fc3bc840508fa) (w 0x87e5588a091276 0x8fc2b98a190a41 0x87c1d88a2b0aba 0x25c4135877f0a02))) (q (q (w 0x12f437b809104be 0x17d4311864911c6 0x24601181f3006e 0x5ac054c26b0151) (w 0x210c43f87e10f02 0xdc01186790122 0x2a845cf409183e6 0xcec343877f066e)) (q (w 0x1d9c321838512e2 0x1dec3b98769043e 0x1dc03d8081145e 0x1a4c30e815501f2) (w 0x19e44fb864f0dee 0x4c1858023097a 0x11f40928559006e 0x2441e08ab1027e)))))) (q (q (q (q (q (w 0x14544ed409183e6 0x272c216856914f6 0xf042fa8b1307be 0x109c4ed41f3812e) (w 0x21bc0b788dc843f 0x1014011821f04d7 0x7ec658421f8856 0x13b437d855f006e)) (q (w 0x8c2a8887510e6 0x186c46e43cf8bea 0x87c13583cf09a6 0xf1c31187270c92) (w 0x101421684270856 0x2a4a10fc1f30046 0x9ae43a887309da 0x21c451581fb14d9))) (q (q (w 0x2ac41d884cf10e6 0x7cc2fa8023027e 0x132c01c8164879f 0x5bc1e7861b09de) (w 0x24410f809702b6 0x1a604b8068879f 0x24ea293cc330a4d 0x25c034852711aa)) (q (w 0x1e2c17d8b528c3b 0xb9c2f882e50546 0x26ec140825f008a 0x18740e7825b1842) (w 0x1a40b281810046 0x7cc26584cf012e 0x1a61e78091043e 0x2b920b2c527063d)))) (q (q (q (w 0x96c14081fb0ff2 0xa8c5ee81651832 0x192404b80a3051e 0x17d44fa89b30c46) (w 0x9c18e81658046 0x25c2f884010066 0x177c2f886588c3b 0x4fc55883b10c3a)) (q (w 0x24410f81f30bea 0x17c432c83fe8c3b 0x19762fa80970bbe 0x1aee44a833f0f71) (w 0x226444d85d30b29 0x212444581e68b2b 0xbd42ca850113f6 0x19241e3873f04d6))) (q (q (w 0x2f7415986bb0c46 0x27d460c89b3006e 0x18743968165062e 0x7cc009802300d2) (w 0x9c1be83bb1306 0x24404b821f1276 0xa3c2f88005000e 0xc4173803305ca)) (q (w 0x2b7c5b6805a80d3 0xbdc4d641658b42 0x227452f8a2b05f2 0x220c4488867112e) (w 0x30ac02d41e7908a 0x79a02dc73d0caa 0x59647e86ef02ca 0x59401b8b6d04b5))))) (q (q (q (q (w 0xa8c03484d900b6 0x9c01885f105ca 0x8c1b3837d0066 0xb9c4c181f30026) (w 0x1c0488097043e 0x24ec1d88401000a 0x1c0488097043e 0x2edc01b4033800a)) (q (w 0x11435e825f1872 0xf3c30e865d0cf2 0x87c01980970046 0x16e003800503e6) (w 0x3e40aa833717f9 0x220c3f288670f7a 0x49447d8555108a 0x8cc60c831f006e))) (q (q (w 0x11412f80b500e6 0x87c01980970c36 0x193c02d84d5000a 0x8c33c86bd11fa) (w 0x2d2022c05b09b2 0x136411d861b056e 0x1142ef85f10caa 0x87c01980970046)) (q (w 0x133402d80050bea 0x149c46a403380b6 0xcc0e7802513a2 0x1404b81f3043e) (w 0xce00380050122 0x22da022c1670f41 0x8c136842502de 0x1a60b7887480b7)))) (q (q (q (w 0x2a433c405b80b6 0x2d619588788123 0xbfc61e41659052 0x3ac22e811a83cf) (w 0x7ce03680b311e2 0xd4075837d097d 0x240e6803b147a 0x186c2a381e703e6)) (q (w 0x241c04b80390bee 0xee08385f102b6 0x13a20e6c005125d 0x34c4b5403b8076) (w 0x1edc36040d381ae 0x35e30d84ef08fa 0x79e13684ab140d 0x7ce1b380770971))) (q (q (w 0x87e17b82f91915 0x1bcc46785a3017d 0xabc37f4233878e 0x181c5b1853d12c2) (w 0x87c2c185d30c5a 0x1d344c485810d92 0x1ed41e3875d017e 0x189c31687ad0f4a)) (q (w 0xf1c39f823b8ba6 0x1efc31684950936 0x8cc3f5426b8f66 0x18b43d9826b078e) (w 0x1ec2119c7bf0ba6 0x6c445684410be6 0x160c4b086470e02 0x1e943da80bf0566))))))) (q (q (q (q (q (q (w 0x174c313862d0f5a 0x18b4304860503d2 0x1bd405585d311ce 0x1efc2e9862d0b42) (w 0x181c1a185b08157 0x9ae316853b072e 0x1904361840f0361 0x108c3b38a450f5e)) (q (w 0x1edc27e86c1080a 0x1e9a17ac7a50f6a 0x1d9c054895d0aa6 0x13fc17a815b0302) (w 0x1e242b388ad055e 0x8ec229849908aa 0x1cfc2b9858304d6 0xf1c33c80bf0e4e))) (q (q (w 0x189c3dd80ab090a 0x18b43d687a50f6a 0x8cc3df85d30c2e 0x60620287308157) (w 0x20d2119c5f3153d 0x5fc21a423b8656 0xbd61b3870284d7 0x279a17fcac313cd)) (q (w 0x31c21e7c4cb1236 0x1924175440f870e 0x161a175c6230cde 0xa0c08543d187a2) (w 0x33a085c5490396 0x1a3c4ed44258816 0x102c23683ee886b 0xe6407343ef8c4a)))) (q (q (q (w 0x125415c892a8733 0x2674303822b072e 0x271a1cbc75d117e 0x104c0ce86c9092a) (w 0xce413a8271082e 0x167a1e3c3c70d6a 0x14a42004417839e 0x274201444184b6)) (q (w 0x16fa229c3c10706 0x2a2439744418882 0x25344e78af50056 0x11561bd8a8e8057) (w 0x1afa236c1d316cd 0x126601189f7061e 0x2672255c5b3179d 0x23e42af44b98046))) (q (q (w 0x110c2e744bf8aea 0x1c7c31c86c5052e 0x16942c48a430e3a 0x14400d822d03ca) (w 0x2ce41268a65072a 0x188c47186790d26 0x2c41e689f51366 0x1340a942978a02)) (q (w 0x54e2b980be809b 0x13343d1833f16e9 0xcbe100832e8887 0x13fe3b7807d101d) (w 0x14a63c2807d10b1 0x2fd229dc0f30885 0x10a41ff453d86ce 0x155652789808a93))))) (q (q (q (q (w 0x1a2a2c3c1010051 0x2a022cac383013a 0x9ec3c245a380ee 0x58c0af87a110ee) (w 0x1efc444815b02ba 0x57e279881e82bb 0x13ce23181430df9 0x164437e803302bd)) (q (w 0x8c279812508ce 0x239457a889882bf 0x29fc0d983671396 0x224c04d806504ba) (w 0x57c43440658046 0x13cc03286fd0b2a 0x1ac404e8b5a80cb 0x243c032415f88be))) (q (q (w 0x9408c804489e7 0x57446986fd005e 0xaec15e84f302b6 0xc6c34b815f16a6) (w 0x192022c90f063e 0x11413e878502d6 0x116487831f144e 0x2ea032c2f31465)) (q (w 0x1dfa05dc023011a 0x59c3b2411982d6 0x62c45a415d82d6 0x225a0afc18d031e) (w 0x2844417427d969e 0x91417142bb9066 0xb8e01183010536 0x2332179c0230695)))) (q (q (q (w 0x8c27a434b8046 0x13d6011860889e7 0x18122cac0230c15 0x8c30345a58046) (w 0x16be01185ae8b67 0x16b22d5c0230b55 0x8c27b45ad8046 0x16c601185b089ef)) (q (w 0x271a302c0231361 0x8c35f46078046 0x182e01187248c13 0x1d7230ec02311b5) (w 0x8c31146278046 0x18b6011875a8c47 0x239232ec02313ed 0x8c456466f8046))) (q (q (w 0x1a2e01188dc8cf3 0x28aa0cdc0230335 0x8c53246b18046 0x1b16011878c8d7f) (w 0x127237ac0231821 0x8c62e449d8046 0xeae01183aa8df7 0x23aa27dc02309f5)) (q (w 0x8c3a047018046 0x1c4e0118a988e07 0xc02050c0230141 0x8c0be43018046) (w 0x2c601180b082fb 0x17421c7c023071d 0x8c0ac45d18046 0x4d6011813482b3)))))) (q (q (q (q (q (w 0x159a332c0230cc9 0x8c37445678046 0x19c601186708dd3 0x15ba38fc0231951) (w 0x8c15b456f8046 0x2460118090856f 0x79a0b6c02302d9 0x8c05441e78046)) (q (w 0xbae01182ea8153 0xf1a1cbc023072d 0x8c3a143c78046 0xa5e01182968e4b) (w 0x20ca011c023065d 0x6944c6432f9202 0x1cbe2e985b28e5b 0x1822398c80905bd))) (q (q (w 0x14045da47418536 0x214c42a87438c46 0x1d76349874a8eb7 0x1d96418866f105d) (w 0xa5614a82b90acd 0x16b23b3c5311671 0x267a2b2c5af0aca 0x316c405477d80ee)) (q (w 0x1f123c4c831105e 0x1cdc2ee478b882a 0x1e8614d871e8f1b 0xda261c4c30905) (w 0x1214303438f871e 0x181a3d6c8130f4f 0x1ec63d4848502ea 0x20723e2c1fb0161)))) (q (q (q (w 0x133440947d98c4a 0xcfc41047b18f62 0x2a0a3d8c7a90f62 0x278c40487b1102e) (w 0x207a3f3c4850bf6 0x1ec440b87e713c2 0x1f9c27188208fcf 0x5bc3d687b18f62)) (q (w 0xd2a3d6c7b11026 0x1b043c7434b8de6 0x204c0b9876f02e2 0x5c640b87a902ea) (w 0x5c440b84b312cd 0x1b7431141718dda 0x5c40b3878e82e7 0x1bb6195882082e3))) (q (q (w 0x101455e478f9016 0x1fc08a47b18d16 0x155412f827f006e 0x21c42508a610ef2) (w 0x276c26881df0f62 0x1fe2cb81ad099a 0x17043cb82ef056d 0x121420484b509e6)) (q (w 0x276c2a684d500fe 0x1bcc0d68597099a 0x10e4531407f8752 0xadc4bb807e856f) (w 0x165c0d689db0a9a 0x299c2f684d9099a 0x1c440f685dc80ff 0xbb433a86470e6e))))) (q (q (q (q (w 0x9945fd41ed85d2 0x69410680b8856f 0x69637984f68173 0x10e616a8ba705a5) (w 0x92a250c2e302b1 0xccc32081b504d2 0x133431542698296 0x203c3ec88128b2f)) (q (w 0x12dc25e45c182e2 0x1fbc19f87b6896f 0x133c0d681af0352 0xb9c21947b1899a) (w 0x101412f81ff05be 0x144c28b85b91682 0x10ce3d8886f0a2a 0xda289c5750e85))) (q (q (w 0x144c4408553196a 0x3640fd8433110a 0x1d2c349832b105a 0x252c3f785150a22) (w 0x6a40d685ed1702 0x10ce2f88817035e 0xec44538a3510a1 0x21bc1b085110d5a)) (q (w 0x252c31186dd0f62 0xd8644281a9035e 0xec42058a0d10a1 0xd84440850113f6) (w 0x1ec4437835d110a 0x7ac3ea8b810fde 0x6a40d7894b0472 0x1921aec405035a)))) (q (q (q (w 0x12545eb86290566 0x2d6431388e7117e 0x252c3f7883f0fb6 0x22240d781ad0352) (w 0x101439e8885082a 0x6a45c087b110de 0x19621981af035a 0xd8650785390b65)) (q (w 0x22243d88a2110dd 0x19440b45118866 0x19628885f70be6 0xd744f185f5189d) (w 0x1cf4444894b0fde 0x6b40d78c8d080a 0x144403287b10352 0x1ec42a340658866))) (q (q (w 0x8a4105406580ca 0x6b60e6859e8353 0x6be178848d09f1 0x16ba1aec78b0d15) (w 0xc12219c41904f2 0x5bc494430580ca 0x145648380930a23 0x20ca28bc4050b5d)) (q (w 0x2f2445045478712 0x112421180ac8c53 0x19459d40ad80ca 0x21d413787468d5b) (w 0x21cc3bc88711052 0x1d2c34586931026 0x9ae032826a84df 0x16cc2ca85d30c51))))))))) (q (q (q (q (q (q (q (q (w 0xd9603283648e7b 0x253a251c0650945 0x1944b7477980ca 0x1ec6032899a8f17) (w 0x10ba211c0650845 0x194007442f80ca 0x36032800c801f 0x11ba004c0650011)) (q (w 0x194204446f80ca 0x134e03284d28813 0xf6225ac0650969 0x19454a43d980ca) (w 0x1f560328a8a8f6f 0x25a2218c0650861 0x1941e247d980ca 0x1f6e0328b5c878b))) (q (q (w 0x1e62259c0650965 0x194623479980ca 0x1fae03289408fcf 0x279a3f7c06512e5) (w 0x19451f47f980ca 0x1ffe0328cb88ff7 0x2982394c0650e51 0x194641481180ca)) (q (w 0x2be03280ae902f 0x43a0bbc06502ed 0x194170410f80ca 0x20b60328c5885c3) (w 0xe1a41fc06511e1 0x1941b4438780ca 0x137e03284de86d3 0x1b321d1c0650745)))) (q (q (q (w 0x19426d46cd80ca 0x9ee032827a89b7 0x74221ac0650869 0x19417f41d180ca) (w 0x103e032840e85ff 0x1b021e7c065079d 0x1945e346c180ca 0x137603284dc9093)) (q (w 0x2792310c0650c41 0xcb4198406580ca 0x1e84097812d0c72 0xd62096c1b50376) (w 0xf5418e412f8e5a 0x19b450b4331868a 0x1cb616782de87ab 0x17cc41d810113fd))) (q (q (w 0xd441a989d290a3 0xd3408084b690c3 0x17cc41d486386a2 0xa2c430486390c6) (w 0x1dcc0b582de8517 0x12ac2df825f050a 0xa2c41182150aa6 0x218643189cb0592)) (q (w 0xfaa145c28b1045 0x16d4015883902e6 0x272c1a7834d0aa6 0xb24430828b080a) (w 0x238c311402b90c6 0x1fd40de85250517 0x21041a9834d0056 0x17bc4ff402b90c6))))) (q (q (q (q (w 0x1c1429282cf0aa7 0xd3417888470c4e 0x16d6431884106a6 0x1572015c02b03aa) (w 0x192428f83eb0302 0x189c31187050dba 0x21041a9834f069a 0x606015884310c6)) (q (w 0x1bac2da817905e5 0x16ec12f874b0d7a 0x10a441e842d0ee6 0x1c1428f852f0b72) (w 0x15742b9834d0c4e 0x210c1a986230c92 0xd3c43188410056 0x2002015c1811072))) (q (q (w 0xb442a94179844e 0x284429285cf108e 0x189c37587051312 0x21141a88353069a) (w 0x1bbc42888410056 0x17d4406402b897a 0x17dc40641818056 0x17f445441d58056)) (q (w 0x189c377870508e6 0x17c442384bd0cf2 0x60442081d51076 0x20341a88353069a) (w 0x32dc278402b8056 0x173a0c0c1cf042e 0xbca0eac51f130e 0x20ca10bc1551166)))) (q (q (q (w 0x101c27b434d802a 0xfb436d834a869f 0xd461e087788697 0x1dc3e88a9b0c65) (w 0xfae0468b7286a7 0x576277826b02b9 0x2a3206fc44b01bd 0xd1c1ae43ed885a)) (q (w 0x182c01443478056 0x290a1aec3670702 0x8b6116826d04ca 0xe0644f832b1065) (w 0x112e42b89a70711 0x62c39688150e25 0x1d2c362808d0496 0x11ce0158623118e))) (q (q (w 0x18e2278c44b04da 0x216015808b010a 0xac05d80530665 0xabc5148085049a) (w 0xb5c16987630186 0x207448f889d0cd2 0x112c27888830fca 0x188c4638627123a)) (q (w 0x9340298154810b 0x28a452e833317d2 0x45c16b80c3055e 0x1d8c48e88c70c9e) (w 0x247c3138623097a 0x20743f28883047a 0x22e0158669113a 0x29408bc5f30051)))))) (q (q (q (q (q (w 0x112e25e864f103a 0xb4c19982af0c81 0x112c121808105ae 0x1d8c48e826104ca) (w 0x20743f288830c4e 0xac0458669113a 0x147c1c985a48117 0x312c3ee444b8a6e)) (q (w 0x12f20c8c18b0322 0x14043e244f18c9e 0x1f6c18d4537921e 0x13342e888748aa7) (w 0x4e40a0832e8b6b 0x21d445c80e48b73 0x136444f460b913a 0x1b6e26c832e8c67))) (q (q (w 0x1c4429f43818702 0x4d41f381fe8e5b 0x1de6195889e8ee7 0xcd444f47c589b2) (w 0x19a456747d18f7a 0x14de29b88908feb 0x39464783790f61 0x133c26988750c16)) (q (w 0x16e44f8833f0f7a 0x21d2072c2f10bf6 0x182e0f1816f099e 0x39644f8b5f01c9) (w 0x39444e85ed0a6d 0x131c1d8881d0c3e 0xa9c4b58599112e 0xe042dc860b13e2)))) (q (q (q (w 0x1ad41c740e581ba 0x182c17883a9010a 0x2c2f98991103a 0xa9c2dc85ef113a) (w 0xe3e1c080dd01ca 0x1a2429bc1010305 0xa9c15280d88f63 0x1ec401b48018702)) (q (w 0x182c40082150f63 0x3944c882a7103a 0xe042dc80dd0016 0x20721c7c38f10ce) (w 0x5d443382a70f62 0x1a220bac7bd10ea 0x2923d8c0770d5a 0x108c03b887502de))) (q (q (w 0xc72400c3fb0f6e 0x2002406c5b9071e 0x10fc226847906ce 0x1bbc32785b9098e) (w 0x306c20048018202 0x208e26787d903c6 0x5bc27b877d0149 0x1bdc327882310ea)) (q (w 0xd94230880c9073 0x208c64743bb8776 0x11dc1dd85ed06f6 0x207408086ef0c9e) (w 0xd9c41c43bb90ce 0x200440e88670776 0x1ef21ddc81d10ce 0x179c26c85b5028e))))) (q (q (q (q (w 0x225c2f687a1113a 0x27a0a3c46112d6 0x1c1bd89e9084e 0x26043e844778016) (w 0x20cc23b85e789a6 0x11de2dc84c10f6e 0x13642b08619113d 0x4b455587bd00aa)) (q (w 0x173c11581b50376 0x19244d98905132a 0x8e42b38295118e 0x225c62f87a10c46) (w 0x13043db807708ee 0x220c3f280bd087e 0xdc419829b0b72 0x323c2d242958056))) (q (q (w 0x1ef45af852f099e 0x4b42b9861f0a5a 0x26542b0889d0366 0x20cc62f85ed028e) (w 0x220c3f2881d0776 0x225c1d880370dee 0x1cfc28185f310ce 0x188c32488c70752)) (q (w 0x131c1fc807712d6 0x4b62fa802b0b72 0x133c43a85f10755 0x51e2fa8007065e) (w 0x21d21ddc5b9166e 0x227420284230226 0xd6c1bd85ed0802 0x12f4419812d0bce)))) (q (q (q (w 0x44e14a85f310ce 0x1dc096c4c10f6d 0x16e409642958b72 0x17c45af889c825b) (w 0x140433c832f09b2 0x1364480432f9122 0xcbc44b83c11446 0x17d400a834d1396)) (q (w 0x1e540c1432f887e 0x4040968099052a 0x113c433832f103a 0x1ab40f989e8825b) (w 0xa562dc831c83e7 0xcbe0968c29006d 0xdc44b875d1209 0xd3404f86ac869b))) (q (q (w 0x16e4005800712e2 0x36c419812d006e 0x36c0a3432f865e 0x44c08885ce828f) (w 0x26cc0a3881d0536 0x4b421f88970472 0x30c2088c0db1066 0x272c3ea837b09a6)) (q (w 0x20fc0888c7113d2 0x113409680db065e 0x8c31940db8016 0x20cc44187e51592) (w 0x207414d87a10056 0x25ac44b80370776 0x8e41985b901b6 0x31d2088c7c51065))))))) (q (q (q (q (q (q (w 0x18b432781fb0b46 0x16d444e4113897a 0x22c444f86f30bda 0x17cc4338507066a) (w 0x20cc14d82c90226 0x4440f18ac90f7a 0x2072011c023000e 0xa54011c0230776)) (q (w 0x17b435888908223 0x11842f4831f03f6 0x225c08880e5054a 0x8c26383b112d6) (w 0x5d2011c5b901b6 0x11842f584d9099a 0x36e152838f0046 0x39623085ef0e31))) (q (q (w 0x39406d8a771321 0x2c01180dd071e 0x36e2dc831d0b72 0x140444b40e58702) (w 0x44e203868a8223 0x2243b98645014e 0xac32e81830266 0x51e01589ac825b)) (q (w 0x18fa0bac02b0911 0xac00142958056 0xcbe01586428007 0x1b221a6c02b0c89) (w 0xac4a443818056 0xeee01586ca871f 0x18f2203c02b0c71 0xac4e0444d8056)))) (q (q (q (w 0x81e015820688c3 0x1d4223bc02b1541 0xac5b244898056 0x168e0158b868983) (w 0xcca2dac02b17d1 0xac5de43338056 0x179e01586608b73 0x1c4a2f4c02b182d)) (q (w 0xac14845eb8056 0x11e01580468523 0x29a1b7c02b06dd 0xac04740a78056) (w 0x2460158090811f 0x2a210fc02b043d 0xac33b40a98056 0xe5e01583968c33))) (q (q (w 0xf1a14bc02b052d 0xac02643c78056 0xae0158268809b 0xdc48f87fd0e95) (w 0xf940aa4269903a 0x18ce04d86f08c3f 0x92231ccb7d1649 0x1a4c0aa83118622)) (q (w 0x18f625e874b0c9e 0x2c23385911561 0x1f4c23e463f8786 0x1d22322c9070c87) (w 0x285231fc5f50c7e 0x13ba31fc63f0bee 0x56c30d847d04f6 0x18fc0318a8084f7))))) (q (q (q (q (w 0x26c00283c30e8a 0x18e04d83c30f6e 0x29fc29581510f6d 0x1404d80630c76) (w 0x7e43b740638786 0x1eda04dc81d1026 0xcac41841518786 0x1428a452b9136)) (q (w 0x24c3f181510016 0x2c228451582a2 0x1f644ee83c3098e 0x9ba228c3c30ff2) (w 0x1f9c1fd8405063e 0xe1c224805f0126 0x11441e185f31396 0x18c01b81510a2a))) (q (q (w 0xf0c263847f0c7e 0x101445881a48127 0x2ac20a8c1f3014a 0x24e1e1800b0126) (w 0x1dfa0d2c9cb070d 0x1d43c087530cde 0x25dc1b384bd0c9e 0xf0c5dd84030a92)) (q (w 0x17409e81250c7e 0x18c01b81a50126 0x1b642bb83b683e7 0x202c1a68b110162) (w 0x1cac40d881d0d4e 0x7ac08080f90f8e 0x1e2c410426f8472 0x50c02e813d0332)))) (q (q (q (w 0x19ba0ccc63f0126 0x6f41a6853318c6 0x20cc41787cb0f12 0xca43dd43878f42) (w 0x66407b83871062 0x55400b826f0052 0x189c32e864f0e0a 0x49402483e3097a)) (q (w 0x7cc0318037027a 0x18fc0498143034a 0x9be2c880928333 0xe1c228c29d05b1) (w 0x20bc4188087037a 0x1d2c35484a102b2 0xaa250c6270e0a 0x20c43dd8263065a))) (q (q (w 0xe1c05087e110fe 0x128407b80fd0296 0x1a4c382826f08ce 0x5c40f1874b0c4e) (w 0xf8c0d281f30332 0x18c01b863f0092 0x24c0a1813d024a 0x58c21588288057)) (q (w 0xb8c03d87ab0ee2 0xffc0a1812502b2 0x4040318037027a 0xac3a2802902e2) (w 0x18fc049805d0786 0xf0c45789808093 0x2082031c09300ba 0x2863d4880b066a)))))) (q (q (q (q (q (w 0x2840a5c1010cb9 0x50c09e812500c6 0xac3a280290092 0x18fc049805d0786) (w 0x12627881548057 0x2ce202ec16f10f1 0x5cc23240638516 0x21ac20680a3093e)) (q (w 0x13d42e282d48127 0x1dcc0c140a185e2 0x58e0d9866e827b 0xb7c19e82f90c81) (w 0x25425841738672 0x696267895c8333 0x25e40aa41e3899a 0x1eba0f9c3f106da))) (q (q (w 0x7ce0f9882518ea 0x17a211dc23b1141 0x1f0a131c36d14be 0x8b43a1426f876a) (w 0x1902116c32b064a 0x20cc192828b8666 0x1902171c7e51106 0xd144e2432d880e)) (q (w 0x120a19ac627123a 0xa5c3a1438781de 0xdb43af84bc852f 0x10ae354874a8787) (w 0x16ca250c9ed1039 0xabc15040e781ce 0xc9c0ed86948963 0x13c63b1890d064a)))) (q (q (q (w 0x241a27ac5eb0e95 0xe416045158502 0x4e44b545918212 0x10ac54e45c5889e) (w 0x113622686ce8857 0x18ee3e080ab0f79 0x7da31fc9bf006d 0x164409083af0bde)) (q (w 0xe425685f706fe 0x186c483810909a6 0x13f20fbc15b09d2 0x1960ad81f700ca) (w 0x20a20fbc16f10e1 0x1fec23e43af82de 0xe9e03283a7120e 0xe4274826b09dd))) (q (q (w 0x133c030426b874e 0x42425482c10236 0x9ac003815b02ba 0x2be402d803680c3) (w 0x17dc2f7830703e2 0x17cc0908591080a 0x42408d80eb1022 0x186c274826b02b6)) (q (w 0x10240328061120e 0xcac1d7405b80ca 0x19626c805c80c3 0x133c030c61b00c2) (w 0x13bc360847c81d7 0x3ae03080eb0213 0xda08dc83f07fd 0x56c402426b8132))))) (q (q (q (q (w 0xe9e1428036860f 0x29b2074c0e90291 0x1b41ab8511041e 0x13a4075805b02b6) (w 0x2b52036c9070c36 0x56c07580e90bee 0x13a430d813b0016 0x1d5c032420f81d6)) (q (w 0xa2403484050c36 0x16425380b304be 0xfc107821900be 0x56c09d80e9001a) (w 0x241c30d84e901d6 0x7c440b400d80da 0x3a4007803f0ce6 0x144409b810501c2))) (q (q (w 0x3ac02d815b001a 0x1b4483861b09d2 0x3c15280de801b 0x3841eb803f06ca) (w 0x128c3108137020a 0x34035806f0a22 0x13a430d890700da 0x36075805b02b6)) (q (w 0xfe006810d02b9 0x3401f83070885 0xfc21b87f8807f 0x3600687e3001a) (w 0x13d201fc16b185d 0x4044e2405984da 0x17b4301886480b7 0x1b541dc405f8be6)))) (q (q (q (w 0x2242304069852a 0x1dc64a82d880d7 0x1b63a581830d52 0x225a02fc05f111d) (w 0x16cc29785a90b7e 0x17a037c40504be 0x1aa448685c30a42 0x17f431387050e96)) (q (w 0x6f42f9888e80bf 0x76c1cb84130d2a 0x17f42eb834700be 0x2194115868b00de) (w 0x1f8424684950ade 0x1cfc35a82c910fe 0x19ba02fc5fb0752 0x2c2037c0190036))) (q (q (w 0x31ea059c05300aa 0x9fc01b40df83c2 0x3a6106803681c3 0x1eca075c3271745) (w 0x1c0401b410589b2 0x4ee53b8036821b 0x247437580a108e9 0x2cc0aa40a1917e)) (q (w 0x5f4303884c82bb 0x214c09e887082fb 0x153c01b417d82fa 0x7c657a803683c3) (w 0x70e0e1832f0cfd 0x3102106c3431389 0x209c303420f8606 0x4044a14219906a)))))))) (q (q (q (q (q (q (w 0x181c57f8c8e8513 0x2064601877e8607 0x1dbc27f8bd4860f 0x19ac3bd812c86af) (w 0x64418383570202 0x4c432786df0e0a 0xd5e37484bd0c4e 0xf5e080820d06dd)) (q (w 0x21b442688291026 0x10263a586a90fae 0x323a05cc27f0171 0x12341d486f3155e) (w 0xad61c082b484ff 0x17aa209c4070e11 0x10de3a5803712e2 0x110e0c6818b0499))) (q (q (w 0x472246c9450b81 0x174442c411d830e 0x2f4421c44e995fe 0x934309824a8873) (w 0x13f614d84f089df 0x28a2073c33d01cd 0x13fe00e8407064a 0xcbc1dc801f0925)) (q (w 0x93418986ff0dae 0xee6195885a8627 0x278c41b4511904a 0x15022a7c83505b6) (w 0x164665284a502ee 0x9e613c84191215 0x20a220cc5f31921 0x16a641a82db09f2)))) (q (q (q (w 0x14342d645c18832 0x8045d145c38a16 0x180e04e86328bfb 0x4cc09884ff0625) (w 0x110c0c184bd0dbe 0x984132874b0d26 0x216c44581130176 0x1d2c34983110656)) (q (w 0x13fe04683b88627 0x2d627f83130169 0x1dc4414816d1049 0x19b40b68c2e8627) (w 0x17d40b6c2df134e 0x13542c5843d04be 0xcac3b18820887b 0x184e197868689ff))) (q (q (w 0x2b3411942098412 0xcac410829b05e2 0x17d4189843d0476 0x1884195849e8c43) (w 0xc4c1dc8313087a 0x26cc05a4313887a 0x260205ac0bb0472 0x20d221ec58b0d1a)) (q (w 0xce407346218ec6 0xea42a7873f0936 0x20dc2e982db0f96 0x20a421e8621106a) (w 0x17d42d085191016 0x285c11940e78626 0xa6c17986b50d42 0x76c215462185e2))))) (q (q (q (q (w 0x168419383250d2a 0x222c3f682f10146 0x2d4376832b0c42 0x39c21e88070ab2) (w 0xee428c85f50626 0x28e18980e7087a 0x20a42058a211069 0x28c05ac833104a)) (q (w 0xc4e26c8ac881cf 0x19a418989370465 0x1a2a189c4a1103a 0x17d4189842b8816) (w 0x175452a43138146 0x101c1dd865d018a 0x26cc32086470b72 0x10540438081064e))) (q (q (w 0x8e417b82f90822 0x10461c481e700b2 0x17d440781af0465 0x28c189885710b2) (w 0x1f1c10f88208467 0x10e2189c2f10c02 0xa6c3f6888b064a 0x9dc189878f0656)) (q (w 0x12543a686a904e6 0xea43a584ff0936 0x1de4205862503ce 0x28c28c85f5100e) (w 0x8cc1dc823301ce 0x9dc21c423381ce 0xdbc189c327064a 0x204c336829b155a)))) (q (q (q (w 0x21343a586a90bea 0x21d43eb886d10ee 0x146405180e70466 0x714029824c8147) (w 0x11841a780a681cf 0xea432e80890de6 0xa4209ec183027a 0x9cc13b80830112)) (q (w 0x31f2119c36f0306 0x1dc3df87b71942 0xf0401b80590652 0x20d43f488870056) (w 0x2604269895c86df 0x105605183c108aa 0x54603b843f02a1 0x134c09c83df098e))) (q (q (w 0x17cc54f83290f7e 0x22741b7876d0dfa 0xf0441a881f10ee 0x404050436f8056) (w 0x3b607685d08143 0x1eca21ec5f3153e 0x2a7c65d832b124a 0x204c336829b0be6)) (q (w 0x10541b7843d1052 0x28e0f180a30bea 0xdbe33681010e81 0xebc5e285f502e2) (w 0x28c20ac16f001a 0xdec21383fa88ab 0x131e2678108884f 0x2272051c0a308aa)))))) (q (q (q (q (q (w 0x13f222ac5d109d2 0x13a641087ed1116 0x280a27ecb8d00b1 0x13ca2eac50b0a1a) (w 0xd3c50283bb092a 0xbb419382908777 0x29450b81330032 0x17cc54f82890a0e)) (q (w 0x189c14d864f123a 0x20d42fa881f097a 0xe62148c8870fd2 0x187425c822b0bae) (w 0x202c16d81ff0ec6 0x14643e588290832 0x10f41b788128733 0x17d41cc85f3153e))) (q (q (w 0x20ca148c5a10522 0x19b402d436f8b82 0xdbc52080ed1026 0x2a7c313891d0bea) (w 0x16e20a82910be6 0x1f92148c0fd02ad 0x19721b7c18b1936 0x162035c18300d6)) (q (w 0x16e45144399811a 0xc460aa83110886 0x16a1f0c3e10ff1 0x16e02d81a5099a) (w 0xd2a20ac0bb0dc5 0x1dc4648807d081a 0x167c20b81990bee 0x209441a88291016)))) (q (q (q (w 0xa1427086e280fb 0x1b7c0f9807703a2 0xec402d84bd0c9e 0x17dc54f858b0ad2) (w 0x136402d89cb15e2 0xca426c87a883a3 0xec403e81d103e7 0x272c2c58af10ad2)) (q (w 0x17dc10c407d80b6 0x8b20e8c8291016 0x110c31e87bb0402 0x2344bc812b0226) (w 0x1d2c349805b0176 0xd2e5638414845b 0xd2c05d822d1595 0x4ac07687be845b))) (q (q (w 0x103607688988697 0x13dc2808715014d 0x1bcc44388930c0e 0x144df44158752) (w 0x103420a859f082e 0x3e403b8083069a 0xd2c32e815501fe 0x1c1425e864f0322)) (q (w 0x1b8c2fb8a9f0c4e 0xc5402d823903d6 0x1f40e8822d006e 0x1f60e881f309b2) (w 0x10d412f828502d9 0x272c578807d0592 0xd3c1c0416d80b6 0x172a0e8c337033a))))) (q (q (q (q (w 0xd042eb822d855e 0x1c1c115849503a2 0x1c6c3b18a050c0e 0x209441a8829105e) (w 0x1bcc30b882b0f96 0x189c4c487050752 0x9bc07b832c862b 0xc9419381b90382)) (q (w 0x300448685010932 0x1ee43dd87a50f6a 0x189c48e82c916aa 0x13643d783290536) (w 0x8e40f583150652 0x1f602d807d02da 0x16c4e583c11225 0x1a9432a416d80fa))) (q (q (w 0x10b41f685df141a 0x73401b80910ee2 0x20d43e5882b0b3e 0x15fc4c043159062) (w 0x15cc2ae83b10697 0x181c12f8c910aaa 0x7ac18a880b0ec6 0x20a4418871b0472)) (q (w 0x5b403e805b106a 0x7ce2fb81f2862b 0x1bcc0f985d1153d 0x81455541f38752) (w 0xd2c1d8855d0ac2 0x17c07b8a9f0ae6 0x285c00e81db0aaa 0xc9419386070932)))) (q (q (q (w 0x1d8c178890d04be 0x24740f581f30536 0xc5451886270472 0x4120f9c07d02da) (w 0x136408e41058256 0x29d400782dd01c6 0x88449489bf08be 0x3e0158a91039a)) (q (w 0xc9c1e687210b11 0x80458885b50162 0x3e43cb800f006e 0x185c2fb8a9f13e6) (w 0x7ac3eb88730b42 0x1dc32e80ef0472 0x16c25e864f02aa 0x97c1298036801f))) (q (q (w 0x1d8c3d08a9d0442 0x3c409866d00fe 0x2474082815500ee 0x21cc25e86270c9e) (w 0xac51881f309da 0x16c03e816d062a 0x1f60418154801f 0xea43798aaf1139)) (w 0x47600780b481c7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,1761313),(7,9335169526510806056992),(8,657604719695413264),(10,1080966727188471920),(17,131955288072304),(20,14362787926),(21,1695883),(25,963884132261617799),(27,1425454),(29,1008920128266493985),(31,1116992772810154017),(34,9150517408498885935224),(35,123623216840922668328001550),(36,2147696654),(37,1053945129088696492),(38,47521665562563928693284526450299518982),(43,1139540460647661738),(44,4169414546461900931086),(45,16644890810),(46,138553498501153),(47,579392512302747952907630862368),(48,15033909281),(49,58830852251686),(50,123155839418401),(52,32039338462675541940060166),(53,15089792469102850474006),(54,579412159893152001696259637270),(55,58830784421895),(58,1288055334098911249),(62,1288072926284955659),(63,139104395567159),(66,74962256289203565623631904),(69,9150666024533581226016),(71,193132550029904561722414415878),(72,450385803542265873),(73,76170222400688170847559697),(77,106394327572149129712156704),(80,1896081969482752055),(81,136355214319802),(82,1288077325875019790),(83,15052993577442018517068),(84,15975330753636013965329),(85,1116978477884383260),(86,8302003223101552771214),(87,810744151738220686),(88,58830449360938),(89,58830448975883),(90,74962256262181968127934496),(92,8892366574258851537069),(93,43433863675930),(95,8389599340),(102,534854176828936409132123234440),(103,68725986951200),(105,129206509035667),(106,98416425255046),(107,10469253148),(108,102816552485034),(109,131953945895024),(111,1360118426701742121),(112,132503030833198),(113,9150666037728258039840),(114,16107331696),(115,50184320121860138040179832348880232454),(116,102815948431406),(117,411078048925826976060124178666756227022882),(118,66526963752992),(120,1085463728806281351),(130,1139533857469980699),(132,15100772385),(133,8892371099300633370793),(134,11806758473766678151200),(135,119310971953294),(136,1080992560946405475),(137,53331616178208),(138,463901001410535438),(139,15503638614),(140,126453501706273),(141,954876934013198478),(142,76473708684605433949143072),(150,2028481147029839834080958077911058),(151,623996742093032377855052742828),(154,48384350666774),(157,129205166882862),(158,247617327518290995371210702870),(163,264949393471234821048244518918),(165,47832447057946),(167,1396182408629755942),(168,4766888730122314386403452682428448),(169,15905824889),(170,157232310468622),(171,157232310435854),(172,1745010702),(174,10552019549200209526795),(175,247723820377620494),(177,91816402411590),(178,138553499009120),(180,123155504037921),(184,12214255649),(185,117270416733627991049125920),(186,14942407690241203429452),(187,132506251927705),(188,262473513614047507381097873418),(190,69521499696976107013406742),(192,8670987630975894544551),(193,2147663886),(200,1612415116274950179),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,1085463728604979335),(205,13578425000094365171757),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,99515601338502),(210,16913277114),(212,10994750418568285085706),(214,70729798237272470224576609),(215,4464621025927757226016),(216,194620672491619),(225,252553672137058329290067755014),(226,10847144912192706764806),(228,116010692018355),(230,8634008573885799587975),(232,479134189942230397364596186577166068351005),(234,7505377983709173423876106913333298),(235,1035927981128999046),(239,1139547611097399374),(240,1121528812326428718),(241,1843386),(243,4464621025927287398432),(245,3416427),(246,4126125166683064166212123992908129399002726434),(248,1058470170803527726),(251,126458870415393),(252,1585329197751205905),(255,53332220182560),(259,17531121683048928624328710),(260,262457192598933338477446643718),(261,10994736881380184383498),(262,1396148323769262102),(263,75263602079690012673384598),(264,1085496717980688557),(267,252227969559511054),(268,74961665921324612059611168),(269,76473450479738993033724076),(270,139104395862223),(271,7707625170971742303089255634116642),(278,203417436569653),(281,279804674938837614119545470998),(283,13356005721448724906026),(284,416),(285,138555109621880),(299,792729752825872427),(300,842273747042099354),(305,6936839126394015496735891782852623),(307,1139547611097399503),(308,72544035498902454085812246),(309,113809185431598),(311,13355924648407215857675),(314,1441218403963764753),(316,15200662114420499152913),(317,113811198804001),(318,9150666053128802877545),(319,5030631860632213280348506895867936),(324,1396163717200535590),(325,247604632505755320172889169930),(326,32946106614372705740537866),(328,1288059732145324039),(330,1787947744971800582),(331,2515283741154743727621145616498722),(332,11437373171306787553299),(336,11289668611578937106450),(340,100067639189650),(346,289708195437664667596891717671),(347,3991996744684384869592982791661288652735299618),(349,886437612163849164542370693178),(351,134702389682322),(352,7969808679346279465096),(353,9335169525961721323692),(354,134700644655253),(355,128653330300961),(365,1116994974383554617),(367,3758489632),(368,123708950913169),(369,594267438039913006890588758026),(373,62871780058454819286024214),(377,175925618933792),(378,5534662808035803062311),(383,132506251952281),(384,32439284351002),(385,871584749913169899889185382432),(386,139103321661585),(387,708171222421128775677394935840),(392,6125995832230598145928760576294918),(393,421968912396457542045338861165224879570978),(396,123157785837664),(401,28723617905),(406,247603725516224686323537100806),(407,1823976541990764550),(408,11437823583498474545185),(409,1751930493898776586),(410,32439284277270),(416,307039355028321197827222159388),(419,34155844189823362929139746),(422,1841990940500246534),(423,1585320400450592800),(424,1139539912771100814),(425,927821796849270799),(427,4665464295147507665836979947790368),(428,623996742093032377854448730280),(430,8523328116590300037175),(432,8296436496586472306858337673609250),(433,2072789),(434,14228750536),(436,9335174030111171772494),(437,14315231909132372639788),(439,1360219032015683619),(442,12027664488512367419398),(443,12027736552154121953286),(448,1824012830304206920),(451,972895731106496535),(452,62126165450784),(453,9298244509318241714379),(454,1035947225669755014),(455,1747451636638908488),(459,20106683054462959648310726340427186210),(460,4169414564054959407136),(462,128656686407827),(463,65289410679054060817121415),(464,1058472919917772935),(465,9187564032779678744752),(467,132503030603822),(468,413),(469,9150666050926625734753),(471,123157785034785),(473,1711436585998622827),(475,1486230763086635018),(476,138552290164795),(477,123323420653510604347793440),(479,132506923409578),(481,463918595677175822),(482,132505379938511),(483,2535600812172690388554471153336337),(487,136905372737696),(488,2515288693821595278891962281033762),(489,1085481323139809415),(490,767597786022712930382746411058),(491,767553050712515421802133209120),(492,114912522731674),(493,9298244509318241452204),(494,1139543212648169641),(495,129206509445262),(496,1135039612953878753),(501,8486430115488344629263),(502,1085485721588998279),(503,826978101976098343806891646990),(504,1504245711217672206),(507,136905037275306),(515,1751918947952836614),(516,67707446794747194811015200),(519,1058470171139063982),(520,299615645351251836144286187552),(521,1625818158386462726),(523,824254950284402785),(526,1035951623716331725),(528,102816552427690),(529,123709286916303),(530,563012082338488352),(531,1040445326933696657),(533,62128917176352),(535,132506252378321),(536,123709286916241),(537,1657386792527863825),(538,139104396075184),(539,72541969292388725611036686),(540,421967084667289578646179748031015021772834),(544,72845455409661261185933454),(545,166029410197518),(547,1522263958689046546),(549,113652235457531251960594505),(550,1472695771055865862),(552,1396146123604934675),(553,1058464123825021063),(554,106394622792125094088597536),(557,8634040110076361064586),(559,96218677321870),(560,1842004685469474822),(561,1040445325121503367),(562,12322888959833724805134),(564,2454461270237363581950908420382726),(566,8671010148973494280327),(567,76171514199766512648708300),(569,819698566112337952),(570,1540279456911474710),(571,255045873156951779398740230154),(572,1540278906820018198),(574,10470162465),(580,299613227610234533879222730786),(582,74962256262186367517638710),(583,7895909108658951888924),(585,1504245711217672239),(587,9335174026812435374233),(588,265743168031686678),(590,106394622638973023098249248),(591,1134986279256711183),(592,1080966177365033011),(593,119311441690777),(594,123159127375905),(595,128657893703713),(597,72846525437937515333279914),(600,1378133375436873746),(601,123705595469969),(602,136903761952921),(603,47834259308566),(605,16175014064),(606,428),(607,109414686451030577359183970),(608,1841990941238583302),(609,972895730300838038),(611,1843233),(617,1638557),(621,1085466478256726191),(622,1121528813467205789),(623,72844680538322124993282214),(626,24830951459),(627,1139547611030438069),(628,51512696454533265760872333295541813264),(629,10551929466763308433433),(630,1053968771675086944),(631,91282754872004453815599118),(632,421970241827277422997691553203412086816784),(634,3689565013364829323278),(636,4464621025927824343072),(637,463901001343385614),(638,554659401448975089958113263648),(639,9297978734806208741408),(641,1917155),(642,13872496542763753201752),(643,1288077325875019802),(648,138552291049550),(649,563012083009773610),(650,1008903635055484961),(651,1657439569421631536),(657,13577366650333239574575),(659,579418808948415062281202778248),(660,1117005966950203407),(661,138554170097770),(667,47832447057934),(669,123705259122711),(670,936862531476611143),(671,13282160193960348811304),(672,113260167282721),(673,13282196226605859799080),(674,1080977165501472815),(675,8855274856800871374880),(676,1085491219147604110),(679,9298276008123997814842),(680,9298240005718076661856),(681,842273747176341672),(683,1117024664621220008),(690,61146921975065661993044060364001869858),(691,7785300018),(693,127005807804470),(694,584378731421040985658298343599),(695,96723216208173269390852128),(706,277331515939561726010775109666),(707,117659958435863),(708,13429788193594314162220),(711,1121528813467541680),(712,132504976212001),(713,1139539913509134509),(714,1693419987324829752),(715,2072609),(716,8855504637148823773366),(717,968387733096882311),(718,138554371817644),(719,100614307520609),(721,50180385210601212298850143197112451078),(722,1693419988130267224),(724,614085966194455548264196816928),(725,1657386792527921232),(726,1657386792527921200),(727,1657386792527724592),(728,1657386792259289136),(729,1693419988130267192),(730,1823983689890152463),(732,1751932692922064902),(737,202317723639856),(738,1058464123824873619),(742,199018785882147),(744,1585333595798167584),(746,1657386792058101839),(748,65289927264466360981422215),(750,112443752373287389384572978),(755,17530678889124769464139782),(756,23878424912839258813906959),(757,130869909538296972991266830),(766,3367558182780851589346452151154772564425146402),(769,8855369496720516964464),(770,1693419986251063352),(771,6510280736),(772,30790016974870),(773,16107044897),(774,1085497266461343889),(775,130304208887976),(777,1346594981489491974),(780,143617366974359995321851920390),(781,15033663521),(783,10551902445167423258650),(785,424),(786,508960090113040416),(787,420),(788,9298276029016866521177),(789,16980377633),(790,32438948806682),(791,68725987016736),(792,136901748490410),(794,1855545175393804320),(795,13429720619805338624043),(796,8633913992795529773191),(797,1135043461646614556),(798,265738769448304654),(799,8633913987295756763182),(800,14315123789751604543522),(801,132506251821089),(802,16174415905),(803,15089887040847405711394),(804,3481963),(805,1053955575052951699),(806,247614305056154502556540813318),(807,3514655),(808,3547451),(809,1135039612953886928),(811,544997684231667760),(812,623996742093032377856596467912),(813,1585335794821365792),(814,2147696662),(815,932341891634372743),(817,12618036865013211848759),(818,9298122867039265226784),(819,931005871798895180185370263648),(820,1117024661197946937),(822,1117015865104793657),(823,58830784872486),(824,9150666037730405523488),(826,14794739135668052885538),(828,7785431122),(829,5030631862445306618670890688569376),(830,3186983),(832,3186987),(834,12550815901),(836,1080977167783157775),(837,6510215200),(839,1139543212648112304),(840,24181431311148993462222862),(841,3547439),(842,2271877479334687806636249575604240),(843,7637758287067730985106),(844,3186995),(847,3350835),(849,117659959230487),(851,8633913996085943459883),(852,3547447),(854,129206509060238),(855,108203325476540737525571663),(856,58830784905258),(857,1035908187906162790),(859,8855473096552094556231),(860,1035927976699158551),(861,138553901416550),(862,3547457),(863,26391433527334),(864,15100747921),(865,3187043),(866,43433863675926),(867,12064621012759039246370),(870,1121520013012082833),(872,3318087),(877,139104328564848),(878,3481935),(879,3514703),(880,3285329),(882,247605539200129040543652315146),(883,3318099),(884,7600878292671192629274),(887,3514711),(888,1080944184179867760),(890,1441182120080048145),(891,3514721),(892,3285353),(893,931005871798895159290219675704),(894,1116972981198831736),(897,72544035498868367010684970),(898,3449191),(899,13208413748962376736809),(901,9150666052578712027296),(902,1053941280395296874),(906,1630361895557537869),(907,1612345298024603689),(909,1053968769124950074),(911,481917599077490714),(914,544988887064903712),(916,1121498023584948377),(917,1053968768856514614),(918,15053047625036465766440),(919,1693422187489067064),(920,1116992773346951200),(921,1414162722278686746),(922,7261726632733512488302100442046562),(926,931007081019835672894481694776),(929,59380809392170),(931,91277847448039477437923375),(933,432),(935,15053083657681976754216),(937,8486322008206566809616),(938,9298244509318174343337),(940,1040428282691068039),(941,8634112167667311427626),(944,14905446625006609326090),(945,66524144861216),(946,8634112156669644849190),(947,13208413754460539248678),(949,936862535503691847),(955,15100739617),(958,113812741693455),(964,886435798775119776134115835951),(966,120906233110589793607516210),(967,138550948839478),(972,98967590625448),(979,14563418144),(982,14564114486),(984,8855495585962928758799),(987,113813010727054),(996,819735405792378934),(998,837749804301860922),(1004,15101206735),(1005,842273747646120104),(1007,1035945575999725773),(1013,1139528917453496519),(1015,1013429227600077003),(1016,1540279456911474743),(1017,9335169525961721282732),(1018,9298276037810811961432),(1019,936862535436583047),(1020,1843400),(1023,139104395862161),(1025,102816082509963),(1027,138555109081147),(1028,136351656902713),(1046,98967926169768),(1055,116562259992721),(1060,1121520016233693344),(1105,118211057508499),(1109,196819561537571),(1111,113813011112078),(1115,9150621011627119288416),(1122,896344759624742151614636867626),(1123,3481903),(1124,1058448728716075162),(1130,13624631466),(1132,1135043459364593742),(1136,8855473062466563088465),(1137,3481959),(1139,544999334170386520),(1145,3547423),(1146,1058448728514674830),(1147,11142297321521979711530),(1149,1441214006924009504),(1153,114363101986887),(1155,15033565217),(1158,1396182408629731366),(1159,12550750355),(1161,1139543212648317130),(1166,3449143),(1167,8855473083357954695207),(1171,1134987379708313724),(1172,1008886590141939808),(1174,8634044613675988443274),(1181,114363102478471),(1197,136354475212833),(1198,16912957596),(1199,126456320720998),(1201,138554169852010),(1202,13208413754460270542886),(1205,129206710821018),(1213,132505715417264),(1214,1116992771535577142),(1215,1139543212648317098),(1216,2072776),(1217,1040445877024571527),(1220,3449203),(1221,968389381894357081),(1224,1053957775351300234),(1228,118211325395022),(1232,1135037413930401964),(1233,102816753819802),(1235,1117005969499996217),(1241,3416435),(1242,8053899350),(1243,16710942806),(1244,1117021357562339383),(1246,1666400589724663858),(1249,13208332681418425950255),(1250,1396148323836420118),(1252,9150639005139001606187),(1253,1884387),(1259,2373289537630070031098943830769682),(1265,68727597629496),(1268,129206576603334),(1269,1914056233065988110),(1271,819734300642893839),(1277,13356005721448725102666),(1281,13577312604388730871887),(1282,12987052816778052313120),(1287,1842040973782482978),(1288,13208413754460270772294),(1289,7302553858654636807934968194465862),(1291,1396163716999209010),(1293,1288072926284955665),(1296,66526963695648),(1298,9298240006267967471818),(1299,792729753094414482),(1300,14315123789751940145186),(1304,139104865435768),(1307,1288114711418036256),(1308,12550619187),(1313,307042983687456028022492430370),(1315,9298244509318174605513),(1317,71032730767543314557501601),(1318,132506990485703),(1319,132506990485680),(1320,130305953980587),(1321,1378133375638200343),(1323,132506923581645),(1324,13318999609771288756258),(1326,14905419600110645796898),(1327,188022327394323),(1331,139104865886381),(1332,819754099772031030),(1334,12550750365),(1340,8892380109248801398926),(1341,1135039063265132751),(1342,13557522579),(1344,8486322025257252274310),(1346,932341891634348177),(1358,1396148323836420134),(1359,14362820694),(1361,11031603344631304355874),(1364,11806425144171730042905),(1365,29922832695026112912244742),(1366,544997681010171936),(1367,106394622638955428831830048),(1368,117661301424274),(1369,8486511180284925698087),(1370,9298244509316563935374),(1372,1049465171377447046),(1374,1121528814205796553),(1375,113259361722383),(1378,138553498763360),(1379,927843788289327131),(1384,12322934001327489499150),(1386,6899902037667010003090),(1387,842269349062525062),(1388,842269899086971035),(1391,139104865845428),(1395,8634004066435935133834),(1396,842274847358926994),(1399,1139544862251368620),(1403,1053969871657287846),(1405,96768768532615),(1407,1585329197751590944),(1408,13577348635934797389872),(1409,13577348635934797389871),(1412,139104932954293),(1413,139104597450987),(1416,13355929156955920621615),(1417,129206576603278),(1419,1117024664621293736),(1424,1139543212648317083),(1425,8634085150470546735193),(1426,8633913992795529773222),(1427,11806461172968749006865),(1428,128104850071694),(1429,9298280541963685331113),(1432,927841582420713487),(1435,102816619380883),(1436,1612347497450889254),(1438,59487841451501625295229686656497401895),(1439,96768767614991),(1441,9298194954321929101383),(1442,14094123083),(1443,1135035757280157795),(1444,9298276032309361516649),(1445,936862535235526801),(1455,1135039055613829232),(1460,1053955572838252627),(1461,102816753828010),(1465,8486430115490425069607),(1472,1035926881885814886),(1473,9150620988537844391975),(1474,1396163716999208998),(1476,968367938397724810),(1478,1008919572671488015),(1484,126454038577185),(1486,129205167055005),(1487,747805852612901954708832616486),(1488,1085468127255675049),(1493,129206576603151),(1494,1058460275534323857),(1496,1040445877024596103),(1497,2069053383298060412922936460328966),(1500,129206576603271),(1504,842273747377537158),(1506,14362001441),(1509,64684246671374755394920582),(1517,891425031574052344718489354278),(1520,767614100285683728870908674075),(1523,503638508511075218679651362702857299361826),(1525,1139543212648169648),(1529,13429788193594314154028),(1530,936862535235256395),(1532,1010267275345448851108805279782),(1533,487304290122605574901487157182466651111458),(1535,65289705903524282327285908),(1536,1116992773615460380),(1540,75264229273503114548084790),(1541,842273747645841542),(1545,108202661326189092844003375),(1550,16980181173),(1551,1121528812259319953),(1555,1139542662824951925),(1560,138554572505200),(1570,8264983604474263158880),(1574,1288072926284922897),(1578,594245071879327059109264850984),(1579,1085491219214500000),(1581,13208350699117684908079),(1586,837755302261776400),(1589,9298122867041077305433),(1591,9298240005716868702286),(1595,9298212957725321977899),(1596,12281905238),(1602,8855139796093801996316),(1609,1085481322938507406),(1610,8633913992243559088167),(1613,1360149213027319846),(1614,932356183070220359),(1619,916151798998420677817390448690),(1621,129207180583113),(1631,1504317179809054790),(1632,1117021358502240355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac3b884051759 0x15cc1d4872704f2 0x47420783c10ad2 0x272c419882f0a62) (w 0x47602d800f1462 0x6e450d813305c5 0x126454e84f1064e 0x21440e86690942)) (q (w 0x220c44883030bee 0xea437988570fca 0x189c48e84bd0c9e 0x115454f412b80b6) (w 0x1f3c208416d8bee 0x79e0f3840b109e 0x9dc07e83251765 0x1d8c119890d04e6))) (q (q (w 0x21ec3ee88190536 0x7ce313891d10a6 0x13e41928495068d 0x213c40789a70ec6) (w 0x7cc29888ab15fe 0x28c409581e702da 0x1c141d486f3001e 0x4ae02d811d0c4e)) (q (w 0x8c30183df1301 0x2a7c202872483cf 0x8162cf85f71772 0x264110c1250d59) (w 0x8ce40c877f0602 0x2c4c04c84d91909 0x8cc29885ab080a 0xca40f38279040a)))) (q (q (q (w 0x15a42b8857303f6 0x1c9c095840f0782 0x28c44e5811d0752 0x13f208ec05b001e) (w 0xc62095c86d0fae 0x5b208ec11d09b2 0x5b600783a90de6 0x1c1c137832705c5)) (q (w 0x19a440e85010932 0x1c1442b8891112e 0x16c11c81eb0c4e 0x1bcc57f880e83cf) (w 0x14040ea42338752 0x2a7c077848500be 0x6bc16a805f89f2 0x14c4119829b05e2))) (q (q (w 0x2d407181e703e6 0x1c1448e816d010a 0x3c08e86271312 0xa3405840b580b6) (w 0xbdc17c8081048a 0x151c02c8b030ece 0x20c4419882f0e36 0x1c9c41587cb106a)) (q (w 0x16c31387050752 0xc9438b828c81c7 0xe24058855f0102 0x22744e480590a02) (w 0x221c3f488931132 0x5b601b86270e0a 0x223c43d87dd0bf9 0x18dc14f862c83ab))))) (q (q (q (q (w 0x190439185b9080e 0x2c0c455850d0c8e 0xbe404081d50a62 0xc94193863d0c6a) (w 0x5b436d826d0712 0x4c0e6803701c6 0xea439382c90756 0x1d2c34986270e0a)) (q (w 0xf8c02d823903d6 0xae4363837481c7 0x1bec24d802104e6 0x1d9c3838763035e) (w 0x202c16d85a90576 0x20c4419882f0e36 0x1cfc41587cb106a 0x8631387050752))) (q (q (w 0x1d8c1788aad0625 0x21ec3ee88190536 0x5b6313891d1122 0xdc54e809d1929) (w 0x22c334881d0de2 0xac313891d0046 0x7362028a208047 0x2c419280810519)) (q (w 0x16458181b7836e 0x7345a580370d4e 0x1cac3b38a1106ce 0x1c9c40d88150ede) (w 0x22ac1d4827907c6 0x189c382816d0a62 0x17c24c41cd80b6 0x73414d82f1035e)))) (q (q (q (w 0x28c40b680230a62 0x2d41f180e30042 0x47431389890e0a 0x95a010c05b001e) (w 0xdc2d8856304be 0x213409583e707d2 0x8e03b83a90e4e 0x1c9c5818201036d)) (q (w 0xf8c015863f0752 0x5540d980770046 0x4145088767116e 0x1f5c43b887110ea) (w 0x8427688731052 0x8e4327870503d6 0x3c08e84bd0c4e 0xb6c1b0400f80b6))) (q (q (w 0x8642e983bb0bee 0x20d441b882f104a 0x1cfc379882b0f96 0x8602d800f0752) (w 0x1e1a011c32b1129 0x105c2fb81990126 0xc94188405f8b3e 0x222c02f8037011a)) (q (w 0x8c34984bd0c9e 0xcac3a5859f0026 0x286a049c8070772 0x6f434a86410b72) (w 0xc9419381c103b6 0x222c3f6829b121a 0x13fc19588951042 0x840498511100e)))))) (q (q (q (q (q (w 0x247425e864f0b42 0x59402d800f0c4e 0x54c2b44021801e 0x24e4e588370782) (w 0x3f405ac5b90c81 0x1ccc13a8271064a 0x1fb441084e9041a 0x13fc0fd832b1116)) (q (w 0xf04102823d0ae2 0x272c11d8093081e 0x189c48e83a90d6a 0x59402d874b0ca2) (w 0x8601085a1001e 0xac2e284530f99 0x126c10f85b28127 0x239c39f874d092a))) (q (q (w 0x20bc29885d30752 0x1f2c41a8833106e 0x2bfc53d885a81c7 0x272c44f83a90de6) (w 0x3c02d80e30656 0x8600781650042 0x1a2c2bd83c70835 0x1b841dd8173017e)) (q (w 0x41634d869f0d32 0x125424487150d15 0xbc42a785b3067a 0x32c08282a10592) (w 0x7ac19c844b0b96 0x1bdc39f87051312 0xea431382390b42 0x38c2e984bd0cf2)))) (q (q (q (w 0x20c441b882f0e36 0x38e41587cb106a 0x22540d6805f10b5 0x1c74130858880bf) (w 0x2ec04685b90c7a 0x216c216893a820b 0x1e1c1e683b1020a 0x31dc0488b110162)) (q (w 0x167c009805f006e 0x14043f6888b0b42 0x8e40f588951136 0xc9c07b89d680bf) (w 0x285c2e785cb064a 0xa6c17887070c12 0x1c144c4805f1042 0x1d2c28086270d52))) (q (q (w 0x228444587ed1136 0x3c01080e3112a 0x84071832b00b6 0x18a202fc05b001e) (w 0x41c01a411d8bee 0x216c3d180970072 0x4742ca862505f6 0x25e5a488a10b3e)) (q (w 0x1cf4077843f1315 0xbc430485cf09f2 0xd9c04b88210536 0x1d9c50887870366) (w 0x227c2808b4904f2 0x1cfc44a88a11136 0x189c4c487050752 0x16c071805f0656))))) (q (q (q (q (w 0x3c0b28021001e 0x157c5f980b0801f 0x1c8c39d85dd061a 0x262419283270c8e) (w 0x76c03140218c4e 0x140416f802103ca 0x5c028832e80bf 0xc3432e81550162)) (q (w 0x1cec2ee829f061e 0xc941938647033a 0x189c4c484bd0c9e 0x1ee40bb879a812f) (w 0x694266800e81c7 0x8bc1e8400f801e 0xbe41a18b010b62 0x16aa08ec53105ee))) (q (q (w 0x10020a9c7150aee 0x38c438416d878a 0x1e6c182877e81c7 0x141c24641ad90e2) (w 0x25604a8036835f 0x10a455a86590a91 0x101c52e8172836f 0x5ce19c80810b6a)) (q (w 0xfc41e5805500d1 0x73607f806988ca 0x18240c180c70bd1 0x79e03b86ac83ab) (w 0x7ce28380a5024a 0x3a102c2e10c89 0x3e00784c700c2 0x18634984430bd5)))) (q (q (q (w 0x836176827705e5 0x1a210cc0890521 0x17b400740698dbe 0x8ce2f8800e843f) (w 0x25fc10d82310869 0x8c605386068437 0x12f436f83ef0305 0x118444182308477)) (q (w 0x60c0aa823b01fe 0x8ee25e864f0226 0x10ac44181130461 0x8ec0448083069a) (w 0x12f4377836d14be 0x8c626c8ac68113 0x2faa0eac1d50cb9 0xd3c326423b8ffe))) (q (q (w 0x86424584b70106 0x181c1b68101014a 0x1f2c41788251016 0x193c1d486f31056) (w 0x14242ee4253897a 0x4c4174873b025a 0x4042838a1700d6 0x247425e864f0536)) (q (w 0x19ba035c6271312 0x206c395836d167a 0xa1411d806b1032 0x1c142fd819106ae) (w 0x77a096c6170c4e 0x3fc08242578f4e 0x1cac36281131622 0x1ac01b821b1036))))))) (q (q (q (q (q (q (w 0x94c12b8191025a 0x17ec30b85ef153e 0x7ac31387050b42 0x8cc10f89cb0472) (w 0xcac44d4105801e 0x1ae195806a825b 0x3fc230807d0699 0xd3c09e80a714be)) (q (w 0x206440a860706da 0xea4379819100d6 0x1c1425e86ef0c9e 0x2a7c12983b90c4e) (w 0x87c082807d8bde 0x416119800f0bf6 0x22209ec5ef001d 0x22640c880f0f8e))) (q (q (w 0xa240c5806b0461 0x2a7c12980890a0e 0x189c327891d027a 0x3c2fd821f097a) (w 0x1f2044c1050466 0x3c2fd8089043e 0x62c0e1407d8466 0x271409882d903ba)) (q (w 0x1df40ff41918536 0x2ffa0e1c35d0306 0x25ac4f4816901a2 0x4e41bd8cab084e) (w 0x34c1e0815b09a6 0x172c22b844681a3 0xec435840d38b9e 0x5a61e683b68273)))) (q (q (q (w 0x7040c1801b12c9 0x6e313870501fa 0x63402782270411 0x55400b830101ee) (w 0x1b145b982d883bb 0x10b404c84408413 0x60c59f82d88133 0x82210dc627123a)) (q (w 0x34a118c037081e 0x7e404740d385a2 0x1f2c015806d053a 0x2cc11e83a90de6) (w 0x20c40c1806f0e36 0xdd2047c3e3105e 0x40407e80f7089a 0x95e289829684a7))) (q (q (w 0x21c14e8293028d 0x189c48e818305b2 0x95c1b9814684df 0x1d9429a829d0526) (w 0x20ac0de878905b2 0x20c4405882f0f96 0x95e3138705123a 0x14c112832f0ec1)) (q (w 0x3f40a684fb022a 0x154568422581ee 0x3192041c08302aa 0x193c32e8ac7189a) (w 0xe2c1fd4271897a 0x20bc4e1852f06ce 0x27a2139c71b0f12 0x8744c0858b149a))))) (q (q (q (q (w 0x214c6538858843b 0x10fc5a280b084eb 0xa1631389890b9e 0x10a43fc854d0ca5) (w 0x71e0e38036851b 0xda10ac215006d 0x27401b41cf839e 0x74e0e98036813b)) (q (w 0xda04fc23d013d 0x96c01b425584aa 0xa0e141803684b7 0xda12ec25d006d) (w 0x94401b42138426 0x72e0e5803684a3 0xda140c281006d 0x117c01b424f849e))) (q (q (w 0xa7e53c80368523 0xda15cca81006d 0x289c01b42bb9006 0xb6e47a803685ab) (w 0xda16ecafb006d 0x18e401b42e19652 0xc065ce803685c7 0xda181cad9006d)) (q (w 0x8f4207430d8ada 0xc4e5d08036861f 0xda18acbc1006d 0x2bc01b43198eb2) (w 0xd1e4648036815f 0xda025c23d0095 0x2a1401b4015802a 0x3c607880368697)))) (q (q (q (w 0xda1a7c463006d 0x166c01b435789be 0xd8632f803686bb 0xda1c5c697006d) (w 0x42c01b43b789b6 0xf1e11e85268217 0xda1e5c4ab006d 0x11401b43d188da)) (q (w 0xf9e2208036808b 0xda1f7c453006d 0x2e401b43f195ae 0x102e59280368173) (w 0x9a20c0c181006d 0x9ec01b4269847a 0x103611e843684f7 0xda036c06d006d))) (q (q (w 0x66401b440f8a2a 0x23e04780368333 0xda04cc099006d 0x86c01b44118c06) (w 0x8c611e82308437 0xda11ecb4b006d 0x345e240378126 0x10564e5830e8127)) (q (w 0x97220bc42d1625 0x342fc44198366 0x1d2c47981f28837 0xa2215c2c90052) (w 0x10de16481f383e6 0x3c215c5ef0855 0xa40448408887b 0x18ac21e82c9027a)))))) (q (q (q (q (q (w 0x63408185a2827b 0x6f447b82d90532 0x23dc02781788533 0x5e63e5882f022a) (w 0xc9c14c87dd17cd 0xe2415981790536 0xea435a826d041a 0x26243a586a90d26)) (q (w 0x14242e541798c4e 0x30c30942998a1e 0x5c0c682270416 0x2a7416982d7009e) (w 0x10260de811511ee 0x2a7419281b517cd 0x20bc3ee829b064e 0x102221ec26d0812))) (q (q (w 0xd1421e440984da 0xd161a28a9c887b 0x2d209ec4cd0279 0xa2428380190316) (w 0x17bc01440b5814a 0x10f20bcc1790883 0x1f221ec29b0532 0x10ae00788290856)) (q (w 0x3f432085b903b9 0xb7c24c822b064a 0x262414c874b11e6 0x10da0eec29b0c4e) (w 0xcac43c807d0bde 0x4f4007874b11e6 0x105403e442b8856 0x1720b2c13d02ca)))) (q (q (q (w 0x4f41d784378656 0x5fc366442b8856 0x4f44e58a7a8897 0x141c19f8262889b) (w 0x20942f78029014a 0xc8c32786ef089a 0x1f2c41788371066 0x98e007813d0592)) (q (w 0xcac19484cf0f81 0x4f6215813d04c6 0x133c264843108f9 0x98e0ad84cb1092) (w 0x4f609e800f0856 0xac2e283ef124d 0xb2419487c103e6 0x25aa0f9c74b11e6))) (q (q (w 0x141c09286ad02a2 0xa401b895c82a3 0x4f4164821d02a2 0xde414874b11e6) (w 0xf8c52b836903e5 0x272c187803682a3 0x272c1958150806f 0xdc187800f027a)) (q (w 0xc342de40379396 0x5462c6841f077a 0x241c04cc3a70131 0xb2409e8037082a) (w 0x1fe4525858e806f 0x10a40a8884903c2 0x4f401b800f1396 0x4144144037882a))))) (q (q (q (q (w 0x20b42f08b0a820b 0x25fc4c0868f0506 0x1fb4035887882a3 0x17bc014832b10b6) (w 0x272c2fd82c902a2 0x4f401b800f020a 0xe9c11d843680d7 0x4f403583af120e)) (q (w 0xec465f8abc80d7 0x7862c589131302 0x17bc01481010461 0xb24007874b0d52) (w 0x59403541f38536 0xd12118c16f02cb 0x59411888291566 0x1ac3a586a90592))) (q (q (w 0x20bc609882480d7 0x13619f804c82cb 0x23cc080821914be 0x1f2c25e86ef0e96) (w 0xa41b681e1106e 0xb2441788250bde 0x1b7c4e58037027a 0xf5a0f0c00f097a)) (q (w 0xa6c14c874b0d52 0x17bc01486271312 0x54419583b90fda 0x272c01b800f03c2) (w 0x7ca01bc2c9027a 0xde01b81e11396 0x1ac01b815b079d 0x28c01bc00f027a)))) (q (q (q (w 0x76c0c5843880d7 0xb7c54e8327064a 0x262414c874b0d52 0x2ac2051c29b0c4e) (w 0x9b42d6413d8782 0xdc2f6806a82a3 0x1ae03e8828806f 0x40403641db875e)) (q (w 0x404047850680db 0x1d2c47988331052 0x3c2f78029006e 0xdc036408f8592) (w 0xac047829b00db 0xb2400785ef0052 0x2ac4033825c811f 0x1dc09281b30016))) (q (q (w 0x60c283828900da 0x23c0ed829b0202 0x23cc16485ef0052 0x2e007874b0d52) (w 0x19e04981010669 0x2152005c00b075e 0x1bcc439889715fe 0x1334005406d8752)) (q (w 0x4460888890811f 0x2a0edc0b50051 0x161a005c08f034a 0x1b343c0408f8bde) (w 0x6960ad82c702d6 0x51c33a829d0f19 0x13bc64d822700de 0x6f4298853505d2)))))))) (q (q (q (q (q (q (q (w 0x1e2441888330a8e 0x1f2c415882f0e36 0x1c143a586930592 0x2c01b86271312) (w 0xb240bc889683c3 0x7844c4829b0532 0x17ec01b86270016 0x2c44b8aad1132)) (q (w 0xd0c54e4179806e 0x257a0f9c1bd0e8e 0x7840bc81f309b2 0x2c3a586a90d26) (w 0xac433c41798c2e 0x326c23881470b9e 0x270c29a810301f6 0x20c44198257037a))) (q (q (w 0x20ac417871b0f12 0x1c143a586930592 0x2c01b86271312 0x10f4178840881f7) (w 0x1aa43498897111e 0xdc31389890e96 0x24c07d86170016 0x1ae419a410382f2)) (q (w 0x24c07d810303e6 0x1aa434982c902f2 0x209207dc00b0e96 0xfa4202807707fa) (w 0x148c27783670762 0x20dc0de89c313f6 0x20bc38d88311066 0x1d2c34983a90e4e)))) (q (q (q (w 0x8e40f586270e0a 0x40e07d800b006e 0x5e607d80370a55 0x5e4011c1f30045) (w 0x1aa400580fb0206 0x642005c74b0d26 0x29428381330032 0x2a07dc2890202)) (q (w 0x17b4005405b80b6 0x6341b7400b80b6 0x15d419e856480b7 0x225c136856e8207) (w 0xcf4393856482f3 0x9b41c483a905d2 0x97c2054191955a 0x1e9c13341e18366))) (q (q (w 0x20a4035800b001e 0x7ce149834080d7 0x6cc0eb82d303b2 0x97c115840b05c6) (w 0x185c01b82c905be 0x2c41587cb00fe 0x150a118c74b0d52 0x2ce40ec839514b2)) (q (w 0xb8c0d981d70eca 0xcec19b825f0816 0x17ec03f85a105be 0x20bc418882b0f96) (w 0x3c01b86270e0a 0x7ca11dc2c90016 0xb7c169822b04ca 0x23da0f9c74b0d52))))) (q (q (q (q (w 0xada115c1fd04c2 0x7b416f81f3066e 0x185c00585a10e36 0x6f441587cb0bf6) (w 0x8ac31389890e0a 0x20bc007874b0d26 0x77212bc0371062 0x28c0c581b900be)) (q (w 0x7ac3a586a9153a 0x262414d82990472 0x12bc0ed41b98c4e 0x1e740448267064e) (w 0x1aa447982c910e6 0x262414d82990e96 0xbb417782e90c4e 0x3c2fd806b0372))) (q (q (w 0xdc00585a10c2e 0xa64280809683b7 0xbb431389890536 0x224257826683bb) (w 0x21c43cd80fb0052 0x1d2c35488f30592 0x17ec03581b905de 0x2c2d08617001e)) (q (w 0x1cdc37c8bda8113 0x14040ee85dd0316 0xba417681db0112 0x17ec30b85a10372) (w 0x2c31389890e0a 0x226035829b001e 0xdc54e81e105bd 0x2c3a586a900fe)))) (q (q (q (w 0x7ac280802081f7 0x262414d82990472 0x2220dcc2ed0c4e 0xc42044c00f0bda) (w 0xb7c0dd83250486 0x1aa44798693153a 0x262414d82990e96 0x76e03580890c4e)) (q (w 0xb240de82890881 0x820eec74b0d52 0xc9c0dd87dd1556 0x1c7c098813317c2) (w 0x17ec0ee888f0402 0x7ac3a586a90d26 0x262414d82990472 0x76c17482ed0c4e))) (q (q (w 0x1ac30b85a1006e 0x17b4044800f0016 0x8ec1184021801e 0xcec3d5406b84ae) (w 0xbbc0f6879102ee 0x20ac38d882f00d6 0x2c2d080370f96 0x1c1401085fb0c2e)) (q (w 0x1ae00786271312 0x138c4af408981f6 0x8454e8089037a 0x86035874b0d52) (w 0x1aa447983270169 0x262414d82990e96 0xa417682e90c4e 0x1ac01082c90bde)))))) (q (q (q (q (q (w 0x18ac00785ed001e 0x1e40ae4021899a 0x1822035c74b11e6 0x7041978333053a) (w 0x674320871117b6 0x1c1419c833d141e 0x1bc02640798c4e 0xa408080a5088a)) (q (w 0x23cc16485cf0bde 0x13631389890e96 0x55c5ed806f0825 0x13414e82cd0596) (w 0x1dc437a806b00f2 0x168416481050132 0x1d2c47983a90d6a 0x3c2fd86270e0a))) (q (q (w 0x20c441587cb0016 0x20dc41780370e36 0x6e444a40898042 0x17a05ac32b0fda) (w 0x7ac19580a30fda 0x262414d82990472 0x4b402fc0b50c4e 0x8400585a10112)) (q (w 0x22600785fb006e 0x1c1416f8339056d 0xbb45fd40a38c4e 0x8ac05182e9016b) (w 0x1c6c4178837037a 0x16843e5882b1062 0x1c143a586930016 0x3ee01b80210c4e)))) (q (q (q (w 0x3ec082c0230259 0x1aa400785fb0112 0xdc010874b0d26 0x22207dc3af0113) (w 0x1e2033c0fb00ce 0x5fc3b886f500d6 0x2c2d0895d09ba 0x20ac3e583a90d6a)) (q (w 0x8441b80371062 0xa32035c00f0bf6 0x19c00780370042 0xb3402640798016) (w 0x5dc03c86c104e2 0x3c03582ef0f22 0x20c43e5800b00ce 0x20dc41780370e36))) (q (q (w 0x17ec02f404d8042 0x4b400585a1001e 0x17e01b8021009a 0x19c00583cf001d) (w 0x14aa02fc05f02b6 0x1aa4349804d0046 0x17c01b80210e96 0x59421482728047)) (q (w 0x2c03382c90e36 0xdc01086270e0a 0x414011809300be 0x1d2c34986a900be) (w 0x11ba005c0370042 0x315a010c3c50fbe 0x1cb2011c43b074e 0x17b40054037941e))))) (q (q (q (q (w 0xd8c08d400b801e 0x15cc219876f04d6 0x207453d83c10ad2 0x2c40983a90e4e) (w 0x13600785f11396 0x6cc0318535012d 0x9ac04d405f8c7e 0x1f1c40585fb00be)) (q (w 0x2c40d881d102a 0x3c30b84bd0dee 0x2c40c872b0056 0x8cc005878f009a) (w 0x8cc0b8404d843e 0x136005804d00bf 0x1ea400583291015 0x8cc005804d099e))) (q (q (w 0x1eb40ef878e809b 0x19e1f1800f0016 0x472026c233009a 0x1ae1c483a90e4e) (w 0x14f203cc4150099 0xc940754089880a 0x9b43a583890d26 0x3c2f6807881d7)) (q (w 0x25c34980de80f3 0x1f1c395874b0712 0x17ec40d8171102a 0x1a9c40e880b001e) (w 0x3aa04bc00b009a 0x1a9c19580970a32 0x20543e3880b00f2 0x134005881d02e2)))) (q (q (q (w 0x109c04f404d80ce 0xac1e0898107be 0x3c2f8804c80cf 0x186439c85dc801f) (w 0x13604380810b6a 0x204a03cc2b30205 0x8cc007800b00fa 0x2e005805f03c6)) (q (w 0x216a007c59f1251 0x2a02fc84d0c5e 0x272c0f8407d8616 0x2a04bc00b0782) (w 0x272c04fc57111aa 0x1e0206fc00b042a 0x8f41d888e10d62 0x1a2c0fc840507f6))) (q (q (w 0xea437983630fd6 0xcdc52140eb8bf2 0x1d0c19d80b1079a 0x1ef444b81110e0e) (w 0x20743f28891113a 0x11a207dc62311c6 0x199c00d851f02a6 0x21b443988b709da)) (q (w 0x3ac409887710e2 0xd8c1b2839101f6 0x17e423384d909aa 0x238c1d4873f0e4e) (w 0xf8c30b86230c92 0xa1200dc0df03f6 0x3ae00585011472 0x3ac081caff10a5))))))) (q (q (q (q (q (q (w 0xe7a075c3a90de6 0x13543388b890946 0x2bbc0ca82c51302 0x3ec07581410586) (w 0x2c30b81fb09b2 0x1cfc613866681d7 0xa413f860681f7 0x1b41d480fb01d6)) (q (w 0x84c07480df0036 0x106200dc62b0016 0x206c3b7876704d6 0x19a417882791032) (w 0xea435a810d01f6 0x186c210862311c6 0x15a075c00b008a 0xe5a02bc00b0ae6))) (q (q (w 0x280c13b884f134e 0x54c02b85ab1602 0xea439385311156 0x1404311864911c6) (w 0xea43798aaf0206 0xcec24a81d080af 0x4443838a050c0e 0x215c448889d0f7a)) (q (w 0x15c40e87e51106 0x238c1d486f301f6 0x186c03684210c46 0x29b4075800b14da) (w 0x6e00580df0036 0x100c451809d0329 0x2c450883b106ce 0x7ec31188e30a02)))) (q (q (q (w 0x228202bc00b0426 0x1cba075c8930a26 0x226444d827d1372 0x3ee1d4873f1036) (w 0x3ac02b83b31129 0x15e0fd83a90e9a 0x1c1c19e857b18a9 0x125424d87430672)) (q (w 0x21d444e889f0222 0x15c40e87f51122 0x188c47185f901f6 0x2bfc462405783f6) (w 0x19241d486f30a02 0x109442941058c46 0x4b608288950237 0x33c05883e5008d))) (q (q (w 0x215c44f81110776 0x4b440e87e51106 0x1d2c47983a90de6 0x33e075889c808f) (w 0x1d9c0ea82d10509 0x216c44a82f10a02 0x1f431188e31042 0x4b61d4874d0766)) (q (w 0x4b40888b5f0cf1 0x4fc4c8843f09ca 0x189c4c480470c76 0x11e00580fb019e) (w 0x4b643885510e85 0x12940fb86af0c15 0x33c09680470126 0x7ec109805701f6))))) (q (q (q (q (w 0x11e005862311c6 0xe2c0d987670d75 0xc7c18d890f027e 0x11407d862311c6) (w 0x2c00d80df008e 0x15c334810c80af 0xea435a85f9001a 0x2c00d80df008e)) (q (w 0x83404186e480af 0x1aec4108879020a 0xa6413a833b067e 0x4fc14782ab0c76) (w 0x1ad418f831b01b2 0x1b743a588f30752 0x11c31389890c46 0x20e005807d01f6))) (q (q (w 0x24c25286af03ed 0x3ec31188e30106 0x21dc21288a08107 0x20e041895b10b2) (w 0x20c18f813f1861 0x37c00d804700ae 0x1dc3db401b8016 0x208428380a5024a)) (q (w 0xa435885130762 0x15e289811a808f 0xea43798aff10b5 0xc7c005405780ae) (w 0xa04147821a8107 0x10c0668187063a 0x181c2428b230e52 0x206c2838101024a)))) (q (q (q (w 0x17bc014874b11e6 0x2c07487990c36 0x9ac052809a8087 0x2e1204dc8af00ee) (w 0x1304323801905d2 0x141c0528607014e 0x21ec3dc85770af2 0x1ac42b085cd1032)) (q (w 0x19243a586a911e6 0x26a00cc0290c46 0x1bcc00c809b8762 0xa43a588f30752) (w 0xec43db40198c36 0x10443588125014f 0x207406d88910a0e 0x1d2c47980430032))) (q (q (w 0x260401484d103f6 0x1e640ec84d90c36 0x17bc26a85991612 0x2c074801b01be) (w 0x21cc04d86b08033 0x260430d801910e2 0x1bcc2f7802909b2 0x37c3a588f30752)) (q (w 0x2f2a00cc1fb0036 0x1004091812106fa 0xd6c41f804102f6 0x1bcc0fc87808087) (w 0x10c269409b8752 0x1dc2428b230e52 0x17bc01480a50c0e 0x206c074874b11e6)))))) (q (q (q (q (q (w 0x225c04d89630016 0x1dc05385608087 0x206444a80a50aea 0x19243a588f3008e) (w 0x2ac204dc0290c46 0x2c06d88910272 0x4fc2f7809b014f 0x2252066c00b03f6)) (q (w 0x1ae432e40db8a02 0xa404d8047024a 0x7ec3a588f30bde 0x37c02180cd1862) (w 0x21ca021c0190036 0x144c02e4047825a 0x10c30584a703ee 0x7ec06f8019008e))) (q (q (w 0x10e151800a8033 0x2a066c2a50015 0x50c0054105842a 0x46e0a0800a821b) (w 0x2a090c13f0015 0x4dc0054123862e 0x4c618d800a825b 0x2a099c3210015)) (q (w 0x1f41054137863a 0x4fe03e82a08273 0x2a074c0e90015 0xa9c00541418426) (w 0x54e15d800a8287 0x2a0aec07d040d 0x2ba4005416595aa 0x5fe03e8a5282ef)))) (q (q (q (w 0x2a0dcc2db0015 0x268c00541c194da 0x7563ed800a83a3 0x2e7a0edca7d0015) (w 0xc0400541dd80fa 0x78e181800a83c3 0x179a0f8c07d0681 0x1f42f441f980fa)) (q (w 0x81e622800a8403 0x2a105c3150015 0x364005421396d6 0x4ee09d800a81b3) (w 0x2a10ac3470015 0x2cdc005421b8c96 0x12e025800a843f 0x2a00ac0150015))) (q (q (w 0x9640054231873a 0x8ee318800a8467 0x2a11ec5990015 0x164c00542578d0a) (w 0x9ae1ab800a84b3 0x1862108c2110015 0xcc005427180fa 0x9ce1e8800a8067)) (q (w 0x2a13ac4bf0015 0xfc40054045808a 0x6a603e81a884ef 0x2a05cc0b90015) (w 0x60400542798662 0x9f6605800a8303 0x2a13fc8a30015 0x1f4258400b8aa6))))) (q (q (q (q (w 0x89603e82248503 0x1320f9c07d03e5 0x37c036404d80fa 0xba416f407d8032) (w 0x203c3e785a7033a 0x121c57f868b0702 0x17bc01486070916 0x15e4584879903b2)) (q (w 0x1d0c2b9850d0aee 0x40c0fd83a90de6 0x1f407483a90de6 0x29a081c0190036) (w 0x20742f78029146e 0x29e0fd874b11e6 0xdb40928b6908f1 0x17bc01485070202))) (q (q (w 0x40c4098871109a 0x1bbc3a588f3014e 0x50400d80df097a 0x187a053c07d0032) (w 0xa1414e868b03f2 0x23cc10c81450242 0x30c405883b50e96 0x20743f288570222)) (q (w 0x1f4053804700ae 0x6600c81fb01be 0x186c0fb851300c9 0x7ec00c860b094e) (w 0xa44057401981be 0x8f458480d8808f 0x1cac2e7405789aa 0x19607b80c3018a)))) (q (q (q (w 0x1f628381250105 0x2084053c33f0f51 0x17bc014807d015f 0x15c3a588f30382) (w 0x1f606f801b0032 0x40e44d842510a9 0x174090850104e9 0x182c253861b03ee)) (q (w 0x6c00c805700fa 0x6606f86230c92 0x3b444c82371141 0x17a00dc6230c92) (w 0x17dc01940578c4a 0x9f408d813680bf 0x1f60a0805f04ee 0x5040a2c5f708b5))) (q (q (w 0xb920e0c3ab000e 0x3bc32e42198586 0x4940918219046f 0xeac0e780e90382) (w 0x18a41d980ea8383 0x7042fb80570206 0x7ec00a83a90e9a 0x1abc2fb885c80af)) (q (w 0x238c439887101d7 0x15c43b884d0c46 0x6400a80df00fa 0x3c08d813280af) (w 0xac022805f04fa 0x40e12f82f280fb 0x23cc0e0c07702a9 0x49410cc25d0e96))))))))) (q (q (q (q (q (q (q (q (w 0x1400381cf028a 0x3ac439423d8756 0x8f443b8871109a 0x1f400a862311c6) (w 0x17c406f801900ae 0x95c30d40578032 0x12940fd807c81d7 0xa3c28086af050a)) (q (w 0x129c00a895b01d6 0x188c471861b0242 0x6402b81f70126 0x5600c85f101be) (w 0xe0c20084050d15 0x15e14183608033 0x6604e80190bf1 0x1cac410897d0b91))) (q (q (w 0x12141c3865c80fb 0x1004224840503fe 0x2741ae838306ca 0x5404e83d30bf2) (w 0xf4c0048c1d158a 0x5405c809d00ae 0xb744bd84c28013 0x65460e85f906fe)) (q (w 0x15e00a81410236 0x2e2401e84ad0581 0x97c1d38731030e 0x307402b803d8282) (w 0x4840a0811b032a 0x3c202bc0150bf2 0x15c3cc80eb8382 0x1d2c47980150172)))) (q (q (q (w 0x4940a0811b032a 0x1d2c47980ea80af 0x1d8c294815481d7 0xd64078c25f074e) (w 0x2e402b80eb015e 0x243a588f3002a 0x4840a0811b032a 0x15e09b8105024a)) (q (w 0xf141e987df06c9 0xfcc1f340eb813a 0x17e425d848307f2 0x3340ed8991076e) (w 0x5413b80d501ba 0x41402b81230282 0xa1200cc01901ab 0x2da0c3c87309da))) (q (q (w 0x61424e8405012a 0x1cc01e839f0d16 0x135460e847b0902 0xaa415e817709b2) (w 0x504003845b1322 0x4141d486f30246 0x1ce6608892807b 0x1cc2e98b471129)) (q (w 0x159c4c485cf007a 0x644c8843f0c4e 0x5405c80d5030e 0xa3c0a0810503f6) (w 0x85a00cc0570246 0x11c534807705e2 0x176201ec28304be 0x1bcc303849d090a))))) (q (q (q (q (w 0x3c440940478752 0x307402385f880af 0x3c40574047857a 0x12f43278057008e) (w 0x4c406c81970012 0x46c0f183a70426 0x20c0928121021a 0x186a004c019002a)) (q (w 0x106c004401983c2 0x12d4351817c8013 0x4c415f8615090a 0xf2c09d811b0426) (w 0x25c1df83f70032 0x542f78029020a 0xe3420040198012 0xe8c07583c504a2))) (q (q (w 0x17bc26a826708ba 0x61c08f8664808f 0x9409b828f057a 0xfd412d81d7005e) (w 0x1e6420283d90c22 0x2e459585bd0b76 0x9604181fb0bde 0x4d4635833f091d)) (q (w 0x47c35181890292 0x4dc14782bd030e 0xd9c55c8031004e 0x178c30a85b70802) (w 0xa0c128882d03a2 0x11744d08071004a 0x11c010835b06be 0xa405c808303f6)))) (q (q (q (w 0x26401580190bde 0x2ba010c0150012 0x963a588f30a0e 0x94133814b0f59) (w 0xa401081250242 0x241c00480150bde 0x4da010c0150132 0x54c22d899101ba)) (q (w 0x8400480258bde 0x58c0cc40278032 0x206c40787c906da 0x1ba432e85070d72) (w 0x43408d874b11e6 0x17bc0148027024a 0x640108009002a 0x186c0908024804f))) (q (q (w 0x2400c8021004e 0x9ac4e581808013 0x2a00cc105042a 0xc4c00c81e301c2) (w 0x17c1054019820a 0x116a013c0090043 0x13540a083c903b6 0xbc1198254805f)) (q (w 0xb92018c0190bee 0x86c1ac812f038e 0x5042fb845b0286 0xc42f8801901d2) (w 0x75409b40198106 0x6407082830063 0x660048015004e 0x9dc0e781c104b5)))))) (q (q (q (q (q (w 0x48430d812505aa 0x6408d874b11e6 0x8dc17240278012 0x49412782df05ce) (w 0x97c00c81210c36 0x9c14180e103aa 0x1bf200cc009002a 0x64005400f801e)) (q (w 0x24013828301c2 0x144c4104009802a 0x1754427400b9032 0x94c3848a12802b) (w 0x31bc3ad40198666 0x15e2808734804f 0x60a02fc00708b5 0x1004241807701de))) (q (q (w 0x1fbc3ec87f906f2 0x17e4004844f04fe 0x1002038c08304ee 0x2742fc83830fb2) (w 0x9da038c00900e2 0x54c0418105125a 0x36a04cc0710bf2 0x4dc1478285137a)) (q (w 0x13340fd80fb019e 0x189c4c4843f0012 0x54c04181051322 0x93c01a40b780e2) (w 0x194c52783ad04a2 0x2dc21787f90b3a 0x1334074848108fe 0x41422d89910892)))) (q (q (q (w 0x264003808302a6 0xd9201ac00900e2 0x96a038c4230fee 0x2661ed835903de) (w 0x2072057c4cf015d 0x120a005c81b0016 0xa42548383015a 0x197407785070a76)) (q (w 0x2c056c4bd0c9e 0x46c13b809d099a 0x7ec01a81250012 0xe0c20040b7820a) (w 0x46c13b40d5813a 0x10a42fc80d501b3 0x2de01a8009016e 0x1e0c3c085130efd))) (q (q (w 0x286c29d86c1093e 0x12f432781550cba 0x356266800b004e 0x1dc04c80f1015d) (w 0x26625e864f02aa 0x49400480d5099a 0x2dc01a80e903f6 0x13142b840b7820a)) (q (w 0x133400440db9396 0x206c3b3881c81bb 0x97405681b31032 0x193c0aa80770572) (w 0x2b631188e3097a 0x6dc01e809d0345 0x1140f180ad0172 0x46c08681250012))))) (q (q (q (q (w 0x37401a80b701b6 0x13c113815c815b 0x1974032801701aa 0x193c092800902aa) (w 0x2b43138989097a 0x35601a80b701b6 0x2b406a80b90131 0x49400480db01ba)) (q (w 0x1a8a01ac0b7006a 0xa4374865d0d82 0x197408080ae8133 0xd620d8034815b) (w 0x190a057c2790125 0x422011c15b0046 0x41404f40b78242 0x9dc2648070813f))) (q (q (w 0x1c600485ef083a 0x1c4072809b12c5 0x7ec00580a500ee 0x133401484bd0c9e) (w 0x133c4e5809f0bde 0x1c601a80830012 0x17bc0148663060d 0x1b04266800b004e)) (q (w 0x10fc25e86ef0c9e 0x20c0fd81531322 0x26e00489cb013e 0x2f45a1833f0401) (w 0x17bc014845b08f2 0x26c29d865d02ae 0x8e44d984e50c9e 0x7ec26680270016)))) (q (q (q (w 0x1bbc4c8843f0106 0x272c04f8153097a 0x9e004803500e2 0x25c14680470105) (w 0x92023c009006a 0xd401380470276 0xa426680ac804b 0x49400480350bde)) (q (w 0x2401a8263004a 0x92010c021004b 0x82c01240278bee 0x84013814100be) (w 0x1972010c08301be 0x12f43278155002e 0xb9c081825a802f 0x197403b80ef05ca))) (q (q (w 0x9dc0e780b702aa 0x48c09280090236 0x1af425e864f0042 0x4c4013c0250e96) (w 0x11e0e78218806b 0x494023810d04f9 0x9401a8021004e 0x260108009016e)) (q (w 0x8608d810d0d65 0x35a012c4cf04f5 0xb842ab402782c2 0x274200852d074a) (w 0x116a01ac1d3070a 0x50400480478be6 0x1741d9860a80bf 0x69c58b8af680e3))))))) (q (q (q (q (q (q (w 0x74c1c2809d1306 0x41400482770552 0x33408287f2812f 0x26e0748137012e) (w 0x6a04fc3d51025 0x27c0ed80e50762 0xa40fd874b0d52 0x2bda00dc1050be6)) (q (w 0x4143fc837b0a96 0x1e640e5809b0036 0xa3c04b80e9019a 0x11c00dc009026e) (w 0x2b9c00481050282 0x41409b81410036 0x241c207834a8037 0x3343cc81cb004a))) (q (q (w 0x960748009012e 0x11e253807112b5 0x414006814108b5 0x41400d802515ce) (w 0x6e04181370282 0x274296829f0801 0x4da012c1d3070a 0x1e640128277019a)) (q (w 0x3a400d80090216 0x1d52038c1050a06 0x41402f40978506 0x242f9802e80bf) (w 0x17a017c071020a 0xbc04b8799019a 0x6c0048071026e 0x6e041810501d2)))) (q (q (q (w 0x6c004803501b1 0x6ba017c1050a06 0xa425e864f0132 0x49400480358be6) (w 0x9a017c01b005e 0x9e00d802f0242 0x664017c6e90051 0x9dc0e985f3004a)) (q (w 0x6c09280090236 0x9601381050a06 0x4b41d3831904ed 0x94011861b120e) (w 0x9600d8009004e 0x17cc3e4814b0051 0x46c0868035069e 0x9400d81250012))) (q (q (w 0x68c0d0803c804f 0x49408d810d03c6 0x6c0228009069e 0xba01ac025004e) (w 0x4940f183a70be6 0x2401280270036 0x65c0984027806a 0x241a7811b021a)) (q (w 0x64a017c01b004a 0x1dc0dc811b021a 0x11f4139810102b2 0x6c09280090242) (w 0xd601381710126 0x56408d810d06a5 0xf604981250202 0x2bdc48381f50e15))))) (q (q (q (q (w 0xb5412e802d012a 0xd401e800703a6 0x9400d8009005e 0x1e013817102b6) (w 0xb52016c023120d 0xb430d83a7025a 0x6c01380070046 0x17b400485f5004a)) (q (w 0x4340d140078012 0x294456f40098236 0xaa40e481db12d6 0x1ac40c401b826e) (w 0xe242e18b8305e2 0x1c9c1368c9b00b6 0x8e31188c70752 0x9648f86691709))) (q (q (w 0x6c56f82350fe5 0x326c1f582488037 0x1c0c42b402784da 0x29ec31188c7004e) (w 0xb60fd80071396 0x33c0058aad0115 0x2bc005402f81f6 0x1c0178627123a)) (q (w 0x6e00d81fb005a 0x22a01ac22502a9 0xd40c140238046 0x6e00d8082806b) (w 0x202401f83050cd9 0x5bc0b381ad0812 0x24740b8800702d6 0xf63118627118e)))) (q (q (q (w 0xfe00386ad004d 0x9140b280bd0b45 0x83401f804583f6 0x1dc1c482b30d6a) (w 0x16c3a585eb010e 0x9b42e18623118e 0xfe00383a90e4e 0x1dc01f86ad101d)) (q (w 0x16c3a584730bd6 0x9b42e18623118e 0xfe00383a90e4e 0x17e1138aa303b9) (w 0x260441f8041078d 0x1e6c3bf84d10056 0x2440fd88f7004e 0x16c3a585eb00ee))) (q (q (w 0x9b42e18623118e 0xea435a8aa90e4e 0x6f40cd4041800e 0xcbc2d1870f033a) (w 0x8340208165017a 0xacc35a801b0bf6 0x204043803f0712 0x231c02d874b0bd6)) (q (w 0x1c9c13685c30c46 0xa12020c0070752 0x59432e81fb018e 0x206c02680bd00ca) (w 0x17ec2f580410e56 0x26cc3a586170036 0x188c463805b0472 0x9b42e183890566)))))) (q (q (q (q (q (w 0xfc00383a90e4e 0x8a455181a8807f 0x193c3d880348083 0x224440e87e5097a) (w 0x1362ac803f000e 0x19407e8337028d 0x7cc16f826904ca 0x238c14b822b03da)) (q (w 0x188c33789b3118e 0x13408888970472 0x220c40e8891123e 0x1c30b803f0fca) (w 0x9a01fc01b0bf6 0x9e31188c714f6 0xba402c8087008a 0xe2402d820d0b86))) (q (q (w 0x1c9c35a89cb04da 0x11631188c70752 0x13602c8a7b1661 0x272c02287c7102a) (w 0x1ae3408138808b 0x1c644780791129 0x168c0fd80bd02c9 0x21c03881bd11ee)) (q (w 0x8342e185eb05d2 0x1d2c136838900b6 0x231c1d487270d6a 0x22459840798c46) (w 0x27ec122866f00ee 0x2c40d80590a46 0x205440c88210e56 0x8e40f580790f8e)))) (q (q (q (w 0x17ec02283a90e4e 0xa4c17482d2808b 0xd453d868880f3 0x28a044c7e50ab2) (w 0x44444b822b016a 0x247403c8089012b 0x189c32788c711c6 0x227c48f84bd0c46)) (q (w 0x1f94441881d1122 0x1c4e5803f008a 0x4ca01fc01b0bf6 0x112c3dc404583f6) (w 0x1c0de87531566 0x326c1478044812f 0x5840b5809705b2 0x5c4049810102de))) (q (q (w 0x189c48e8623118e 0x129a04cc60b000e 0xa740438147034a 0x326c16c824b05da) (w 0x170c04b8b8500f2 0x9b40b7816102d6 0x5c404980070202 0x188c46383a90e4e)) (q (w 0xfa04bc627123a 0x2b7a00dc01b0132 0x16ca01fc01b0b16 0x126c38485d70a7e) (w 0x15430383331556 0x3cc2af8561035a 0x60c0aa857300ca 0x984121823f15be))))) (q (q (q (q (w 0xbc45938763111e 0x2e0c0de81bb036a 0x1ad425e864f0316 0x188c32483a90e7e) (w 0x26600386271312 0x2974486829d0b69 0x26e3f0889910fe 0xec414b84030f9d)) (q (w 0x18c05883670a16 0x23404d85010cde 0x231c27d88f700ee 0x189c48e80790c46) (w 0x18c28581468137 0xd403280fd04ca 0x12f43278183022a 0x189c48e80791312))) (q (q (w 0x1cc0f6409d831a 0xb7c3b18227110e 0x26c0c6809d0482 0x262431188e30b42) (w 0x16d4126409b8c4e 0xa7452e80fd028e 0x24343b181d905ae 0x224c4478b8105e2)) (q (w 0x1e404d87dd10f6 0x185c2d0807f0132 0x189c48e8623118e 0x15cc56f4099800e) (w 0x8fc03040a38e86 0xa042e540ad848a 0x51c00185d70d36 0x60c032801f0007)))) (q (q (q (w 0x1f1c31389890482 0x14e4292881b0406 0x1d2c40a80ad0a42 0x206431188e30e56) (w 0x203c03b8c92815f 0xd9c05784730bd6 0x1dbc05180ad0a4a 0x1cac40f881b0152)) (q (w 0x2643e388151032 0x1c31188e30e96 0xfe00d803f0133 0x2604239825f0d1d) (w 0x1c52b8369015f 0x1c3460f8854816b 0x18343b440b78f02 0x142c14b85730f9e))) (q (q (w 0x2dc62d866f0e86 0x23dc046807b04be 0x7b205cc1bd09f6 0x140462d822b0a16) (w 0x1ec12080b705be 0x2e40c6809d011a 0x231c2fd85a1037a 0x189c4c4862311c6)) (q (w 0x214c04786c4816f 0x2e04054877f183e 0x1fc05b87dd10f6 0xdaa03fc74b0c2e) (w 0x2c40df83cd080e 0x188c463824d0e86 0x2f6c1b884128153 0x984054823f0cde)))))))) (q (q (q (q (q (w 0x11cc06080b304ca 0x77c05d86c5011a 0x20643d6872b1036 0x185c2d0807f0f8e) (w 0x2d431188e30bf6 0x6c4e58007007e 0x1fe3568852807f 0x2d603b86ad1661)) (q (w 0xb5c04083331451 0xbc43b1803500f2 0x193c45087ed1116 0x6f4313891d097a) (w 0x193c2218034816f 0xd631188c7097a 0x1d8c514833305ad 0x269c42787cf00f2))) (q (q (w 0x2040468627123a 0x1dc0de86ad0173 0x3360038559006a 0x23406686ad10b1) (w 0x1564003803500ee 0x16cc1cd8036819b 0xbc40ec80cf93c6 0x224c44a8b810ba6)) (q (w 0x1cfc06687dd10f6 0x84401f85a10752 0x33a066c9cb0036 0x269a067c2f10e7e) (w 0x1542d9849312d6 0x205423b851b0a3a 0x14c09c40d5903e 0x10fc06a80d7849a)))) (q (q (q (w 0x1a6409f85670b96 0x3041308a290d02 0x15640c1815500c2 0x193c3a588150f8e) (w 0xea439f84bd0dbe 0x189c4c48623118e 0x25f419c80d5816a 0x1c06688191042)) (q (w 0xa2c13740cd807e 0x1c1c14b820303fa 0x222c44d85010cde 0x53c31188e30fda) (w 0x366313891d037a 0xcbc383850b0339 0x80c0fe850118b6 0x13ec01a806501fa))) (q (q (w 0x238c46381830886 0x6f40a789890c46 0x2fe206dc627123a 0x3f40f28203069a) (w 0x60c08a84fb00ca 0x6f429086271312 0x16ca06ec62311c6 0x19417881730a16)) (q (w 0x189c4c483a90e7e 0x36e06d80870ba6 0x36a06fc42d1205 0xbc416b82d3031e) (w 0x6f4313891d01b2 0x234649885881b3 0x3743c2836700ee 0x1cc44c80911386))))) (q (q (q (q (w 0x168406c88870fd2 0x33a06cc62311c6 0x22542e9876304ca 0x3643ee887b1126) (w 0x33e00383a90b42 0x1bc2be80510659 0x14627d87430162 0x32c037c2af04e1)) (q (w 0x6fc00f866e81b7 0x60c0aa80b301b6 0x26242e584bd0c9e 0x20403740db8c4e) (w 0x172c06580db010e 0x2084395897d1036 0x33c3e3881900fa 0x1c06686271312))) (q (q (w 0xb62037c03f0036 0x189c48e81bd011e 0x7a45c240cb800e 0x14845ed839506ea) (w 0x1102066c1bd1386 0x28a42d140e1896e 0x1b4c066850905da 0x16d41a684070e1e)) (q (w 0x20404385fb0b42 0x156401a808d118e 0xb5c0658293053a 0x247431188e3011e) (w 0x63c00381bd0c4e 0x29422040e58196 0x1dfa074c4bd0c9e 0x23403d8853183e)))) (q (q (w 0x3945c080e901d7 0x6c0378211000e 0x140406e40e59396 0x188c4638443006a) (w 0x1e0406f80e081bb 0x1b4c06685010b8e 0xa742da834d0e1e 0x168404780cb031e)) (w 0x247431188e30bf6 0x23404380770c4e 0x37e003807b0102 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,33798574704019111466079101366826672865894406897670),(3,46),(4,12147974278),(5,76171182126845787447410730),(6,1761313),(7,9150593967491581558918),(8,657604719695413264),(10,1657437920154132577),(11,2147696647),(12,3991996744684384869592983750995567674436804618),(13,1080990366621401242),(16,126454240165990),(17,5030631862444421048859508785627168),(18,6288161067935538878908365411901487),(19,5111761502371956351913608238981162),(20,14362787926),(21,1695883),(22,9298240006268235727019),(23,5111781310923889784483276850020384),(24,100616858042522),(25,117661637206151),(26,3911173644627768246286),(27,309518863618569955963084013602),(29,1008920128266493985),(30,76473708711613832675278881),(31,9335088429278967316512),(32,269902968788015713165857013770),(33,12282405043),(34,11946639403),(35,114857251139427585899626529),(36,2147696654),(37,128654807236655),(38,343044507463105379413462467030827737038880),(40,1393942232877045037352374095678724989245472786),(43,7261726632733512488302100442079335),(44,4169414546461900931086),(45,166042362306595),(46,138553498501153),(47,50180507023902286943013823994103382050),(48,15975330754186642194446),(49,58830852251686),(50,13651644583313924087827),(51,9335110974216950825007),(52,583942155996578168060292146327339778818054),(53,1751958532116537354),(54,8855491120852517077024),(55,9150620988541871800352),(56,61149599552751706422435309837659537442),(57,1117021365884354659),(58,1288055334098911249),(60,170427993727014),(62,916151800548456154392152391734),(63,8671005627229710106702),(65,1392794),(66,74962256289203565623631904),(68,47525012610813114264575609631463039008),(69,9150666024533581226016),(71,136901411921943),(72,450385803542265873),(73,704545),(74,17979470804371517922789771790497027527625927481916993508229152),(75,9187532517476213334049),(76,626472622171603138404649697312),(77,337600155725597331029601040787024170500128),(78,38884584281558935335720902078113251342),(79,93700901614100699509612594),(80,1896081969482752055),(81,9335169492967848992810),(82,1288077325875019790),(83,100066028134454),(84,1382798666589792989669726248688067980388581386),(85,1116978477884383260),(86,15975330753636618002464),(87,76473450479714796596224032),(88,58830449360938),(89,58830448975883),(90,8670789454441690292239),(91,623996737775917734027000668192),(92,5030547668012388994067462497763343),(93,43433863675930),(95,8389599340),(101,1121496369686044722),(102,4014621474257271621708025832087259142454370310),(103,623996742093032377854850424864),(104,71032915307041644348596257),(105,916177786918888017844827774994),(106,41210834686245972426609755311789432864),(107,747805852612852412913304166414),(108,41875712501564385193057795292363350048),(109,19275976411754140723612196230421282830),(110,38884584281564075373635296831801131022),(111,616566985978759729988946550799),(112,1121496368276881430),(113,8892366527523834789912),(114,71032878224387468970876960),(115,50184320121860138040179832348880232454),(117,75264524637575024002588687),(118,66526963752992),(125,76171477301774766809989226),(132,15100772385),(135,119310971953294),(136,1080992568865325155),(137,53331616178208),(138,463901001410535438),(139,15503638614),(140,126453501706273),(141,1269907),(142,7464233779847732975262146411044898),(144,1286299),(149,8265069148673967251488),(153,11946770586),(155,1458330),(156,1342130966025822218),(158,1058463574069035154),(159,1378131176279400466),(162,8634004068634958381194),(163,264949393471234821048244518918),(168,1657386792527921199),(170,157232310468622),(172,1745010702),(175,247723820377620494),(180,1486247805651083274),(182,1085484072321990798),(184,12214255649),(185,2535600812170845502468570789044230),(186,14942407690241203429452),(188,792356587398950580700332810272),(191,168229104672791),(193,2147663886),(200,309519165960705299321945604128),(201,91819019944070),(205,13578425000094365171757),(206,14905419600110310195234),(207,92918531571846),(216,194620672491619),(225,571990866776062484439521034262),(226,10847144912192706764806),(230,454634856566621551944209795503268194041870),(237,1654931),(239,1139547611097399374),(243,129206509060111),(245,3416427),(248,37480389991079618889924636),(251,126458870415393),(252,1254504712646430900230),(258,1085491219147202593),(259,1008892638596743264),(260,6288116491816483679071804720414742),(262,1441214006856851488),(263,75263602079690012673384598),(264,132506923581613),(270,139104396075215),(271,12282183827),(272,129206508961819),(277,11142315362309238022189),(278,203417436569653),(280,15705161875),(284,416),(285,16711581866),(297,23576710133417695477161994),(300,139103993348269),(307,1139547611097399503),(311,2170465432223050018738192322396182),(312,16322417255883433553510406),(316,1396200552719114273),(318,100617327558790),(325,247604632505755320172889169930),(330,1787947744971800582),(331,2515283741154743727621145616498722),(332,24831107122),(346,289708195437664667596891717671),(367,3758489632),(373,62871780058454819286024214),(378,5534662808035803062311),(383,132506251952281),(386,139103321661585),(407,1823976541990764550),(409,1751930493898776586),(422,1841990940500246534),(424,1139539912771100814),(443,12027736552154121953286),(452,62126165450784),(455,1747451636638908488),(460,4169414564054959407136),(464,1058472919917772935),(465,9187564032779678744752),(468,413),(469,9150666050926625734753),(481,463918595677175822),(493,9298244509318241452204),(494,1139543212648169641),(496,1135039612953878753),(502,1085485721588998279),(515,1751918947952836614),(518,72540862289556782375501838),(523,1085496716705276046),(525,136354878373921),(531,1040445326933696657),(538,139104396075184),(545,166029410197518),(547,1522263958689046546),(549,136904298438801),(552,1396146123604934675),(569,819698566112337952),(570,1540279456911474710),(571,255045873156951779398740230154),(585,1504245711217672239),(587,9335174026812435374233),(594,123159127375905),(601,123705595469969),(605,16175014064),(606,428),(611,1843233),(617,1638557),(627,1139547611030438069),(629,10551929466763308433433),(630,1053968771675086944),(634,3689565013364829323278),(637,463901001343385614),(642,13872496542763753201752),(643,1288077325875019802),(651,1657439569421631536),(657,13577366650333239574575),(667,47832447057934),(672,113260167282721),(674,1080977165501472815),(691,7785300018),(693,127005807804470),(695,96723216208173269390852128),(706,277331515939561726010775109666),(712,132504976212001),(715,2072609),(719,100614307520609),(721,50180385210601212298850143197112451078),(722,1693419988130267224),(726,1657386792527921200),(727,1657386792527724592),(730,1823983689890152463),(737,202317723639856),(742,199018785882147),(744,1585333595798167584),(750,112443752373287389384572978),(757,130869909538296972991266830),(770,1693419986251063352),(772,30790016974870),(775,130304208887976),(781,15033663521),(785,424),(787,420),(788,9298276029016866521177),(797,1135043461646614556),(800,14315123789751604543522),(802,16174415905),(804,3481963),(807,3514655),(811,544997684231667760),(813,1585335794821365792),(814,2147696662),(822,1117015865104793657),(823,58830784872486),(828,7785431122),(829,5030631862445306618670890688569376),(830,3186983),(832,3186987),(836,1080977167783157775),(840,24181431311148993462222862),(841,3547439),(844,3186995),(852,3547447),(859,8855473096552094556231),(863,26391433527334),(864,15100747921),(865,3187043),(866,43433863675926),(872,3318087),(879,3514703),(883,3318099),(887,3514711),(891,3514721),(894,1116972981198831736),(898,3449191),(907,1612345298024603689),(917,1053968768856514614),(922,7261726632733512488302100442046562),(926,931007081019835672894481694776),(933,432),(935,15053083657681976754216),(945,66524144861216),(947,13208413754460539248678),(949,936862535503691847),(955,15100739617),(982,14564114486),(987,113813010727054),(1016,1540279456911474743),(1123,3481903),(1132,1135043459364593742),(1137,3481959),(1145,3547423),(1149,1441214006924009504),(1155,15033565217),(1161,1139543212648317130),(1166,3449143),(1197,136354475212833),(1214,1116992771535577142),(1215,1139543212648317098),(1216,2072776),(1220,3449203),(1228,118211325395022),(1235,1117005969499996217),(1242,8053899350),(1243,16710942806),(1244,1117021357562339383),(1246,1666400589724663858),(1249,13208332681418425950255),(1253,1884387),(1269,1914056233065988110),(1271,819734300642893839),(1277,13356005721448725102666),(1282,12987052816778052313120),(1288,13208413754460270772294),(1298,9298240006267967471818),(1300,14315123789751940145186),(1315,9298244509318174605513),(1318,132506990485703),(1323,132506923581645),(1326,14905419600110645796898),(1327,188022327394323),(1331,139104865886381),(1332,819754099772031030),(1341,1135039063265132751),(1364,11806425144171730042905),(1365,29922832695026112912244742),(1366,544997681010171936),(1368,117661301424274),(1375,113259361722383),(1391,139104865845428),(1409,13577348635934797389871),(1412,139104932954293),(1413,139104597450987),(1424,1139543212648317083),(1429,9298280541963685331113),(1432,927841582420713487),(1436,1612347497450889254),(1455,1135039055613829232),(1465,8486430115490425069607),(1472,1035926881885814886),(1474,1396163716999208998),(1478,1008919572671488015),(1484,126454038577185),(1493,129206576603151),(1496,1040445877024596103),(1520,767614100285683728870908674075),(1530,936862535235256395),(1536,1116992773615460380),(1540,75264229273503114548084790),(1550,16980181173),(1551,1121528812259319953),(1581,13208350699117684908079),(1591,9298240005716868702286),(1596,12281905238),(1609,1085481322938507406),(1613,1360149213027319846),(1614,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xab438b814700a1 0x197416b82d9018e 0x316c33783950032 0x216c42787cf0a02) (w 0x23404080df10aa 0x16840de80dd010e 0x247431188e30bf6 0x26d200cc0070c4e)) (q (w 0x12f432785fb014a 0x183c11d40518032 0x2e0421682870b7a 0x1ec07588530efe) (w 0x1c00c8051011a 0x6c037803f01ca 0x10ec32d881280a3 0x18412f85bf080a))) (q (q (w 0x1dbc25e86f70e96 0x2cc43e388150122 0x3024048876f183e 0x1f1c2d0821114d2) (w 0x176c11640df902a 0x262440a822308ee 0x97c2f540e58c4e 0x20543e38a691656)) (q (w 0x7941a6874e81d3 0x18c125801f072a 0x39407440638cde 0x55403280b300c6) (w 0x1f1c2fd85a10306 0x12f4327874b1042 0x189c4c48623118e 0x39640d872b1032)))) (q (q (q (w 0x2cc44f7842d00ad 0x206c072805780ee 0x208431188e301be 0xfc03780511032) (w 0xfe00d89cb000e 0x1642022c04509f5 0x3841b386451926 0x1c3c36980cd0b8e)) (q (w 0x23404085b5069a 0x17ec0228077010e 0x63c147829d0836 0x189c471891d05b2) (w 0x168400381bd0c46 0xfc04981710202 0x59c07140458036 0x114028c16f02c2))) (q (q (w 0x8a00dc03f0036 0x185c2ac80070482 0xfe0fd80828047 0xd40de80230d7e) (w 0x224a011c0070ab2 0x1c0118891155a 0x32c14781368047 0x1e6c2978496808b)) (q (w 0x1144488aa902a2 0x6c0118b090ae6 0x1c1d487270d6a 0x1164e580268047) (w 0x224425e864f0111 0x8c04181fb008a 0x1902011c0071396 0x17c64d404580d6))))) (q (q (q (q (w 0x17e13688fb05da 0x15cc30a852f0b59 0x47440f8b090bc2 0xb9c40a87c70c2e) (w 0x207405a805880d7 0x1c01187c7102a 0x1be1ca82528047 0x9bc62d866f0406)) (q (w 0x326c1a183e30b86 0x23ec02d82ed02f2 0x1ad427380850116 0x238c46383a90e4e) (w 0x9ba042c1bd0c46 0x63429a839904a6 0x316c1ca850b0406 0x6f4337862311c6))) (q (q (w 0x3ec017808b0113 0x2240408044805f 0x326c04e85c3044e 0x9b447d805b05da) (w 0x231c1d487270d6a 0x227a022c1bd0c46 0x1143f28883012a 0x6f4042802f0bf6)) (q (w 0x188c47188c70556 0x1c42738892805f 0x224413688fb05e2 0x1c9c35a802f0fba) (w 0x2fd4058402f8752 0x195c1228367080a 0x188c47187671422 0x1dac337407180ee)))) (q (q (q (w 0x27ec05684050762 0x139c410800b0a46 0x1dc5988071103e 0x1cac40d805904da) (w 0x1f1c40a8819103a 0x1c9c3248023005e 0x1c1d486230e96 0x6f435f40238036)) (q (w 0x2164f58622805f 0x214239807700fd 0x3dc069407f800e 0x1b9c1218183014a) (w 0x189c4c484bd0c9e 0x16d419984508113 0x2474044824d0102 0x6c43118627118e))) (q (q (w 0x1fc52e8a290d86 0x156400d82ab000e 0x1fe01f887b0fba 0x7ec065828f0265) (w 0xd2044c007005e 0x1c03f855903ce 0xccc14e8208812b 0x213c52e8a290b6a)) (q (w 0xaac04480950f9e 0x234313891d0036 0x156403f80350102 0x3dc2284089800e) (w 0x79c05c8858812b 0x156401a808d0112 0x1fe003807f037a 0x18201fc03f005d)))))) (q (q (q (q (q (w 0x1c3a58815016a 0xe8c1ad84d280c3 0x17bc1e180288113 0x1ea452b8089101e) (w 0x1c23b812900aa 0x35c40c88151396 0x15640c181550182 0x188c46384bd0c9e)) (q (w 0x98434080b5000e 0xaac030825f1452 0x20543e380230036 0x35202ac00700fe) (w 0x20844be80070556 0x1fc40c801b00aa 0x2cc4526816c80ab 0x1794124898100ee))) (q (q (w 0x10d458581fb04be 0x231c02a897f0b16 0x272c003807f0c46 0xa2a02ac0230036) (w 0x60c0fe8203036a 0x188c46380850496 0x16d452f89b680c3 0xb7c176833d033a)) (q (w 0x1dfc216840106ce 0x1dc046807b10a6 0x1bbc155800700c2 0x225443d87dd097a) (w 0x1ee40bd820e80ff 0xa43cd8129095e 0x55407780f30666 0x12f43278183014a)))) (q (q (q (w 0x2542da40898fba 0x1dfc044809d8486 0x1fc0488a5d1452 0x8c00d82ab019e) (w 0x1f740038627123a 0x1fe02a888f10f6 0x224a044c10f03bd 0x1dfc21680890ec6)) (q (w 0x1dc046807b10a6 0x21ec3ee82ab00c2 0xccc09481f080c3 0x98404e818302aa) (w 0x18452e8a2904ca 0x21ec447807f0c2e 0x8c00d82ab0fba 0x189c48e84bd0c9e))) (q (q (w 0x4e2030c00700aa 0x334280807f844e 0xd3434186d30e22 0x254043808d052a) (w 0x6342fd81bd0b42 0xbc08a804f809e 0x189c48e862311c6 0x154067800700c2)) (q (w 0x14bc1ed409d8046 0x9941308aab0a42 0x25406e80870102 0x238c2d082ab0356) (w 0x6f4313891d0c46 0x33c2fd809d04be 0x18402a80230036 0x13c04d409d800e))))) (q (q (q (q (w 0x188c471802f022a 0x185c0de8627123a 0x23425d81de805f 0x168400385fb01ba) (w 0x185c017809b04be 0x8c03081bd013a 0x11da017c00700aa 0x60c10181fd00ca)) (q (w 0x188c46380850496 0x15a027c6271312 0x15e40d862311c6 0x17ec031826108ed) (w 0x20543e385a10556 0x1f44be80da80c3 0x13c03280b300c2 0x208402b818302aa))) (q (q (w 0x231c25e864f0556 0x1f1c31389890c46 0x206c3958819102a 0x158c056866e80af) (w 0xffc20083b106ce 0x1dc59889ef085a 0x19243a582ab009e 0x1cac40c88150c46)) (q (w 0x7c292404f9036 0x194059832f08ee 0x12f4327818302aa 0x189c4c4862311c6) (w 0x90414b852480c3 0x98452e80610486 0x206c02b8617009e 0x1f1c40a88190e56)))) (q (q (q (w 0x15431188e3005e 0x6c15580070046 0x1c01f80508047 0x2e12017c02302e2) (w 0x189c48e804f8692 0x24c0038051037a 0xbe017802302e2 0xb6017802d0105)) (q (w 0x7dc08c83051731 0x8c2cb802c80ab 0x25c25980aa805b 0x46444881611732) (w 0xbc01681f7112a 0xfc0b840578046 0xfe02b80070046 0x24740b8804f0125))) (q (q (w 0x15c0de803f0c4e 0xfe003802302e2 0x6741b98095065d 0x80c02d850b0a6a) (w 0x326c62d822b0cde 0x139c0de8025007a 0x238c48e803f00aa 0xb43118627118e)) (q (w 0x8c0498171005e 0x6e003801b0556 0x8e00d81250091 0x1dc03d84170efd) (w 0x1c05d88530046 0x1e12011c01b024a 0x1ec3b4877b02e6 0x5c04780b7082e))))))) (q (q (q (q (q (q (w 0x3dc2ac803500ee 0x2662012c0070cba 0x216c42787cf02e6 0x40407b8029004a) (w 0x8c01a865d002e 0x6c09280070176 0x2eac0aa40238ab2 0x203c3b7864f085a)) (q (w 0x205405d8091097a 0x49400380230f8e 0xce402040238036 0x22440c88027041a) (w 0x15643ee887b112a 0x168a012c3a90d6a 0x1f3c03c826d041a 0x6f453d8689109e))) (q (q (w 0x55407b8081004a 0x272c05d865d002e 0x12f4327801b024a 0x188c46383a90d6a) (w 0x1c0118627123a 0x2054026881c804b 0x1c01180250f8e 0x272c59040239396)) (q (w 0x4041a88028804b 0x193c0aa80770cba 0x8c00d8125097a 0xba416785a2804f) (w 0x224447d826d041a 0x326a016c7dd10f6 0x1f3c2da868700fe 0x2040138b730d12)))) (q (q (q (w 0x193c46380f702aa 0x9425e86230cba 0x6c09280070176 0xbf2013c0230ab2) (w 0x3e407a832f0d56 0x29a42f781d90052 0xacc08e806b103e 0x964040826d0712)) (q (w 0x5c327872702aa 0x272c25e83a90cba 0x1f1c30b8559024a 0x1c40c87ad102a) (w 0x6c0118025103a 0x14cc1294023804e 0x1482012cc5b0cde 0x1f9408889c300de))) (q (q (w 0x9e0de862311c6 0x1f3c62d806f0cdd 0xfb4010403590aa 0x86429802d0efe) (w 0x188c46383a90d6a 0x1c03a80170176 0x49432e84bd0c9e 0xb400c80d8805b)) (q (w 0x12f432785070052 0x2624092865d00ca 0x6c00380230c4e 0x9c03c80448033) (w 0xa401681bd0032 0x55428380650102 0x6c09280bb0cba 0x262448e84bd0c9e))))) (q (q (q (q (w 0x6600380230c4e 0x19ba010c021000d 0x22404d402d852e 0x6f430b8781085a) (w 0x94c2168768807b 0x19bc1b383950802 0x188c471803d18b6 0x6f401a403d837a)) (q (w 0x960de8024806b 0x9443f807900bd 0xd401e802700b6 0x1dc0408021037a) (w 0x5c0aa802900ca 0x141c32e80750176 0x1a4c1d486b5024a 0x1c143a586a911e6))) (q (q (w 0x6400386271312 0x177200bc0230036 0x9b40bf82b300e2 0x26241d486b511f6) (w 0xdf400440198c4e 0x10b404c8401183a 0x1cac00c881d04ce 0x1dbc40d88190f5a)) (q (w 0x1dc05d880f00ea 0x1942da87390d3a 0x55431389890cba 0x1d2c479801b024a) (w 0x5c3e38023000e 0x327429240198c2e 0x91412085af0762 0x2074005857513f6)))) (q (q (q (w 0x189c38283a90e4e 0x2064395823903d6 0x2e41080771036 0x64005842d0e69) (w 0x5543b7880f00ee 0x1cac40c80750176 0x189c4798705002e 0x6c01181250e96)) (q (w 0x141c08b400b800e 0x168a00bc74b11e6 0x1ad4106826d0b86 0x1d2c34983a90e4e) (w 0x25416c82d7055a 0x1a4c02d86a9010e 0x5a42af40198e96 0x8611c81eb0162))) (q (q (w 0xea4393851705d5 0xa4c17486088047 0xa5436a80211556 0x53404680870102) (w 0x8600381b5048a 0x159c22c83930569 0x32452f860908ea 0x15e42bb8021018e)) (q (w 0x90c12285c30046 0x1bbc1d487270032 0x1d2c349805b097a 0x22a00cc14d000e) (w 0xa400c80238bda 0x1c00580170be6 0x1c3c0cd819c8033 0x49c26c87ae804b)))))) (q (q (q (q (q (w 0x83417480250b6a 0x213c42b88fb155a 0xea439386b5011a 0x9e3a5869300b6) (w 0x9c00c85ed02f1 0x1c0058519002e 0x91a00cc3a90d6a 0xbb4443814714ba)) (q (w 0x9e16b807905e2 0x84216822f05d5 0x90c12287630f0a 0x1ec04385b5004e) (w 0x17b43a586a90d26 0x3002010c14d000e 0x31c093860909b2 0x862f6814d0042))) (q (q (w 0x6340c7818b17c1 0x1a4c00380170042 0x1d8a010c74b0d52 0x23442c80b90486) (w 0x26e412182d6804f 0x5c010814d0ade 0x1aa400c85ed004e 0x1c1d4874b0d6a)) (q (w 0x40408b40198016 0x2c00c80218306 0xd62e888128033 0x1c40a87c700b1) (w 0xd201fc81d007b 0x1bcc2f6881f099a 0x2c2f980290752 0xe8403340198032)))) (q (q (q (w 0x9c010800a806b 0x17b40054027800e 0xddc3f84027804e 0x1b442da844514be) (w 0x1c9c02d85c3004a 0xbb417486ef0d26 0xe2425e874b0752 0x2a012c08704da)) (q (w 0x1dc01a40418be6 0x640038537006b 0x10401480270016 0x9655680248083) (w 0x203c59880af007d 0xfe0208019000e 0x207201ec0410079 0xfc00c803d043a))) (q (q (w 0x6401f80350082 0x93200cc00b000e 0x88400b4035828e 0x2c013802100ee) (w 0x1c1f18024807b 0x842f980290046 0x2c0138519000e 0x1bf42168bb08043)) (q (w 0x70c43c40238f0a 0x9601481010c52 0xfe44c80ed10e5 0x8c05e833f03f1) (w 0xa740b940238056 0x8c076886d013e 0x1edc1d8803f0b9a 0x5c35481eb024a))))) (q (q (q (q (w 0x20403b874b0472 0x4040c1807b010e 0x9400385f30052 0x841f085ed0be6) (w 0x2c013803d0032 0x1bdc2e8856a802f 0x2c2f98029097a 0x133c053400b802e)) (q (w 0x5c410800b1026 0x5e2fa800b8032 0x216200cc5f70015 0x170c1cc8853023a) (w 0xea4393838904da 0x8e2f8800a8043 0x55435b80f90399 0x215c43388910306))) (q (q (w 0x1a4c02d80210d12 0x12f43a5864f0dbe 0x642ac80070c2e 0xe62010c023002e) (w 0xea4393826d0b86 0x224435b81cc804b 0x2ec060802510ce 0x12f436f808d0d8a)) (q (w 0xbe40ba819c804f 0xb7c28285810b06 0x212c46c8b030672 0x216c2a2885710b2) (w 0x16c0138853109e 0xea434987270e7e 0x6401180210e96 0x8600b8559000e)))) (q (q (q (w 0x41c01c82f50a3d 0x2afc28087670a62 0x214c42c867b00ee 0xeac02d839900b2) (w 0x1a4c3938705002a 0x1d2c1d486270256 0x2c01185f500da 0x181200ac021000e)) (q (w 0x19041c782f7092a 0xeac0598013080e 0x30450285f50222 0x1bdc39f826104ca) (w 0x13d408981830176 0x8c44e84bd0752 0x1a2442b8875112e 0x2c00a88830fca))) (q (q (w 0x1e4a009c021000e 0xbec3ba8c6f060a 0x214c42c80911606 0x9b41c480250b86) (w 0xea4349872700b6 0x1c01180170e96 0x219a00ac0130042 0xc143cf85f709d6)) (q (w 0x36c33c4025800e 0x22740128b5f004f 0x12f4206864f0be2 0x225c2fa81111122) (w 0x220c3f2868910ae 0x2c1648013002a 0x18a009c021000e 0x140405980a9047e)))))))) (q (q (q (q (q (q (w 0x1d2c34984430182 0x861b681cc802b 0x28a433e81c50069 0x19f4073402584ca) (w 0x99452e8a29065e 0x156c2e540298886 0x7409f8493049a 0x28a40128699003e)) (q (w 0xd609c824c804b 0xa43408001003a 0x613080c11452 0x262425e86df0049) (w 0x1d2c34984430c4e 0x31c4de401d811a 0x60c04381730192 0x9631389890cba))) (q (q (w 0xa606180c50acd 0xc201cc08702e5 0x97c348840507ba 0x2c8421a83b103f6) (w 0x844003891312fe 0x3fc07c8068807b 0xdb436280bb097a 0x22543f685f710d6)) (q (w 0x1c4e5808d007a 0x69c56f403d8ab2 0x216c590858b0062 0x4c0058211007a) (w 0xc600b89cb0046 0x224c2f582610029 0x2ec36288871132 0x1d2c349808d0886)))) (q (q (q (w 0x167c0028144802b 0x1605d8125043e 0x11dc0a383710cdd 0xcdc13082650152) (w 0x13b43d985eb0166 0x14436887310e2 0x1a4c046844309b2 0x1b1405d80c10e96)) (q (w 0x1c2d084cd002a 0x19bc1b88002800b 0x99405980a9047e 0x226c2f5850104c2) (w 0x5400288951116 0x1b1405d84430182 0x1a4c2d082c9011a 0x1c31389890e96))) (q (q (w 0x172c2eb81468007 0x4cc337828f003e 0x99405481fb047e 0x49406080b304c2) (w 0x1d2c0c181550bd6 0x189c4c484bd0c9e 0x90c01640058a02 0x2b459c40158482)) (q (w 0x10c2e580a30bfe 0xb7c533804b051e 0x21542808005002a 0x213c3e7885910b6) (w 0x1c144c4800310a6 0x2c018874b0c4e 0x5c00380130b42 0xce400040038046))))) (q (q (q (q (w 0x1a4c221887b0bd6 0x1606080208003 0x1c046855918f2 0x1a4c22184bd0dbe) (w 0x23436280bb0002 0x1c164874b0ab2 0xd542c280be802b 0x1a6409f89bd088e)) (q (w 0x99452e8a290dce 0x1a4c22185eb04c2 0x17dc42f401f8672 0x1b7c1648005003e) (w 0x110c3138989097a 0x3043a58693011a 0xd2002c6c50176 0x98451484770d02))) (q (q (w 0x8634984430bd6 0x2ec00080050029 0x1684164808d0d8a 0x62ac80070e96) (w 0x172c235851b0b49 0x7c126813f137a 0x8451480530d32 0x12f432781550bd6)) (q (w 0x26241d4873f0d26 0xa43a583390c4e 0xa401c8005804a 0x1f3c42c88d9004a) (w 0x15640008853109e 0x185c00385a10592 0x18c19c84768003 0x1cc2f580b304c2)))) (q (q (q (w 0x110c44388991126 0x3043a58693011a 0x17aa00ac6c50176 0x110c43d888f003a) (w 0x3043a58693011a 0x9a00ec6c50176 0x1a4c22180050a02 0x9c2002c5d30e96)) (q (w 0xa6459c80b3037e 0x14285850910fe 0x542e98339003a 0x1b1405d84430182) (w 0x1c143a58693011a 0xe200ac6271312 0x236400280250052 0x214c42787cf10b2))) (q (q (w 0xc30b8001002a 0xb240038023002e 0x600985a10016 0xe015827d026d) (w 0x4417286c10611 0x64c0cf800f01de 0x46c004865d00ea 0xac001827d024a)) (q (w 0xcc25e864f000e 0x8c000800b0032 0x5c2002c5970003 0x24c3a586a904f2) (w 0x17b4002863b0242 0xda004c00102c2 0x1cf45c28491036a 0x17b44ad866d0142)))))) (q (q (q (q (w 0x1464006805d10da 0x4040af816f0b42 0x1644046809302e2 0x189c354873f098e) (w 0x4002874b0752 0x269a004c0070012 0x2dcc2a08b850896 0x1aa455f808d171a)) (q (w 0x4040b7874b02b2 0x1c000809302e2 0x17d4004801b024a 0x135c51282308013) (w 0x2341e183b11562 0x7dc30d84a50242 0x2e4e58093001a 0x2400080050212))) (q (q (w 0x1400584cf000e 0x2e00380090002 0xf0c1d881db1561 0x24c006861b0242) (w 0xbfc3bb400f811a 0x1440ad8007001e 0x400585910012 0x2621384d2800f)) (q (w 0x11a005c4d30c35 0xf042f683a90e9a 0x1448380070012 0xa004c0010c36) (w 0x484004801b0076 0x2600380010c36 0x2426780010212 0x34068813c8013)))) (q (q (w 0x2a006c1210002 0x10b4002800d148e 0x186c00480070c8a 0x48401740058002) (w 0x2400080050c36 0x167c1038002800b 0xec30d85f112b6 0xe0008007000a)) (w 0x400182050eed 0x70012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4028,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1038,(R (R Z2009 u111 111) u119 119),Z3087⟩,⟨⟨(R u15 Z314 15),Z4144,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1214,(R u123 Z2212 123),Z3517⟩,⟨(R u15 Z531 15),Z1428,(R u57 Z2499 57),Z3774⟩,⟨Z821,Z1789,Z2767,Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1074,Z2041,(R u63 Z3235 63)⟩,⟨⟨(R Z348 u79 79),Z4167,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1256,Z2252,Z3572⟩,⟨Z616,(R (R Z1498 u94 94) u125 125),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2859,Z3938⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,Z1132,(R u57 Z2067 57),Z3323⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),(R u110 (R u109 Z2307 109) 110),Z3632⟩,⟨(R u109 Z663 109),(R u30 Z1525 30),Z2671,Z3859⟩,⟨Z937,(R u109 Z1892 109),(R Z2911 u128 128),Z3960⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4117,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1184 32),(R u110 (R u98 Z2160 98) 110),Z3445⟩,⟨Z486,(R u123 Z1382 123),(R u110 Z2370 110),Z3692⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3004,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1046,Z2016,(R Z3094 u59 59)⟩,⟨⟨(R u15 Z318 15),Z4150,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1227,Z2226,Z3536⟩,⟨Z547,(R Z1446 u96 96),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1794 u97 97),Z2779,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1083 18),Z2045,(R u63 Z3267 63)⟩,⟨Z379,(R Z1285 u121 121),Z2256,Z3579⟩,⟨(R u15 Z620 15),(R u32 (R u30 Z1503 30) 32),Z2630,Z3827⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2878,Z3944⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2091 109),Z3331⟩,⟨(R u1 Z424 1),Z1341,(R u110 (R u109 Z2356 109) 110),Z3639⟩,⟨(R Z718 u94 94),(R u32 Z1623 32),Z2680,Z3866⟩,⟨Z949,(R Z1901 u97 97),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3984⟩⟩,⟨⟨⟨Z244,Z4122,Z244,Z244⟩,Z1189,Z2172,Z3463⟩,⟨Z497,(R u32 Z1395 32),(R u63 (R u15 Z2392 15) 63),Z3718⟩,⟨(R u15 Z784 15),Z1752,(R (R Z2747 u119 119) u125 125),Z3898⟩,⟨(R u18 Z985 18),Z1971,(R Z3015 u121 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4039,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1058,Z2025,(R u123 Z3106 123)⟩,⟨⟨Z329,Z4154,Z329,Z329⟩,Z1236,Z2231,Z3542⟩,⟨Z590,(R u30 Z1455 30),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2787,Z3924⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2052,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z400,(R u18 Z1297 18),Z2261,Z3602⟩,⟨(R u15 Z630 15),(R u30 Z1508 30),Z2652,Z3835⟩,⟨(R u82 (R Z916 u66 66) 82),Z1852,(R Z2884 u55 55),Z3950⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4107,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,(R (R Z2114 u97 97) u121 121),Z3339⟩,⟨(R u65 Z441 65),Z1355,(R u110 (R u109 Z2361 109) 110),Z3649⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 (R u1 Z1668 1) 34),Z2692,Z3875⟩,⟨Z961,(R u34 Z1917 34),Z2965,Z3994⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4135,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1196 32),Z2185,Z3488⟩,⟨(R u15 Z513 15),(R u32 Z1401 32),Z2435,Z3756⟩,⟨(R u32 Z789 32),Z1765,(R (R Z2752 u119 119) u125 125),Z3902⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),(R u127 (R u123 Z3051 123) 127),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1069,Z2031,(R u30 Z3195 30)⟩,⟨⟨Z336,Z4160,Z336,Z336⟩,Z1247,Z2239,Z3553⟩,⟨Z612,(R (R Z1494 u94 94) u95 95),Z2594,Z3806⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2795,Z3933⟩⟩,⟨⟨⟨Z172,Z4079,Z172,Z172⟩,(R u82 Z1115 82),Z2056,Z3317⟩,⟨Z404,(R u30 (R u18 Z1306 18) 30),Z2267,Z3617⟩,⟨(R u109 Z651 109),(R u32 (R u30 Z1513 30) 32),Z2656,Z3848⟩,⟨Z926,(R Z1877 u45 45),(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4112,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3392⟩,⟨(R u65 Z449 65),(R (R Z1367 u31 31) u59 59),(R u110 (R u109 Z2365 109) 110),Z3670⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1735 98),Z2700,Z3881⟩,⟨Z970,(R u110 (R u98 Z1942 98) 110),(R u57 Z2971 57),Z4000⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4140,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1202 32),(R Z2196 u59 59),Z3495⟩,⟨(R u15 Z525 15),(R u32 Z1412 32),Z2460,Z3763⟩,⟨(R u32 Z797 32),Z1777,Z2757,Z3909⟩,⟨Z1021,Z1997,(R u123 (R Z3068 u121 121) 123),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4029,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1039,(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨⟨(R u15 Z315 15),Z4145,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1215,(R Z2218 u111 111),Z3521⟩,⟨Z532,Z1436,Z2511,Z3784⟩,⟨(R (R Z824 u79 79) u96 96),Z1790,Z2768,Z3914⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,Z2042,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z353,Z1262,Z2253,Z3574⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2871,Z3939⟩⟩,⟨⟨⟨Z187,Z4093,Z187,Z187⟩,Z1135,(R u57 Z2074 57),Z3325⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),(R u110 (R u109 Z2309 109) 110),Z3633⟩,⟨(R u109 Z664 109),(R u32 (R u30 Z1617 30) 32),Z2673,Z3860⟩,⟨Z940,(R u109 Z1893 109),(R u57 Z2921 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1186,(R u110 (R u98 Z2161 98) 110),Z3447⟩,⟨Z488,(R u123 Z1383 123),(R u110 Z2371 110),Z3697⟩,⟨(R u15 Z781 15),(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R u18 Z982 18),Z1958,Z3007,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1048,Z2019,(R Z3096 u59 59)⟩,⟨⟨Z319,Z4151,Z319,Z319⟩,(R Z1229 u96 96),Z2228,Z3538⟩,⟨(R Z564 u79 79),Z1447,(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1795 u97 97),Z2781,Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u30 (R u18 Z1087 18) 30),Z2046,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z380,Z1288,Z2257,Z3586⟩,⟨(R u15 Z621 15),(R u32 (R u30 Z1504 30) 32),(R u123 Z2640 123),Z3829⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),(R Z2880 u55 55),Z3945⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4103,(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1154 u31 31) u55 55),Z2094,Z3333⟩,⟨(R u1 Z426 1),Z1343,(R u110 (R u109 Z2357 109) 110),Z3641⟩,⟨(R u15 Z729 15),(R u32 (R Z1631 u31 31) 32),Z2683,Z3868⟩,⟨Z950,(R u34 Z1906 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨Z275,Z4123,Z275,Z275⟩,(R u32 Z1190 32),Z2174,Z3464⟩,⟨Z498,Z1398,(R u63 Z2399 63),Z3719⟩,⟨(R u32 (R u15 Z785 15) 32),Z1754,(R (R Z2748 u119 119) u125 125),Z3899⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R Z3016 u121 121),Z4014⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,Z1063,Z2026,Z3111⟩,⟨⟨Z330,Z4156,Z330,Z330⟩,(R u57 Z1239 57),Z2233,Z3543⟩,⟨Z593,Z1464,(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2788,Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1108 82),Z2053,(R u63 Z3272 63)⟩,⟨Z401,(R u30 (R u18 Z1299 18) 30),Z2262,Z3613⟩,⟨(R u15 Z632 15),(R u30 Z1509 30),Z2653,Z3837⟩,⟨Z917,Z1855,Z2898,Z3952⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4108,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1176 u95 95),Z2117,Z3341⟩,⟨(R u65 Z443 65),(R (R Z1363 u31 31) u59 59),(R u110 (R u109 Z2362 109) 110),Z3651⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 (R u1 Z1669 1) 34),Z2695,Z3876⟩,⟨Z962,(R u98 Z1932 98),(R u57 Z2966 57),Z3995⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4136,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1197 32),(R Z2191 u59 59),Z3489⟩,⟨(R u15 Z518 15),Z1403,Z2453,Z3758⟩,⟨(R u32 Z791 32),Z1766,Z2753,Z3904⟩,⟨(R u82 Z1008 82),Z1985,(R u127 (R u123 Z3061 123) 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1070,Z2034,(R (R Z3198 u46 46) u61 61)⟩,⟨⟨Z342,Z4161,Z342,Z342⟩,(R u57 Z1248 57),Z2240,Z3559⟩,⟨Z613,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2598,Z3809⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),Z2802,Z3934⟩⟩,⟨⟨⟨Z175,Z4081,Z175,Z175⟩,(R u82 Z1121 82),Z2057,Z3318⟩,⟨Z405,(R u82 Z1316 82),Z2268,Z3618⟩,⟨Z652,(R u32 (R u30 Z1514 30) 32),Z2664,Z3849⟩,⟨Z934,(R u109 Z1880 109),(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4113,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),(R u110 (R u98 Z2148 98) 110),Z3395⟩,⟨(R u65 Z450 65),(R u123 Z1371 123),(R u110 Z2367 110),Z3680⟩,⟨Z777,(R u98 Z1736 98),Z2719,Z3882⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),(R u57 Z2972 57),Z4002⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4141,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1205,(R u123 Z2199 123),Z3496⟩,⟨Z528,(R u32 Z1413 32),(R u110 Z2472 110),Z3764⟩,⟨Z814,Z1778,Z2761,Z3910⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),Z3071,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1043,Z2011,(R Z3092 u59 59)⟩,⟨⟨Z316,Z4146,Z316,Z316⟩,Z1218,Z2223,Z3522⟩,⟨Z542,Z1440,(R (R Z2538 u97 97) u121 121),Z3787⟩,⟨(R (R Z826 u79 79) u96 96),Z1791,Z2776,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4053,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1077 18),Z2043,(R u63 Z3265 63)⟩,⟨Z376,Z1267,Z2254,Z3575⟩,⟨Z618,(R u32 (R u30 Z1501 30) 32),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2872,Z3941⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4095,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1141,(R u57 Z2080 57),Z3327⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),(R u110 (R u109 Z2311 109) 110),Z3635⟩,⟨Z671,(R u32 (R u30 Z1618 30) 32),Z2678,Z3861⟩,⟨Z941,Z1894,(R u57 Z2922 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4119,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1187 32),(R u98 Z2163 98),Z3460⟩,⟨Z489,(R Z1388 u95 95),(R u63 Z2388 63),Z3703⟩,⟨(R u15 Z782 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2733,Z3895⟩,⟨(R u18 Z983 18),Z1962,Z3010,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1051,Z2020,(R u123 Z3099 123)⟩,⟨⟨(R u15 Z320 15),Z4152,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1234 u96 96),Z2229,Z3539⟩,⟨Z565,(R u30 Z1452 30),(R u34 (R u18 Z2560 18) 34),Z3797⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1796 u97 97),Z2782,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2047,(R u63 Z3269 63)⟩,⟨Z384,(R u18 Z1290 18),Z2258,Z3595⟩,⟨Z624,(R u30 Z1506 30),(R Z2643 u119 119),Z3830⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),(R Z2881 u55 55),Z3947⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4105,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2097 109),Z3335⟩,⟨(R u65 Z434 65),Z1344,(R u110 (R u109 Z2358 109) 110),Z3642⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1663 1) 34),Z2690,Z3873⟩,⟨Z951,(R u34 Z1911 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨Z287,Z4133,Z287,Z287⟩,(R u32 Z1191 32),Z2179,Z3465⟩,⟨(R Z510 u66 66),(R u32 Z1399 32),(R u63 (R u15 Z2401 15) 63),Z3721⟩,⟨(R u15 Z786 15),Z1763,(R Z2749 u119 119),Z3900⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),(R u127 (R u123 Z3049 123) 127),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1064,Z2028,(R Z3123 u128 128)⟩,⟨⟨Z332,Z4157,Z332,Z332⟩,(R u57 Z1242 57),Z2235,Z3546⟩,⟨Z594,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2793,Z3929⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u82 Z1109 82),Z2054,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z402,(R u18 Z1303 18),Z2265,Z3614⟩,⟨(R Z643 u45 45),(R u30 Z1510 30),Z2654,Z3843⟩,⟨Z922,Z1868,Z2901,Z3953⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4109,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3359⟩,⟨(R u65 Z446 65),(R (R Z1364 u31 31) u59 59),(R u110 (R u109 Z2363 109) 110),Z3665⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1723 34),Z2697,Z3879⟩,⟨Z965,(R u110 (R u98 Z1936 98) 110),(R u57 Z2968 57),Z3996⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4137,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1199 32),(R Z2193 u59 59),Z3491⟩,⟨(R u15 Z519 15),Z1404,(R Z2458 u46 46),Z3760⟩,⟨(R u32 Z793 32),Z1768,Z2755,Z3906⟩,⟨(R u82 Z1009 82),Z1988,(R u127 (R u123 Z3062 123) 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1071,Z2039,(R u110 Z3220 110)⟩,⟨⟨Z345,Z4163,Z345,Z345⟩,(R u57 Z1251 57),Z2242,Z3560⟩,⟨Z614,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2610,Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2804,Z3935⟩⟩,⟨⟨⟨Z176,Z4085,Z176,Z176⟩,Z1129,Z2059,Z3319⟩,⟨Z406,(R u82 Z1322 82),Z2269,Z3619⟩,⟨(R u109 Z653 109),(R u32 (R u30 Z1515 30) 32),Z2665,Z3854⟩,⟨Z935,Z1881,(R (R Z2909 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4115,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),(R u110 (R u98 Z2154 98) 110),Z3397⟩,⟨(R u65 Z452 65),(R u123 Z1376 123),(R u110 Z2368 110),Z3684⟩,⟨(R u15 Z778 15),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨(R u18 Z972 18),(R u110 (R u98 Z1948 98) 110),Z2991,Z4005⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4142,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1211,(R u123 Z2204 123),Z3498⟩,⟨(R u15 Z529 15),Z1418,(R (R Z2486 u111 111) u128 128),Z3765⟩,⟨Z816,Z1779,Z2762,Z3911⟩,⟨Z1027,(R Z2006 u111 111),Z3085,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1044,Z2013,(R Z3093 u59 59)⟩,⟨⟨(R u15 Z317 15),Z4149,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1224,Z2224,Z3524⟩,⟨Z546,(R Z1442 u96 96),(R (R Z2539 u97 97) u121 121),Z3789⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1793 u97 97),Z2778,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u30 (R u18 Z1081 18) 30),Z2044,(R u63 Z3266 63)⟩,⟨Z377,Z1273,Z2255,Z3577⟩,⟨(R u15 Z619 15),(R u32 (R u30 Z1502 30) 32),(R u123 Z2629 123),Z3826⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2875,Z3943⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4099,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R Z2086 u45 45),Z3328⟩,⟨(R u1 Z423 1),(R Z1337 u94 94),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3637⟩,⟨(R u30 Z674 30),(R u32 (R u30 Z1620 30) 32),Z2679,Z3864⟩,⟨Z948,(R u109 Z1898 109),(R u57 Z2932 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1188,Z2170,Z3462⟩,⟨Z495,Z1394,(R u63 Z2390 63),Z3704⟩,⟨(R u32 (R u15 Z783 15) 32),Z1746,Z2736,Z3896⟩,⟨(R u18 Z984 18),Z1965,(R Z3012 u121 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z2021,(R u123 Z3105 123)⟩,⟨⟨Z323,Z4153,Z323,Z323⟩,Z1235,Z2230,Z3540⟩,⟨Z588,(R u30 Z1453 30),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1798 u97 97),Z2783,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u30 (R u18 Z1094 18) 30),Z2051,(R u63 Z3270 63)⟩,⟨Z387,(R u30 (R u18 Z1293 18) 30),Z2259,Z3596⟩,⟨Z626,(R u30 Z1507 30),Z2647,Z3833⟩,⟨(R u82 Z914 82),Z1850,(R Z2883 u55 55),Z3949⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4106,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1156,(R u109 Z2103 109),Z3337⟩,⟨(R u65 Z437 65),Z1349,(R u110 (R u109 Z2359 109) 110),Z3644⟩,⟨(R u15 Z737 15),(R u34 (R u1 Z1666 1) 34),Z2691,Z3874⟩,⟨Z960,(R u34 Z1912 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨Z288,Z4134,Z288,Z288⟩,Z1192,Z2181,Z3467⟩,⟨Z512,(R u32 Z1400 32),(R u63 (R u15 Z2402 15) 63),Z3722⟩,⟨(R u32 (R u15 Z787 15) 32),Z1764,(R (R Z2750 u119 119) u125 125),Z3901⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),(R u127 (R u123 Z3050 123) 127),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1065,Z2029,Z3177⟩,⟨⟨Z333,Z4158,Z333,Z333⟩,(R u57 Z1245 57),Z2236,Z3547⟩,⟨Z596,Z1490,(R u98 (R u82 Z2587 82) 98),Z3805⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2794,Z3931⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4064,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1114 82),Z2055,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z403,(R u30 (R u18 Z1305 18) 30),Z2266,Z3616⟩,⟨Z650,(R u32 (R u30 Z1512 30) 32),Z2655,Z3847⟩,⟨Z924,(R Z1874 u45 45),Z2904,Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4110,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1178 u119 119),(R u34 Z2125 34),Z3385⟩,⟨(R u65 Z447 65),(R (R Z1366 u31 31) u59 59),(R u110 (R u109 Z2364 109) 110),Z3668⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 (R Z1729 u2 2) 34),Z2699,Z3880⟩,⟨Z967,(R u98 Z1937 98),(R u57 Z2969 57),Z3999⟩⟩,⟨⟨⟨Z300,Z4139,Z300,Z300⟩,(R u32 Z1200 32),(R Z2195 u59 59),Z3493⟩,⟨(R u15 Z524 15),(R u32 Z1407 32),(R Z2459 u46 46),Z3762⟩,⟨(R u32 Z796 32),Z1769,Z2756,Z3907⟩,⟨(R u82 Z1011 82),Z1991,(R u127 (R u123 Z3063 123) 127),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1072,Z2040,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R Z347 u79 79),Z4164,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u57 Z1254 57),Z2250,Z3561⟩,⟨Z615,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2805,Z3936⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,Z1130,Z2064,Z3321⟩,⟨(R u1 Z411 1),(R u82 Z1323 82),Z2270,Z3620⟩,⟨(R u109 Z654 109),(R u32 (R u30 Z1516 30) 32),Z2670,Z3858⟩,⟨Z936,(R u109 Z1886 109),(R (R Z2910 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,(R u98 Z2157 98),Z3437⟩,⟨Z455,Z1381,(R u110 Z2369 110),Z3686⟩,⟨(R u15 Z779 15),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R u18 Z974 18),(R u110 (R u98 Z1949 98) 110),Z3003,Z4006⟩⟩,⟨⟨⟨Z310,Z4143,Z310,Z310⟩,Z1212,(R u123 Z2210 123),Z3505⟩,⟨(R u15 Z530 15),Z1423,Z2488,Z3773⟩,⟨Z818,Z1781,Z2763,Z3912⟩,⟨Z1032,(R (R Z2008 u111 111) u119 119),Z3086,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
