import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2494671 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128656685744206) (lf 90119) (lf 90119)) (lf 7046832169) (lf 7315497035) (lf 132507057856689)) (node (lf 1140973575) (lf 96218744414351) (lf 14295916691) (lf 139104664527037)) (node (lf 117110136348821) (lf 100617260679318) (lf 5570650139) (lf 3211625)) (node (lf 213014) (lf 458800) (lf 57181517430822) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 1966309) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 44535523139599) (lf 6577340466)) (node (lf 113809185431687) (lf 132503030849705) (lf 16443449557) (lf 3326211)) (node (lf 12282159251) (lf 8120639513) (lf 68725718491165) (lf 85771570872336)) (node (lf 811043) (lf 125358554317000) (lf 132506789404873) (lf 16643981347))) (node (node (lf 900812294115631238) (lf 8633913990596238000266) (lf 44535523155985) (lf 1135041811574325428)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 118761350283414) (lf 3309867)) (node (lf 1946378251) (lf 138001260109979) (lf 1843297) (lf 85772107743256)) (node (lf 1876141) (lf 7047028807) (lf 59380809351210) (lf 102266795671606))) (node (node (lf 13624369291) (lf 12684992653) (lf 132505178595473) (lf 16980599019)) (node (lf 10403094675) (lf 7852236853) (lf 16711950553) (lf 3342661)) (node (lf 102264984453258) (lf 4094074909) (lf 7181492323) (lf 10469269532)) (node (lf 127005338443943) (lf 5302231115) (lf 13429788191944442740780) (lf 126456320278586)))) (node (node (node (node (lf 1138823) (lf 15033213024) (lf 1138823) (lf 1138823)) (lf 15637749927) (lf 7315628109) (lf 132506990739632)) (node (lf 43433863553039) (lf 96768768655502) (lf 6241820755) (lf 1139548161054703804)) (node (lf 1237015) (lf 100617260679318) (lf 5503533082) (lf 3178861)) (node (lf 88521223381137) (lf 811075) (lf 128108608413863) (lf 548899))) (node (node (node (lf 13355786375) (lf 16913309820) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 43985767284750) (lf 8121131061)) (node (lf 783705509597364358) (lf 797232803100295312) (lf 9003002018649834406036) (lf 3211543)) (node (lf 48932092846103) (lf 33539064487963) (lf 123709890863261) (lf 100065222246416)) (node (lf 1859747) (lf 12027628456416746422278) (lf 136905372803273) (lf 100067235512366))) (node (node (lf 5033287691) (lf 7315234859) (lf 53331750395921) (lf 66528305946681)) (node (lf 7674638256168252850312) (lf 100617462112403) (lf 66526963769429) (lf 3162419)) (node (lf 3959644179) (lf 1126003273486450842) (lf 6510313552) (lf 100065759117336)) (node (lf 30239724216359) (lf 7047159881) (lf 138004616011947) (lf 12214640694))) (node (node (lf 95117487743115) (lf 26941189349415) (lf 132506252353737) (lf 2072701)) (node (lf 12013723795) (lf 16443220149) (lf 16711884953) (lf 3162443)) (node (lf 88521223397525) (lf 95509714816837451367415836) (lf 827491) (lf 10469531676)) (node (lf 127005875364007) (lf 7181262859) (lf 139104127639757) (lf 138550948364346)))) (node (node (node (node (lf 1335435) (lf 16107962464) (lf 1335435) (lf 1335435)) (lf 1044931881915957384) (lf 14832771277) (lf 1085497268139327664)) (node (lf 3154239495) (lf 3288719401) (lf 5973385237) (lf 2056415)) (node (lf 3691175955) (lf 3825655833) (lf 8389402717) (lf 3285391)) (node (lf 88521156264080) (lf 827469) (lf 127558852591782) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 114912858300559) (lf 112434676557187076642734132)) (node (lf 44533509398543) (lf 1080961228892078224) (lf 14967054535) (lf 3260709)) (node (lf 119307817394325) (lf 32989308665898) (lf 1135030266232471756) (lf 123154966773776)) (node (lf 10773348927599370633250) (lf 15503794375) (lf 8855486620552901755048) (lf 123156980039726))) (node (node (lf 9597722763) (lf 7315365933) (lf 123709085573325) (lf 66528238829624)) (node (lf 1812111379) (lf 837768498751226002) (lf 53332287234073) (lf 3211577)) (node (lf 483355) (lf 1548349) (lf 123709890896033) (lf 123155503644696)) (node (lf 56628540203047) (lf 13490512009) (lf 1126029664987136170) (lf 16107618358))) (node (node (lf 112711552835723) (lf 216198623455920142) (lf 8855446076609906966728) (lf 68727262249020)) (node (lf 14161436819) (lf 31339772796967) (lf 136904298930377) (lf 3244369)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 1876195) (lf 15369207836)) (node (lf 8486285992611741450374) (lf 129206375243915) (lf 132507057627309) (lf 15704342595)))) (node (node (node (node (lf 1006706695) (lf 15436914790) (lf 1006706695) (lf 1006706695)) (lf 58827831877675) (lf 14832738445) (lf 6644457523)) (node (lf 81605370723237347941498886) (lf 11215841098488869093392) (lf 14832804051) (lf 3195139)) (node (lf 10268893331) (lf 3825639449) (lf 8389369885) (lf 3252619)) (node (lf 1008894837687255184) (lf 1876169) (lf 66527500754985) (lf 15704342563))) (node (node (node (lf 110511187370119) (lf 16644964472) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 999913480378695822) (lf 139104664330421)) (node (lf 114908697043081) (lf 3959857203) (lf 14966907031) (lf 3260711)) (node (lf 972865490711134356) (lf 138001394393267) (lf 1135028616360984732) (lf 128652524994576)) (node (lf 1417385) (lf 1035941177416278150) (lf 59930565173323) (lf 128654538260526))) (node (node (lf 10403045515) (lf 15906218155) (lf 132505178595529) (lf 16712106216)) (node (lf 3422773267) (lf 7852171315) (lf 15101272277) (lf 3195205)) (node (lf 102814874558603) (lf 8389107771) (lf 1013431976714698912) (lf 128653061865496)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 1941613) (lf 113262180548666))) (node (node (lf 918820095555379338) (lf 25841342136334) (lf 1728595) (lf 139105067245789)) (node (lf 117108257235091) (lf 30790016974870) (lf 9150593986187708924056) (lf 3342681)) (node (lf 8117414155484147122316) (lf 1135011022027194524) (lf 1892455) (lf 136349911810076)) (node (lf 3288670247) (lf 128656552321162) (lf 8855504637150434525356) (lf 123159127523406))))) (node (node (node (node (node (lf 548871) (lf 16107814990) (lf 548871) (lf 548871)) (lf 7046897705) (lf 6241787981) (lf 132507057660081)) (node (lf 43431850270727) (lf 792729753094504590) (lf 14228807826) (lf 139104664395965)) (node (lf 954848893111279762) (lf 12282380454) (lf 6174687306) (lf 3260777)) (node (lf 213006) (lf 581699) (lf 56631426072614) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 16643981413) (lf 4764917767) (lf 4764917767)) (lf 90067113590792198824411146) (lf 44535523106831) (lf 2007157)) (node (lf 113811198713999) (lf 132503030849681) (lf 14564368533) (lf 3350935)) (node (lf 12282159239) (lf 94300641405253634983526424) (lf 139103322218709) (lf 9663963152)) (node (lf 1368227) (lf 1630279) (lf 132506789404841) (lf 16644333688))) (node (node (lf 900812294652502150) (lf 1417261) (lf 53331750412361) (lf 2039929)) (node (lf 7674566190327676371080) (lf 3959840787) (lf 122060287819926) (lf 3326251)) (node (lf 3959660571) (lf 138001260044443) (lf 53332555800657) (lf 10200834072)) (node (lf 1876149) (lf 5973352521) (lf 59380809154602) (lf 12214362166))) (node (node (lf 13624500363) (lf 15906349229) (lf 132506252353741) (lf 16980598971)) (node (lf 12013707411) (lf 12685058227) (lf 15101272217) (lf 3162439)) (node (lf 1286173) (lf 8389107765) (lf 106993846205060452603936802) (lf 95667980976156)) (node (lf 100616656707719) (lf 7181279307) (lf 139104396091627) (lf 128655343566906)))) (node (node (node (node (lf 1204359) (lf 15369764960) (lf 1204359) (lf 1204359)) (lf 11879653513) (lf 14027432139) (lf 1085497268139327664)) (node (lf 3154239499) (lf 96218677297294) (lf 7852433491) (lf 1139548161054572732)) (node (lf 1677910035) (lf 3825655861) (lf 1810525) (lf 3244397)) (node (lf 123705863938201) (lf 598083) (lf 127008828350631) (lf 13825064995))) (node (node (node (lf 10134610055) (lf 128658296356966) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 43435675926542) (lf 8389566549)) (node (lf 927820697673220230) (lf 1080961229026328744) (lf 14967054547) (lf 3178789)) (node (lf 396347555212083220) (lf 33539064422427) (lf 139103322218653) (lf 102264245534736)) (node (lf 827433) (lf 12027736542807803314182) (lf 136905372803241) (lf 102266258800686))) (node (node (lf 2885902347) (lf 4094042157) (lf 53331750363153) (lf 66527500640313)) (node (lf 7674638256168252833928) (lf 102816485367955) (lf 53332287332377) (lf 3277107)) (node (lf 221203) (lf 1126003273486385306) (lf 6510280784) (lf 102264782405656)) (node (lf 56628003282983) (lf 14027399367) (lf 130307900137643) (lf 15369420854))) (node (node (lf 112709673787531) (lf 26941189349391) (lf 123709085524113) (lf 68727329366109)) (node (lf 14161207443) (lf 16443154581) (lf 136904298930389) (lf 3293515)) (node (lf 121506840682651) (lf 103916399665309) (lf 860261) (lf 113260167282716)) (node (lf 127005338427527) (lf 99740291179273090748661770) (lf 139104127639725) (lf 13825065027)))) (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 15906513101) (lf 7852548179)) (node (lf 5301723143) (lf 3288719377) (lf 7852499029) (lf 2048222)) (node (lf 3691175943) (lf 8120639543) (lf 6510321693) (lf 3277173)) (node (lf 123156108116120) (lf 11953940565911115726914) (lf 127008761233574) (lf 827427))) (node (node (node (lf 13355901063) (lf 16108044394) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 114912858267791) (lf 139104933028053)) (node (lf 88520417992841) (lf 1466419) (lf 14967054487) (lf 3309861)) (node (lf 119307280490633) (lf 32989308665882) (lf 1008927826794610844) (lf 9664503824)) (node (lf 1384611) (lf 15503843527) (lf 9150634525732254580904) (lf 11677769774))) (node (node (lf 10403029131) (lf 11879686315) (lf 132505178595533) (lf 66527433523256)) (node (lf 1812127763) (lf 1482805) (lf 66526963769369) (lf 3277117)) (node (lf 3959644179) (lf 4094124085) (lf 123709622460577) (lf 10201374744)) (node (lf 56628003266567) (lf 14564335817) (lf 1062978719843958954) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 26391433527334) (lf 8265082710607389065360) (lf 68727262117948)) (node (lf 7748434236364146507923) (lf 31339772796951) (lf 123709622395033) (lf 3260753)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 1908965) (lf 126454307012636)) (node (lf 8486322021408760414342) (lf 129206509461643) (lf 139104127393965) (lf 1966147)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 15906480269) (lf 7785431122)) (node (lf 96216999387275) (lf 97318524526737) (lf 16443416787) (lf 3227907)) (node (lf 100615582834823) (lf 8120639541) (lf 68725987057749) (lf 3187075)) (node (lf 319523) (lf 1745101) (lf 13282128667113555558440) (lf 15704809578))) (node (node (node (lf 92919001391241) (lf 16913399932) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 999912930287337614) (lf 1135043461982748884)) (node (lf 97317584773257) (lf 3557187603) (lf 122060287918278) (lf 3309863)) (node (lf 972861642219094152) (lf 138001394393259) (lf 1843423) (lf 16107307024)) (node (lf 1482921) (lf 1646665) (lf 59930565173291) (lf 16107552814))) (node (node (lf 11476787339) (lf 12685025453) (lf 114912858284177) (lf 16712106200)) (node (lf 5570256915) (lf 4094107701) (lf 16711885013) (lf 3227973)) (node (lf 85772310036618) (lf 33539064504349) (lf 1013431976446263456) (lf 16107372568)) (node (lf 88859811120682653817520134) (lf 14564270217) (lf 68726792478797) (lf 123157785346106))) (node (node (lf 918828891648401546) (lf 97318524510375) (lf 696403) (lf 139105067180253)) (node (lf 99516339626131) (lf 30790016876566) (lf 6241804363) (lf 3318163)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 57731273482279) (lf 138548935098396)) (node (lf 3825541159) (lf 1679437) (lf 9298226494919463764140) (lf 13825253454))))) (node (node (node (node (node (lf 548883) (lf 136353267253326) (lf 548883) (lf 548883)) (lf 11879653543) (lf 7315529805) (lf 132506789224625)) (node (lf 3154255887) (lf 96768768688294) (lf 1744981) (lf 139104127525053)) (node (lf 954862087250813074) (lf 12282380438) (lf 6174687258) (lf 3309929)) (node (lf 180238) (lf 614467) (lf 128108608643271) (lf 12482723875))) (node (node (node (lf 4765048839) (lf 16644874360) (lf 4765048839) (lf 4765048839)) (lf 90068884478223274941366282) (lf 43985767317574) (lf 8389599349)) (node (lf 113811198697611) (lf 132503030833297) (lf 16443482325) (lf 3162383)) (node (lf 819738705199775878) (lf 1531963) (lf 123709890928797) (lf 10939924496)) (node (lf 1400995) (lf 56630151028807) (lf 136904835915977) (lf 16912449571))) (node (node (lf 1138699) (lf 3288703019) (lf 44535523123217) (lf 66528306077785)) (node (lf 7674638247921714299016) (lf 92484965266054652776169490) (lf 122059885166742) (lf 3178801)) (node (lf 237595) (lf 846779546229620890) (lf 53332488683600) (lf 10939990040)) (node (lf 1026919682631073954) (lf 7047094345) (lf 58830449360938) (lf 113261912113206))) (node (node (lf 7453250302387237781643) (lf 8707709976289488486540) (lf 123709085556881) (lf 16846250171)) (node (lf 14161191059) (lf 12148170901) (lf 16711885001) (lf 3211591)) (node (lf 414364153013288980) (lf 8389107757) (lf 126459139874978) (lf 100066027552796)) (node (lf 127005875314855) (lf 7181295691) (lf 132507057873101) (lf 16107651130)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 15637815465) (lf 14832738507) (lf 132506990543024)) (node (lf 5301723147) (lf 1450033) (lf 6241853525) (lf 1139548160517701820)) (node (lf 1677910023) (lf 66524279136309) (lf 6510321749) (lf 3309933)) (node (lf 123705863938193) (lf 827465) (lf 127558852821190) (lf 13825761358))) (node (node (node (lf 11208351879) (lf 16108011622) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 114912858300615) (lf 8389566517)) (node (lf 927837190347636870) (lf 1080961229026328720) (lf 14564352199) (lf 3195173)) (node (lf 396347555212083208) (lf 32439015923739) (lf 139103053717661) (lf 9664225296)) (node (lf 827437) (lf 13893181639) (lf 132506789159081) (lf 11677491246))) (node (node (lf 5033385995) (lf 3288702989) (lf 12396576851988690042896) (lf 66528238960728)) (node (lf 1204243) (lf 102816619585683) (lf 66526426865689) (lf 3309875)) (node (lf 3959644171) (lf 9224218816401005428890) (lf 123710025212065) (lf 10201096216)) (node (lf 56628540153895) (lf 14564270279) (lf 138004481532075) (lf 126456051843126))) (node (node (lf 95118293049483) (lf 26941189316623) (lf 132505178546321) (lf 68726792364093)) (node (lf 12013756563) (lf 1098981675319574676) (lf 123709622493337) (lf 3342667)) (node (lf 86322065875085) (lf 139100906021045) (lf 893029) (lf 123155772080156)) (node (lf 127005875298439) (lf 129206509478091) (lf 139104396091597) (lf 15033172035)))) (node (node (node (node (lf 89070240874630) (lf 138553498501216) (lf 89070240874630) (lf 89070240874630)) (lf 32438747504683) (lf 14027432077) (lf 7852548147)) (node (lf 43433863536647) (lf 3288702993) (lf 6241820693) (lf 3162371)) (node (lf 10256632912558071889926) (lf 66524279136297) (lf 8389369941) (lf 3309941)) (node (lf 123156108116112) (lf 1679561) (lf 1908841) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 129205167055019) (lf 999913480378728646) (lf 139104933028021)) (node (lf 97317584773263) (lf 32439284441139) (lf 14564253847) (lf 3326245)) (node (lf 720660063086346376) (lf 32989308600346) (lf 1135030266232471708) (lf 15369109520)) (node (lf 1417379) (lf 13893165191) (lf 9150666052578913616040) (lf 15369355310))) (node (node (lf 11476770955) (lf 12684992683) (lf 114912858316945) (lf 136905641238745)) (node (lf 3422740499) (lf 3825639475) (lf 66526426767385) (lf 3350935)) (node (lf 3959644171) (lf 4094124077) (lf 1013431976714764496) (lf 15369175064)) (node (lf 56628540137479) (lf 15638077641) (lf 1126029664986939562) (lf 138550679928886))) (node (node (lf 112710479126669) (lf 26391433527310) (lf 8855378520966094717072) (lf 68726725247036)) (node (lf 86321931657363) (lf 31339772698647) (lf 136904298930329) (lf 3342673)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 1941733) (lf 128653330300956)) (node (lf 8486322024707295297670) (lf 128656686547147) (lf 9298240007368016167116) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 8707854109071898132620) (lf 7785431090)) (node (lf 113809185431691) (lf 132503030849709) (lf 14295916693) (lf 3260675)) (node (lf 10268893319) (lf 3825541145) (lf 68725987057741) (lf 3219847)) (node (lf 352291) (lf 1876173) (lf 13282196222757233557544) (lf 1966115))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 8633913991695816810658) (lf 1712209) (lf 1135043461982748852)) (node (lf 114909770817673) (lf 32439284424723) (lf 999917878626533526) (lf 3162411)) (node (lf 972865490711134344) (lf 102816351084699) (lf 15101321423) (lf 136349106503696)) (node (lf 1876137) (lf 5436416071) (lf 58830516477995) (lf 136351119769646))) (node (node (lf 13624270987) (lf 11879686285) (lf 132506252353743) (lf 136905574121688)) (node (lf 5570453523) (lf 3825639445) (lf 14564368537) (lf 3260741)) (node (lf 102265051635858) (lf 68723570860077) (lf 1013430876934635680) (lf 136349643374616)) (node (lf 100617059377319) (lf 15638012041) (lf 68726792478765) (lf 12483076154))) (node (node (lf 1171471) (lf 97318524510351) (lf 5704933395) (lf 139105067180221)) (node (lf 99516339658901) (lf 30239925518358) (lf 6241804315) (lf 3342691)) (node (lf 1812127759) (lf 491576) (lf 57181517660230) (lf 11677319203)) (node (lf 7046766631) (lf 5436448843) (lf 9298240007367613317292) (lf 15369617486))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138552290541646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11342766217) (lf 5436448781) (lf 132506990739664)) (node (lf 5301739535) (lf 96768768688270) (lf 5973385299) (lf 1139548161054703836)) (node (lf 954862087519248530) (lf 12282282134) (lf 6174621722) (lf 3342697)) (node (lf 1745010702) (lf 680003) (lf 128108608643239) (lf 12483584058))) (node (node (node (lf 11208302727) (lf 16912449637) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 43985767317518) (lf 8121131093)) (node (lf 113811198697607) (lf 132503030800529) (lf 16443416725) (lf 3244303)) (node (lf 1253401) (lf 33539064487979) (lf 139103322218701) (lf 95667175669776)) (node (lf 1466531) (lf 56630151012359) (lf 136904835915945) (lf 16912769148))) (node (node (lf 2885804043) (lf 4094009387) (lf 53331750412305) (lf 66528306077753)) (node (lf 7674638256168252850316) (lf 102816619602099) (lf 1777753) (lf 3211569)) (node (lf 3959660571) (lf 1126003273486450858) (lf 6510313560) (lf 95667712540696)) (node (lf 1368103) (lf 5436416009) (lf 130307900334251) (lf 123157516910646))) (node (node (lf 86321394720907) (lf 1433647) (lf 132505178579089) (lf 138555311341754)) (node (lf 10403111059) (lf 16443154611) (lf 14564270233) (lf 3342663)) (node (lf 414364153013288972) (lf 8389107741) (lf 128658163130530) (lf 102265050841116)) (node (lf 100617059360903) (lf 5302214667) (lf 132507057873069) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 128657893703776) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 15906480331) (lf 132506722107568)) (node (lf 43433863536651) (lf 3288719405) (lf 7852466261) (lf 1139544861982818492)) (node (lf 3691192343) (lf 3825655849) (lf 6510321741) (lf 3342701)) (node (lf 123705863905425) (lf 696397) (lf 127558852821158) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 122609573945547) (lf 68727597867093)) (node (lf 1187857) (lf 1080961229026295952) (lf 14564352151) (lf 3227941)) (node (lf 119307280507017) (lf 270248416591036442) (lf 139103053652125) (lf 113259361976336)) (node (lf 827445) (lf 113812943986823) (lf 136904835670185) (lf 113261375242286))) (node (node (lf 5033517067) (lf 7315267629) (lf 12396644407632368042000) (lf 66528238960696)) (node (lf 1543675923) (lf 819754100241744018) (lf 66526963769417) (lf 3326259)) (node (lf 221195) (lf 1126002723126591642) (lf 123709890961569) (lf 113259898847256)) (node (lf 30239724199943) (lf 15638012103) (lf 1126029664987136202) (lf 128655075131446))) (node (node (lf 112710479093899) (lf 25841409253391) (lf 132506252353681) (lf 68727262249052)) (node (lf 14161240211) (lf 1499191) (lf 136903762026649) (lf 3211601)) (node (lf 121508719763613) (lf 103916399599773) (lf 958565) (lf 10469810204)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 139104396091565) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 15435874405) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 15906611405) (lf 7852417075)) (node (lf 5301985295) (lf 3288670225) (lf 14564368595) (lf 3187075)) (node (lf 100615582834835) (lf 66524279136281) (lf 8389369933) (lf 3342709)) (node (lf 123156108083344) (lf 1745097) (lf 66527500755017) (lf 15436374118))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 999913480378728590) (lf 136905641074869)) (node (lf 114909770817679) (lf 3691421747) (lf 14161600663) (lf 3162407)) (node (lf 7969714099905612644488) (lf 32438948806682) (lf 1135030266232406172) (lf 126453501706256)) (node (lf 1482915) (lf 15503777927) (lf 1925227) (lf 126455514972206))) (node (node (lf 13624254603) (lf 11611234445) (lf 123709085573321) (lf 136905574121688)) (node (lf 5570224147) (lf 4094074931) (lf 12691900403601361141784) (lf 3178821)) (node (lf 102814874558611) (lf 4094124061) (lf 1013431976714764448) (lf 126454038577176)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 1126029114627145898) (lf 12482797626))) (node (node (lf 112711552966797) (lf 26391433494542) (lf 8855446076609772716176) (lf 139105067245805)) (node (lf 99516071190675) (lf 30790016974886) (lf 136903761928345) (lf 3211609)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 2007269) (lf 16107405340)) (node (lf 1384489) (lf 113263389532298) (lf 9298240007368016167084) (lf 16912449603)))) (node (node (node (node (lf 4764852231) (lf 1966181) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 1695823) (lf 7785300018)) (node (lf 96216999387271) (lf 97318524493969) (lf 14832836821) (lf 3293443)) (node (lf 12282175639) (lf 8120639529) (lf 68725987057693) (lf 83572547584016)) (node (lf 417827) (lf 1876181) (lf 136905372803303) (lf 1966243))) (node (node (lf 900803498022609030) (lf 8633859947400709554314) (lf 53331750412365) (lf 1117027413064843444)) (node (lf 114910844690577) (lf 3959873587) (lf 122060287918230) (lf 3244331)) (node (lf 1269787) (lf 138001260109995) (lf 1827023) (lf 138548129792016)) (node (lf 1482925) (lf 5973286983) (lf 59380809351242) (lf 138550143057966))) (node (node (lf 11476885643) (lf 15906250925) (lf 123709085573265) (lf 16712007896)) (node (lf 10134659219) (lf 7852204085) (lf 15101272265) (lf 3293509)) (node (lf 102265051635850) (lf 68723570860061) (lf 1859683) (lf 138548666662936)) (node (lf 96218610196615) (lf 1663051) (lf 13429720636300764741676) (lf 15369453626))) (node (node (lf 1140973579) (lf 97318524477583) (lf 679955) (lf 139104664527069)) (node (lf 117108525703317) (lf 100617327796375) (lf 6241738779) (lf 3178857)) (node (lf 1745010702) (lf 491568) (lf 57181517660198) (lf 11678277678)) (node (lf 3825606697) (lf 6241755211) (lf 132507057856721) (lf 126457662455886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20fe1c183890af9 0x21060cd81a10afd 0x10da421c3d30741 0x9d2422c43b0796) (w 0x134c3ab4847810a 0x2044269875a9093 0x5440c0484b9072 0x213e22a8436909b)) (q (w 0x212641788491019 0xe82428c1510fb5 0x8242da485389ce 0x215e015843890ab) (w 0x10e442cc40b1085 0x115422d83a090b7 0x217e11a828a90bb 0xd2a430c1d104e5))) (q (q (w 0x219609f88638426 0x46c433c1e7060d 0x21ae289877690d3 0xc12436c3570eed) (w 0x424182486f822e 0x21ce08e84c290e3 0x10ea43ac1510305 0x87413a485b90b6)) (q (w 0x1b2638d86c890ef 0x16ca43cc31305ed 0x182243dc3cf0b12 0x130a43ec60f0826) (w 0x7c243fc3cb07a6 0xe82440c0350762 0x220e1e583b908a6 0x2216143805d0ba9)))) (q (q (q (w 0x181a443c10f0309 0x117430348898bc6 0x216624b88589117 0x197a446c1e90b1d) (w 0x13d432f488f89d2 0x224e2f185ce9123 0x156a44ac45d0ab5 0xdcc40a489788d2)) (q (w 0x1e9c00a48998fb6 0x1e463c880149137 0x1b823c3c7870029 0x227635a83930d46) (w 0x149c29184570741 0x10d244fc5570ab6 0x11442ac48a18766 0x13cc27683a10a4e))) (q (q (w 0xe82451c53d113e 0x214a452c5270a46 0x3c0ae485389ba 0x11441d0415d82be) (w 0x15d42bb868682bf 0x1e0e3c18014914f 0x196a454c1e90611 0xc4c40948ab89d2)) (q (w 0x1c7435648ad8f8e 0x1f52457c1b10da2 0x228e3e587c51146 0x1a22458c6d70725) (w 0x712459c5750aee 0x1ad23d3c8290f4e 0x1b84351c1b10d46 0x1a4a16ec39305ba))))) (q (q (q (q (w 0x17c1a346b58cc6 0x69c18448b58692 0x8d414248b78346 0x22ee15f83329173) (w 0x155245ec53d0d25 0x16a445283a108c6 0x22fe32d865f0c66 0x2306418859f1075)) (q (w 0x1832461c3ad0871 0x17405448c58bda 0xe82054c439086a 0x11442ac8435081a) (w 0x23260f4828a918f 0x232e1ac83570ef5 0x1efa466c36706fd 0xc8a467c76306ce))) (q (q (w 0x52457c823115e 0x22dc00a477f8efe 0x1e363c68014916f 0x41a468c561101d) (w 0x5143b648d385ca 0x235e119828691ab 0x220c30748d9814a 0x114c2f8860a9107)) (q (w 0x236e24084be8c17 0x68c0f848dd89ba 0x237e104860e83e3 0x183430483d50b65) (w 0x238e0a1877291c3 0x23962b985770cb1 0x239e08b82cd0609 0x23a61e983d90c1d)))) (q (q (q (w 0x23ae3b685191029 0x23b612a82630ba9 0x23be2ba84130bf9 0x11de1cb839b08ed) (w 0xfe2478c2930701 0x23ce21c843b0816 0x17ea47ac6250ce5 0x1c6c34a48f78aea)) (q (w 0x6c400386ab11f3 0x23f610b821f11f7 0x20d247fc21d04f1 0x1a5400349018626) (w 0xcc21c46958d2e 0x240e312861e8d2f 0x902482c5610b89 0xafc17c490784a6))) (q (q (w 0x242e1a8837c9213 0x243618883130eb9 0x243e3f3821d0f79 0x218a488c3130f51) (w 0x11641d0491386a2 0x245e15f8336922b 0x159248cc1d10b05 0x175a2b2c1a90ae2)) (q (w 0x175a48dc05f00c2 0xe0248ec05b00ba 0x178c2e8491f8626 0x248e25285329243) (w 0x249631183510d15 0x1882493c5e30d0d 0x191430d4929857e 0x24b6250863e9257)))))) (q (q (q (q (q (w 0x24be42981190979 0x24c628586230d15 0x24ce34682e90d0d 0x24d612a825b050d) (w 0x18fa49bc205050d 0x11840cc493985ce 0x24ee22c84388333 0x181a49ec6030bf1)) (q (w 0x1294346493f8b42 0x1ba638d86e89283 0x15524a1c625100d 0xa4c39d494588ba) (w 0xc124a4c7bb128f 0x13641d0494b8566 0x253626284bf075a 0x131425f83cd0771))) (q (q (w 0x137c1d684c2929f 0x155421684c292a3 0x25341d084970932 0x2c241442d92a2) (w 0x254e1d9843a92a3 0x255601880350989 0x10d24abc49f0741 0x6fc1584959875a)) (q (w 0x216642c84c292b7 0x181c306820d0b65 0x257e25083a092bb 0x258625083db0741) (w 0x258e26c84df0741 0xe824b2c3b50989 0xacc184496789e2 0x25ae24c83a092d3)))) (q (q (q (w 0xab615781b90559 0x120a157c5950cbd 0x115c0af496d8932 0x25be33285ce82bf) (w 0x1b5a3a2c7450029 0x1b5e1c9800711f2 0xad615a82bd11f5 0xaf625f84990aad)) (q (w 0x120a0d9c1b30029 0x11a41d048f981de 0x25ce24b848292e3 0xbc4bac4c50986) (w 0x156c208855692ef 0x227644e81b092f3 0x155a4bdc2bf0f89 0x1a1a4bec55907a6))) (q (q (w 0xe6c29b497f8942 0x214c43945358a6a 0x13141e684be8a6f 0x2606042872890e7) (w 0x106406249838f52 0xb2418244198822 0x261e3128650930b 0x1b5a4c4c5110a05)) (q (w 0x12fa1f0c3e107ce 0xd9c1be43e789c2 0x155c0c684749317 0x26361cd83970aaa) (w 0x18822fdc4170bf5 0x10a196c5c5065a 0x183a4c7c02907a2 0x54428349918b3e))))) (q (q (q (q (w 0x13cc27683a09327 0x265e2ca860e932b 0xc841c08653051a 0x259e27589669333) (w 0x141a4b8c46312e1 0x17ea4cdc3e5028a 0x2676307860704be 0x78400a822b0389)) (q (w 0x17c41d0499f83d6 0xd1a4d0c8e90c12 0x60a4d1c2e705d2 0x50c0c049a5810e) (w 0x14fc1d984c4934f 0x26ae28885069353 0x2a249bc9370515 0x10da4d6c439005a))) (q (q (w 0x60a4d7c06100b2 0x1b5437649b1812e 0x1bb600383eb0d42 0x26ce3a383210ca5) (w 0x26d61f685e90b9d 0x1924dbc5130a8d 0x168c2c749b980ce 0x110c2a549bb83ca)) (q (w 0x26fe10281f0937b 0x1d8a28fc51f0a8d 0x144c3df89c186e6 0x78c18349c38a22) (w 0x271e2888546938b 0x1d1a370c6e10725 0x47c3a349c98272 0x273621e85489397)))) (q (q (q (w 0x12fa4e7c5ff0cad 0x10d2019c4bb0066 0xcca4e8c437005e 0xee425d49d386be) (w 0x138432d49d58066 0x2766270855493af 0xc0c182803103e1 0x27760ba876293b7)) (q (w 0x277e20b84130aa9 0xc124f0c49b0cb5 0x169c32f49e381d6 0x169c0f2858e93cb) (w 0x1b6e36d839293cf 0x21562c688550b25 0xcda4f4c59f0cad 0x14442a449eb82a2))) (q (q (w 0x27be10485b093db 0x12ec262811f09f1 0x1b7e36f839293e3 0x16724f9c32106f9) (w 0x27d62be858303fa 0x109a4fbc4e113a9 0x27043d549f9810e 0xfda4e0c151028a)) (q (w 0x27ee2e885cf00c6 0x272e48883211395 0x14444fec6870f7d 0x14f44a249ff8a16) (w 0x28061d984ba928b 0x1412501c59f0c0d 0xe8c2144a05828a 0x281e0c281090986))))))) (q (q (q (q (q (q (w 0x281a504c3110701 0xc41814a07810e 0x21c3934a0b860a 0x234e07188d2941b) (w 0x7ba168c1a705a1 0x68c0fa41ef8346 0x18ee2bb863a83eb 0x190231fc5770c7d)) (q (w 0x6a42b346418aee 0xb3e0d382ce8acf 0x8f211dc1a50475 0x694120423d834a) (w 0x8fe0d2823e8483 0x21ea0f9c1a303e5 0x15dc31e487b8ae6 0x17e62ba85f88c7b))) (q (q (w 0x16d22d8c5730b61 0x15d42fe45b58ae6 0x17d62ba85f48bfb 0x16ca2fbc5750bed) (w 0x14fc45045b38ae6 0x25862bb89609143 0x241a496c5771259 0x15dc49c4907834a)) (q (w 0x276629d89d89273 0x2202112c19d0449 0x15ac2cd48818346 0xeae1c183aa8b37) (w 0x89a1f5c38507d5 0x15ac2ce4227833a 0x18c62b786308b3b 0x75a162c19f0589)))) (q (q (q (w 0x15b42f041d78336 0x177e2b685de8bc3 0x76a111c19d0445 0x66c0ec41db8336) (w 0xea61c183a883b3 0x23722b1c1a10ac5 0x14fc4b248dd8232 0x24f62ba893c92cb)) (q (w 0x227a4e2c11b1389 0x1e84457489f8a7a 0x2636292898c915f 0x1bb24cfc1a5133d) (w 0x67447e46ed870a 0xf861c283e091fb 0x22fa463c395118d 0x1a7c00348bf91ca))) (q (q (w 0x1a8635080068d3f 0x1a34cc699000d 0x1a74003469b8d36 0x1a7635581b0800f) (w 0x6c2355c6ad0361 0x1ac40d846ad8d5e 0x6c635981b08d5f 0xe4a358c6d90725)) (q (w 0x1c6c37143938dba 0x1a9638d86a48d67 0x1af235bc71b0d6d 0x1c7434c46bd8e36) (w 0x1aae38e86aa8d33 0x1a6a358c71d0d61 0x1c64356469b8e32 0x1b6638c86da8d5b))))) (q (q (q (q (w 0x1bca35cc7110d71 0x1c4438146db8e22 0x1e38880068dbb 0xe4a357c7110d5d) (w 0x1bec37543938e22 0x1a7e37d869e8dc7 0x1b0a36fc6fb0dbd 0x1b5436746c38daa)) (q (w 0x1a8636a86a08d9f 0x520d1c1a30029 0x6a400a41b7836e 0x6960d280148353) (w 0x520d3c1a70029 0x1e5c00a41b5836a 0x1bae3cf80148dab 0x52379c7a30029))) (q (q (w 0x1c9400a46fb8f36 0x3600681c4802b 0x712008c0110389 0xe242b140138026) (w 0x15c42b341c58ad2 0x159e104887a8ac7 0x24f2381c49b1271 0x14ec4a647118826)) (q (w 0x1c6e1ce88c68e33 0x26ca216c53d0859 0x183a38ec4c709c6 0x23dc12f81b90b66) (w 0x274a3cbc95d0e4b 0xdec327479b828e 0x1e8e01381f08f3f 0x21ee008800d034d)))) (q (q (q (w 0x1832463c35706f9 0xc841c04939882e 0x165c2cc889c927b 0x26ce02f823e929b) (w 0xd3c1a48255047d 0x25724e9c00f01de 0x1741fc4a0f8bda 0x284e21c84351423)) (q (w 0x181c307825f11ed 0x285e1b286a2942b 0x10f42378a0d084d 0x286e28c899a9433) (w 0x6342ac4a1d8ec6 0x28862948465143f 0xdfa511c2010d45 0xa341c04a25851a))) (q (q (w 0x1dfa514c60d144f 0x28ae0088013001a 0x60a516c3e513f1 0x28943074a2f80fa) (w 0x484091877e9463 0x142c46786729467 0x148c3df86250a4a 0x10a2467c7b50742)) (q (w 0xf8251ac083074e 0x14142838a3788fe 0x28ee2ec866e9473 0x1ef251ec3a30849) (w 0x127c32d48cf919e 0x233c3da83a1094a 0x28fe2ec860c919f 0x140c30d85b90cdd)))))) (q (q (q (q (q (w 0x1e6c30b85048b73 0x1eac0a3835f0ce6 0x185e30b867286bf 0x1a2c3b184a702e9) (w 0x1e6e09f89c1028a 0x189428c83670ce5 0x290608481809383 0xdcc3454a43897e)) (q (w 0x291e29d8692948b 0x11e427d8a3d0975 0x272c19089c89493 0x292e29d85569393) (w 0x68a526c1450ec5 0xacc4384a4f805a 0x294e190898694a3 0x186a18bc3170ca1))) (q (q (w 0x1b7c3824a558c46 0x29662f189fa94af 0x21c52dc1450305 0x177c36f870c94bb) (w 0x166a530c25114bf 0x1dfa531c6ab0e02 0x7940204a6580ba 0x27043b14a678276)) (q (w 0x634506818494d3 0x1ebc0c081450ec6 0x283634884bf0212 0x2834535c9450f75) (w 0x29a2506c6910aae 0x26943934a6d931a 0x1eac0a88a6d08de 0x1a4433086650f7e)))) (q (q (q (w 0x29342844a6d8f5e 0x1ee41f28a19131a 0x15543d7869114da 0x291c50684790d22) (w 0x1ed41d088cf0f7a 0x28661ac837e941b 0x13644678a6b1419 0x1872506c7b50742)) (q (w 0x188c32d4a4d8566 0x29be2cf865e94db 0x196a538c13f02e9 0x263450e4a738c66) (w 0x1ed41d084eb0f5e 0x4fc0c04a1d941a 0x29de23c84be94eb 0x1ee428c866506bd))) (q (q (w 0x1a444c68a1d0ec6 0x291c3da83a109d6 0x126c4fb4a1d941a 0x1a4432f865b0b3e) (w 0x291c3da83a109d6 0x19ca50eca1d141a 0x29cc3df4a7994da 0x1ed41d084eb143a)) (q (w 0x13ac4678a6b141a 0x233e50687b50742 0x27f6311862513f9 0x25e6467853b12f1) (w 0x1a4a4f1c0f113c5 0xba43464a0d8a9a 0x29ae23187ba943b 0xba431f4a7b919e))))) (q (q (q (q (w 0x29fe29d855494fb 0x25e64bc8a0d14f6 0x118c2aa852914d1 0x1552506c6910f76) (w 0x28343df852714d6 0x1ef446789790d22 0x2836159834892f3 0x5ec0bb80e10209)) (q (w 0x29ee1f2850294d3 0x131c2718a530e8d 0x1a32540c7bd14a7 0x156253ec68714fa) (w 0x233c29384130a76 0x1a4453585589507 0x149c1cd8a8314fa 0x25e454087bf119e))) (q (q (w 0x2a0e37283aa94d7 0x1822542c40d0b9d 0x9242f04a87944a 0x2a2e2e28a898b7e) (w 0x1a32515c7b51455 0xeaa4e1c50b1386 0x27243284a8d803e 0x27fc53e89fd094e)) (q (w 0x11c04986d693fb 0xe8c212842b0886 0x184c32685950b1a 0x1edc3cd850908fe) (w 0x16fc2e183a10ac2 0x1ecc3da85d90bda 0x158c1f2877d0f5a 0x27f43de4a8f8b6e)))) (q (q (q (w 0x2a3c3dc49fd8a16 0x1ef44fe8a8f8bc6 0x1eec286850f0a16 0x166a4fec7af0f62) (w 0x2a46328864d0406 0x1c2c54585610c26 0x11ec35886d90e02 0x151a549c3e514f6)) (q (w 0x27f63df87b113fa 0x2a561f285610b7d 0x2a5e2ec85e30f72 0x129c1a889c906f9) (w 0x1ef44ff8a7d0d1a 0x15845464a998a16 0xf942df8427084a 0x17643dd85e30f72))) (q (q (w 0x150c35886e51532 0x133c3d687b30a1e 0xe8254dc7bd0992 0x1a3454ec52d0a5e) (w 0x1e6c2968762953f 0x1ee41f285071336 0x1ed42f685e30742 0x272417586888a5b)) (q (w 0x28ac1bf838106a2 0x1c9c14682a7054a 0x152421e84470c1a 0x1ebc3dd852d0f37) (w 0x27f43de87af1536 0x1c3a296c7bf0f62 0x127c4bf49c98d46 0x131c2a387b092ff)))))))) (q (q (q (q (q (q (q (w 0x29f254dc52d13fb 0x1ef45478aa192fe 0x142c287850d098e 0x1ec429687bb1536) (w 0x1422296c7bf0f5e 0xf944c9432d865a 0x10943728a8c951f 0x133c2a186b1084e)) (q (w 0x163c102860e951b 0x28ac21285a3087a 0x12a425d81010746 0x127453885088953) (w 0x144c3b184a908f2 0x2a5c1d087b7151e 0x19f433d85ed0bde 0xf9434887b50cee))) (q (q (w 0x158c33187ab0f76 0xcb2254c6610f72 0x150c5468a490ac2 0x2926286850f07ca) (w 0x181c2ca89cb0ca5 0x12ec1d18425087a 0x54428449cb897e 0x29244e5847914e3)) (q (w 0x2a3c1f287ad0f66 0x1ee43de87bb0952 0x1a4433187ab0cc2 0x4fc0a389dc8953) (w 0x184c19086509397 0x128c3a389cb0a12 0x17b42df83a110a6 0x1ed42ec867d0cf6)))) (q (q (q (w 0x198c3d586610f72 0x10fc54949cb898e 0x27ca4eec5450886 0x1374347874706a2) (w 0x105430344dd8942 0xbac326817b0b2a 0x131c3478623125a 0x168c21e895c951f)) (q (w 0xdd45158a870a96 0xe84547835106ee 0x142c289876309ba 0x12a426389cb13ba) (w 0x19843dc83e50f76 0x1ecc3da87bf0a5a 0x1ebc3de87b10f5a 0x1376312866e8953))) (q (q (w 0x120a296c1f90361 0x272e26184bb01d6 0x1e6e33085e30f35 0x19bc33982510bbd) (w 0x1e6c3df862513bb 0x152421f86d90e16 0x131c3dd87ad0f66 0x1ee43de84c9099e)) (q (w 0x60c00d8a388f37 0x6243b181450302 0x1ecc2a484470e4e 0x1c2c2ef4a398efa) (w 0x2a3e2d0858c950f 0x15845454a938762 0x1eec2548a930f6e 0x1a8254dc5b70ac6))))) (q (q (q (q (w 0xe8c0a7842b0126 0x2a8e3be87ad0976 0xe0451582c71221 0xa3415282a70692) (w 0x1a440a8860d0f56 0x17641a8813f1546 0x2a6c312866f0ce6 0xf9428387bb083e)) (q (w 0x1ef453d847f08f2 0x1b6437087270e16 0x152421e843f088e 0x134c3a38a390f36) (w 0x1ecc26384cf0992 0x151c3de85410f5a 0x244617383488f37 0x1a4a2afc55f0c39))) (q (q (w 0x47c0f74a398cca 0x1ee41f28a8c9537 0x1eb43d985e3152e 0x14443df850d0a1e) (w 0x2a8e0438874951b 0x270c0c487ab0e4e 0x1d8c28887bf1532 0x134c3a384c70a26)) (q (w 0x29243d54a998f7a 0x1a4433086630f72 0x1eb43d98a8d1532 0x1e6c28887bf0f7a) (w 0x1d1a524c4c70f76 0x111c39381891332 0x2a4c254854b087a 0x178c54b85630f6e)))) (q (q (q (w 0x1ef43df8541083e 0x181c1e789ca951b 0xe5c2738a7d0d22 0x111c39381890952) (w 0x150420f854b087a 0x10f44cc44a98f7e 0x2a3425487470a96 0x144c3b1850b0f7a)) (q (w 0x29243dd879b0a22 0x1e6e1d8858c8953 0x29261e783cb0c0d 0x2a3630683d50c11) (w 0x6c254bc3b10b21 0xbcc1624a99863e 0x10241ff85be954b 0x1b7c38689dc954f))) (q (q (w 0x2aa6469813a93bb 0x2aae2c983cf0b1d 0x2ab61a78371047d 0x130a557c43d0c0d) (w 0xb8c1674ab1876e 0x2ad61a7834b1567 0x2ade1e983d91111 0x1dfa55cc1590695)) (q (w 0x156255dc11d0232 0xf945384abd92e2 0x2b062ec8610957f 0x274a561c6490ce5) (w 0x8c42fe49d381e2 0x155a562c5d712de 0x2b1e29d8abd09b2 0x15542348463119d)))))) (q (q (q (q (q (w 0x1ec429d8a530f76 0x294e3de87bf0952 0x2b261cb83cb1395 0x14ec53584df112d) (w 0xe5c1d889ca9597 0xa342ca8ac0959b 0xc841c0864f0cde 0xe5c29c818b0e8e)) (q (w 0x153c2a88979072a 0x189425487b11596 0x2b0628587bd0f7e 0x1eea565cac90ab5) (w 0x29da529ca531582 0x11e430f4ac18212 0x29aa568c2b3159f 0x137c5654a6b92fa))) (q (q (w 0x294c3da8a6b114a 0x1c72535c4a90f62 0x294c2f686070b2a 0x12a43d885530f7a) (w 0x1ec446789790f76 0x15522a9ca6b0952 0x1ec42a984df1592 0x16842b245538952)) (q (w 0x19842f1888913f6 0x25e6285899a8e3b 0x1ec42a9852b0ec6 0x1eea565ca530952) (w 0x154456587b90e3a 0x29ac2a988a50a4e 0x1ec4529841f0f6a 0x12a43d8853b0952)))) (q (q (q (w 0x1944492837c8953 0x1ab435f82248aa7 0x163401a81ee94a7 0x131c32d4a6b8b1e) (w 0x2b4e2d483a09597 0x2b5627284db0741 0xe823cdc5a50f35 0x151a277c4f709de)) (q (w 0x104442144f7898e 0x16a432f4843893e 0x2b662f2860695af 0x196a56dc5a50cbd) (w 0x10f42a54add8c82 0x131c2f1859f0c0e 0x2b861ac837c95bf 0x1a2a571c6350cb1))) (q (q (w 0xb3a572c63506da 0x2b9e1a3834b01da 0x2ba634e86bd0445 0x612575c5610c35) (w 0xb341844aed810e 0x16542c04aef8242 0x2bce53784a895e3 0xc1c24d85890981)) (q (w 0x2bd608f865f0cb6 0x2bde1b582c70691 0x2772579caf30f75 0x1ecc24289dd94da) (w 0x2be62db84a90f5a 0xf7c4c4847b13b9 0x2be41d085e50b9e 0x16dc3d687b30f6a))))) (q (q (q (q (w 0x1eec21f84430a22 0x1eec56b84a913da 0x1efc2548af30aca 0x2b5c4ea49dd8f62) (w 0x54428284790f76 0x1a4433287ab15e6 0x107c3df851113ba 0x1a324eec7b10952)) (q (w 0x2be633085eb06ee 0x197a57dc6610d25 0xec09e4afd8b56 0x94c31a8a2a95ff) (w 0x102c206860d124e 0x2bf42e789fb0ba2 0x15943dd86610bc6 0x12a44ee8af3083e))) (q (q (w 0xe5c1cd88ce93bb 0x27dc4a883b895e7 0xf3c29d8af30b3e 0x102c20689d892a3) (w 0x107c4a887ba9603 0x14ec57989cb0cbe 0x27764ee89518952 0x2c0e2d881bb0c81)) (q (w 0x12a2582c6350cb5 0x176c36b4b078cbe 0x16fc1d383a50096 0x1edc2b0857d0b8a) (w 0x11fc4d587bb0b3e 0x1eb43d98a7b08f6 0x1ee41f284a90efa 0x2c1c584c5950a22)))) (q (q (q (w 0x2c2e4ee87b10f7e 0x28aa4e1c6631385 0x1eea586c37506ee 0x1a82587c4a90b3e) (w 0x1eac196822108fe 0x143c28689c30dc2 0x17143be87ad0f66 0x88a588c5bf0bb2)) (q (w 0x12c34f86c102a2 0x2c4453d850708fe 0x16fc1d383a50492 0x1edc2b0857d0b8a) (w 0xf943be87ad161e 0x2c2c3d889dd0f72 0x10f451e49dd8b2a 0x2c1a51ec6070b1a))) (q (q (w 0x28f43dd49dd93ba 0x2c1e29d89ca947b 0x28da4a8c95113b9 0x131c4e349dd88f6) (w 0x2bec3df4a3792a2 0x2be43b14b0b946e 0x1eea589c50b0a26 0x1efc4a884a915be)) (q (w 0x22243dd4adf946e 0x17cc51e4b15887a 0x2b5457189e71456 0x1efc4a884a90f6a) (w 0x183a4f3cb0f146e 0x81421287bb087a 0x16342c78a6b0746 0x2c3c585856313ce))))))) (q (q (q (q (q (q (w 0xf9457d87b893cf 0x279e51b87bf13ce 0x2b7c2b184b10b19 0x1ec44a88b0f13ce) (w 0x28ae51b87b093cf 0x2b542f489ff0a8d 0x19543d884c70f6a 0x254451587bf0cc2)) (q (w 0x2c442a349ff8952 0x1efc2be83a7074a 0x1ee458483e50ac2 0x1edc3d8859513fe) (w 0x27fe4a884c713ce 0x28ac3df8b150a95 0x27fc4a884c70f62 0x28de4fe895093ff))) (q (q (w 0xf941d383a51621 0x745884a3d8ac2 0x109421585830886 0x28ac3df8a37147a) (w 0x27fc3dc83e50ac2 0x279e3d889e70f6e 0x279a4ffc97115b1 0x12a64a884a909c2)) (q (w 0x18424a8c43d0c19 0x98c34549e7854a 0x28de08781809457 0xe8251ec5ef0d11) (w 0xecc2c64ad98bca 0x2c262b0857c95bf 0x2284585c3a30f6e 0x2c2c25d4b0f886a)))) (q (q (q (w 0x2624585c4791402 0x21d258acb0f07be 0x1ebc21b8b1780fa 0x5444d54b198952) (w 0x1eac58c83df1637 0x2c543dc86930cca 0x2c562ca84a90f5e 0x1b1a58cc6370cb5)) (q (w 0x130a363c2990d56 0x1efa42bc3b510ae 0x181c3dd4b15962a 0x195c311866f0bb2) (w 0xe8258ac7bf162a 0x2c2c2814b1d94e6 0xabc585cb0f07be 0x12a43d78afb0f72))) (q (q (w 0x27421d4b15962a 0x2c8624d83a0963f 0x1ec44fe89cd1629 0x28404e877e93fb) (w 0x22c437483ea962b 0x16ac2cf81f08dd3 0x188416c86309647 0x18cc1d04b258c36)) (q (w 0x215c5328438964f 0xd22532c3b31142 0x2cae1738b2985d2 0x130a596c1090309) (w 0x28041d98a6501d6 0xe842f48a7c94cb 0xd643394b2f8cc2 0x1eac3df8b318c4a))))) (q (q (q (q (w 0x1ef434986650cc2 0x19844934b3393fa 0xe5c1d689ca966b 0x2ce602d8436966f) (w 0x272c2408b1508ed 0x1d1a58ac3b31402 0x131c26984c31576 0x27c407883049577)) (q (w 0x1dfc0f7839b1466 0xf6402e802d07f2 0x27f453288a10872 0x2b7c1d985930412) (w 0x12a43d78b330ac6 0x10f42a287b08eff 0x2454d45458efe 0x134c55d84c30e8e))) (q (q (w 0x8242a28747898e 0x1ec41d98adf0b26 0x2ccc2b189fd0f7a 0x3ca2a2c4a90f5e) (w 0x140452140f981f2 0x176430d85bf08f2 0x1eec585895d0c8a 0x1ed42a384c7166e)) (q (w 0x1edc2b084a90f5e 0x1dfe3dc89cd0f7a 0x1dfa4f8c6b10dc9 0x27f43d88b330a8a) (w 0x1dfe1cb85328a8b 0x27f62cc81cd0afd 0x15f2519c13f0305 0xb40f74a438746)))) (q (q (q (w 0x2c2e20689569537 0x213a599c3f3086d 0x103c303484f87da 0x114c2cf88a11677) (w 0x24562298914967b 0xe824acc45912b1 0x25fe2f18ab712fe 0xecc4508a110871)) (q (w 0x2cfe1d68a129423 0x2852392c40f0e49 0x1c944ae4b419676 0x25ae206896a8e4b) (w 0x15125a1c6cb0589 0x151625487af0a7e 0x2b7a38ac6df0e29 0x168c3a34b458b3e))) (q (q (w 0x1d1e1d98adf0b26 0x1ef25a3c3c50af9 0x1efa3a3cb450e8e 0x2d263d885450a22) (w 0x152c21e8b170871 0x12a43d786630f56 0x2d364b989a89697 0x2d2c5a7c53f0d25)) (q (w 0x2d243d8853f0766 0x28025a5c4a90f5e 0xecc29f84c301d6 0x1824102859096a3) (w 0x19843468b0d0b46 0x39c4d44b0d8bc6 0x136c5394b5381de 0x17441f9823a96ab)))))) (q (q (q (q (q (w 0x178c58989c30b9e 0x943504b138cc2 0x15fc2be870f08fe 0x16542f0832d0442) (w 0x270c30382490f56 0xf7c2f685bf0b8a 0x1df43d684351426 0x1ee42b0850f0cd2)) (q (w 0x13fc5178436865b 0x181c2ec85bf07be 0xcb41d1857d0b2a 0x1ee42b0854b087a) (w 0x1edc2b287bb1626 0x2d243d8853f1696 0x1df625487af0a8a 0x10ec3de83f31575))) (q (q (w 0x272c5868b1516aa 0x14fc3d883b314ca 0x2c4c3dd49c3898e 0x144c3b189c30aca) (w 0x1ebc2a2850b0f62 0x196c42a49c38952 0x2b343a389cb0936 0x14fc3da83b31402)) (q (w 0x2045884747898e 0x42452084ff030a 0x29cc3de84cf0986 0x114c22c87270742) (w 0x14fc3da832d08c2 0xcb63dc8561098e 0x191430d84fb1515 0x1b7c382870d13ea)))) (q (q (q (w 0xcb41d1857d0792 0x1d1c3db85610f76 0x1df44e187b90ac6 0x12a43d787ad0f66) (w 0x14342878b490cd2 0x2152196c7b10a8a 0xdfa2a2c58d07b2 0x17b453e472786a2)) (q (w 0x8140f747478736 0x1c5638a8b248efb 0x10d23d8c4130741 0xe6c2fc47b3881e) (w 0x156c51089628f6f 0x1ebc579815f0a7a 0xcb40c687b50952 0xcb42708a809387))) (q (q (w 0x57c29e855514cb 0x12a43d7832d15e6 0x156a53ec7bf0f6a 0x29f42948a8192c6) (w 0xcb4579815f0a7a 0x2a2e3da84a90f5e 0x2bcc0af853d1185 0x233c3da84a90f5e)) (q (w 0x120c25e48c3865a 0xeb4054800b0056 0xcb4579815f0a7a 0x230c3da84a90f5e) (w 0x14a44678a8b0a9e 0x2a64e1832d14fa 0x164c25ec0b51359 0x230e53287be8a9f))))) (q (q (q (q (w 0x159428c896f06bd 0xcb4579815f1142 0xd7e25487af0f6a 0x16541af8b0f0f71) (w 0x1efc3b187bb0c0e 0x2a429c840d13be 0x2bcc0af88c30aaa 0x12a43d7853d0f6a)) (q (w 0x229459740a9865a 0x1954393868e86bf 0x17b43068607051a 0x57c2788967114a) (w 0xcb405487b515e6 0x10e23b1c4a90f5e 0x183429e83b30a9e 0x25743da8af302be))) (q (q (w 0xd7c2f685590ac6 0x57c29e88cf114a 0xcb405487b515e6 0x153e3b184a90f5e) (w 0xe541e68ab71425 0x14f43dd854f0ec7 0x1ebc1968af302be 0x153e05487b50952)) (q (w 0x153c2aa8b371149 0x14f43da8af302be 0x2a419684a90f5e 0xcb631a868a8153) (w 0x181a254c6350d1d 0x2c722a7c3a1082e 0x196a3dac45308b2 0x167c2c647b9894a)))) (q (q (q (w 0x230e22889668f7f 0x1a22467c6550c0d 0x1284320496f84be 0x14124e1c659135b) (w 0x3ac0d14a65828e 0xed42614a7d8062 0x2aee309857c9517 0x144c3ea83730ec9)) (q (w 0x8cc1a54af38a22 0x101c24882dc961b 0x59c0b281ff049a 0xb7627184c2849b) (w 0xd3a587c3210fa5 0x84c1434b11846a 0x130c24b885a9627 0x151a58ac965076a))) (q (q (w 0x18943e94b2f89a6 0x5240a686a09693 0x2d561b1837c9697 0xb7c3394b578636) (w 0x1a725acc36306fa 0x1a7a5adc28f0522 0xe825aec14b029e 0x15545afc5290a4a)) (q (w 0xd4c18c837c96c3 0x231623388c496c7 0x2d9614782910361 0x2d9e1a582e3069d) (w 0x1e0a5b4c35706fd 0x2dae3e580130022 0x1df25b6c6250c35 0x2daa3bec02d04fe))))))))) (q (q (q (q (q (q (q (q (w 0x27c1444b6b801a 0x2dc6151828696df 0x2dce33282350695 0xa1a5bac603050d) (w 0x29421d4b77853a 0x24dc0f9828a96f3 0x2df6171868a96f7 0xa2a5bfc0350515)) (q (w 0x1a32483c289120e 0x27fc4b34b818cc6 0xa8c1444b8389d6 0x2e1e288866e970b) (w 0xfda5c4c1e10b1d 0x2e2e2eb85d1081e 0x15625b5c7cb16d5 0x28844ca4b8d88be))) (q (q (w 0x3ec0ab8174971f 0x5dc070817a9723 0x2e5610481f29727 0xd1a5cbc1e10509) (w 0x18325ccc34b01da 0x98403d4b9b84b6 0x1d425cec17302ea 0x2e7e18888ad09d2)) (q (w 0x10e25d0c5630b25 0x9da050c3b50142 0x2c0c32d4ba3838e 0x17642e04b038cbe) (w 0x2e9e311865c974b 0x130a5d4c2e7059d 0xbea5d5c4bb14fa 0x23825d6c593038e)))) (q (q (q (w 0xde25d7c1b9053a 0x69a5d8c25b05c6 0x216421c4bb381d2 0x2ed62ee867090b3) (w 0x2ad25dbc24711f5 0x7a41834bb98466 0x6940d1828a9777 0xecc0318b7a977b)) (q (w 0x7ba5dfc439086e 0x2f062c685930412 0x1f1a5e1c2bf05ed 0xecc2c94b9f973e) (w 0x2f1e1d98bc0978b 0x7c40dd82d10609 0x72c47d4bc9860e 0x15942e941cb83a6))) (q (q (w 0xe0c4f883a89797 0x15cc56f881893e3 0xfcc2b14bcd8ae2 0x254c42c89a8979f) (w 0x12b442d48598766 0x15a447d4bd1892e 0xf3c2614bd38712 0x9a41984bd587b2)) (q (w 0xbc2c94bd785ee 0x21fc59f4bd9805a 0xa4c50c487f872a 0x2ab6556834897b7) (w 0x10e21d7c3af1275 0x24ee22c8a15079e 0x265a5eec59f0b1d 0x2c2c2ac4997887a))))) (q (q (q (q (w 0x2f862b18a6a97bf 0x25a256cc8e915b1 0x16240f84969838e 0x2f96132801097c7) (w 0x22f25f3c2e305a1 0x158430e4be98cc2 0x2fb62d4860697d7 0x2fbe2e8840f0bad)) (q (w 0x2fc604b80850e5d 0x1db25f9c0970309 0x14442824bf586ce 0x2fe60a1876a97ef) (w 0x50c3bb4bfb8fb2 0x179c2e84bfd8fca 0x30060a2877697ff 0x15542ad816b0a71))) (q (q (w 0x30161ac83309807 0x301e111869f0d81 0x1f7c008800d0f0d 0x6940d182849813) (w 0x293a605c011001a 0x293e143828500b2 0xd12604c0131811 0x8cc0d24c0d859e)) (q (w 0x30465cc8a4e981f 0xd2a605c0131815 0x304e1148c119822 0x1a3434484a50c7d) (w 0x183c20988f6982b 0xdc45734c178c12 0x25064a0863e9833 0xd2a60dc5ef175d)))) (q (q (q (w 0x120a60ec229126a 0x307e26183b9072e 0x200a31ec9410c79 0x144c3bd4941888e) (w 0x25cc60f4c218a22 0x1de42698740983f 0x2f565ea85b29847 0x1832612c9710c1d)) (q (w 0xb42613c39b08e6 0x158c2c74c2981e2 0x1f6c28987669857 0x30be2f18608985b) (w 0x109a618c3e50849 0xe8c2154c3387ca 0x30de0f38308986b 0xd3a61cc6651715))) (q (q (w 0x25344184c3b9766 0x15ac31286290f4a 0x30fe312873e987b 0x31061a280e91819) (w 0x17e2621c5610f99 0x8d461c4c45882e 0x311e11a85d69873 0x1a2a475cc2111d5)) (q (w 0x31263448c45988a 0xce25f80330249 0x312e5ec81eb0511 0x30aa0efc1df16dd) (w 0x11ac1d04c2b8cca 0xc41444c4d88ca 0x31465d98c4f8056 0x14ca629c3070606)))))) (q (q (q (q (q (w 0x129454e8411114a 0x315e1168bfe98ab 0x196432d83d913dd 0xe5c4f7865e98b3) (w 0x316e62c86410942 0x11ca62ec4830981 0x17c1a44c5f8736 0x1a4417382e91346)) (q (w 0xa2402d824098c3 0x319601e813698c7 0x2a9616a80d51549 0x249a16ec53b05b9) (w 0x1a32493c5e3143a 0x182250ec68918aa 0x1f41434c558b3e 0x18d41b6868898cf))) (q (q (w 0x25c42aa4c698cc6 0x31b62f1868898d7 0xe82637c3e50a0d 0x14ec4fb4c7188da) (w 0x272c00583b893ef 0x8742e04c738906 0x31de2d3858e98eb 0x31e62f285a10741)) (q (w 0x10da63dc06102c1 0xddc3474c7d8a7e 0x15842c14c7f953a 0x320e1ea85b49903) (w 0x11d2642c2e71851 0x20da643c3970736 0xb9c1814c8987ca 0x32361ee80c49917)))) (q (q (q (w 0x323e25d83cf13a9 0x309e32085a9184d 0x120a648c05b0509 0x3a41684c938936) (w 0x1a3a64ac3070606 0x325e1cd85230bf2 0x22125dfc0a5177d 0x32441444885846e)) (q (w 0xe544ca88969923 0x11742378bf09933 0x19642508ad89937 0xc0a56cc65f182e) (w 0xa2264ecc950672 0x24ea64fc20d0412 0xfe4422493b872a 0x16ac60b4ca1872a))) (q (q (w 0x32961e880409947 0x1a82653c0970f89 0x13e2654c6e10116 0xe82655c4a301fa) (w 0x97c38846398c72 0x32b6077896c8e23 0x27ba2fdc5750bf5 0x198c57249ef8ae6)) (q (w 0x254e29f895295cb 0x2562500c53f1401 0xdac5c849598a7e 0x28629f80a09723) (w 0x2fb243dc01310f5 0x70460d4caf88b2 0x32c61168b769837 0x30da493c661124d))))) (q (q (q (q (w 0xf4c5644c378246 0x215e29f88569593 0x1d8a59bc53f166d 0x6845e9476387a6) (w 0x25d6348897497a7 0x1c6a63cc57518f1 0x14fc508471b8736 0x25fe330897e9423)) (q (w 0x2efa374c3850dd1 0x19945624bbf8012 0x21fe29f887e958b 0x301a42cc53f10b1) (w 0x239462c4c07833a 0x31fe0e08c7e98b3 0x2682651c1b91945 0x136c57a49a18382))) (q (q (w 0x72e0cd81ca95eb 0x30f24a6c56b1299 0x139459b4c3d8c4e 0x1c6e29e871a9967) (w 0x2eba5dfc53f177d 0x3c5dc4baf8382 0x12ae2558bd09773 0x2c5238ec3950e39)) (q (w 0x9642fc4b158a7e 0x1a6c353809897a3 0x30263ef8c088d4f 0x15fa3d5c9b10f55) (w 0x16245ca4cb58ac2 0x111c39f4cb7806a 0x111c3b54cb9900e 0x9641204cbb8e42)))) (q (q (q (w 0x172e2e58063197b 0x32f61428c911979 0xa2265fc39511ed 0xfda660c07d038e) (w 0x165460b4cc38816 0xe742ba89fa998b 0x253a664c571198f 0x2c0f84ccb88f2)) (q (w 0x15d43044ccd85a2 0x7744704ccf8ae6 0x32fc2d94cd183d2 0x334e0f48c58997f) (w 0xc1c18180e917cd 0x163c55585b497cf 0x126423a85548b6b 0x3252555c3970736))) (q (q (w 0x18c11d4cd583ca 0x1a4a11dc5d10b9e 0xba432c4cd78cce 0x336e07e817a99b3) (w 0x337632c82e70609 0x337e2e88bef0bf9 0x1bca670c0131779 0x338e00680110026)) (q (w 0xf942e24ce5904a 0x33a624d84be99cf 0x56a675c00b02b5 0x8b41424ced81ce) (w 0x33c6331868a99df 0x305a679c0a30189 0x10c42e74cf58412 0x270c32f4cf78c1a))))))) (q (q (q (q (q (q (w 0x33e608f83049387 0x28e22e3c5c70c11 0x198c60a4cfb8a76 0x33f62f7868c982b) (w 0x33fe2f7863d1479 0x258a680c259068d 0x4c0d44d038a52 0x34162b8800d0022)) (q (w 0x341e2e08213068d 0x68a684c2c710f5 0x126c3204d0b8026 0x343e312883a9a1b) (w 0x2ba2688c5190ef1 0x1abc3694d13848e 0x40e08182ec8da7 0x2e641a5806102b5))) (q (q (w 0x345e2528b029a2b 0x346633282351821 0x18ea68dc10d0d41 0xdbc6844d1d8942) (w 0xd1268fc34f0696 0xa2a690c36b058e 0x34241824d23813e 0x349e01881e31a4b)) (q (w 0x1742694c6630d11 0x18f46944d2b8cca 0x13141e689568c7b 0x31146944957897e) (w 0x1edc31f4c458cc6 0x18f662286630c7a 0x1ede016802b060d 0x31161ea83d30cbd)))) (q (q (q (w 0xa2a320c2c70c81 0x5646904d2d83ce 0xd1407383049a43 0x247442f4d2f859a) (w 0x337c12f85d09a63 0x32fe65f8c169a67 0xc0a69ac1210609 0x7946844d3783d2)) (q (w 0x18f269cc305060e 0x26b432f463d858e 0x167c259865e9a77 0x198c1b683489a7b) (w 0x4400987449a7f 0x35063aa800d0eaa 0x4c008800d0df5 0x7741834d43903a))) (q (q (w 0x4c00681a49a8b 0x44006878c9a8f 0x11ca6a4c7fd0026 0x11ce304860f0bda) (w 0x352e3ff81d10f89 0x24826a6c2c90605 0x167c53549218cc2 0x295e52b859c94d7)) (q (w 0x32426a7c3e50ff1 0x8743e74d5183e6 0x2cbc3a54d538f82 0x343c84d558fb6) (w 0x1ea6abc0110026 0x35660bd817500a6 0xa1a6adc151146d 0x3576004802d0482))))) (q (q (q (q (w 0x5446afc1450ecd 0x1f3c61987c49ac3 0x359600880149ac7 0x1b526abc80b1aad) (w 0x20640088013001a 0x35a60e882769acf 0x35ae39587e1010a 0x20ba6b6c2b313b5)) (q (w 0x183a6b7c7d303a2 0xa4c1bf4d7188c2 0x35d604b842a9ae7 0x9dc1398047176d) (w 0x35e6188837c9aef 0x35ee08c811d0349 0x21326bec0970ff1 0x22c34f4d7f8212))) (q (q (w 0x360e04281849b03 0x19cc2a386231595 0x15dc2b986569597 0x16c0288be49b0b) (w 0x1f3c0e8882a97cb 0xaaa6c3c27710ee 0x362606380c30416 0x60a6c5c50b02ed)) (q (w 0x363e0a88d8d810a 0x1b7a423c21d108d 0x18943384d918a36 0x285e1b18a169b27) (w 0x365626484cf0dbd 0x1b826cbc047044d 0x9da6ccc51d0a36 0x26f26cbc2731b2e)))) (q (q (q (w 0x14746c849bd899e 0x18be31786de9b23 0x9cc13a801d03b5 0x367616583489b37) (w 0x16d26cfc02103b1 0xa1a6d0c58f193e 0x353464a4da3846e 0x369604d88d69a9b)) (q (w 0x151a6d3c0a5050d 0x166a561c37d1586 0x53434a4da983a2 0x36b62cf86589b57) (w 0x31da6d7c4f50cb5 0x1ab45434c7783c2 0x315412c8c168d5b 0x36c6237860c950f))) (q (q (w 0x36ce29e845f0ab5 0x36ca6dac1510665 0x31325c7c53d171e 0x36de2ad85570a4a) (w 0x15226dcc2bf1b69 0x71c17e4dbb888e 0x2c4e03e8b129b7b 0xa0a6dfc07d0511)) (q (w 0x44c34a4dc1838e 0x371622889949b87 0x30ba6e3c3c30dad 0x2a3454e4dc98b46) (w 0x2e526e5c5ef0d1a 0x57c2aa4b95805a 0x373e2898a649b9b 0x1a72245c48b0c61)))))) (q (q (q (q (q (w 0x13bc32f46318d6e 0xcca6e8c5ed0b56 0x2b3a6e9c3570286 0x16a46124acf8c46) (w 0x375e251817a9bab 0x155c2ac84ed1899 0x376e28985489bb3 0x16726eec1130309)) (q (w 0x377e2bf85830782 0x183447484170741 0x378e17a81849bc3 0x1a746d5c1491b55) (w 0x370e0888dc29bcb 0x23d244ac53d1129 0x14443394de78a22 0x37ae10e83309bd3))) (q (q (w 0x15642ad852912cd 0x37be2f683a09bdb 0x122e30e848b0c41 0x54e0aa81530d3d) (w 0x9ca0aac0911b01 0x178c3064215842a 0x287e2378a1e9b03 0x183a6f0c49f1bc1)) (q (w 0x22942ab4df188ba 0x37d61ac8de69be7 0x1bde35886f709ad 0x37de129825f0ba9) (w 0x183430785f115a5 0x31c62338c7095a7 0x2e8c1834df995a6 0xc0c6488c509bf7)))) (q (q (q (w 0x316a628c1e91776 0xe026fecc5905ce 0x32446294a999532 0x2946528818098a7) (w 0x196a6ffcd7f1775 0x2b8c31a85b107b2 0x11b449f4e018376 0x27264e485e0927f)) (q (w 0x380e2e284010bc1 0x38162d0846d0c1d 0x1a8c200870f0bc1 0x3252703cc750b8a) (w 0x24fc54f4e09838e 0x2a7e0ee8c94927f 0x1a8c705c7071bbd 0x383e04b88749c1b))) (q (q (w 0x2d92708c21d0669 0x4241834e1382aa 0x36d270ac1e90302 0x259c2ab4a5194a2) (w 0x37660c78dd89c2f 0x1dea56ccad90c11 0xc4c3b24e198c4a 0x3876288883c9c37)) (q (w 0x20f270fc0270275 0xa4c48f4e21938e 0xdfc48982749c47 0x389648f87d49227) (w 0xc1c10981c704e1 0xd4409f81090696 0x1a441bf8183030a 0x214713c29304e3))))) (q (q (q (q (w 0x2ae61198ab89c53 0xde2715c1591a3d 0x38b61a4834f04aa 0x1f40c24e2f8d22) (w 0x28fe51f88389c63 0x2d92719c8eb0a8d 0x9641a54e358d3e 0x21413b4e3784c6)) (q (w 0x23d44094e398526 0x16ac3e84e3b86ce 0xa240544e3d96d6 0x1f40e3826d1c7f) (w 0xa5c1c04e41851a 0xda2722c30f1c87 0x1b4e16b83698da6 0x24da723ca410609))) (q (q (w 0xc2c5b24e49814a 0x39361b3876a9c97 0x4ea5d4c0ed1751 0xc2c34e4e4f8076) (w 0x348e11a8d229ca3 0x394e401859f0ffd 0x3956131825b18a9 0x9e272bc2c706f1)) (q (w 0x29c1454e598096 0x1f342cf87d09cb7 0x397e1ee80409cbb 0x424a0c9410e75) (w 0x8241834c6198c2 0x22d634888b49cc3 0x1902731c5a70b21 0xa9c3074e65894a)))) (q (q (q (w 0xa1a733c4610b56 0x3232734c2290536 0x2c3c3a44c8d988a 0x774144490d921a) (w 0x446a34b0f853e 0x5ac57282ce9a8f 0x15d46944e6b82ae 0x84c13a4e6d8aee)) (q (w 0x5e42f4807a9cdf 0x96400780f5047e 0x39c6348868d059e 0xb3c46980e90275) (w 0x2c1401d865b0c66 0x39ce6c28b0510f6 0x56a73ac5af0741 0x1cc273bc0130022))) (q (q (w 0x21439d4e299c52 0x39ee2f7860c9cf3 0x2a741d085ed0d19 0x197c31985a91cfb) (w 0x355a73fc6910cb6 0x22c2740c37106da 0x121c1fe808b1b86 0xf0c282850714b6)) (q (w 0x144c0c085490a8e 0x2446544e83828a 0x296c23f848707fa 0x151c1e185050a0e) (w 0x32a60a285130a92 0x3a1608a86990d51 0x3a1e39d85e30e71 0x208c3d08ca90ef1)))))))) (q (q (q (q (q (q (q (w 0x1e646544e898fea 0x3a2e3ba881b0fe2 0x3a3648f8e410309 0x340634883711a01) (w 0x38a605481891c51 0xd22747c3671585 0x22d411f4e719ce2 0x1822748c691068e)) (q (w 0x1742749c5ab054e 0x3a563488d051a8e 0x1a4474bc37119f9 0x37466e88e929d33) (w 0x3a4e4028e230e5d 0x3a6e39e83130e51 0x1a4432889310a8d 0x3a760d183029263))) (q (q (w 0xe741cf8533114d 0x34342604e9f8d22 0x4ec1ee80410052 0x196c44781b9037e) (w 0x4240bf402989d2 0x2fc40b4802902ff 0x2b9a014c13f032a 0x3a860df81698d22)) (q (w 0x2b42608c8d0771 0x95c0ad800b13a6 0x1a44750805f04a6 0x2b644784e90312) (w 0x95e04b83e50855 0x3a0c3b54c8d9066 0x1f143f5878b0ff6 0x13041d18c8d1d47)))) (q (q (q (w 0x3a8402f815b13a6 0x62434880ad0b3e 0x2b6054888f09d2 0xf409d80e1020d) (w 0x129c08349d3872e 0xe8c5d0410781c2 0x18342d88803191a 0x4ec01b80bd03de)) (q (w 0x2b412d826313a6 0x41c44781b90152 0x6fc0c484e90cb6 0x2e860df82ce815b) (w 0x2b609f8a410159 0x201c3b583671bd1 0x16c42c284c0991b 0x4ec05e80bb0c1a))) (q (q (w 0x6240dc81bf13a6 0x17440ad80ef0232 0x5a4476826300c2 0x62408386910462) (w 0x266c4074107837e 0x2b42c2c7f90eda 0x13a4447865b020e 0x2a4014818911d6)) (q (w 0x35a472940298a7e 0x251c13a40ad8526 0x144439f41078152 0x2fc4613810693a7) (w 0x223c32d80a90426 0xd2c129825909d2 0x6fc29f869106de 0x296a083c1950052))))) (q (q (q (q (w 0x394e3bb8c27812e 0x38da750c4a711a5 0x4645d04e378d22 0xa9430680bd0276) (w 0x188c0548c8d1ca6 0x624274865b1d42 0x3a96613876c9743 0x2a45d08ea78ff2)) (q (w 0x6247178e370312 0x6fc29f8029020e 0x41e4a085488053 0x2e863bb83671075) (w 0x15245d0828d12a1 0x1cba754c37d0702 0x2b65f887c5015a 0x3aae4a089ed1075))) (q (q (w 0x28ee21e8a3b0c19 0x27b2756c6950e11 0x3abe3118a3b9476 0x2446348836b1221) (w 0x16ac1548eaf0f4d 0x351c1a742a99d56 0x24441544eab90f6 0x2a45f88183027e)) (q (w 0x3abe1a88d728553 0x28ce3488a330696 0x28ca488c13f1221 0xaa44e982931cde) (w 0x223c274865b17e2 0xaa6014853f0152 0xa4c4788de304ed 0x378e3e387311467)))) (q (q (q (w 0x2a429f8bf10552 0x188c64642a9832a 0x1302646c4e90cb6 0x4640778e6f8772) (w 0x38ba758c15b0016 0x31847588b2b10f6 0x394c2d585a90b3e 0x3614348888f0cb6)) (q (w 0x6247538c8d09d2 0x2a429f80290552 0xaa674987c48053 0xd8c595c6df16c9) (w 0x271c1be891f0992 0x1c8c399873d0626 0x111c221843f0e5a 0x111c4f64c8d93da))) (q (q (w 0x323664687291c5f 0x20f43ea8e230e7d 0x2fc46f182a9191a 0x1dac189898a991b) (w 0x262e40387c5100a 0x208c3d08e830ef1 0x1d845954de38fea 0x133c21f87690ede)) (q (w 0x27b41b383630992 0x378c48f8ac3138e 0x1d9474787d29657 0x296c3bd4b2b9656) (w 0x23ac4c580971656 0x1db44758e3a9317 0x32340c4898b102a 0xa6054853f0052)))))) (q (q (q (q (q (w 0x2fc43e28a330e5d 0x264439b498b8152 0x9d413c828d03a2 0x60c09f834b0426) (w 0x28cc3488549087a 0x32366dd87289657 0x2cae0548b2b020d 0x32326f1c24706d1)) (q (w 0x2cae0548bf11656 0xdcc3488e710695 0x17a473a888e9c77 0x34041a38e911a8e) (w 0x1a343198e3b1cd6 0x262c595850b0d16 0x2c146c2819506e6 0xa429f869109d2))) (q (q (w 0x168c54b84729317 0x74439b8dcb10f6 0xb4c16b8879038e 0xa4409f83690692) (w 0xdf40c1828d051e 0x1ccc39e83130702 0x1a446468a330e46 0x39b40b18669064a)) (q (w 0x2fc4054810706e6 0x109a239c0a90552 0x2a5e1f289310a86 0x28cc39e83131d0e) (w 0x2cae348850b0d1a 0x9d418f831b1bc5 0x1f4c14988f106fe 0x2cac3e487810e52)))) (q (q (q (w 0xdcc15484730cd2 0xc940ca8bf102c6 0xa429f898b0152 0x1fe40448a328553) (w 0x2b5c54e44738e62 0x2a429f84729317 0x3a8a154c2a90f8e 0x38472744738312)) (q (w 0xd240ad8d470232 0x1a4473988b5068e 0x14ca070c4e9160a 0x18cc299c60d08ce) (w 0x3a6451e85ef054a 0x3a7c0708e530d22 0x1e7440f8e8281c3 0x22d63bb87d10fe6))) (q (q (w 0x1a446a38e77069d 0x223c2d588b49657 0x3841b88e731656 0x13a474f8b0508e6) (w 0x23540c140e18312 0x6240708ea688e7 0x62475187f881c3 0x2cae52d8764916b)) (q (w 0x17bc74c84a50a65 0x1302252c691147a 0x11e408484c7186a 0xf9453d82f91262) (w 0x25c74887750566 0x248a299c3130152 0x36043468d2908ce 0x14ca491c6910bc6))))) (q (q (q (q (w 0x12944918775152e 0x1de41898381051a 0x1292299c0a9012e 0x15ac32744a5854a) (w 0x6740cd82789247 0x2a46138532947b 0x1f0c65487648a67 0x394c29987c90f02)) (q (w 0x296c3bc45338152 0xdf2646c097152f 0x32345958d018626 0x2a42998351012e) (w 0x38445a8ea50a67 0x2a401482a90312 0x387c0f840298a7e 0x8242748af501fe))) (q (q (w 0x386447811f060e 0x13a40ca865b0c82 0x16c2154c02919f2 0x130444085891cfe) (w 0x82407083730906 0x47c4478195060e 0x239447382a909d2 0x162462e42a98052)) (q (w 0xdc0f88af51103 0xc1c1048ea10276 0x13a408f888f0cb6 0x239c154818919f2) (w 0x389c39742a98052 0x389c39e48b597e2 0x2cae5f8827095eb 0x317610981c704f1)))) (q (q (q (w 0xa4c39f8c3f1475 0x2a4595828d1292 0x28ec71389d29477 0x2fc457a80a917e2) (w 0x389c3984a3b8152 0x28ee0548bf11476 0x193a45ac8b50151 0x1a8c2ca831b0c52)) (q (w 0x10f421f86e10c1e 0x151c2a484c9099e 0xa4439687230e66 0x9c4146828f0526) (w 0x2a45f888b5020e 0xd453383b8820f 0x18fc260839701fe 0xc1c1638703125a))) (q (q (w 0x142c345811f19f2 0x38a41b98691020e 0xaa40148a3b15ea 0x2a429f8bf1032a) (w 0x1dac7478806820f 0x9c647587f9100a 0x1b84754831f142d 0x1324267843f0bb2)) (q (w 0x38644e389ed0cde 0xd9c3b4876f0ec2 0x32a43bd47039586 0x1c0c3fb88270f4a) (w 0x22d61b388f48e07 0x2a5c38188150eda 0x9c613888eb012e 0x1e2c3fd8ca90ed5))))))) (q (q (q (q (q (q (w 0x62405487f90fd6 0x28ee64680a88e07 0x1a84109802104f1 0x4fc069814f0696) (w 0x133c21f81830dc2 0x151c2a481850992 0x1a443b4876f0ec2 0x299e04b8a5b012e)) (q (w 0x296c3bb89cd0c1d 0x34241838209040a 0x3a7c5338371060a 0x8c2154a67812e) (w 0x13fc37086a1152f 0x60c4de80d3029e 0x1da43b78761030a 0x299c289850f0a1a))) (q (q (w 0x11cc533c097023e 0x11ce05480971476 0x237e15388df060d 0x14fc13884730e05) (w 0x62401482a90152 0x2fec0c04029820e 0x4246fd410797e6 0xa4c04282a9830a)) (q (w 0xc8e368832288e7 0x1b4618282b3066d 0xcda381c2b30665 0x25c1544a3b843a) (w 0x30fe1bb8cfc9657 0x21d2646c1430305 0xd6450c833504d6 0x36ac5ad4cfd82a2)))) (q (q (q (w 0xcac13a4de38306 0x193270cc1830657 0x6c270fc56f0ad6 0x1b7c18d831f06aa) (w 0x38a65828c949c4f 0x28cc3e0811f1bf5 0x2fc43958a338526 0x2fc443a4e3b8a7e)) (q (w 0xa40548e3b0a7e 0x393e08f83069c77 0x1f6c729ce0f0ff1 0x1f6461387669cd7) (w 0x33c2038dc69cdb 0x21342a485470922 0xd5c289816502ce 0x1e2c3fd8bf90ed6))) (q (q (w 0x24404b808b0fd6 0x2a473688750a7e 0x38ec0c4853f0052 0x59621e8426819f) (w 0xa405480cf1cd5 0x1c0c67c40298a7e 0x59e0fd8272819f 0x4fc1838c5d0695)) (q (w 0x19cc2028a60880f 0xd4443244918cde 0x1a441bf818104e6 0x36041528e948e07) (w 0x15b433748658bc6 0x2d6c6e182fa94c3 0x2b0c48f836304da 0xbea5fcc08b0a22))))) (q (q (q (q (w 0xff42834c5d9d1a 0x60a6e3c50f0a92 0xd8c5b28e3b96ba 0x1444561891f1cd7) (w 0x244e34889129ce3 0x2bda739c22f0695 0x1cc0bb4af78d22 0x2a665b28a989ceb)) (q (w 0x234a675c00919d5 0x39de09e81350946 0x39fe0088d091a7d 0x347c03982530181) (w 0x347c1178d489d1b 0x3a3e57b87fd0d22 0x27143db8e8d0019 0x1ede57b8691006e))) (q (q (w 0x2716348836f1ce5 0x6d2739ca171b31 0x209467287b7138a 0x226a746c8e715ee) (w 0x20a43d387b7138a 0x35923dbc8e715ee 0x3aaa6b2c00d0026 0x3a46348836d06e2)) (q (w 0x39da749c2e710f5 0x46c5058307004e 0x2400581609417 0x3a564e387d49cef) (w 0x34140088a6b0da9 0x1f0274cc00d0026 0x13bc6324e9f82a2 0x3d45c9852f153a)))) (q (q (q (w 0x319603983770382 0x21ba73ac3771ce9 0x3fc0b9486f81da 0x211e14988469d47) (w 0xc1a74ec1a71d39 0x21452d4ea5840e 0x1f52753c72b0ece 0xc4c62e4ea999fa)) (q (w 0x20d2755cbf3100a 0x1894248490f921e 0x19bc202844c9d63 0x2b431186f5015e) (w 0xc3c447865b142e 0x271c4f683c30702 0x1f143fd878b09d2 0x2a429f88070a22))) (q (q (w 0x35242d58802815b 0xc2c44783690486 0x1fac7418381061e 0x2c1429f87fb0f16) (w 0xc9405480ad0cd2 0xdfc29f87c509d2 0x135c1c7844c815b 0x1bd44e389ed0786)) (q (w 0x14445658a170df2 0xdcc6e58d48871f 0xe3c4038b051ba2 0x200c3978e830ed6) (w 0x2b414682930522 0x2a409386910f8a 0x1fec3c587eb1b0a 0x3a3a056c53f09d2)))))) (q (q (q (q (q (w 0x3a841c7c78d02b2 0x223c32d8209004e 0xc1409e813911ce 0xa4056811f060e) (w 0x244a056c4e90a7e 0x25c26bc183027e 0x223a489c0a90df3 0x1fcc71a4dd18b56)) (q (w 0x1fbc71a4e8f903e 0x20fc0e54e35902e 0x16543378e350ade 0x183430789910bb2) (w 0x9e40cd80211d1e 0x53c0a5834b0426 0xd441b18183027e 0x6144f68acb087a))) (q (q (w 0x1444147828d0d22 0x31941674acb812e 0x300458289e51a8e 0x36144a3883b105a) (w 0x23045828e9898cb 0x18343078e370b56 0x13fc21348c19b0a 0x23046324e358a92)) (q (w 0x3a12460c13f051a 0x8446081d10f86 0xd2410982790336 0x13a409386910696) (w 0x1e9a093c13f0212 0x83c748877b06de 0x223c32d813d05d2 0x52c71a843d024e)))) (q (q (q (w 0x60c52d813f029e 0x13a46c281850212 0x244c56580a9012e 0x2b60548029015a) (w 0x9c253888103e1 0x196c09e81390412 0x47c18388e7111e 0x2b601484e9015a)) (q (w 0x49e75581131c75 0x1fd41b1888196ca 0x201404b87a11046 0xdf418588809183) (w 0x1e8441187f51182 0x183a440c805012e 0x10f46b788c18b46 0x25c0c18e3505ee))) (q (q (w 0x338c1be82d70fa6 0x49c5b282d30616 0x1cf429983731b96 0x20e44408293107a) (w 0x1fd434886f9051a 0x25c3d08823104a 0x1f4c054853f100a 0x237c7464881815a)) (q (w 0x38d409f8779087a 0x20e408f818314b6 0x14fc402809715ea 0x2b405480291102) (w 0xda416b8878815b 0xc4c1be8bf904da 0x247c148828f1d06 0xbdc2678da89103))))) (q (q (q (q (w 0xb8416b89310c9e 0x39ac3828b65100e 0xd440898881024e 0x247c1be8c5d0522) (w 0x1fec3c587eb0c86 0xda2440c3250626 0x5f412380d717ee 0x1c0c1398d771952)) (q (w 0xc6c18f8307038e 0x1e2c3f583250702 0x24408f853f0ff6 0x113226bc37f09ae) (w 0x1bd42678b5d1b8e 0x285c4e389ed16ca 0x1bd6148829306c6 0x12963488dcb0949))) (q (q (w 0x131c2528aff1a49 0x1fac37a88071262 0x1f143fe87fb0f16 0x1cbc401828d1102) (w 0x1bd61bd83510526 0x14443118a45100d 0x141430f876b0a16 0x1a7c0c080d71952)) (q (w 0x33e45b282b316ba 0x1fac348837d0636 0x1c0e29f87fb0f16 0x4fc431c86304f1) (w 0x2440c281830042 0x1bd634883510dea 0x1c0e048808b0e05 0x16dc1b7837319e9)))) (q (q (q (w 0x84c113834b1a3e 0x60c13c813f029e 0x1af4654876b0e06 0xc6c1838b5b038e) (w 0xa3c40186f506fa 0x1f1408f84d7051a 0x1e2c3fd87fd1102 0xc9429f86910fd6)) (q (w 0x38146f7893e89af 0xe1c73846f58d22 0xb841f083691312 0x194c32784c90ade) (w 0x1fcc6e14703812e 0x16542cd860f0dfe 0x9e451e81d10e06 0x38d41a5843d0426))) (q (q (w 0x60c4de813f029e 0x3aac088811314b6 0x25c32183250d22 0x265c327470386a2) (w 0xdec29f87029103 0x244c146828f0522 0x2b401480a909ae 0x2d7401088628e07)) (q (w 0x2d940c18185027e 0x25c348836310c7 0x220471a48e786a2 0x24fe17088818306) (w 0x1f54299816306d2 0x25c321832511ce 0xdec148828f051a 0x1f443e187810f92)))))))))) (q (q (q (q (q (w 0x244c14987030e52 0x2a4056802909ae 0x45635481148e07 0x25c348831b10c5) (w 0x1f54299837306fa 0x1ca43e486431bce 0x1e043e1837f0526 0xa426b87031a02)) (q (w 0x60a299c0a9015a 0x101e04b8691080e 0x1aa6054811f06a2 0x101e054811f080d) (w 0x20ec39f88df0f6d 0x9c608f853f04e2 0x10f4138837314cd 0x35cc0c18e35027e))) (q (q (w 0x379c26b80970c86 0x135c29986a9080e 0x2b605680290152 0x2fcc70c81131bc5) (w 0x1302138c353012e 0x3214104802717c6 0x33e432d8307027a 0xc3c1c04027911e)) (q (w 0x6046e18b5b0d3a 0x1e2c3f5808b080f 0xd541a988750ff6 0x135e0a887c50152) (w 0x5541bf8e4b06f9 0x135c43a884d0222 0x1fac3c587fb0f8a 0x135e29f80a90fb2)))) (q (q (q (w 0x14ce1b285df0cdd 0x1fa45828afd10c9 0x121c53d87e30a66 0x1c242868547091e) (w 0x1cac6e187e51162 0x53c21e843f0886 0x1f5c3ee87c11466 0x383c0c18e350f0a)) (q (w 0x13a46c2809717e6 0x14ce1ab8720891f 0x2a4056848f09ad 0x1e8413887d2891f) (w 0x123c3f387f51046 0x9c605480ad09ae 0x53c1858dc316b5 0x1e143eb87dd0f82))) (q (q (w 0xdfc1be8e0f0306 0x9c4247c09717e6 0x9c605480ad09ae 0x9e08f84e9004d) (w 0x201226bc0fd0271 0x9c401387e71c1e 0x2b429f80a90052 0x2d940458126804f)) (q (w 0xd541a9891f080e 0x1e2c3fd87c502a2 0x190c29f87d90fd6 0x2d9449f87e484e3) (w 0xc4c48f8127051a 0x1e143eb87dd0f82 0x9c470780970c86 0x34043e241278a7e))))) (q (q (w 0x2a429f8127091e 0x14fc59587d8824f 0xda421f862e84e3 0xb8471a89bd16ca) (w 0x1f5c3c287ab1102 0xa3c14680970fba 0x2a43f2837b0522 0x1f64736816304e2)) (w 0x9c605481270a7e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(19,8265145743406563000417),(20,1008928923755749529),(25,8191327261707488919698),(80,114363102011527),(84,1425454),(86,8265145750554798137441),(103,824242848475340826),(112,9187437916044978790553),(124,64383048328715367900954771),(129,604178819176496170611382616210),(131,927843788289073174),(138,14462490561363849658374),(147,8228085626472386994273),(169,14942159969718018203654),(170,14942159963120948363279),(174,12483526811),(175,1026944424327389391),(178,114904267309070),(179,256731570193645609),(180,8228094636420958159018),(191,10133651470),(204,72846045714492562034884760),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,194620672491619),(229,2089335797133173826439968242941962),(235,10846928735012546469894),(236,10847144907794660253702),(237,10847144912192706764806),(239,792729753027223687),(247,819750800968704134),(248,1035923583082487942),(249,1035927981128999046),(250,1035927981531652230),(266,265738769448411174),(273,10994520702001000833034),(274,10994736874783114616842),(275,10994736881380184383498),(285,75566571647587284057178284),(286,1053944579064430763),(287,1053937981860438154),(288,1053944578930204810),(294,1115162498626862568999740453831568170053509146),(299,58829174259759),(312,67404477416003858569076794),(340,100608535552014),(342,131953275027600),(343,16711876713),(346,16616688732438838669006218255830958086),(350,8302034751048125776022),(354,11289668611578937106450),(359,100067639189650),(360,102266662445202),(366,123708346933398),(395,544999332492271641),(401,118479157797546218477649944),(405,2250768515762013560846),(406,9335178538107838890165),(431,76473708734157127096631496),(436,2515266397298923014271456770277404),(455,4523487429434542413219445949382734),(457,14794739153262386675778),(468,1468216364308684806),(469,1468229558448218118),(471,8892330556458223648903),(496,247613398214211335395356065798),(499,1121520017173266582),(501,12175328513094859710474),(524,8154384215269987958920),(534,8412728721340859244694),(569,12281307153),(571,1080987070167130256),(581,13724936103170975105074),(584,2535588434585796994196948690468930),(594,42041723991980810521281530577265467537),(596,9335174027361385939125),(597,1026940026213752974),(606,4503209977636230425253699359350927),(619,7969808679346547925142),(622,68727597793372),(631,1121521666105114777),(635,14563418204),(655,68725987016733),(662,122105197364106410166902818),(665,702640710801121296),(666,138553499295900),(667,8412715208892306628743),(674,74962256293719262833090758),(679,72846340947973834312122568),(681,9335178522158275690552),(687,15234662450),(689,1917155),(690,1884387),(691,136355079839911),(706,8634085146072768577628),(717,1621353597059530792),(718,1621361843598065704),(728,1080992019110232232),(729,1117020816129196200),(730,9150666051479267508390),(732,563013732277125202),(739,8892389116999019921579),(741,130305752514731),(751,1639370194860736556),(752,1639378441399271468),(762,1135039063399416012),(763,1135039063399415980),(764,1080994218401956012),(765,1135037413930541228),(766,1135039063399170220),(773,8892375592454766067885),(779,563000536526716979),(792,10884029392041627942946),(796,9335156008563756302517),(797,138555110105300),(798,5132063720527541265758797658742956),(799,136355885252788),(800,9298262511619103187123),(842,14351864145614343323654),(843,8191291231259122057351),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,3186959),(851,1582191371073917348503010435743750),(853,14499591230488700059682),(854,269902968788123804504984715298),(855,14794739135668052885538),(856,14499591248083033849922),(857,3187015),(858,16980361403),(859,3186983),(860,3285287),(862,3186987),(865,3350827),(867,247603725700719154157431570448),(868,3186995),(871,3350835),(872,824241199140651034),(873,2515266397298923009767857142906908),(874,1035908187906162790),(875,2028448957264014187361744988487686),(876,14647165200672710262850),(877,3285329),(878,3285353),(879,14942313105852063088706),(880,15052993570294320398402),(881,3318091),(884,262473514573395310948597170186),(885,131951194357894),(886,262466865186225991416331452422),(889,1116972981198831736),(890,42041723999409659682921513796647493777),(891,297135835857880420980431011864),(892,1004405526542811183),(893,1053922586415644778),(904,130307833077937),(906,2515315926688997054387065165774914),(908,8412728722990328021142),(909,1013423729370775712),(910,9335137998013806002377),(914,5111781311226121239412233716981960),(915,1548336),(930,684627416971264024),(931,9335178537559492624589),(945,9335137990867584409801),(958,100067437764751),(959,1008927826257715356),(961,819735405792378934),(963,837749804301860922),(966,927821796849270862),(968,1008886590141939808),(971,5111781311226121239412233716990152),(973,136904701657289),(975,544999333566062641),(977,1035923583082487945),(979,1135006073687965820),(981,837765193504604186),(984,1067478470241165512),(985,8744756604418706219206),(986,76473745654666871675953359),(988,136904030486741),(991,1121528813870399686),(1055,6980165699),(1056,6980165667),(1057,125359158403281),(1058,999912930287362190),(1059,58827831894033),(1060,9150621011629736509529),(1061,1117024664016846937),(1062,483350),(1063,8670969627573977489550),(1064,123157785346075),(1065,125358889861273),(1066,74962256293719262832951494),(1067,118761216139399),(1068,1040456872140914830),(1069,68916963049800271264268430),(1070,1026937277300465809),(1071,1058448728514674830),(1072,463901001410535466),(1074,5132046387855612792625309716643985),(1075,100617059221639),(1076,100617059246215),(1077,131951865110621),(1078,131951864815675),(1079,100615717068947),(1080,12282380311),(1081,122059885191318),(1082,483342),(1083,481917598943272974),(1084,66524144877606),(1085,1026919683100868776),(1086,132506722082992),(1087,128656753631382),(1089,596757225119620152176533700742),(1090,9224435015571264102539),(1091,3691192334),(1092,1139543212648366288),(1093,1085497268139466959),(1094,1044962122311065775),(1095,16712007833),(1096,136904768757913),(1097,9335178533710799323338),(1098,1085491219751624864),(1099,8892344075504450085024),(1100,8264992611671437213754),(1101,1134987379708313724),(1102,2028448957264014187371642338213922),(1103,9335079445721628926112),(1104,127007553347786),(1105,68008792688825782694953014),(1106,1139536065151606984),(1107,139105000005852),(1108,1040432131183337622),(1109,16712106137),(1110,1117015865104793657),(1111,614054529363309102598229131288),(1112,14315123807345938333762),(1113,139105000005820),(1114,68727597662237),(1115,824241204979908742),(1116,1058448728581857446),(1117,32989308706842),(1118,16779059407),(1119,9335174030110500831448),(1120,1085494517749383337),(1121,9187505493132019638479),(1122,1139543210634641553),(1123,3959881757),(1124,1040432130981970062),(1125,138548934582331),(1126,8389001245),(1127,9187582063123053093072),(1128,1053965465020031072),(1129,116560246309013),(1130,123155772080155),(1131,842269899086741643),(1132,932347939015483531),(1133,999917878827466899),(1134,122060086124691),(1135,8892267492867153510545),(1136,74962293209726508034556072),(1137,1035913683047768091),(1138,2040037),(1140,132505715417264),(1141,138553498763357),(1142,1126029113016426669),(1143,1135039063399211180),(1144,3758481425),(1145,8634076139426088599690),(1146,68727597662268),(1147,1135037413930401964),(1148,14228807835),(1149,2028404384168011861222355525255174),(1150,2170465435547780508135207559380998),(1151,481917598876090382),(1152,1117021357562339383),(1153,68727597580338),(1154,58830784905258),(1155,8633913992245169733770),(1156,32439351566358),(1157,1548344),(1158,136351656902713),(1159,9150639005139001606187),(1160,9039909001651069100059),(1162,1085492868750647503),(1163,32439284351002),(1164,463924642386993199),(1165,1126029114626760843),(1166,1126029114626662539),(1167,8120623152),(1168,1139543212648317098),(1169,66528238936120),(1170,1139548159443116093),(1171,1139543212648267957),(1172,53881573171255),(1173,544993285849686098),(1174,136355885293748),(1175,68916963018270675221815443),(1176,76472786185225426669600824),(1177,1139548160517701813),(1178,103915594293390),(1179,96218677321870),(1180,1085489020191482032),(1181,76171219020329538498928782),(1182,8120565785),(1184,1080977169931051089),(1185,1135020363916157006),(1186,1085491220020134095),(1187,131951059410991),(1188,131953073455153),(1189,12282150963),(1190,2454431560583041301546289728946210),(1191,8486502188486216564870),(1192,132506990280785),(1193,127007486197902),(1194,122059884912775),(1195,8412715218238961189014),(1196,132505044336841),(1197,1080963428250878096),(1198,74962293209726508034818248),(1199,1103507267595632840),(1200,134704738697353),(1201,125359426838732),(1202,115462613680263),(1203,1121521666642092236),(1204,100615380688935),(1205,1026942225236975816),(1206,14832787602),(1207,9335178535356912246957),(1208,1085492869623087313),(1209,14564352146),(1210,138001998069906),(1211,999881590447399047),(1212,121503216164893),(1213,927841584031424563),(1214,1013431976714641568),(1215,9335137998015148269772),(1216,819734300642893839),(1217,819750799357165583),(1218,100617461874835),(1219,68727597629496),(1220,68725986967626),(1221,76473745654666872011554973),(1222,72543851211628798608523421),(1223,109412682498185),(1224,1121528813870252208),(1225,6174621755),(1226,1026944424662892697),(1227,132502963167313),(1228,1085481867526471705),(1229,58830046748701),(1230,76171219020335037466517712),(1231,69823878608786598065922194),(1232,8892375597952793968813),(1233,1126034609567867050),(1234,5301813265),(1235,3959660566),(1236,127007687565462),(1237,68725986902042),(1238,138554908549300),(1239,999913480378343563),(1240,5301985306),(1241,1053937981860438171),(1242,9335178530411660304589),(1243,6510280733),(1244,61057026490673648194666635),(1245,1085494518957400233),(1246,66526963687497),(1247,1035925232752582790),(1248,8389599261),(1249,138555177107636),(1250,8228090125123071459467),(1251,8389402712),(1252,307042076661049923723839471650),(1253,122060287934662),(1254,14026547292),(1255,9187577559523492823249),(1256,999913480378728583),(1257,1134986277444886544),(1258,8486502191785020342472),(1259,16712106209),(1260,136904298954960),(1261,1035928531555958952),(1262,30226208005707572233650182),(1263,1067476821644869837),(1264,136903694917843),(1265,14161469587),(1266,136904701575337),(1267,8892393620597372199057),(1268,1121530463808970968),(1269,3959832618),(1270,8389402704),(1271,1080992019110232231),(1272,30226244894692669781499910),(1273,8120664089),(1274,108807751447820059793752134),(1275,9187514500330804592840),(1276,43985767317521),(1277,9224435015574619799756),(1278,544992186337779753),(1279,72846451646456524242059469),(1280,127008090243279),(1281,1121528814205984976),(1282,6174687261),(1283,999917869901406225),(1284,3691380761),(1285,824246703209259143),(1286,1126003273486254131),(1287,626472622171585122908373622984),(1288,1053969320358043852),(1289,8634076139976448901318),(1290,9298244509318241714380),(1291,15089999657227509891106),(1292,8389091376),(1293,68726658031645),(1294,76473782525637020488368316),(1295,8892344075504718160017),(1296,1013431975707648145),(1297,123616539322239865447612450),(1298,1450044),(1299,1450040),(1300,132506990542904),(1301,9335178535360200933549),(1302,58829241442321),(1303,1171482),(1304,132506722107452),(1306,463914747386011655),(1307,3691200537),(1308,15772401851),(1309,481917599077490714),(1310,3154403342),(1311,1117007068609314925),(1312,1237018),(1313,109408387129442),(1314,9335178535359059812509),(1315,2048225),(1316,132506990485703),(1317,123709823844512),(1318,12013437026),(1319,792729753094414482),(1320,100609340956698),(1321,2150183021712667094620374800023562),(1322,16442474578),(1323,297137347420983308888509530152),(1324,76473782548158868056817868),(1325,237582),(1326,5301837841),(1327,269902968788159846498022473772),(1328,68727262191708),(1329,259998239548003133278107533346),(1330,50583038287901),(1332,544757697290793403921059741836),(1333,75264524642109965081100456),(1334,16711876725),(1335,136905372786904),(1336,5503533115),(1337,139104932790485),(1338,1269782),(1339,122060287426643),(1340,1121515062860415036),(1341,58830046773327),(1342,116009685147786),(1343,123709823844560),(1344,8412728729587464896672),(1345,1765467133854670854),(1346,9224435015574619922637),(1347,623997044324487282614945054891),(1348,110016824859400576166346795),(1349,999917878424813703),(1350,132506990485680),(1351,1085494518957547718),(1352,13282200732404309229640),(1353,132506655146185),(1354,59380809392207),(1355,355825054036115463),(1356,122105972343531937550663714),(1357,819750800968704143),(1358,1139536064882999453),(1359,837770148085883049),(1360,9335178537559157080281),(1361,5302083601),(1362,1378133375638200343),(1363,58830449516621),(1364,65289816484907333759189128),(1365,594279229125663118201359810704),(1366,626473226376046830916977508490),(1367,132506990739537),(1368,1040453574210011271),(1369,103916064104594),(1370,9224214310052061986962),(1371,1139543212648243401),(1372,9224218816400803995787),(1373,526978337919885382),(1374,72846193360510996046315680),(1375,58829375660091),(1376,122060286877719),(1377,563016480385105980),(1378,76171182131347189529133243),(1379,1085492869623152800),(1380,14899880137),(1382,127008492945609),(1383,16443400242),(1384,14161436788),(1385,75264524628591471362441389),(1386,136904500256972),(1387,136905372664009),(1388,76171514199765414210568364),(1389,136904701575369),(1390,1135044009792274612),(1391,127558852821199),(1392,8389091384),(1393,139104932921525),(1394,1139547609687875765),(1395,9224218816401273946282),(1396,2028384577127457100133599765872650),(1397,63778855903314),(1398,5301780497),(1399,102816619479187),(1400,128100017422374),(1401,6973711533054597242934),(1403,8228090130622240235674),(1404,1139539913106366621),(1405,16980467934),(1406,136905372663977),(1407,7969754636150751019153),(1408,136904298832075),(1409,76171514195260714266558664),(1410,139104932790453),(1411,123709555376326),(1412,58830852251718),(1413,1026942225639629000),(1414,9224218816400803971211),(1415,824254950418817166),(1416,9224430485583491883162),(1417,96768767647759),(1418,1026934524561440903),(1419,1171515),(1420,136903694917813),(1421,68725986902075),(1422,9335174022963071123656),(1423,8191286724913869758603),(1424,1103507267192979656),(1425,9187564044322335940742),(1426,13724936103170975367250),(1427,9335174032309725266120),(1428,9224475521579966939290),(1429,100610615935023),(1430,1237006),(1431,66526963793945),(1432,68727597662267),(1433,8670969628123867496587),(1434,1139544862318485724),(1435,14497210569),(1436,8191291231262544846987),(1437,1085495067505434827),(1438,1121528813870244045),(1439,8634076139976448901321),(1440,9298244509318241714379),(1441,14757656497436332810258),(1442,1121528813870399695),(1443,463924643125338182),(1444,1116992771535577142),(1445,15089733922307694616582),(1446,1040450824826962066),(1447,2048207),(1448,127008090218643),(1449,127007485812883),(1450,8389066805),(1451,8389599285),(1452,8389361717),(1453,14315123789751940145186),(1454,1823994135250690054),(1455,1026944424931295389),(1456,68917073752784910748811421),(1457,3959857177),(1458,14905419600110645796898),(1459,1126002723327918234),(1460,3959816221),(1461,819754099772031030),(1462,68727597711442),(1463,792729752825897095),(1464,1085463728873414798),(1465,1058449279075868826),(1466,8892398111550401233038),(1467,1085463729074946190),(1468,8191286724913870004363),(1469,8486322025257252274310),(1470,9335178535359059763379),(1471,896312544523829383),(1472,1139540462862303419),(1473,75264524660127665212891353),(1474,1085463728604979342),(1475,68727262249057),(1476,1044962122311000233),(1477,9224430507025847632010),(1478,8302034753246746378385),(1479,68917073685200126589739153),(1480,8117409665079062012051),(1481,8117414157133615882380),(1482,1049465169229701263),(1483,1040428282691272873),(1484,1126003273486385299),(1485,1085497266528559277),(1486,544755278406032920444406988938),(1487,1008925625757204537),(1488,138554572505149),(1489,91812442529806),(1490,130299309342762),(1491,136904768684149),(1492,134702389682331),(1493,999917877820973194),(1494,8523413684425008275478),(1495,9150670557827942441133),(1496,1135011021960126620),(1497,98416425255046),(1498,563013732276863021),(1499,16616688737389691836617105506075492358),(1500,9224214310052397531275),(1501,127005875363990),(1502,788210208669253766),(1503,936862534161784971),(1504,8523413684433464967302),(1505,32439351566374),(1506,127008761307302),(1507,8523413689381267292294),(1508,69520097640890996886749318),(1509,1062978720112394410),(1510,15369625702),(1511,124808462950539),(1512,1080994218401956011),(1513,29922832695026112912244742),(1514,9150634525731851665558),(1515,18136064262251954406039599),(1516,127008760782983),(1517,68723436544017),(1518,1121528813870399654),(1519,564568668182818492454092210336),(1520,8634121188615428358312),(1522,584376614251204040031361687691),(1523,103916332572838),(1524,139103993340111),(1525,63778855903282),(1526,1121528814205796553),(1527,1126029114627170474),(1528,113259361722383),(1529,5301985302),(1530,1008892086827352125),(1533,927843788289327131),(1534,131953878859803),(1535,9224457533572756381866),(1536,16107405339),(1537,623989790068512244248981635227),(1538,68723436568618),(1539,163425616307353245215308726278),(1540,837768498281513018),(1541,8412526042313250930856),(1542,56826413423925238221193362),(1543,842269349062525062),(1544,9224218816400871252138),(1545,9224218816400871252141),(1546,9335169523759611076788),(1547,9298244509318241452204),(1548,76473782304935348033396906),(1549,9335169526511208620205),(1550,9224214306203972616334),(1551,69521425932582685726883974),(1552,138548934877277),(1553,9150287705671201398812),(1554,8892375604000980631728),(1555,5301985309),(1556,116010960453811),(1557,1130531065322496166),(1558,1008908581582118970),(1559,1139543212648366256),(1560,58829241442374),(1561,58829241442318),(1562,109406709170190),(1563,100617260753031),(1564,8670987641421523443850),(1565,75564763573894499974332550),(1566,623991297499098544450279325740),(1567,9335178533709792256157),(1568,56826413423925238221193367),(1569,1035927977034801206),(1570,16711819465),(1571,9224430507025579335855),(1572,76473782561672416254722220),(1573,1040455770549117063),(1574,1026944424327389329),(1575,96768768532615),(1576,127005875372207),(1577,100617126535334),(1578,1121528814205984944),(1579,9224457533572756398253),(1580,1121530463741853863),(1581,76171514195260715071602855),(1583,8265100726655300206736),(1584,74055119171099181291208843),(1585,70729023428980979902275750),(1587,96768768688143),(1588,1139547610761617589),(1589,72846193360510996046348500),(1590,9335178535360469491900),(1591,58830046748698),(1592,1085492868750647441),(1593,69521425955103986492752072),(1594,486447590205251631),(1595,1121523315976298665),(1596,8892398125847945208020),(1597,111612913737874),(1598,114363102478478),(1599,9335151509361906786461),(1600,58830784872486),(1601,1117024664621293736),(1602,134704335896755),(1603,1080981022584717456),(1604,1135035757279961163),(1605,134702456807590),(1606,3959660558),(1607,8597218688323234185422),(1608,96768768655499),(1609,16443400338),(1610,102266863780006),(1611,626471413208890032881357258924),(1612,72846193360510994770821273),(1613,1085491219280551951),(1614,1130507422601216166),(1615,128104850071694),(1616,8634076139426289926282),(1617,9298280541963685331113),(1618,896308694488260742),(1619,927841582420713487),(1620,3689785700192803373085),(1621,74961665934843113161072789),(1622,14832787611),(1623,1121528814205788361),(1624,1085496714558021774),(1625,16711803081),(1626,58830852251686),(1627,128106460790951),(1628,9298086833846011830353),(1629,7600761199081552486428),(1630,8744810635517526139046),(1631,5111781311226231937892171847663784),(1632,96768767614991),(1633,114912791191690),(1634,9298244509314483322985),(1635,1126029114828669134),(1636,137454725931214),(1637,8486502186283435081811),(1638,69520097627382948394500263),(1639,16175112368),(1640,614091105974070521880817033383),(1641,9187577558970112794791),(1642,1040433780786364585),(1643,138554170392762),(1644,136904768463029),(1645,66497856869815823421874316),(1646,1121523862846480534),(1647,76171551088751611135492266),(1648,564555066033151200969620537478),(1650,1116991675178483832),(1651,58830449401898),(1652,1103503968993714326),(1653,10470252679),(1654,85772310077578),(1655,1058442681200779430),(1656,1139544860908814523),(1657,62871780364736984255660168),(1659,619042866131243591819385503887),(1660,12282380441),(1661,15772426427),(1662,8389091375),(1663,76473782579687361432944813),(1664,8120664119),(1665,1026944424931434653),(1666,124806650757288),(1667,75564800543957032312332386),(1668,8412557571359201657000),(1669,68915413320611904489603206),(1670,138554908500148),(1671,138554572218485),(1672,1116978477884440669),(1673,2028392006581302911773276692037642),(1674,9224286370945775779996),(1675,623997044472088255702203302088),(1676,1058449279075877039),(1677,123615100178949695544115210),(1678,138555110105305),(1679,619038935314314707081465405594),(1680,6899906541816393212043),(1681,8670811983992216232071),(1682,8412557571358731862166),(1683,8412557571358731853959),(1684,1139544861982556347),(1685,1062978719843836074),(1686,824254950485901447),(1687,846779546565165203),(1688,75566534713545298776735883),(1689,76171551088751611135533226),(1690,12282380435),(1691,127005875388591),(1692,8523422685585472848022),(1693,1135044011738595508),(1694,1121528813870375063),(1695,1139513522210095258),(1696,810742502202212376),(1697,1053941280395296874),(1698,100617059377302),(1699,1026919682631098536),(1700,927840490828922958),(1701,8486430115490425069607),(1702,102266863665299),(1703,1008919573410086987),(1704,69519950035413760782459014),(1705,8633913996085943459883),(1706,8264979098123574673466),(1707,1008905284121591904),(1708,544755279439118145865691332752),(1709,3959873561),(1710,70729023428980979902242951),(1711,102265050841115),(1712,12483526683),(1713,8634004068080235757582),(1714,8412526040113757683728),(1715,1035926881885814886),(1716,463901001410535438),(1717,69520097465186833368743983),(1718,1035928531287474227),(1719,9150620988537844391975),(1720,1085495067438088337),(1722,43435675926575),(1724,4026982425),(1725,94018513068170),(1726,1008919572671488015),(1727,1237051),(1728,1139543212648169648),(1729,3154296849),(1730,16711983320),(1731,70730646769417284110114830),(1732,594274089419844137426158207116),(1733,6936696433977169379421),(1734,3154329617),(1735,3959808017),(1736,122408351372412926619615298),(1737,68727597793340),(1738,122408203798460336674799682),(1739,90068884532268669761585190),(1740,123315045737123898500644930),(1741,88859811120687052400967720),(1742,9224218816401206624403),(1743,10847144907794660253719),(1744,74962256293718159898493070),(1745,1058442681200525451),(1746,842269899086766219),(1747,932341891634380939),(1749,14351864159359312551942),(1750,136905574195431),(1751,136905574064281),(1752,1085497267669303441),(1753,1013428677307007121),(1754,4027015218),(1755,68917073752784907527233681),(1756,4027015223),(1757,53332488609809),(1758,91812912316438),(1759,96768768655375),(1760,792729753094307879),(1761,14351864157160289263626),(1762,8412728726838752960665),(1763,6510190618),(1764,9335137998015349260457),(1765,626473226634485901031325933725),(1766,68917073752787110309036239),(1767,53331817357341),(1768,136905372278937),(1769,3959832605),(1770,75264524628598618456662192),(1771,66498926925102680015872140),(1772,8412728729588269785233),(1773,6510215197),(1774,3691102215),(1775,13282196221657587449894),(1776,8892357585753643548848),(1778,2028404386283927211470834052063238),(1779,68727597703228),(1780,68727262158908),(1781,481918149437308975),(1782,75264044999740253589995677),(1784,1085495068646301872),(1785,76472970819354883301900448),(1786,68727597703227),(1787,1126029113016328365),(1788,75264524628591469214933137),(1789,824241198402494478),(1790,76171514195260715071594663),(1791,127005875363899),(1792,1139547611030405301),(1793,110016824868412724699562026),(1794,1085494517279621265),(1795,168797834445712715574075383027014320848930),(1796,102266863779879),(1797,15053083652733704405030),(1798,2434144198313054525625848377425954),(1799,5302083631),(1800,481918149437284378),(1801,247607957051781782249547120655),(1802,127005875363866),(1803,75264044999740254395662496),(1804,274752016084230158),(1805,819740902209036316),(1806,1135043453593067613),(1807,8121000024),(1808,1135043453593067608),(1809,66524144853009),(1810,1135007169977983024),(1811,20106601885204116591857458377887522850),(1812,9335174016363987919014),(1813,619038935314314707081465405579),(1814,76171550850030591093735578),(1815,68725986942993),(1816,1171478),(1817,1135030261869453400),(1818,436893149621870606),(1819,1067475719784079514),(1820,3154427921),(1822,9187527987488173162550),(1823,96768164479022),(1824,3288653839),(1825,3758432273),(1826,3691323409),(1827,12282380314),(1828,932341341543014539),(1830,927827293534535741),(1831,12282282137),(1832,117269494108169190139822114),(1833,1008919572671586351),(1834,1121528813870096557),(1835,76169300347255247863120028),(1836,211690075019395083),(1837,932341341542989959),(1838,1121524412534538294),(1839,1049431081818857606),(1840,128105386942614),(1841,1121523314097201318),(1842,9298262516566905512115),(1843,1121528812259319953),(1844,842269349196734606),(1846,927843788289163311),(1847,69521204567150204940370054),(1849,2535548817784198423396314847182882),(1850,76472675437228434505547921),(1851,12483518599),(1852,131951059394575),(1853,1139543210835968173),(1854,626473226634485914227076202653),(1855,626466575550026989830371754123),(1856,9335061411529963667552),(1859,1139541007517171728),(1860,1116978477548707887),(1861,1053928081825996847),(1863,594226936700630129229778993158),(1865,1103507265045233832),(1866,1135007168165773366),(1867,9335178533709792370861),(1869,1116992772810154000),(1870,100615112966278),(1871,102266795638811),(1873,66498779112442267255906444),(1874,100616656568457),(1875,837755302262030383),(1876,1135007165615357999),(1878,13466420430076284846086),(1879,12683960337),(1880,2535600813986189847999697681711170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2494671,get4 s2494671 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2494671 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c10e83eb0a11 0xacc3718155066e 0xe0418f8cf90362 0x38640c08dc70116) (w 0x1fac1a9835502a2 0xfae29f87fb0f16 0x2d946e38d951261 0x1fec40383eb06f6)) (q (w 0xd4429f87eb0f16 0xd641a980a902a2 0x9c09382711c1e 0x89a138c0a9015a) (w 0x8c13c842b07ca 0x2d6c34a81c70d7a 0xc6c0a7814b060e 0x1e141be8bf30f56))) (q (q (w 0xa3c04b87dd0fae 0x14fc3ec837f0152 0x33a1f5c127023e 0x49c13883eb02a2) (w 0x2942013c0ad004e 0x1be43fc40ad82a2 0x9c05480cf8a7e 0x6c41858b54824f)) (q (w 0x2fcc089818316ba 0x119c4294271812e 0xa3c148827087d7 0x1e3c4048815024e) (w 0x2a429f87f90fda 0x1f6a093c0270f8e 0x3fc37a40cf819e 0xec0e88137101a)))) (q (q (q (w 0x84c1698d5704f2 0x22641a58b65094a 0x60c3b6813f16ba 0x2fcc084811314b6) (w 0x1fb43c788090d22 0x19a43ed80971016 0xa4c3988811051a 0x204439888c510a6)) (q (w 0x49c067828d0526 0x1fe440580290f8e 0x9c3ed80a90a7e 0x196c3208cf8819f) (w 0x37ea070c4e901c2 0x2a429f87f9012e 0x49e01380cf023e 0x3841838a0b1645))) (q (q (w 0x89a070c11f111e 0x8421582791a9e 0x2d6c5ae86bd0046 0x60c5ab814f16ca) (w 0x1fb43c7880917e6 0x14fc14787f9012e 0x237a09bc813102a 0x9c608f8aff07d6)) (q (w 0x49c40880e1026d 0x1f6c06780290152 0x3a0425240e1804e 0x1cc41388d2501c2) (w 0x49c14682931022 0x2a401480cf023e 0xa601387db1016 0x9c014853f1ca5))))) (q (q (q (q (w 0x277428240278152 0x1a445c540298a0e 0x3860e38272819f 0x1a7a093c5111061) (w 0xdac6a44137808e 0x386c3bc42718ed6 0x1f14189880487d7 0xddc1ba8c08880f)) (q (w 0x129638585e0891f 0x4400680130dd5 0x207c3f9889c8c5f 0x81c3d146a98f3a) (w 0x1bd628888368dc7 0x4f237cc2bf17ad 0x371c37047039d4a 0x22c048817d0d42))) (q (q (w 0x1eae10e89ea8f47 0x351a3dbc5131335 0x2206106886384a6 0x22663f187b70ecd) (w 0x339a462c1d11969 0x286c3b248df8ac2 0x239e3e287cf0faa 0x244e3f18d8f0e71)) (q (w 0x24c63f2821d1065 0x33e249fc8750fd1 0x1f624eec11f1552 0x81418349eb812e) (w 0x28ce0a883349417 0x299e43a8a5b0ecd 0x1a440678cc71a8d 0x114c30640cf9a0a)))) (q (q (q (w 0x18be410862e9553 0x2b2e3a784d31009 0x1f9a57ace0f0fc9 0x134c38f4b5589a6) (w 0x152456584470e7a 0x1cd46b24b8b8a8e 0x2f8e29f8d4897af 0x2fde3af84d31079)) (q (w 0x1d2a5fcc5411c65 0x144465c4b5596aa 0x2fda62ec54b0a8e 0x2e2e62e8b8b0a22) (w 0x60404b81450ed5 0x178c11d4c65830a 0x131401a894e8477 0x5443f44cb9860e))) (q (q (w 0x2140a8872a998f 0x13e2671c1850302 0x48c0d44cf58736 0x12d432f4d658242) (w 0x35de4268b549ae7 0x270a6cac59f1385 0x261c41d4da999ba 0x1fa410e88369bc7)) (q (w 0x38665f988029bdf 0x215258fc3f3163d 0xecc5e68545159a 0x12c0c145458af2) (w 0xd45e44e1b84f2 0x335271dc9e3060e 0x378c41c4cd58376 0xe5c1ec8adc9c97)))))) (q (q (q (q (q (w 0x2b7616389c30b62 0x175a729c3b30985 0x346854e6b8472 0x5444f54d0b8022) (w 0x31224f5c1850302 0xf3427c496f92de 0x216a738c4bf098a 0x33a431f4e818766)) (q (w 0x168c60b4ce9925a 0x18342078a129d07 0x1a3a742c3b31142 0x45c4c24e8d8c46) (w 0x3a4601a81f0930b 0x33364ed8ccd1929 0x3a664198d0f17d5 0x1d343a187531951))) (q (q (w 0x72c1394ea18e82 0x207c65487769d4b 0x1d62755c7f30f3a 0x8342c74eb38ac2) (w 0x127409d4eb583ca 0x4f438180409d6f 0x31c1eb80428e07 0x5644e243d78182)) (q (w 0x123e1b9848e938b 0x3182698c6651a61 0xe744ff4c618aee 0x8ee330823a93ff) (w 0x2382740c53f1d01 0x198c55648e1999e 0x33fe0df8cfe955b 0x2ba2555c4971555)))) (q (q (q (w 0x6746894ae9833a 0x297e2b68a5e9a27 0x2e3a356c56d0d59 0xe5c6ea4b8f8312) (w 0x27262b689c89bab 0xad2441cccf1105 0x70456942b5833e 0x37e60e08df895a7)) (q (w 0x37f262dc8e518b5 0x7046e54dfd91ca 0x2b666678ad89b97 0x32622a2c53f0a89) (w 0x333c6f04c998732 0x37e61528df89bc3 0x317a6e5c3771b95 0x3a644164c5f872e))) (q (q (w 0x9646a34e999072 0xc146148cb89d73 0x3aee28c88f49853 0x155a75ec5190ecd) (w 0x2af26ebc5251bae 0x3b062ab8ebf89da 0x69a66fc26319bd 0x7a42da4ec3859a)) (q (w 0x2d0e0038b429d8b 0x2382763cc510151 0x944f84cbf997e 0x2aac24140258afe) (w 0x13e0278ae893e3 0x10da555cc230ed9 0x1dda611cbcb04fa 0x3af447a4ebb9d76))))) (q (q (q (q (w 0x2a7e0dd8a9e9d7b 0xaf2764c13f1349 0xaf62328c4d12c6 0x1dea232c4c714ed) (w 0x1a32765c7e9191a 0x1c420e4ecd914a 0x318e63182849d9f 0x18844b4c9690b05)) (q (w 0x12fc26184790746 0x3b12769c1091da3 0xb3469a4ed5953e 0xc0c13d83469daf) (w 0x3b6e2b08ed09db3 0x368a76ec1dd1921 0x212c6f14da38136 0x31403381929bc7))) (q (q (w 0x81c0f84edf8192 0x3b8e190875a9dc3 0x23ba6f1c5411bc6 0xa1c5e5843704be) (w 0x23be11b83f3014a 0x3b965aa8df517ed 0xd12773c9c71075 0x2b441824ee986a2)) (q (w 0x22da568c11f097e 0x18945684eeb823e 0x47c76d4ad1898e 0x2b4441888371ddb) (w 0x378c77384c71472 0x343c1ac8de895a3 0x2b46568883b0fca 0x198c1a583711cfd)))) (q (q (q (w 0x378c1178e7e9bc7 0x205c65487729bc7 0x18f273fc7950fde 0xd2c1a48239045e) (w 0x69461d463d8cc6 0x69208bc663022e 0x30ee1a58349059a 0x2a475583730c79)) (q (w 0xdcc755463d95a2 0x198c054863d1876 0x564755463d95a2 0x55c7554ee78152) (w 0x2a431e8ee70dd6 0x3aae42687e08c7b 0x2cca773c84d0fb1 0x2a7473a4b33813a))) (q (q (w 0x36260618d89007a 0x115454e8ea30741 0x19c04e8d8908b6 0x3d40c481349b13) (w 0x3a8e26384be826b 0x3bbe073811f0e89 0x3541aa8e8f1d49 0x24c43d5833505ae)) (q (w 0x207c3f9879d1066 0x3622747c7e502a2 0x1524425886b0312 0x3a3c599843d0a96) (w 0x363c40180910e76 0x150457a884d10ea 0x1143f288210152 0x3626416863d15a2))))))) (q (q (q (q (q (q (w 0x3c0c081091791 0x362631e8d89027e 0x21ac6e784650a8d 0xef455d4dcf8eee) (w 0x3a8c2cb854b0c9a 0x142428684790f46 0x3a3c2db86ed1326 0x424048808b1b8e)) (q (w 0x2bd4426887502a2 0x1f9440f87f30f3a 0x2a46c486eb019a 0x35da31ec82d0c7a) (w 0x3a723d1c109023e 0x3bac3a24abb9dae 0x35de0c4817095eb 0x34d26c4c9e31d45))) (q (q (w 0xdcc61d4e8f81da 0x19842eb4ea58cc6 0x3bc603e8b2c9dd7 0xdfc1468283060e) (w 0xd2c6f1835103ba 0x1f92779c6630466 0x373c3f24ef59afe 0x194c1aa894c9b9f)) (q (w 0x3bde19089f316c6 0x112c1bf8e270701 0xa7c31740b18162 0x5cc73a80c701fa) (w 0x2c439d80670312 0x143421e8ef70eb6 0x1e742a3854b0a16 0x389e03e881f0fe6)))) (q (q (q (w 0x8944a685bd0af9 0xccc19b835506a6 0x130c28480d50746 0x1b8423c86c10d42) (w 0x13242678ea30dbe 0x373c7138ef9898e 0x54443a8dc70036 0x1fcc3ce8267109a)) (q (w 0x3bcc3f28045103e 0x20847798ef51042 0x45c1804dcf905a 0x18bc19081dd0eb6) (w 0xd441b6837106fa 0x2b443318c3b059a 0x4d208bc6eb0c7a 0x5d41ba862f0076))) (q (q (w 0x1cec07a81891cea 0x42477b80b10eb6 0x21ac42688750a1a 0x142c40f87f30f3a) (w 0xc062a3854b0806 0x6c1f080490dd1 0x54443a8dc70a12 0x3b4423c8561109a)) (q (w 0x133c425811f1d46 0x150418084c70992 0x1bac066881f0f3a 0x2cdc1d043018fca) (w 0xc02374c8dd10a6 0x18f45688dcf022e 0x131c76d4117905a 0x6042a388330212))))) (q (q (q (q (w 0x56443585650bae 0x4fc4168ad10cc6 0xc0608b805f00c2 0xdfc008835119b5) (w 0x31c01d828d0536 0x1d6c39d81890186 0x143421e8ef70162 0x1e742a3854b0a16)) (q (w 0x3be4410881f0fe6 0x371c08488750036 0x1fcc3ce82670302 0x5743f28045103e) (w 0xc0402c8053027e 0xee08b882d0c7a 0xc060ab886b0a8d 0x143477b8cf90eb5))) (q (q (w 0x1fcc3ce8dc70a8e 0xc043f280ed027e 0x1bac07380ef1d46 0xee41681170076) (w 0x3b60d8801b026d 0x142208bc8cd1079 0x1194282413781ae 0xec41c43018a8e)) (q (w 0x60408483008077 0x129e253817888cb 0xd24173863f00aa 0x198c1b9868b0696) (w 0x18f62a38c5d0a16 0x395a425c4a70c7d 0x24841a7834b17fe 0x3bca568c6650472)))) (q (q (q (w 0x1dc62898c210ee2 0x2e9262ec5d90b85 0xd2c0dd8c150426 0x2e963318de306e6) (w 0x336e41888191de5 0x3a826e7c6b51841 0x151c26384d31dda 0x2a473f8e8b1b9e)) (q (w 0x1dcc77687749b9f 0x131c26981450e82 0x2b443b8854708ca 0xec5688dcf0aca) (w 0x18c59c47718aca 0x10dc1d6872495a3 0x1cfc04e8b398872 0x229c5d24dcf9052))) (q (q (w 0x85c2524ba58cc6 0x26f42df85c50db2 0x1fdc6e7880707ca 0x1a2a252c561174a) (w 0xdcc03381bb1096 0x1ce4425cde30cc6 0x373e285881d0dea 0x2064418884b0e6d)) (q (w 0x10f42398dcf094a 0x387c285850d0a1e 0x2a42a3854b138e 0x2b2c2308b38894b) (w 0x2fcc3aa871f00fa 0x3b44084811f030a 0x212e23984c70ac2 0x1bd441b8eb10a91)))))) (q (q (q (q (q (w 0x134c425881b0fe2 0x212e35a84cf0992 0x12741b7849902f1 0x12fc57f8d090906) (w 0x19c08f8189060a 0x212c40c88490e6e 0x2a425284c708e6 0x1dc4007803b0a82)) (q (w 0x206604d8b70894b 0x71c1d18c811a85 0x39241458439053a 0x336c31e80a511b2) (w 0x34842a589c7087a 0x4231ec2331032 0xa1c0ee8849853a 0x6143aa807d0516))) (q (q (w 0x2122425c109023e 0xe7c1dc88d91c92 0x12fc2618483072e 0x18f426384d31096) (w 0x8cc690800f0076 0x129651c8771094a 0x30f41c0824b06f9 0x194c328850f0fee)) (q (w 0x2aea31ec547138e 0x13fc19a44a5894a 0x31d42e289c904a2 0x20c418d831f0ac2) (w 0x37bc31e86f50f4a 0x151c28789c70fd2 0x29040a8874a8c7b 0x152c21e811f1332)))) (q (q (q (w 0xec0078bc90ee3 0x212e3d18bc89093 0x2126252800f1092 0x2bec5e48d7f0fd1) (w 0x2bfe60f894e9577 0x212c00789c71575 0x32043b9484b801e 0xb940bc8abb8eea)) (q (w 0xdfc1a8830505a2 0xa1c02b83a3051a 0x2b440e384370872 0x1dc457f8307014a) (w 0x152c2858513087a 0x253260fc00f0a8e 0x10f416985490a1e 0xa1c1158ad11a8e))) (q (q (w 0xdf41c0828d0496 0x16040d083890c96 0x30f605284c90b06 0x26466dc31f1c85) (w 0xd541a986a50d46 0x294400d88b10dc2 0x3aac0a888751b8e 0x1e543f788170fc2)) (q (w 0x71c0ee839f187a 0xc1c24183a3083e 0x1e8c25f84c315fe 0x307c26384c9099e) (w 0x12941338045001e 0x2c204cc8490076 0x1cfc49f850d0a1e 0x209c3f487a50fee))))) (q (q (q (q (w 0x2c64e385470a96 0x29421b8b750ba5 0x2c2352c23707e6 0x1a9457f811f1dca) (w 0x26411b89211032 0x129401d85651092 0x283c1d04099801e 0x283e1508edc9093)) (q (w 0x18f409084c71da1 0x1f8c2b087870152 0x23743a54b758fc2 0x253c43f89991092) (w 0x152c21e812113c6 0x3b4260fc03b0fbe 0x2dd460f84c70f46 0x1f843f185610f0e))) (q (q (w 0x1d6446e884896eb 0x1d8c4cc87ab103a 0xc1425f894f0566 0x2dd474e812113c6) (w 0x10f401d863d0132 0x18f625280a90a96 0x1e8c2618e3b1d45 0x129431e881d898e)) (q (w 0x248412a8cfe8c7b 0x2c211dc6610476 0x23ac1838ee1026a 0x1e9477b875f0a82) (w 0x151c286850f0fd2 0x4844e388310fee 0x8ec40e89c71136 0x18f425280990aca)))) (q (q (q (w 0x103c4ae463d8076 0x284c21a8395073a 0x1e1c6fa889a903b 0x77467b828896eb) (w 0x1d1c00983f70542 0x178c2e78927114e 0x271c3f44c1f8cc2 0x2f54151860a987b)) (q (w 0x2a7c05886e90026 0x3bdc3af89851852 0x20c441487a50fee 0x151c4e3850d0a1e) (w 0x2122305c121187a 0x26643a588dd09ce 0x15842a5843d1da2 0x4843ef87e10fc6))) (q (q (w 0x20a601d8afb1d3a 0x10dc2b38b3b07f1 0x207443a807d120e 0x278c4a7499995f6) (w 0x10f409089991677 0x3a7430588290a96 0x129404c863d0076 0xe6c2298848894b)) (q (w 0x4846c484a48c17 0xa1204cc0991d3a 0x30ea252c2a103ba 0x62409c463d961a) (w 0x26664f18bc89053 0x4ea586c2e716f9 0x378a5bec3cd07a2 0x245421a4bd5941e)))))))) (q (q (q (q (q (q (q (w 0x30ee0ab8bf89853 0x2fe604c815917f1 0x2645fc8c3b1d39 0x2fdc4e08aaa97f3) (w 0x15040ac84bf023e 0x2aae5fc84c70132 0x2645558eef097d 0x2aae5fc84d3098e)) (q (w 0x2bd40ac8c2108c9 0x2fe42698aab01de 0x335c232c099027e 0x1e8e3d18afe9557) (w 0x212e232884b1555 0x119442588190161 0x2c604c803b00be 0x2c442586a50f45))) (q (q (w 0xec5558565001e 0x3a3c5ba40b188ca 0x2c604c84650162 0x1dc457f44658d6a) (w 0x16463d803b086e 0x152c21e809902c2 0xdd4347477188ca 0x306c52780110e22)) (q (w 0x17c1838bc903ba 0x120c4d7839f0936 0x29047518aff195a 0x5840ae80b1027e) (w 0x119401d80990ee2 0x356204cc0991d1e 0x2bec04c4465832e 0x144418040998162)))) (q (q (q (w 0x1dc62308b328163 0x9d441e823b121d 0x1f9c3de829317b6 0x2bfc0848bf28f47) (w 0x2a745d2484b900a 0x20d41d685611672 0x118404e87710872 0xec239873d1096)) (q (w 0x20bc3798e89104a 0xf7c48244738132 0x118421b8835121e 0x1f439e88050476) (w 0x21d46c78e0f107a 0xec23987e719fa 0x2642b2882f0f7a 0x1ef404287a288e7))) (q (q (w 0xdfc6848ee88f47 0x209446c828d053a 0x2012425c233141e 0x20f439e884b1c5e) (w 0x20941198bd51032 0x283e1d18c809097 0xc1c25581c7098a 0x158442681091da2)) (q (w 0x209435280a5106a 0x1f9c2b286f3105e 0x84c46f88348d4b 0x1cf415188191b46) (w 0x5443528805134a 0x1bcc417884b0fce 0x11ce04c803b08e6 0x182c1fc46a59dae))))) (q (q (q (q (w 0x8ec6508461086e 0x1cf441e807d100a 0x1e8c67e88751c1e 0x209401d86a50fce) (w 0x15943de8473001e 0x32ac23246a58132 0x182c6728ed10dd2 0x21fc2528b710ac2)) (q (w 0x307c03e8241106a 0x20f443a87791836 0x2c41a883570a16 0x20942a08a510602) (w 0x1f9c0a88121001e 0x1a9401d85651dae 0x2c604c882f08e6 0x11cc05881211675))) (q (q (w 0x79c05389068163 0x11ce00589768603 0x36122fec5fd1795 0x137c59b46a589c2) (w 0xa3414389488dd3 0x136426f88488f47 0x1c942b98b408f7b 0x28542b987968e4b)) (q (w 0x117427087bc8f2f 0x21260bc81908f7b 0x212e2b985750c0d 0x2f1243fc3cf0771) (w 0xecc5a88bab0352 0x25261f68962920f 0x22844ae85e512c5 0x25de4a284df1292)))) (q (q (q (w 0x2856450840d1421 0x21e2520cd170cb5 0x2aae3e8882d03a2 0x6ce0d181b30b69) (w 0x328a3ddcaab0f75 0x167c2c78aab840a 0x8cc5bd4af594d6 0xf2e1e584ba9667)) (q (w 0x130a59cccbd0c19 0x1d5259dc02f0056 0x1cfa5a8c7cb021e 0xe5c2984b75810e) (w 0x74413c4531872a 0x24e62088938974b 0x2f26208841712b9 0x2f562068df71271))) (q (q (w 0x2f6e00580e91cdd 0x2fde18a81cd05f5 0x2fe6235818f0ab5 0x2a3260fc2a31c09) (w 0x178c5464c218546 0x1dfe1ca877e9877 0xe0261ec4df1149 0xd9c3bc4c7b921a)) (q (w 0x32ae72688069943 0x201c3bd899b106d 0x345e52d876a99ef 0x348639b81d10e51) (w 0x3a0a6c4c44713f1 0x7ac5b74d8f8372 0x12fc23c850296df 0x37de0f08e629b9f)))))) (q (q (q (q (q (w 0xede1db81eb0b25 0x381621583e51065 0x389e0ac81570f19 0x2fca4e2c9c50021) (w 0xd446084e2f821e 0x2752721c37d051a 0x1f42726c499093e 0x1caa72bc82d03a2)) (q (w 0xb841b44e63810e 0x390e72183809cdf 0x22cc2f18a1d12b9 0x27547268c729ceb) (w 0x39fe4a188049c9b 0x3a0e5af8d031599 0xbec146807d1b81 0x692744c381030a))) (q (q (w 0x3a2e1848c370242 0x36b42cf85ef1a75 0x35146924d3b98aa 0x69c015828a9d1f) (w 0x34b2750c2cd05fe 0xa1c0544d2d8056 0x35ae6b587c09d57 0x197a016c02d03e5)) (q (w 0x2e541434eb192ce 0x21346af4b95850a 0x24e429c4d5f8302 0x120a768c53b18d6) (w 0x13845374edb93c2 0x3b860e38dde9dbb 0x345611a8d150bad 0x241a239c02b08e5)))) (q (q (q (w 0x99259dc53f1676 0x198c60c4ee58452 0x3ba603381729833 0x3bb626584d10dc1) (w 0x167c3328aab1855 0x3bbe645865a9557 0x156a779c09d0871 0xb2469a4ef59bc2)) (q (w 0x236e09088da8593 0x2a2e29f81231515 0x197c32d85a91641 0x3bde04b84289643) (w 0x1522767c5f11d9d 0x3b9277cc43f0a1e 0x12fa772c36f00e6 0x1a825edcbdb0a7e))) (q (q (w 0x1343504efb8216 0x3bf62a484271b32 0x1b5a645cc8b1b59 0x1b5a77fc48901b6) (w 0x2eda068c49501a2 0x34c025802103f6 0x6140c1827704ea 0x17bc5cd449585b6)) (q (w 0x2ede31989e89737 0x3c06501825f1321 0x394a781c5e718a9 0x12541bf4e538a7e) (w 0x27bc1834f058702 0x13a4261865f079e 0x104c2ea4f07804e 0x5cc09980ca9e13))))) (q (q (q (q (w 0x4ce1ed80428197 0x69a2aec9950ab9 0x316a785ce5b014a 0x68a62ccc5905d2) (w 0xc1c18281e7059a 0x2c463328b109e1b 0x2e62787c1e90b25 0xd44794f118cc6)) (q (w 0x178c61d8ecc9e27 0x3c562b088349d9b 0x178278bc2a10151 0x10341fb4ead9d5a) (w 0x39ae3328e6a9e33 0x3386008800d19c1 0xfbc0324cb19962 0x3c7631986569e37))) (q (q (w 0x71c78fc2850151 0x3c8e14580a89e43 0x3ab2792c7090bc1 0x158a756c2210432) (w 0x247c39e4f2795f6 0xcd2795c7291e53 0x140a796c2510492 0x149c3a34f2f8a16)) (q (w 0x14ac0c685568a4f 0x27a464786569e63 0x225e44b8df28caf 0x37e26f9c0970151) (w 0x3cce2f78c7f0c66 0x2c724e7c9cf0d1d 0x197c2d4884b0bda 0x18741788380963b)))) (q (q (q (w 0x188c74e8e3d0afe 0x1bec2b085950cb6 0x351c6828921001a 0x212c2d580110026) (w 0xa3432f85ab1ace 0x244a006cb1d0c1a 0x1f41a68ea710ee 0x26ba1a6c3ef00ca)) (q (w 0xb441a64ea78a7e 0x2a7433c8ea70696 0x18cc1d083ef083a 0x974152828d0cb6) (w 0x1594490829d0152 0x2e6c0da860d04a6 0x197c2d48b1d001a 0x3c4464a434d9096))) (q (q (w 0x1f3220ec60d137e 0x186c30f8561057e 0x12fc23c8d6b1226 0x1f846b487c08cf3) (w 0x4246714d6b9b0e 0x196c31186791b0f 0xd3420e80a90d22 0x159449082a5053a)) (q (w 0xa3400682531736 0x31f233ccb1d0c1a 0x1a3431983a1081a 0x35ac03e86790d12) (w 0x2a414685a91096 0xa7432f834d083a 0x94c5cd85651242 0x306458e860d001a))))))) (q (q (q (q (q (q (w 0xa74129834d083a 0x2c740068b9b0c1a 0x365378b0510ae 0x1db21a6cd850f69) (w 0x1d4220ec7db118e 0x3233cc7c71af2 0x178c50e400d869a 0x173c20589fa869b)) (q (w 0x27ee14e8c128f6b 0x1a3258ecd6d0c39 0x17bc4908bd504aa 0x1584704857e9737) (w 0xdc44fd8b1c97ab 0x2e6c400856117aa 0x197c2ca85a90742 0x2c146a487ff0ffa))) (q (q (w 0x1594319862315fa 0x2c760068a6f0cb6 0x20042b08ed31dcd 0x2c7434886630cc2) (w 0x2c76537800d0ffe 0x188431184790cad 0x200415f85610c3a 0x1a4433186610fb2)) (q (w 0x29b430e46578ffe 0x2c743e282bf14db 0x2abc2a44bd5801a 0x352233fc50b0cfe) (w 0x2abe346837115fa 0x2abc2ec86811a0d 0x18d45ea87d90cae 0x29bc311861d0566)))) (q (q (q (w 0x1a060068b1d0f8a 0x2f8c3fc85ab0cfd 0x18d434989fb148e 0xabc2bf467f8d06) (w 0x1ffc33f87af1a96 0x29bc5ea87d90cae 0x1a040068b1d0f8a 0x343ff85610cb6)) (q (w 0x3c6459a42af94de 0x195c2f185cf00c6 0x24845378b1d0f8a 0x19fe00682af1002) (w 0x35242d58a25185d 0x3c64346835104aa 0x173c031867f0c6a 0x2c743e286571242))) (q (q (w 0xabc40085e314de 0xabe5378565001a 0x314a32bc11f1775 0x101c1c0467f83ba) (w 0x1a0e03f81828d03 0x71c3d7cbf104ed 0x2f565b487d8955f 0x2a25f1c213066d)) (q (w 0x159461c4c539362 0x352e230860c9a0f 0x35ae04f80370191 0x35b664c8b5f1d81) (w 0x36226c2c13f145d 0x3d40b94d8987ca 0x3b0628584f682e7 0xaae0dd81bf0555))))) (q (q (q (q (w 0xb6143802d0509 0x2fe2769c0f1059d 0x37644528bf989e6 0x339c30c85089dcf) (w 0x7ac72d4f1187ca 0x6fc31a8c489e6b 0xa1414687269893 0xdb44d18d288e4f)) (q (w 0xf942e14f378cc6 0x3cee1408c109e73 0x229429185a11849 0x298e1008a628b43) (w 0x35b2612c3e518b9 0xbc46ef4c5d8316 0x3cf63be84389adb 0x26ce1a489b3068d))) (q (q (w 0x3cfe1b7836b1815 0x1b5a206c40d0869 0x264c06b84870092 0x60c00d8dc714ca) (w 0x151c1e181430302 0x86447d4a658a92 0x60c19a80470036 0x258c4a248fb8302)) (q (w 0x51c1ab83349e83 0x220e1cb88829e87 0x3d16224844b1161 0x10dc21c83cd1615) (w 0x27642708e4c879b 0x13c456d4f478a76 0x188c4b78c1089e3 0x3bac41985610c3a)))) (q (q (q (w 0x1bac159856500c2 0x7a44168b99068e 0x25be0f386630c7a 0x8cc56dced70dd5) (w 0x18ba4b7c1e712de 0x7744b7836d06e2 0x3d264108d2492df 0x37f474c4f4b83ba)) (q (w 0x34ac1828f4d8566 0x3d2c13182550aca 0xd127a5c96f03d2 0x19947a482291e9a) (w 0x25bc0f381dd0c7a 0x1baa31ecf4b03d2 0x23327a4c15702b2 0x1ddc1a08c11051a))) (q (q (w 0x79c31e8f490452 0xc144b7883b1e96 0xc1c0ee88211a4a 0x42453a834e8c7b) (w 0x30040c0496f8c7a 0xbfc51282849e97 0x25be31e835112de 0xbfc14580591d41)) (q (w 0x18f44b783470696 0xbfc53a834492df 0x3a8631e81090516 0x26c4018aed0e75) (w 0x1bac7508f4d814a 0x18f469681091a5e 0x208479f8f4a9a5b 0x3aea750c63d0212)))))) (q (q (q (q (q (w 0x3a8412d862f06d6 0xd4419c830303ba 0x25bc331883b1a5a 0x48c5d9496f9072) (w 0x25bc31e82330606 0x3a840f38ada9d43 0x1baa4b7c96f0466 0x18f456dc1210246)) (q (w 0x334e1748cd29d43 0x4241198e310515 0x3d3275dcea10c7a 0x18f631e8ea10212) (w 0x18f631e88d71d41 0x18f412d8cd30c5d 0x34b475d81dd12de 0x36ca31ecea10466))) (q (q (w 0x14f422f80a3079a 0x235e29e845f0ab2 0x25be41b85190ee9 0x2f7a669c3130fcd) (w 0x36cc22f853d09e6 0x1da43b7849497bf 0xe0452d82770336 0x1f45c7828d06fe)) (q (w 0x14f421b88d70152 0x1f9224acbdf08be 0x102435648d782a2 0x2f7e14e80a8971f) (w 0x23860dc85ef11c1 0xaba696c2a1172d 0x19841fc4ea192fe 0xe242df87f09d77)))) (q (q (q (w 0x37940c14f4d870a 0x44c185830f06aa 0x3d3e0c2838106fe 0x370c19983530d39) (w 0x36ac7284f5182fa 0xad47a8818105f2 0xfcc11b85d6856b 0x2e3e1278b8e9ca3)) (q (w 0xc3c04680930569 0xdfc1c08f4f06aa 0xbdc193837c9e9f 0x4ea7a8c1f903fe) (w 0x263423840398072 0x3604106888888e3 0x14ac0c58558931b 0xa1c102885e9ea7))) (q (q (w 0x268c0b44f55846a 0x2e5c6834f578d16 0x8d414f80a30136 0x2cc09c4d079eaa) (w 0x13cc1af4f598276 0xb7401344ed89da 0x210c6f044f38986 0x3d6e14e887a9bc3)) (q (w 0x3d7616384a5050a 0x20327afc1231d85 0x10f44f648d191a2 0x28840c68e169ec3) (w 0x230c5394e1796be 0x102c78448c382be 0x6e453a8de29e13 0x2fac39b4a7591ca))))) (q (q (q (q (w 0x6140428f638e72 0x119c3084f65854e 0x4bc4b0803f0bda 0x2a201fc21107b6) (w 0x188c01f82a11eca 0x21ec2d58afd0cb2 0x42416382b314ea 0x23947af800905fe)) (q (w 0x4be1198f5c807f 0xbfc2b18bdd007d 0xfc44bf8a6e807f 0x24842f185d50aca) (w 0x3d7c331803f0472 0x19945ff403f91ca 0x8e625986928423 0x3d8a1edc94518c9))) (q (q (w 0x4fc1a582610182 0x6140c0807d010a 0xf6c08f80430326 0x2a42d585a90212) (w 0x196c31185650422 0x14fc5f881868183 0x2ec41a58693027e 0x399471580c1054a)) (q (w 0x42415982390cb6 0x16ac43d822f0012 0xfc6ca80a91386 0x3d7c472812f058e) (w 0x2fac3ba40c185fe 0x1dca11cc145030f 0x188c0c08239028a 0x84408482b30cb6)))) (q (q (q (w 0x270c2d5887b045e 0xb1c01f8d950aca 0x2fc211ccf5f11ca 0x1814767818507de) (w 0x17c429a8df904ca 0x2b54270839b00e2 0x21ec11781090472 0xfc05489c30b56)) (q (w 0x32747af88e5025e 0x1c616382ff0182 0x61403e8f1b17e1 0x196c56a839b1bf2) (w 0x190211cc8e50212 0x1b411c8e65094e 0x3041a08c9d00e2 0x16ac43d822f0152))) (q (q (w 0x4bc163803f1386 0xfe17f8f5f11ca 0x3d7c11982ff0515 0x1b605481091c62) (w 0x2324141820d15b9 0xbfc16389c31de2 0x1c67af8233007e 0x291a060cba106fd)) (q (w 0x25cc76d412f8cc6 0x1b40848e18845f 0x2504408406d807e 0x1bd458481268473) (w 0x254a093c3a31022 0x1ad2130cbc5179e 0x29021edc06d0a7e 0x3b7a1f8c41915aa))))))))) (q (q (q (q (q (q (q (q (w 0x10662708ad508aa 0x204222ac5551dbd 0x117c09384a78a92 0x106425d8455087a) (w 0x270c2ca88e5023e 0x49e47283f1045e 0x83c0938e790309 0xb3456e820d0b5e)) (q (w 0xb1c4e18f5f0212 0x1c40368a390152 0x984778803f07b6 0x1b47af82ff1de2) (w 0xf5a01fc06d0a7e 0xc1a034c00900d2 0x8d4695406d807e 0x49e14d80a880e3))) (q (q (w 0xf5e60581dd18c5 0xf6e21d840b0871 0x227c2ac87631149 0xc0a1f8c45d1096) (w 0x6fc60c406d80da 0xe844748c6a8817 0x2f4420585f88833 0x14d62d5860e88ab)) (q (w 0x320f1c1e300d9 0x15d475c45af95aa 0x227e1cd89fe8c83 0x311a4b0c66118d9) (w 0x8c410849ff8cca 0x29d61cc8dd48423 0x2aaa275c4eb1e39 0x63c24a4aab8cc6)))) (q (q (q (w 0x2b766678de0892b 0xfc2034c1b900d1 0x212c4ce43f18a7a 0x2576425895c933b) (w 0x219250ec8b31439 0x14fc4834865931a 0x25de22e8976920f 0x29624c6c3951791)) (q (w 0x6745294a598cc2 0x2c260788bda94a7 0x298a540c53b1501 0x13d42764a638ad6) (w 0x115622a85f489db 0x3bfa15ec53b0579 0xe5c23845f5870e 0x2e860ce8eac88e3))) (q (q (w 0x174a5d8c53f1d09 0x1745e586090b0e 0x8b414285e716ee 0x8d414345d3853a) (w 0x26632180989793 0x26325cdc6611735 0x6fc69d439d873a 0x2c260748b08931b)) (q (w 0xd325e5c6611ce9 0x1984766434d8cc2 0x2f6e3328d14979f 0x11c25f5c6631ead) (w 0x47c78344718736 0x306629d8e4c97ff 0x36fa623c28f14c5 0x15ac2bf4c65851a))))) (q (q (q (q (w 0x247408baa98db 0x2f1c5e28bd90766 0x21143d88436993b 0xd761ae8bb48f63) (w 0x42422cb770151 0x362a5dac0cf1992 0x33262848503027e 0x2a25dac6911769)) (q (w 0x6ec62d4d1583ba 0x34ae48e8f5498b7 0x30e269dcb0d10f5 0x168c5c44d2b9a56) (w 0x183466185d49b17 0x179c11685d3053a 0x183444086068ba7 0x17565f785e50f6a))) (q (q (w 0x5ea2f3c07302f1 0x14e0b0815d00a6 0x5763a583210fcd 0x7be0f782051b1d) (w 0x22065c4820d172d 0x1a1a661c1510fb1 0x162432f4a2b9456 0x1d446ad87da9b2b)) (q (w 0xb26eac7c71b7f 0x1640b0422d845a 0x2c00780aa9bc3 0x9c08f8d449c33) (w 0x334c3e04e4d8a76 0x1f44189883899a7 0x17562ea8a589ccb 0x77a73ac31315c1)))) (q (q (q (w 0x83430341df853e 0x2b2c4e34e858c1a 0x14444034ead900e 0x3b3604b88029d73) (w 0x1fa2767c11901e5 0x232e465876706ce 0x1460288de102f1 0x3d6a029c05302e9)) (q (w 0x3c2c1454de18542 0x3b7e18e83809db7 0x263a77fc6b30dfd 0x3c1e06380c50312) (w 0x1552785c45d15a1 0x317278dc95d09be 0x21a474e4f1d9096 0x210c2a74f57930a))) (q (q (w 0xa8429a449f893e 0x152c2218d988a6b 0x93c34e454f8a8e 0xdf40ff867516b2) (w 0x9145294f5b86fe 0xccc198804b1ebf 0x9361e1824c9ec7 0x385a7b2c2a10cfd)) (q (w 0x11c2235cded08d6 0x257a238cc4d08de 0x257e2958f3112fa 0x2a044b1845f08e1) (w 0x33e40c844719442 0x233e467868e92fb 0x19ec4ce4ded8bda 0x18142d84f678c0e)))))) (q (q (q (q (q (w 0x21c2994f6987aa 0x14ce0a888bb10ea 0x1f442998e6314cd 0x14cc5ea876a8a67) (w 0x224432b8f688a67 0x6e414681910a66 0x197a448c0bf055a 0x7a464a4bd59ed2)) (q (w 0x18fc0dc8bd51cc7 0x2f5615681bf0736 0xa2c70c8c930065 0xcc65b89ca8067) (w 0x22440c58bd50cbe 0x6fc1cd863f04a6 0x2e0405f82ad08a2 0x1a442aa868f0aae))) (q (q (w 0xce12d825f0d1a 0x6e41ea8b271905 0x4246af42ad8382 0x1f3c48f883487ab) (w 0x6fc758863e9123 0x62c3ad4b278382 0x1f945b483210eee 0x2c9c27583811072)) (q (w 0x2e041468033055a 0x1a442aa85570d1e 0xce12d825f0d1a 0x2a44ea8aaf0b1d) (w 0xa74234845d0936 0xa340198c6b0c0a 0x19842b1868f0382 0x1a442aa8557017e)))) (q (q (q (w 0xce12d825f0d1a 0x70445283cf160d 0x2fe32f80330a46 0xab60c889dd0a65) (w 0xa6c7738ccd18f5 0x14ac0dc828d055a 0x3d9c1e88b37182a 0xf3c31f86890cc2)) (q (w 0x2b34564855b1396 0x2fc29d81c1114a 0x97c12d80330a46 0x3ce43e74033837e) (w 0xf462ec82ad8f8a 0x29ba275c3570ed5 0x25c755453389ea 0x2a8c39d4aaf80fa))) (q (q (w 0x2c9e64f80a8960f 0x2da60c28bf300fa 0x37225eac1e500d9 0x251c7824ccd8542) (w 0x1e7440f8dc98fe6 0x3dae79c88329ed3 0x241a7b6cf390e71 0x215c450843900ba)) (q (w 0x96012857c9edf 0x32ea532c51314c9 0x32ee2a3854b0a26 0x1a727b8c3210e81) (w 0xc2c1878b5b042a 0xff420285be842b 0x80c0fd857e9ee7 0x315420989909eeb))))) (q (q (q (q (w 0x1f8c2b087e09eef 0x310e62187ce9ef3 0x21827bdc02d004d 0xf1c0684f7d843a) (w 0xf1e383859c81a3 0x29622cec6c1044d 0x2a1633085e3150a 0x339c02583a70dad)) (q (w 0x3dcc1de847f08f6 0x29ec2b08c6f0856 0x29aa36bc3e51866 0x3dfe5ee8c55040a) (w 0x3e0622f845d128d 0x317272fc20f1cbd 0x2de239ac71f0e6a 0xd344444f8387e6))) (q (q (w 0x3e1e66882889f0b 0x290a7c4c4470a95 0x2147824a438b2a 0xd9c3b94f8b8526) (w 0x229c69d4f8d9062 0x34ee28884dc914f 0x259234bc02b0d2d 0x2c545812312e6)) (q (w 0x3e3e4728ad492cb 0x2cca180c0090601 0x13ca599c009014a 0x220c1dc44f39d22) (w 0x33e41638de111b2 0x47c786830703ce 0x62c04c8d569107 0x10438189dd0a7e)))) (q (q (q (w 0x7041cf88250772 0x8cc40c88830732 0x33e416385671e1a 0x47c18381dd03ce) (w 0x4e440c81948733 0xe7c24e8233138a 0xb7426084831e1a 0x3b5c0ee83990986)) (q (w 0x33e4163811f060e 0x12fc24e848285bb 0x1b8c279813b1c9a 0x47c1838ed705ba) (w 0x8a414e828485bb 0x2b44032439983ce 0x2744d783ef00d6 0xe7e29d8ee680d7))) (q (q (w 0x36822b3c1bb12b5 0x1742371cbd903d6 0x37142ab45d199be 0x1f0c47d47038ab2) (w 0x67406a82f30f92 0xccc0c0829705aa 0xd6450c837d066a 0x342c6828bdc9107)) (q (w 0x2f143028f3c92b7 0x2c524d7c3b315be 0x2f1c54d89dd8062 0xf6c1d04a9b978a) (w 0x3716270855a99bf 0x32721e5c3cb13a9 0x2f3466f4e91979a 0x39545ca4bcd8766))))))) (q (q (q (q (q (q (w 0x339c3cc4cdf84aa 0x23ca773c19d0342 0x3cf65e283b30502 0x3e464078c6f0ff1) (w 0x36aa7c9c1470ef1 0x2060c281810102 0x325a238c18d08e1 0x31344af8dd700e6)) (q (w 0x14ac29d85591442 0x28865b18de492bf 0x8d42e88d331a31 0x1b416845d18cca) (w 0x196c0f88b0905ce 0x1b824edca6f13b6 0x151c2a5850d0886 0x3b7a626cef91dda))) (q (q (w 0x3bd42ac4c978522 0x36cc24a8adc9a67 0x36ce29e818f1bb2 0x4de0a581370301) (w 0x295a065c1890195 0x192e10183c90c96 0x217a52bc27b182d 0x3c226ebc0310056)) (q (w 0x17947bb8a0304f6 0x3b7e3328ae69bcb 0x3bd611a86651345 0x318a1a6cc3b0699) (w 0x318a61dc1b90412 0x1a441964f09838e 0x10ec03188f2865b 0x3e5e10982829f2b)))) (q (q (q (w 0x2a1a77dcefb1dd9 0xb8444e4a878b3e 0x193c12583c30992 0x151a44ec37d0ca6) (w 0x364436f8f998992 0xa5422584490362 0x2627cdcb5719b6 0x10e27cec1e703d2)) (q (w 0x36027cfc289196e 0x3e7c307434d869a 0x348e0f58d229f3f 0x25727d0c6011729) (w 0xdf27d1c3950bda 0x11f43104fa58c8e 0x1c2c34a86d90576 0x8042f089c90e12))) (q (q (w 0xf04024801f049e 0x100465a827904e6 0x253215dc5610b8a 0x19c42e082db048e) (w 0x137430d84890c9a 0x1d7c2ec8625130e 0x1d343a1860b12ba 0x15843ae83fb0eaa)) (q (w 0x137c263875b0eae 0x1d3c0af896309c2 0x11f63ac84d90eaa 0x4841468dfb0151) (w 0x1d145d8877d04fe 0x158c2398545178a 0x1f41f784e10a76 0x57c23e88a11d02))))) (q (q (q (q (w 0x1d544b1874f09b2 0x1d6c1ce897688fb 0x57c23e83ed1142 0x1d544b184e10e9e) (w 0x1894326439d89b2 0x137c263835f0ebe 0x227c2ca84e10eba 0x1d6c3aa84d912c6)) (q (w 0x2a4446890c86bf 0x16542c683a31aea 0x18944c383e50c9a 0x291c33185630ebe) (w 0x1d64270875d098e 0x30c223ec39d06be 0xd44746470b8746 0xa342ca837f0c9a))) (q (q (w 0x25c42f6860d0c0e 0x13644b184c70eb6 0x1d5445284e10eba 0x199c523474589be) (w 0x11f63a2835f08fa 0x1d5c4ae85d91529 0x11f41ce84df0eb2 0x1d5426c875b12e2)) (q (w 0x1d721afc4e106be 0x1d0c7c5439d8c4a 0x272a23ec7530e9a 0x1d045af85251492) (w 0x19bc33985d906ce 0xd7c29d87550a16 0x28b438f43678ebe 0x15543a7843d08de)))) (q (q (q (w 0xd7c29d8367128a 0xd9e3af8759073a 0xd9a1cec45d0f69 0x23d43ae436799f6) (w 0xd9c3a5875f06b2 0x1ab433844df8a16 0x186c28b831b0ac2 0xdfc1be8295052e)) (q (w 0x1c7c23c862511ea 0x25142aa846f0796 0xd9c3a5835909be 0xd7c29d87430eba) (w 0xf2a1b3c7570ebe 0x1d544ec84631642 0x137e1b3835f0a76 0xd7c26f8ad71831))) (q (q (w 0x1ee44a244df86ce 0x2d40c8474586be 0xe847688b01086e 0x117456b8b5f0e8a) (w 0xd9c26f8945112a 0xd9e1af853b0eaa 0x117426fc3b31edd 0x12644e547458a76)) (q (w 0x1ed629d85550976 0x1d0453789c10eb9 0x15543da83b116be 0xd9c3af853b0eaa) (w 0x2a8c3a543b186be 0x21c61987591472 0xd9c3a2874f0a76 0x11bc38f843d06be)))))) (q (q (q (q (q (w 0x3d9c34943678762 0x2cdc38e89cb079e 0x14ec6358971114a 0xec61b3875506be) (w 0x1d043a583731701 0x16fc0a281510bb2 0x1d642b083e50306 0x1d5c1cd856514b2)) (q (w 0x1554237871f010e 0x148c4a2874f0a76 0xec61af83670762 0x249c57c8ccd1a81) (w 0x11f461980a90eb2 0x2b344528191010e 0x14ec3aa8367112e 0xd7c1d887450e9e))) (q (q (w 0x11bc38f843d015e 0x14ec56688a50aaa 0xec41af83670eaa 0xd6453c40af8eb6) (w 0x60400d802886bf 0x11521b3ca5b0053 0x143c45843b193be 0x21c3e244558a1a)) (q (w 0x21c402447d8e52 0x30f4563471d8e7a 0x3afa3dac53b112e 0x225664c8897114a) (w 0x225e03e843917e1 0x2ba44fc5771d25 0x321425f4977821e 0x28b629d8dc49383)))) (q (q (q (w 0x207253cc45d086d 0x11662d983cf08b2 0x2a563068a8d1439 0x2b1e3a0810f1abd) (w 0xd6e1ad82b90665 0xecc379806116f1 0x20d2590cb530a7e 0x20bc1098235120a)) (q (w 0xed4053843b07be 0x277472d49058a7e 0x39dc0538825120a 0xa2c11986f2920b) (w 0x28e441a49dd95de 0x3bc26283a31902 0x2de45078834966f 0x2cdc37980611cd6))) (q (q (w 0x14fc2b289dd038e 0xe024eecb21105e 0x2dea507c2f51c82 0x4fc0c1807d13ba) (w 0x27762bc80e70016 0x27764ee8b53105d 0x20d2590cf351641 0xe8c2b28c8113fe)) (q (w 0x1841458b79038e 0x1bca59bc82f014a 0x24165908b37120a 0x2c860538f131cb5) (w 0x2cde14282a11071 0x1de260cc0f11351 0x151c52d8e1d06e6 0x4ec26384e31026))))) (q (q (q (q (w 0xbf4071810f0eba 0x2e641a782b31766 0x277410381c700fa 0x392449b80a70de6) (w 0x81e59b81dd0fa6 0x198c3328c171071 0x2cdc13f8209040e 0x20e2103c1b9126e)) (q (w 0xd1401682cb1bc2 0x15e410388251a5e 0xa3479f4b3793ba 0x1f452d877906fe) (w 0x3392642c351104a 0x321449a8b7b0592 0x2c1038579166e 0x1a441d988f2966f))) (q (q (w 0x3c1038c850cca 0x3062642cb37105e 0x20bc64283451766 0x2774007800b166e) (w 0x96c4d4802c966f 0xb345d980f119ca 0x2cdc5cc834f16ce 0x81c005800f13ba)) (q (w 0x369c05381b493bb 0xd2c672825b126a 0x2cde4ee820716ce 0x24164ee853f1209) (w 0x2c843794b37966e 0x10e422e88389643 0x320405883a31026 0x294004882f1666)))) (q (q (q (w 0x10e43028c829833 0x369c1d986058b1a 0x241460c82070ac6 0x2c84052828b038e) (w 0x1a44332883513ba 0x2cb45dd4207966e 0x30cc41a490580fa 0x2acc0f3872693bb)) (q (w 0x255414547278016 0x1584310847908e6 0xd2c5b98691106a 0x1c9e159882f0e4e) (w 0x2ecc1038169129d 0x1bcc16580f1059a 0x378463341698e4e 0x1fd433588390dae))) (q (q (w 0x187441287a11046 0x15841f285bf0566 0x1a1c4bc87789643 0x1764590883d06e6) (w 0xb2c40283e50b7e 0x5a419c87270de6 0x20bc2b0861d0c46 0x30e441a82b3040e)) (q (w 0x1cf20b4c565040e 0x206460386d70106 0x11fc41c82490cd6 0x188430e8ce70b7e) (w 0x20f441a83e50ac2 0x208c3fa86630cca 0x201413383250f42 0x1742041c045040e)))))))) (q (q (q (q (q (q (q (w 0x20d448e8d2b1962 0x2014412883d1642 0x1a1e1598083040e 0x11fc603809314b5) (w 0x339c31085bf0492 0x34c441a856107ca 0xdcc6f1877903ba 0xc9441287f50d0e)) (q (w 0x1142b2880504ce 0x20c5dc834b16ce 0x5a441782070566 0x29ec335861a8107) (w 0x30c20b4c3e50b7e 0x1afc1d386d9168e 0xf942e28223180e 0x204c21e8f1a8cd7))) (q (q (w 0x31bc4d589dd0a16 0x11ec335804b008e 0x176c2ee816908fe 0x17142df88390bb2) (w 0x198c2b0883d07ca 0x2c441a788350d22 0x208c3fa882f0106 0x81c4028267064a)) (q (w 0xd2c1b88ce48107 0x19ca0b4c66316ce 0x33941a8836f1a22 0x5a441e8b670696) (w 0xfec1de86de8d0f 0xfdc315842b084e 0x96c476888507be 0x8c1d543f784c6)))) (q (q (q (w 0x27741f2842b077a 0x6c435983f7106a 0x1a1c16f830f0d3a 0x208c3fa82fd05ee) (w 0x15e410388050f42 0x1f41a782b30486 0x7a43e981c7183a 0xa161a5825b050a)) (q (w 0x2d9c7aa8c1d19c9 0x20f21fbc2350cca 0x20c0b48ce5050a 0x5a6332823516ce) (w 0x38646eb8bbb1565 0x19941a5834f0156 0x20c5cb829f07ee 0x5a611a820702d2))) (q (q (w 0xfdc0b489051771 0x361411a86650106 0x3ce421e8a3e82d3 0x1bca142c83513ba) (w 0x317204fc09f0136 0xfde41289770a76 0x29ec417849315d5 0x1f4c2b1847b1e1e)) (q (w 0x53c34a88b107ee 0x26941d180230ef2 0x20e4409842b14b6 0x4dc22284470882) (w 0x208c3fa89dd15da 0x1f441a83e50f42 0x151a1fbc169100a 0x11544588a7b090e))))) (q (q (q (q (w 0x60c011814f0d2a 0x614221843f0856 0x208c3fa807d13ba 0x5a441a83e50f42) (w 0x1cf404f80cd100a 0x1b5c1d5444187ee 0x8c3d088230fea 0x111640283e50856)) (q (w 0x1b9c2228403089d 0x53c34d86a10de2 0x10ac0c183bd0046 0x1e843fa89dd030a) (w 0x334402883507ca 0xfdc39e809f0882 0x20e204fc16900fa 0x10cc2be85950c22))) (q (q (w 0x120449743f78746 0x10d441c8c2908a6 0x14fc13e882507ee 0x2bbc3e9810f0eba) (w 0x17142e085d907be 0x1bcc5e2882f0ac2 0x158c14080a5014e 0x81c1098169106a)) (q (w 0x5a603e8185013e 0xdfa1fbcd1d05d9 0x141221ac7e510da 0x3492220c3330c2e) (w 0x33f43ec44459cd2 0x2982227c9b1100e 0xa6c67044938ade 0x26c0544617853e)))) (q (q (q (w 0x1ace12786ac8d0f 0x201c39f8cc71349 0x8c61188ede8daf 0x3d8a393cf8b0151) (w 0x22160ff82bf0616 0x26e2476c29d19dd 0x2bc432f49058136 0x25e63308be0925f)) (q (w 0xd54197824506fd 0xc3c18582f30d3a 0x26e643687e4865f 0x33e408f84e91381) (w 0x245a4e0c6911156 0x146463749dd8426 0x2986662864e947f 0x18e2559c4c70ca5))) (q (q (w 0x70c346868b0bda 0x2bae2b085c08c73 0x3092577c7ff1002 0x84c2e48aef0426) (w 0x31cc4ea4b218bb2 0x203c4e384c7166f 0x193a5a3c6911e8e 0x3c744a680af0642)) (q (w 0x14541b28363101e 0x1374338851112de 0x1a445a388350c4a 0x20ac3cc87f10bb2) (w 0xc5a28ac663106e 0x3c740578555098e 0x1374288896f101e 0x198c41b86910c4a)))))) (q (q (q (q (q (w 0x25be3488b36862f 0xe5459085150bed 0x23dc20983fb0736 0x14562e482590cc6) (w 0x240078d7f15fd 0x2c8428a82410fc6 0x145612c85c90d22 0x172433189dd0fc5)) (q (w 0x18047778ec49643 0xa2418384b50c82 0x7a44468f0f19aa 0x96411e805b0ac6) (w 0x2c843e74b378b92 0x1f8c28a8151166e 0x245a590c5c90cc6 0xc5c41a4b4782a2))) (q (q (w 0xc5e2b187cf15ea 0xc0c0e3809704f1 0x8cc20980a9062e 0x17ec47b85f7067e) (w 0x84c2ec8b210cce 0x1724400851504b2 0x2c860f48e8a862f 0x193a5f0c0fb02f1)) (q (w 0x165441a86250626 0x158c2c78bdd1833 0x1f3c33188370bee 0x8fc120833f1642) (w 0x172428a831704b2 0x2a1c60c8c16984b 0x2c843e78c2504f6 0x198c19f85f7106e)))) (q (q (q (w 0x96418b8241047e 0x2a1a18bc5c90a2a 0x163a60ccbdd04f6 0x17243334a5794ae) (w 0x31be79c87d8984b 0x320e65e86010b1d 0x2f0a642c10102f1 0x31bc79c87c5080e)) (q (w 0xc5c10985d91933 0x158c64181e9038e 0x14542e48259047a 0x320c56a89e89907) (w 0x19dc28a85750bda 0x19dc32c4c83984a 0x13a40924677984a 0x19dc65b89cb098a))) (q (q (w 0xe6c24180090d22 0x7a40078c8317a2 0x172412c823d0a2a 0x39745a38c6e8cef) (w 0x176433b858f166e 0x14542bc85630426 0x326233bc5c9062e 0x19dc6d081c703d2)) (q (w 0x158c10985d91906 0x8f402d83170a2a 0x2fc233bc5c904b2 0x138c2aa4b379e0e) (w 0x328433a4b478d22 0x19d64758cf709ba 0x18ec33a8b470205 0x194c14288048207))))) (q (q (q (q (w 0x2e2c6a78555098e 0x3f47838b37121a 0x198c348810302f2 0x180432080a90b86) (w 0x2f042c785950b46 0x84c2ec8af503de 0x2418b85150ac6 0x16c02a805f001e)) (q (w 0x17ec119833f0676 0x17dc47b84130736 0x9642e486770cc6 0x18040708c2a8207) (w 0x64405480c5051a 0x8cc02d80550426 0x15540998575157a 0x26ec2fd86910826))) (q (q (w 0x17dc28a85630206 0x198c47b839b0012 0x3862e482590cee 0x384299813107ed) (w 0x15d43488555157a 0xe6c2fd833f0676 0x26ec32088f70826 0x17dc28a85630206)) (q (w 0x9642e486770cc6 0x198c2ec867481c3 0x276c25a8cdc8263 0x4ce4dd859f0f7e) (w 0x190409980e10261 0x23dc1ca81031376 0x8cc12c86630bee 0x158c28a80090cee)))) (q (q (q (w 0x162444b40e18b92 0xa3460b80c504f2 0x2a40e3869104e6 0x3f402183030cc6) (w 0x26ec32080e102f2 0x17dc1ca84130206 0xcfc11985fb11ee 0x16c33b86630676)) (q (w 0x84c004805f00aa 0x14542e4856304b2 0x64455e8d4e81c3 0x40e34880c51716) (w 0x1a4404f8ea30ca5 0xbb407280df0206 0xcfc3318043121a 0xd0c19d8be11896))) (q (q (w 0x1a441fb8554813f 0x170c04f80f70cea 0xc5c10985d90aea 0xe6c31d8413072a) (w 0x165419f8b211832 0x180462581a517c2 0x8fc52b85a30c82 0x106c2fb85150ac6)) (q (w 0xcec33185fb11ee 0x172407082410686 0x11e455f409f84b2 0x40e52d877281c3) (w 0x1584098ca5b0ee9 0x2f84081c1030afa 0x106c2fd85350c82 0xd0c0d2807d0746))))))) (q (q (q (q (w 0x305c2ca89d10676 0x90411f843704fa 0x103c614845315a2 0x23dc2ba86910736) (w 0x4ce2e4809f04b2 0x3d425f890d1565 0x40c0bc80e501be 0x17ec745813302d2)) (q (w 0xe6c61483a30836 0x694140807d0aea 0xcfc19d834313a2 0x9f460b85950482) (w 0x2b4411f840f086e 0x27c34888f708a6 0x158c79e82590b92 0x23dc2298ad1047e))) (q (q (w 0x27c12c85c90d22 0x4ce1ab88ba8207 0x16c4a94147828e 0x198c120809f0b96) (w 0x7be2e482590206 0x8fe3ed8f430ed9 0x8fe11f8ddb1575 0xa163f18c810fc1)) (q (w 0x1f3218bc2fb0f9d 0x42418b8c8105f6 0x127407f84bf121a 0x32140bc83d70946) (w 0x7bc2d7823f0d22 0x1c441d18c91038e 0x3c2c21d87b1087a 0x17c02a805b15a2)))) (q (q (q (w 0x17b4120823d0b96 0x40c331867d0cf6 0x172410985750d22 0x90202ac09f04b2) (w 0x17dc209866315a2 0x96404f805517a2 0x5da02ac6910b92 0x30ea02fcb9302c2)) (q (w 0x210c347409f841a 0xf6404f85b081ff 0x31fa04fc6610cc6 0x2dac3b281038be6) (w 0x43c0818d4082ef 0x2d441d08177158e 0x151a0bbc663109a 0x32520f7c7db185a))) (w 0x3aca11ec6631c02 0x1f4415f861d1ab6 0x13a431187e5105a 0x8fe330823d0cc6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1139547611097399503),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(18,257522661701004387570382635080),(19,123160269013145),(20,30226540047099247187935247),(22,8486322025807343861928),(25,1139534415279825069),(28,7969898747490334834823),(29,74962256289212361784475745),(31,1121499123834839191),(39,247610677356250354299502420008),(40,544750443661985150461935739019),(41,66497856892333821558685842),(42,16846266539),(47,66497856892333821558620298),(52,53199119357152700186869899),(53,8191291231262745960587),(54,136901748514982),(56,1062978719843836079),(64,14351864159359312510993),(65,74961887160650264221007992),(76,8486502173637977514081),(79,76473819437142316605448367),(80,114363102011527),(84,1425454),(86,12281413691),(87,15100739608),(88,74961887318280648151580769),(95,9335174021313803460781),(96,138554572505136),(101,4462667441651053929332178511077516),(103,71032620078056829302931594),(104,136128400686889749762659555718424179056646),(112,116005658026043),(118,16616688715104353277841031299877453839),(124,64383048328715367900954771),(127,76473561164708136510693564),(129,9335151492319476555933),(131,927843788289073174),(138,14462490561363849658374),(139,1135043453592666141),(147,97318390079534),(151,16980385979),(152,128653330300942),(153,32439284244506),(154,5792966772361025167496),(155,606227),(163,3959873565),(169,14942159969718018203654),(170,14942159963120948363279),(174,1116994972370288697),(175,1026944424327389391),(178,114904267309070),(179,256731570193645609),(180,1116995523670302840),(185,66496823744058005826723980),(187,344407464801790367081118450661743384813596),(191,10133651470),(195,8633778851816526987292),(204,72846045714492562034884760),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(216,14905419600110310195234),(217,74962256293718157952106630),(218,95117554827398),(219,99515601338502),(226,194620672491619),(229,2089335797133173826439968242941962),(235,10846928735012546469894),(236,10847144907794660253702),(237,10847144912192706764806),(239,96218610016391),(241,1121499123834757255),(247,1008908581582078010),(248,1035923583082487942),(249,1035927981128999046),(250,1035927981531652230),(259,9150517408498885935224),(264,1085496717980688557),(266,960671695807917995167299452962),(273,10994520702001000833034),(274,10994736874783114616842),(275,10994736881380184383498),(278,71032878224385271357874344),(279,16711835794),(280,8670816494189987397805),(284,1080987069696835665),(285,76473708761182573218447534),(286,76473819477678561542201510),(287,626473529161165299652564295846),(288,1053944578930204810),(294,136128234695661932878741025752085136908314),(299,58829174259759),(304,1040445324517294219),(312,62266653421680964301078556),(322,8634112156669644849190),(340,100608535552014),(341,131953543487662),(342,8634004068082114805802),(343,1139547611097399374),(346,16616688732438838410733783525577801734),(349,168798166894700920821188868643951332343842),(350,8412728722437417648273),(354,11289668611578937106450),(356,12282405011),(359,100067639189650),(360,102266662445202),(366,74962293182697210937532569),(384,8634008573885799587975),(401,118479157797546218477649944),(405,2250768515762013560846),(406,9335174020214560358581),(407,960671695807917995166426939415),(422,9335137998015148032176),(429,32439150026778),(430,563013732276854829),(431,1121515062860415035),(435,30226540047099247187959834),(436,2515266397298923014271456770277404),(455,4523487429434542413219445949382734),(457,14794739153262386675778),(460,8892172917275381571719),(462,75566756119536571267162321),(463,1139536065151049873),(468,1468216364308684806),(469,1468229558448218118),(471,8892330556458223648903),(472,594282856345884357202697216182),(475,127008761045127),(483,1837534625711849512),(485,8486502191785020367054),(486,68916963067817418620002446),(488,8744810646513044078634),(490,12483526807),(491,579424854020289055635369484460),(493,999912930488664206),(496,247613398214211335395356065798),(499,1121520017173266582),(501,1116992773615460380),(504,1139543211977072800),(515,1117005969499996217),(517,1139513522277163178),(518,8191349778607792300230),(524,596756016009306079611418411184),(526,1008908581582143544),(534,8412728721340859244694),(538,131953878859824),(544,563000534983204890),(546,564557181948496942549448138894),(551,1135020368277659674),(554,14315123814493904764994),(556,614091105900306089425726202024),(562,4543804506497413293108400376414352),(565,75264044999740250368745617),(568,1026944424998051985),(569,14899339399),(571,1080987070167130256),(574,927841588460568591),(581,13724936103170975105074),(583,1139514620849135674),(584,2535588434585796994196948690468930),(585,8389435484),(586,8412728721339046895761),(591,8892375604000712237256),(594,1085468127255675049),(595,131956428472400),(596,9335174027361385939125),(597,1026940026213752974),(606,4503209977636230425253699359350927),(619,7969808679346547925142),(622,68727597793372),(623,1040453574210486479),(629,927827290380279867),(630,9335110972568892022937),(631,1121521666105114777),(632,136904701649097),(633,69521204404999725419536534),(635,14563418204),(655,68725987016733),(659,9335178537559492665549),(662,122105197364106410166902818),(664,138553499295945),(666,1121528812326477993),(667,8412715208892306628743),(674,1117024664487215311),(679,123315045737123898165157954),(681,9335178522158275690552),(686,68917073743773313178796185),(687,15234662450),(689,1917155),(690,1884387),(691,131953543487632),(706,8634085146072768577628),(717,1621353597059530792),(718,14905446625006609326090),(720,76473450461725696653500592),(727,9335174030110702035148),(728,1080992019110232232),(729,1117020816129196200),(730,9150666051479267508390),(732,563013732277125202),(739,8892389116999019921579),(744,9298240006267967332527),(745,9224457533571414220973),(746,626473226634517448222305796276),(751,1639370194860736556),(752,1639378441399271468),(755,66497856833785376934101137),(762,2028471242300489109506482273075206),(764,1080994218401956012),(766,623994324020014191021168885930),(770,5030609578316264205775183522627726),(773,626472622171585122908306514120),(779,8412526042863006523534),(791,131953476337832),(792,10884029392041627942946),(796,76473782548150619974631605),(797,138555110105300),(798,131953946189999),(799,136355885252788),(800,130304208887976),(805,31737992514565309171515449),(811,127005875363993),(821,9774940824157369107820706218047308518519583424522),(828,1008906382290452540),(831,100617126535337),(832,1117005969499996208),(833,1744969739),(835,79724190720046),(842,14351864145614343323654),(843,999913480378310791),(844,14499438098204019736582),(845,14647012050793696149510),(846,14315123789751604543522),(847,14942159955973048975366),(848,15089733908562725388294),(849,15089887040847405711394),(850,16711983329),(851,1582191371073917348503010435743750),(852,72538648572195291275821096),(853,14499591230488700059682),(854,32947139636544433371283490),(855,14794739135668052885538),(856,14499591248083033849922),(857,32947139636544433706827810),(858,16980361403),(859,3186983),(860,3285287),(862,3186987),(865,3350827),(867,247603725700719154157431570448),(868,3186995),(871,3350835),(872,824241199140651034),(873,2515266397298923009767857142906908),(874,1035908187906162790),(875,1135020368278454396),(876,14647165200672710262850),(877,3285329),(878,3285353),(879,14942313105852063088706),(880,15052993570294320398402),(881,9150666051479267565703),(884,15101190345),(885,131951194357894),(886,262466865186225991416331452422),(889,1116972981198831736),(890,1135035756072149085),(891,297135835857880420980431011864),(892,2213875032013178019887),(893,1053922586415644778),(897,68917073752787109704630425),(901,109408588267599),(906,2515315926688997054387065165774914),(908,8412728722990328021142),(909,1013423729370775712),(910,1117005966950203407),(914,623996742093032377856596467912),(915,783681315173318673),(922,72846082666500015677177872),(930,1085494518890561743),(931,9335178537559492624589),(945,9335137990867584409801),(952,8892389111500119351435),(958,100067437764751),(959,123160135016604),(961,819735405792378934),(963,837749804301860922),(966,927821796849270862),(968,1008886590141939808),(971,623996742093032377856596476104),(973,136904701657289),(975,544999333566062641),(977,1080957378722119729),(979,1135006073687965820),(981,58827831918639),(983,927820691297132582),(985,8744756604418706219206),(986,1139543212178546848),(987,58830382293021),(988,136904030486741),(989,8855473083362116050994),(990,76473450457222097026097359),(991,1121528813870399686),(1036,1085463728873414795),(1038,614091105900292574227858055366),(1044,7969700589106730533009),(1055,6980165699),(1056,6980165667),(1057,125359158403281),(1058,1085462629361762350),(1059,58827831894033),(1060,544750442739634438176733528204),(1061,16175112400),(1062,483350),(1063,8670969627573977489550),(1064,123157785346075),(1065,125358889861273),(1066,74962256293719262832951494),(1067,118761216139399),(1068,1040456872140914830),(1069,68916963049800271264268430),(1070,1026937277300465809),(1071,1058448728514674830),(1072,463901001410535466),(1073,1026919682966642856),(1074,626470506330030858474769252497),(1075,100617059221639),(1076,100617059246215),(1077,131951865110621),(1078,131951864815675),(1079,100615717068947),(1080,12282380311),(1081,122059885191318),(1082,483342),(1083,481917598943272974),(1084,66524144877606),(1085,1026919683100868776),(1086,132506722082992),(1087,1049465170840576134),(1088,1040455770481967273),(1089,6715177851611529822225),(1090,262473513687866016570915823662),(1091,3691192334),(1092,1139543212648366288),(1093,1085497268139466959),(1094,1044962122311065775),(1095,16712007833),(1096,1117021362663014448),(1097,9335178533710799323338),(1098,76473450448213248302121113),(1100,8633913981795178242106),(1101,1134987379708313724),(1102,164713947582160565438961515220624677863458),(1103,134702188298408),(1104,127007553347786),(1105,68008792688825782694953014),(1106,1139536065151606984),(1107,9335178522162168692904),(1108,1040432131183337622),(1109,16712106137),(1110,1117015865104793657),(1111,614054529363309102598229131288),(1112,14315123807345938333762),(1113,139105000005820),(1114,68727597662237),(1115,824241204979908742),(1116,1058448728581857446),(1117,32989308706842),(1118,16779059407),(1119,9335174030110500831448),(1120,1085494517749383337),(1121,9335174022963675144399),(1122,481942341645951023),(1123,3959881757),(1124,1040432130981970062),(1125,138550948626493),(1126,8389001245),(1127,626472924403067043765989015740),(1128,1053968771675086944),(1129,116560246309013),(1130,123155772080155),(1131,16107651099),(1132,932347939015483531),(1133,999917878827737235),(1134,122060086124691),(1135,58830784946218),(1136,9335169526511208628397),(1137,1035913683047768091),(1138,2040037),(1139,9298212968724331462710),(1140,132505715417264),(1141,138553498763357),(1142,1085496714558021798),(1143,623994324020014200917109104779),(1144,3758481425),(1145,8634076139426088599690),(1146,68727597662268),(1148,14228807835),(1149,17780452848009836217045239751548026898),(1150,2170465435547780508135207559380998),(1151,481917598876090382),(1152,1117021357562339383),(1153,68727597580338),(1154,61057211016662830317445259),(1155,1040450275071049862),(1156,32439351566358),(1157,1548344),(1158,136351656902713),(1159,9150639005139001606187),(1160,9039909001651069100059),(1161,1053944577050624047),(1162,1085492868750647503),(1163,32439284351002),(1164,463924642386993199),(1165,1126029114626760843),(1166,1126029114626662539),(1167,8120623152),(1168,1139543212648317098),(1169,66528238936120),(1170,1139548159443116093),(1171,1139543212648267957),(1172,53881573171255),(1173,544993285849686098),(1174,136355885293748),(1175,1121515061383839782),(1176,1080992565912002603),(1177,1139548160517701813),(1178,103915594293390),(1179,96218677321870),(1180,132505983885488),(1181,76171219020329538498928782),(1182,8120565785),(1183,138550948364302),(1184,1080977169931051089),(1185,1135020363916157006),(1186,1085491220020134095),(1187,131951059410991),(1188,8670996659068152176843),(1189,12282150963),(1190,2454431560583041301546289728946210),(1191,8486502188486216564870),(1192,132506990280785),(1194,122059884912775),(1195,8412715218238961189014),(1196,132505044336841),(1197,75264524642111064458494120),(1198,9150670557827942711496),(1199,5132043911673302775957305420914833),(1200,1139544862318485692),(1201,125359426838732),(1202,13893034119),(1203,1121521666642092236),(1204,6752183927553227538483),(1205,1026942225236975816),(1206,14832787602),(1207,9261301471677974692040),(1208,1085492869623087313),(1209,14564352146),(1210,138001998069906),(1211,123705259122711),(1212,76473819401112416853278888),(1213,927841584031424563),(1214,824256599149478032),(1215,9335137998015148269772),(1216,819734300642893839),(1217,819750799357165583),(1218,100617461899411),(1219,68727597629496),(1220,68725986967626),(1221,76473745654666872011554973),(1222,1121528813869990061),(1223,109412682498185),(1224,1121528813870252208),(1225,6174621755),(1226,1026944424662892697),(1227,132502963167313),(1228,69521019991610430659412102),(1229,58830046748701),(1230,9298244509318241820880),(1231,69823878608786598065922194),(1232,8892375597952793968813),(1233,1126034609567867050),(1234,5301813265),(1235,3959660566),(1236,127007687565462),(1237,68725986902042),(1238,138554908549300),(1239,72846304045479037058334897),(1240,5301985306),(1241,75566497648920365718945964),(1242,9335178530411660304589),(1243,6510280733),(1244,131953878859837),(1245,1085494518957400233),(1246,66526963687497),(1247,1035925232752582790),(1248,1130540408151400601),(1249,138555177107636),(1250,68916999808162835058630795),(1251,8389402712),(1252,37480722140563735033741346),(1253,122060287934662),(1254,14026547292),(1255,626472924513770026206316077244),(1256,999913480378728583),(1257,1134986277444886544),(1258,8486502191785020342472),(1259,16712106209),(1260,136904298954960),(1262,94012204048410),(1263,1067476821644869837),(1264,136903694917843),(1265,14161469587),(1266,136904701575337),(1267,8892393620597372199057),(1268,1121530463808970968),(1269,113262180294678),(1270,8389402704),(1271,1080992019110232231),(1272,72543851211626049359200400),(1273,8120664089),(1274,108807751447820059793752134),(1275,9187514500330804592840),(1276,43985767317521),(1277,9224457507731615899821),(1278,544992186337779753),(1279,1058470170803527855),(1280,127008090243279),(1281,1121528814205984976),(1282,6174687261),(1283,999917869901406225),(1284,3691380761),(1285,100617193595030),(1286,1126003273486254131),(1287,30239187197967),(1288,1053969320358043852),(1289,8634076139976448901318),(1290,1053969321230467279),(1291,15089999657227509891106),(1292,8389091376),(1293,68726658031645),(1294,9335178530960275210428),(1295,8892344075504718160017),(1296,2028404386283632045547957185093638),(1297,123616539322239865447612450),(1298,1450044),(1299,1450040),(1300,132506990542904),(1301,1139548161054572717),(1302,136904298856608),(1303,1171482),(1304,132506722107452),(1305,4027015210),(1306,463914747386011655),(1307,3691200537),(1308,15772401851),(1309,481917599077490714),(1310,3154403342),(1311,563008782595235866),(1312,76171514195260714602135752),(1313,128106460143714),(1314,9335178535359059812509),(1315,2048225),(1316,132506990485703),(1317,123709823844512),(1318,12013437026),(1319,792729753094414482),(1320,100609340956698),(1321,262473513392659557448776220682),(1322,16442474578),(1324,9335137998015013961932),(1325,237582),(1326,5301837841),(1327,32947139672586426409041964),(1328,623994626214332394553543131192),(1329,31738066224962816346259490),(1330,3689785700193608679453),(1331,12483526670),(1332,544757697290793403921059741836),(1333,75264524642109965081100456),(1334,136903693975602),(1335,136905372786904),(1336,5503533115),(1337,139104932790485),(1338,1121528813467541680),(1339,122060287426643),(1340,8892344075503846113422),(1341,58830046773327),(1342,116009685147786),(1343,123709823844560),(1344,1026944424058912928),(1345,1765467133854670854),(1346,9335137998015014084814),(1347,76171514199766513923522731),(1348,110016824859400576166346795),(1349,118761148833927),(1350,132506990485680),(1351,1085494518957547718),(1352,13282200732404309229640),(1353,132506655146185),(1354,9335178533710866120880),(1355,355825054036115463),(1356,122105972343531937550663714),(1357,69823878815969773849264296),(1358,1139536064882999453),(1359,102266863739049),(1360,9335178537559157080281),(1361,5302083601),(1362,1378133375638200343),(1363,58830449516621),(1364,1085497266461581488),(1365,9261387053816064991401),(1366,76473192009122789901680778),(1367,96768432398351),(1368,1040453574210011271),(1369,119305132638264),(1370,9224214310052061986962),(1371,1139543212648243401),(1372,9224218816400803995787),(1374,72846193360510996046315680),(1375,58829375660091),(1376,122060286877719),(1377,563016480385105980),(1378,76171182131347189529133243),(1379,837755302798876700),(1380,14899880137),(1381,9150512885652569923662),(1382,127008492945609),(1383,16443400242),(1385,9187564032779745624237),(1386,136904500256972),(1387,136905372664009),(1388,9298280541963551113388),(1389,131953677492362),(1390,132505983983792),(1391,127558852821199),(1392,8389091384),(1393,139104932921525),(1394,1139547609687875765),(1395,9224218816401273946282),(1396,247605539200129040543652315146),(1397,59380809392170),(1398,5301780497),(1399,8634112167667311427626),(1400,128100017422374),(1401,6973711533054597242934),(1402,623997044324487282064853745838),(1403,8228090130622240235674),(1404,1139539913106366621),(1405,16980467934),(1406,136905372663977),(1407,8486502186283435180166),(1408,136904298832075),(1409,76171514195260714266558664),(1410,139104932790453),(1411,131951059656763),(1412,1035946674974253203),(1413,1026942225639629000),(1414,1139548159443640499),(1415,824254950418817166),(1416,1058448728716075162),(1417,96768767647759),(1418,1026934524561440903),(1419,1171515),(1420,136903694917813),(1421,68725986902075),(1422,9335174030109896532046),(1423,8670969627573507727499),(1425,9187564044322335940742),(1426,13724936103170975367250),(1427,128104447197230),(1428,9224475521579966939290),(1429,100610615935023),(1430,1237006),(1431,66526963793945),(1432,68727597662267),(1433,8486434621845811880075),(1434,1139544862318485724),(1436,72846414644858892733243558),(1437,1040450275071090826),(1438,1121528813870244045),(1439,8634076139976448901321),(1440,9298244509318241714379),(1441,1338782651207984607975840436797446),(1442,1121528813870399695),(1444,1116992771535577142),(1445,15089733922307694616582),(1446,1040450824826962066),(1447,2048207),(1449,127007485812883),(1450,9150422813660022513722),(1451,8389599285),(1452,8389361717),(1453,14315123789751940145186),(1454,1823994135250690054),(1455,1026944424931295389),(1456,68917073752784910748811421),(1457,3959857177),(1458,14905419600110645796898),(1459,1126002723327918234),(1460,128104446681110),(1461,819754099772031030),(1462,68727597711442),(1463,1040428282691068039),(1464,1085463728873414798),(1465,1058449279075868826),(1466,1134986279256711183),(1467,1085463729074946190),(1468,8191286724913870004363),(1469,8486322025257252274310),(1470,905332936777318548),(1471,896312544523829383),(1472,1139540462862303419),(1473,75264524660127665212891353),(1474,1085463728604979342),(1475,68727262249057),(1476,1044962122311000233),(1477,9298276019117101285473),(1478,8302034753246746378385),(1479,32947139713105627372126242),(1480,8117409665079062012051),(1481,8117414157133615882380),(1482,8597218666330316988586),(1483,1040428282691272873),(1484,1126003273486385299),(1485,9335137998015013953709),(1486,544755278406032920444406988938),(1487,1008925625757204537),(1488,2515288694122941222529935329083398),(1489,91812442529806),(1490,463901001343385614),(1491,136904768684149),(1492,134702389682331),(1493,999917877820973194),(1494,8523413684425008275478),(1495,9150670557827942441133),(1496,8892384612848361922736),(1497,98416425255046),(1498,8670974130622171545768),(1499,9335174030110903435477),(1500,9224214310052397531275),(1501,127005875363990),(1502,788210208669253766),(1503,936862534161784971),(1505,32439351566374),(1506,127008761307302),(1507,8523413689381267292294),(1508,1058448728581857422),(1509,76473708761182573486997692),(1510,69823657391990495759155302),(1511,76473450479740095162712240),(1513,29922832695026112912244742),(1514,1121523313359118505),(1515,810742502202146832),(1516,127008760782983),(1517,8670987631525918793884),(1518,1121528813870399654),(1519,132503030833198),(1520,66497856869814173953056908),(1521,94012204007450),(1522,584376614251204040031361687691),(1523,103916332572838),(1524,139103993340111),(1525,76472786329377454425555114),(1526,1121528814205796553),(1527,1126029114627170474),(1528,113259361722383),(1529,5301985302),(1530,1008892086827352125),(1531,544992183451983894),(1532,1013431975439179921),(1533,927843788289327131),(1534,131953878859803),(1535,75264487744117118590107801),(1536,16107405339),(1537,623989790068512244248981635227),(1538,68723436568618),(1539,163425616307353245215308726278),(1540,837768498281513018),(1541,8412526042313250930856),(1542,56826413423925238221193362),(1543,842269349062525062),(1544,9224218816400871252138),(1545,9224218816400871252141),(1546,9335169523759611076788),(1547,9298244509318241452204),(1548,623997044324487282064853688491),(1549,9335169526511208620205),(1550,9224214306203972616334),(1551,1085494517279613073),(1552,1085497266058682513),(1553,4787230567801684267853193982386351),(1555,5301985309),(1557,1130531065322496166),(1558,1008908581582118970),(1559,1139543212648366256),(1560,58829241442374),(1561,58829241442318),(1562,109406709170190),(1563,100617260753031),(1564,8670987641421523443850),(1566,1139536065151607001),(1567,9335178533709792256157),(1568,56826413423925238221193367),(1569,1053968768856514614),(1570,16711819465),(1571,31738066224962816346284066),(1572,76473782584190414391574709),(1574,15052993577441347256345),(1575,96768768532615),(1576,127005875372207),(1577,11677589530),(1578,1121528814205984944),(1579,9224457533572756398253),(1580,9298280541413661188263),(1581,9298280541413661024423),(1582,8892357587953001930905),(1583,1008923428546789520),(1584,9039909001650465210507),(1585,8633913992795529773222),(1586,96218407903247),(1587,96768768688143),(1588,1139547610761617589),(1589,72846193360510996046348500),(1590,56631627628582),(1591,7600896287279835201578),(1592,1085492868750647441),(1593,69521425955103986492752072),(1594,486447590205251631),(1595,1121523315976298665),(1596,8892398125847945208020),(1597,136351656902704),(1598,114363102478478),(1599,9335151509361906786461),(1600,58830784872486),(1603,1080981022584717456),(1604,1135035757279961163),(1605,9187564043223428407462),(1606,3959660558),(1607,8597218688323234185422),(1608,96768768655499),(1609,16443400338),(1610,102266863780006),(1611,3154452505),(1613,1085491219280551951),(1614,571997215260491957862472794286),(1615,128104850071694),(1617,9298280541963685331113),(1618,896308694488260742),(1619,927841582420713487),(1620,3689785700192803373085),(1621,1135020366264647741),(1622,14832787611),(1623,1121528814205788361),(1624,72846451628415734097707150),(1625,16711803081),(1626,58830852251686),(1627,128106460790951),(1628,8486502188486216835222),(1629,927827294809759832),(1631,623996742093032377854448730280),(1632,96768767614991),(1633,113262180548635),(1634,9298244509314483322985),(1635,138550948364315),(1636,6936696433976229380170),(1637,8486502186283435081811),(1638,9335137998015349252265),(1639,16175112368),(1640,614091105974070521880817033383),(1641,1116994974383554617),(1642,127006076756137),(1643,138554170392762),(1644,136904768463029),(1645,8120508433),(1646,1121523862846480534),(1647,616566985941785177053134708909),(1648,8412526041763293757582),(1649,102264245444630),(1650,1116991675178483832),(1651,58830449401898),(1652,1117027412661928086),(1653,10470252679),(1654,85772310077578),(1656,1139544860908814523),(1657,62871780364736984255660168),(1658,9150593986187239162008),(1659,9298212968722586370140),(1660,12282380441),(1661,15772426427),(1662,8389091375),(1663,9335178537559492362413),(1664,8120664119),(1665,1026944424931434653),(1666,124806650757288),(1667,1058448728514699409),(1668,8412557571359201657000),(1669,1026919682631073959),(1670,138554908500148),(1671,138554572218485),(1673,247606446115881703097323814922),(1674,100616656707630),(1675,113260167282702),(1676,1058449279075877039),(1677,123615100178949695544115210),(1679,619038935314314707081465405594),(1680,8486322008206566809616),(1681,8671010148973494280327),(1683,8412557571358731853959),(1684,1139544861982556347),(1685,75566534713555744942579881),(1686,1085494515534741673),(1689,8892344075503913009312),(1690,12282380435),(1691,127005875388591),(1692,8523422685585472848022),(1693,68727597793377),(1694,1121528813870375063),(1695,1139513522210095258),(1696,810742502202212376),(1697,1053941280395296874),(1698,100617059377302),(1699,1026919682631098536),(1700,927840490828922958),(1701,1085497266461343889),(1702,102266863665299),(1703,1008919573410086987),(1704,69519950035413760782459014),(1705,8633913996085943459883),(1706,8264979098123574673466),(1707,1008905284121591904),(1708,544755279439118145865691332752),(1709,3959873561),(1710,70729023428980979902242951),(1711,12483526678),(1712,12483526683),(1713,8634004068080235757582),(1714,124806851911818),(1715,1035926881885814886),(1716,463901001410535438),(1717,62870636662092568835793031),(1718,891353099860532900090033365032),(1719,9150620988537844391975),(1720,1085495067438088337),(1721,136904768544919),(1722,43435675926575),(1723,56825306493165181198278796),(1724,4026982425),(1725,94018513068170),(1726,1008919572671488015),(1727,1237051),(1728,1139543212648169648),(1729,3154296849),(1731,102264716001327),(1732,58830382293009),(1733,1085494518957334697),(1734,3154329617),(1735,9298244509318174343337),(1736,122408351372412926619615298),(1737,68727597793340),(1738,1121523315305406631),(1739,90068884532268669761585190),(1740,123315045737123898500644930),(1741,88859811120687052400967720),(1742,9224218816401206624403),(1743,10847144907794660253719),(1745,1058442681200550027),(1746,842269899086766219),(1747,932341891634380939),(1748,1135044010865778838),(1749,14351864159359312551942),(1750,136905574195431),(1751,136905574064281),(1752,1085497267669303441),(1753,8892357587951995265169),(1754,4027015218),(1755,68917073752784907527233681),(1756,4027015223),(1757,53332488609809),(1758,91812912316438),(1759,1008908581313708087),(1760,792729753094307879),(1761,14351864157160289263626),(1763,6510190618),(1764,8855085728705661911054),(1765,9335178533706839466141),(1766,68917073752787110309036239),(1767,999917874599133258),(1768,136905372278937),(1769,3959832605),(1770,1008908583327432800),(1771,1058448728514551943),(1772,8412728729588269785233),(1773,6510215197),(1774,3691102215),(1775,13282196221657587449894),(1776,8892357563211104788655),(1778,619045284167350264563475275943),(1779,68727597703228),(1780,68727262158908),(1781,481918149437308975),(1782,626472924402994984522079641788),(1783,9298212957725321977899),(1784,1085495068646301872),(1785,11677589519),(1786,68727597703227),(1787,1121523314097250473),(1788,1121528812594897041),(1790,9298280541413661106343),(1791,127005875363899),(1792,1139547611030405301),(1793,110016824868412724699562026),(1794,1080992558731542542),(1795,168797834445712715574075383027014320848930),(1796,102266863779879),(1797,15053083652733704405030),(1798,2434144198313054525625848377425954),(1799,5302083631),(1800,481918149437284378),(1801,247607957051781782249547120655),(1802,127005875363866),(1803,75264044999740253053100177),(1804,113259563843727),(1805,25841073504267),(1806,1135043453593067613),(1807,8121000024),(1808,1135043453593067608),(1809,66524144853009),(1810,1135007169977983024),(1811,7600900817820719300686),(1812,9335174016363987919014),(1813,619038935314314707081465405579),(1814,76171550850030591093735578),(1815,43434400669721),(1816,1171478),(1817,1135030261869453400),(1818,436893149621870606),(1819,1067475719784079514),(1820,3154427921),(1821,69521020050158875686846614),(1822,9187527987488173162550),(1823,96768164479022),(1824,3288653839),(1825,1126002722925264952),(1826,3691323409),(1827,12282380314),(1829,1135043461646057528),(1830,122607828803737),(1831,12282282137),(1832,9224430507025914781835),(1833,127008090218646),(1834,1121528813870096557),(1835,1080990366620311591),(1836,211690075019395083),(1839,128102769434758),(1840,128105386942614),(1841,1040433780786364591),(1842,136355549462585),(1843,1121528812259319953),(1844,842269349196734606),(1846,927843788289163311),(1847,2515308499047396165929477815418908),(1848,74961665957367710313808022),(1849,2535548817784198423396314847182882),(1850,68727597391927),(1852,131951059394575),(1853,1139543210835968173),(1854,626473226634485914227076202653),(1855,1135043459364593742),(1856,8523422702080093708430),(1857,8523422706478811422877),(1858,132506990543017),(1859,1139541007517171728),(1860,788223397036744726),(1861,6752310067930112245898),(1863,8412557571358933221526),(1864,571996610649963159211478466662),(1866,1135007168165773366),(1867,9335178533709792370861),(1868,9298276037814302588978),(1869,1116992772810154000),(1870,100615112966278),(1871,102266795638811),(1872,76473745654670720771915854),(1874,76471457997153916479946886),(1875,114363102093451),(1876,1135007165615357999),(1877,96768432914478),(1878,9298276019117100900430),(1879,12683960337),(1880,1121523865866739916),(1882,1040455771018895529),(1883,7969952822571901829256),(1884,1135020362305347662),(1885,1139548708125892746),(1886,6862891425689420398650),(1888,14832836705),(1889,842273747645841542),(1890,74962256293718160435437736),(1891,127005875372078),(1892,10402521105),(1893,1135009371148746766),(1894,131955220144143),(1895,7748434236364347834515),(1897,116010692018355),(1898,74962256293718160636829871),(1899,12550856851),(1900,75564800543959785789595823),(1901,7637758287067730985106),(1902,136905372786913),(1904,13282407900186258718760),(1905,131951596871737),(1906,71333523232276441975726225),(1907,15704121379),(1908,66496823744058005491163275),(1909,1139539913509257386),(1910,123314123386405014953541657),(1911,1121515066753458342),(1912,1237135),(1913,8191291231262276198539),(1914,1103511113872875695),(1915,43985767284783),(1916,6510207053),(1917,16617317561419301641822431885672923142),(1918,1393932703973444559008054141442573408223215622),(1919,2957639),(1920,1121528813870252205),(1921,9187564045425672847533),(1922,3689646078708750237710),(1924,8633913992795529773095),(1925,8892344075503845859467),(1926,842273747377504394),(1927,1040455772025577647),(1928,481928594260836378),(1930,1117021358502240355),(1931,132503030800430),(1932,121509860958346),(1935,96768433111086),(1936,96768432128039),(1937,93469629595694),(1938,1747464832456163372),(1939,16980402398),(1940,1116971876116463632),(1941,1116992772810080272),(1942,59927343505434),(1943,14831730762),(1944,9335065933273478963345),(1945,76473745654651475627057297),(1947,1139540460647653546),(1948,59380809195562),(1949,75564800543955937297490063),(1950,579425762190568947732821926026),(1951,68915745429563624255717533),(1952,8892357587952868122828),(1953,3959767069),(1954,117269494288329120636485649),(1955,9187514500330670375112),(1956,1080966725443477638),(1957,16107405334),(1958,15704358979),(1959,30226060373199390167662626),(1960,265742617873309737),(1961,9335065933272942092441),(1962,1058448728514699406),(1963,824258249356419210),(1964,7969682573058819367055),(1965,14315236406133789261858),(1966,596756014607177867081553363110),(1967,262473513392673069347169959946),(1968,14026776673),(1970,132503433502889),(1971,9261351021170822717648),(1972,131951059394574),(1973,1080992560677773354),(1974,8633724804221341351952),(1976,702645112874147868),(1977,58830449418317),(1978,56631425966121),(1979,1121528813870227632),(1980,1053968769124950074),(1981,569520126145240954462455267481),(1982,3948067134974747607087),(1983,75264524664630714949877934),(1984,1013424829015400495),(1985,8670969627573507973259),(1986,76473450479742294387392700),(1987,614091105974070521880817033358),(1988,53332220174353),(1989,450396249775161361),(1990,1135033560404377661),(1991,16711885004),(1992,8634085146068742012954),(1993,1116978477548396571),(1994,8634076139426088837262),(1995,792729752825872427),(1996,66526963794005),(1997,2535600812172690388563818008821777),(1998,8191178623677325320289),(1999,596754201993319784273983955086),(2000,72846525437937515333279914),(2001,9335169526511208890573),(2002,66528306077756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2494671 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4433088c51065 0x165404f80a9105a 0x27e11e823f0cb2 0x1f943a88d5b0f8d) (w 0xaac062423d8cc6 0x245c03e82130516 0x1d40a8887502ee 0x10f44a0851310d6)) (q (w 0x8f43e8854b0a8e 0x12d41d083070fca 0x15cc2d38655131e 0x27c2c78593178a) (w 0x139427484e109b6 0x19842b18663098e 0x31615f8a3a813f 0x1f1a0bbccad0981))) (q (q (w 0x131c28584e10a8e 0x30f476087c6847b 0x22d43ea423f8f96 0x142c11e87d3047e) (w 0x138c3e3423d8eca 0x131c4c3851f121a 0x26da155c7d30eca 0x138c3e38317898e)) (q (w 0x24342a943f78eca 0x1f5433183f70827 0x8f426387d30556 0xaae18b8764847b) (w 0x8f611e84e10f8e 0x1384271890d06f9 0x1d941ab82ab0f8e 0x171211ec23d0f82)))) (q (q (q (w 0xe5467a42ab8426 0x131c4e387c6862f 0x261c271890c87ef 0x1f4a28ac4c70c86) (w 0x104a28ac51509c2 0x13843e9852b098e 0x104e11e85150faa 0x11f474087bd0fa1)) (q (w 0x198c3e0887500fa 0x1f2c26c84710826 0x14543ea853b047a 0x11f421e8c328827) (w 0x1c0c7a988a30f9e 0x104c0c584ed073e 0x14543ea852b0a76 0xd22209c23d0f96))) (q (q (w 0x1d1c3e8451585ca 0x1f5428586630a3f 0x214c27489c70a8e 0x104c3e384c70f96) (w 0x1d45728a688a67 0x169e1b9839b062e 0x128c08282eb0d15 0xdcc3318b9302f6)) (q (w 0x5b428a417b847a 0x39c20b6c3730cc6 0x5d409f81810212 0xdcc5c8897302da) (w 0x24b411e841302f6 0x8f41b98cf10942 0x169c56a416d8a16 0x8f43e5850b02da))))) (q (q (q (q (w 0x1f1c26385470826 0x106c534416d8826 0x136c2978b8115ca 0x35620bac37315aa) (w 0x33c449682eb037e 0x5b40ba8317047e 0x104c11e87cb06e6 0x1f1c26385331d2a)) (q (w 0x13dc3e3416d8826 0x28ca0bac50b0826 0x214a0bdc21906aa 0x1f408488591f46) (w 0x110c43a884d0f8a 0x1f3c0bd86a30dc2 0x18943ea87d1166a 0xc6c18f86230c4e))) (q (q (w 0x1f24329864d121a 0x1f043e587c30f02 0x151c201843d0fa6 0x104c3e384c70a96) (w 0xd54511838082f7 0x18a47d286470dc2 0x2224621423f8c4e 0x12243ea85790c36)) (q (w 0x1c043708d991522 0x1e043e486ab0d46 0x104c3e384c70f86 0x12841aa8a308943) (w 0x194418d831f0fa2 0x5ec2ca83c5047e 0x152c2a3843d0806 0x1f0c3c087c90fa6)))) (q (q (q (w 0x1f0420987c7098e 0x1f420b6c17502da 0x152c21e81758c1a 0x5ee26384130f8e) (w 0x2d7c03a80b90ab9 0x544220403d807a 0x12860c68db68173 0x128e3e5853b0826)) (q (w 0x14563e08ae10fa9 0x14ce3e884131289 0x284a28ac5150a56 0x23c40b780a916e6) (w 0x115c1d68c030ab6 0x2d7c29485251a06 0x243428a85330a56 0x14f425187290f96))) (q (q (w 0x10a41d283e088af 0x614086810b084e 0x10f43e2847d090a 0x14ac2aa894518d6) (w 0x1f2c3c087c90a76 0x281a214c7490946 0x14ec28ac555087a 0x14ce39489450f8a)) (q (w 0x21d42aec9ff0f81 0x169e20f80871ac6 0x169e2d389590f89 0x1f045b98b3f07e9) (w 0x19aa1fac3df1326 0x3dcc2df87c50bba 0x2dcc3e78c4312b2 0x140c3e0814f08f6)))))) (q (q (q (q (q (w 0x1f244c981370a0e 0x17263d487cd0f86 0xf9443a855d0f9d 0x17244ac87c508fa) (w 0x3e2c3d483f50b4e 0x15943e187810f92 0x5ac0b7854d0e52 0x142c5af85290aa2)) (q (w 0x62c21487d50a66 0x128c3e684130f96 0x11a4540416b8fa2 0x5ac5258b5f0a52) (w 0x5ae20987cb0fa2 0x1ca429d8e830a29 0x5ac20987cb0946 0x11743e8416f8f8a))) (q (q (w 0x13c422b43f582de 0x1f2c2ad8b610316 0xfd429e816b0826 0x1dc534416b82de) (w 0x1f6c616854882df 0x2a40448d6887eb 0x279a044c28d053a 0x198c74b442988da)) (q (w 0x33fc7b3868e88af 0x31fc1bb83d907a6 0xf4e0df892d0bde 0xf660df83711829) (w 0x17bc79985a90851 0x25c44678c6a8853 0x14ec295868f0c66 0x11b61bb85ef0382)))) (q (q (q (w 0x1f6c4078f7d1019 0xa7405489790a96 0x233c4d0843d051a 0x6e417784c70caa) (w 0x17bc22b868f0c66 0x1a44564896e8947 0xa7453544f1883e 0x25ba28ac1b918aa)) (q (w 0x107c28a84f117da 0x18cc2b184a3055e 0xbbc3478c3f15f2 0x11b623683770bde) (w 0x2b5423681c11315 0x11b60e0846d0a5e 0xddc67f866107a5 0x292454743d388da))) (q (q (w 0x14a40e08a9c8a53 0xddc67f86610ac6 0x30c2299c5ef08da 0x1f8c3ec8a29087a) (w 0x28041778d7f19a6 0xf6425d83a3097e 0xf4c67f86610d22 0x11b40df863f0936)) (q (w 0x17bc1bb85330d1e 0x1f9c7be882e87a7 0x2a41468891123e 0x19841e98c1b11c2) (w 0x17bc17783d919fe 0x12fa1e9c46d06ee 0x214c236c6911d6e 0xfd4484810918e2))))) (q (q (q (q (w 0x183421e80bd08ce 0x17bc0e08195054a 0x11b205ec66307a6 0x119e3488ab11cbe) (w 0x1834304897107aa 0x138c0198db111c2 0xf4c2f781c1017a 0x54406240bd8cc6)) (q (w 0x119c043817e87ab 0x18243a28971080e 0x138c01988e10c1a 0x7040c78e9b02a2) (w 0x198c05e8cd30bde 0x267c144403385de 0x26c446e80a916e2 0x183420380b718e2))) (q (q (w 0x5441528d4b11c2 0x17bc0e081bf032a 0xf4c3318cd30d22 0xce05e82ef0066) (w 0x2de3b588c70fb1 0x2f6177828d18f5 0x5fe0e3870b0b25 0x2f0c1fa8db10321)) (q (w 0xbbc486856302fe 0x11740cc417f887a 0x2384306817f016e 0x198c1e985ef017a) (w 0xbbc019890d0cc2 0x1dd446387e282ff 0xcc486817f032b 0x198433183d305de)))) (q (q (q (w 0xdf41ab8ac68067 0xbbc48683d30cc6 0x10f43da83f482ff 0x17bc0e080bd0c1a) (w 0x198c0bf83d30066 0x183421e83f4817b 0xbbc6698895144e 0x1a441e985ef0382)) (q (w 0x5fe05e80330cc6 0x2dc5e18e411865 0x376c40940b78702 0x2dc18983eb112a) (w 0x1a441e981c105de 0x5fc05e80330cc6 0xa741ea80a88067 0x1e479e8264816f))) (q (q (w 0x8ac6d340798ac6 0x1e41a888ba817b 0x54406280a9017a 0x10f40198d4b08a6) (w 0x5fc05b88e10c1a 0x198434883d30bde 0xcc48081948067 0xce330866307a6)) (q (w 0xf4c3ba81470fc5 0xaba03cc6610cc6 0x118c49c84a309e2 0x158c01985150736) (w 0x17bc30682ef0cc2 0x245c46f88e2816f 0xabc32a80fe82ff 0xb466f821302fe))))))) (q (q (q (q (q (q (w 0x14541e981c10372 0xbbc33085630066 0x17bc304860d00f2 0x31446288e281ff) (w 0x18242ca80ff0152 0x158c019851507a6 0x1e417785ef0cc2 0x87443088e281ff)) (q (w 0xa3414e80a9018a 0xcc28a83d301fe 0xbbc2f786610ac6 0x35b4245407980f2) (w 0x1abc35187130e0e 0x273a07fc30b061e 0x1f6c319852312ce 0x10f405b8ddb0742))) (q (q (w 0xdf4546860d06a2 0x1f847bc80ff144e 0x1e43b387dd0f0a 0x158c01986430a2a) (w 0xbbc33486630cc2 0xf4c2f782430382 0xdf41a88a948067 0x1f743c280ff144e)) (q (w 0xcc2f782430cd2 0x2de1488e0c80f3 0x8a4016417f83a2 0x31b40bf41958372) (w 0x289c0ca80a903a2 0x5fe12182ef0702 0x5fc07f82f118d9 0x188c30e819f056e)))) (q (q (q (w 0x19a403c83711a52 0x3a8203cc5ef0486 0x7045cd8a59083e 0x1954657849e82ff) (w 0x70415788010333 0x22439c42658bde 0xcc2f78a951bf2 0x2e04694863304ca)) (q (w 0x1e42b08f7906e2 0x15940bf86430bde 0xf64669890a80f3 0x1ffa044c5ef19fe) (w 0x142c4cd82af0332 0x1dcc1b88b811a52 0x5fc03c87e11056 0x17bc0e082ef0112))) (q (q (w 0x1e62b2803307a6 0x22647181330ee5 0x1dd2099c14700f1 0x5fc0c341998ac2) (w 0x17bc3448cff0c46 0xc4c0cc80fe82ff 0xd4412a837d1242 0x4cc3b0876f02fe)) (q (w 0x159403c82bf0112 0xcc1e982430cd2 0x188c2af851480f3 0x2262f7868919fe) (w 0x3e4a099c8ad0839 0xd4472a88bb1a02 0xf4c17782bf0112 0x1dfa044c0790066))))) (q (q (q (q (w 0x158c7c2868d08d2 0x14542cf8a031caa 0xdf20bfc5ef0382 0xf641a8808919a6) (w 0xbbc03c817f19fe 0xce01983d30bde 0x1e617c8d9f05ed 0x1f02044c5ed1551)) (q (w 0x2224298417f90ea 0x61e421849f1706 0x2b520ccc41307ed 0x80c1c042558f96) (w 0x80e2bc859b0402 0x103c64e827f02e9 0x14fc4508bc5179a 0x10f42bc87cb0f8a))) (q (q (w 0x366a0bac39b072a 0x194c331831f1aa6 0xa8c3e987470f52 0x17b43068a03051a) (w 0x111c10187d10e52 0x1b7c35b870502ea 0x144428684550faa 0x15e42b187c30f92)) (q (w 0x152c201843d0a16 0x131c20987c70a8e 0xf1411f8e6e82eb 0x194c32882010496) (w 0x1d244868c7b13e6 0x271c28787d310a6 0x131c2a3854b04aa 0x1f2c3e187810f92)))) (q (q (q (w 0x104c3e3823d02c6 0x8f40c4816c8407 0x5b61018413062e 0x1d1c305866102e9) (w 0x111c22587d10f8a 0x152c013816d0e52 0x1f1c3e584c7062e 0x8f429783950826)) (q (w 0x13ec38a41758406 0x151c2e2844b0a1a 0x1f0c3e48c430a96 0x3e243e2423f8f9e) (w 0x354c11f85791d22 0x1a3211fc7a90ac6 0x14bc33085e91d5e 0x996653887484ab))) (q (q (w 0xe6c12a823f0a7e 0x1f043ea87a907f6 0xa9c0bd423f8c86 0x17b4467837516d6) (w 0x14bc1ca87d11e66 0x1ca421e8203047a 0x8f40ba84c7047e 0x104c3e382030faa)) (q (w 0x104c3e384c70a96 0xe6c73e87d082eb 0xdcc33187cb072a 0x80c3ea823d02ea) (w 0x84c15641758332 0x2e045f585d90bd2 0x271c3ea852f06e6 0x1f1c11e84c70a7e)))))) (q (q (q (q (q (w 0x3a520bdc2030826 0x1f1c263817b0d6a 0x17143e7417b8826 0x142429f884f0c32) (w 0x12439487c5066e 0x54403f808d008e 0x1a9a0ccc87500fa 0x1a8434a8c4d1e8a)) (q (w 0x1434086810b0332 0x151c2a58875109a 0x131c3e187810f92 0x99c10184130f8e) (w 0x1d240bd87c102ea 0x10dc23e417589d2 0x1f42a5843d02da 0x1f1c0bd87c110ea))) (q (q (w 0x8f626381750826 0x1a5211fc6910a3d 0x1ca41ef8f45026e 0x1f5411f816d047a) (w 0x271c0cc850d0036 0x152c2858875109a 0x5ec3e081750a8e 0x1f0c3c087c9098e)) (q (w 0x5b610184130f8e 0x35ac06380670345 0x33820bac2a3170a 0x264411c417b993e) (w 0x38744094199887a 0x8f61cd863a8407 0xa4c308846f17ad 0x7040de81c3051a)))) (q (q (q (w 0x8fe41085750ae6 0x9562ba85731115 0x26945eb846f1095 0x70c0de82550ffa) (w 0x1f7c0a888210382 0xc5e1468cce84ab 0xc843aa84e305b9 0x95441083170702)) (q (w 0x163a12ac6a5104a 0x15c404b8277038e 0x2b7c3fe42dd8ae6 0x2234054823f05ba) (w 0x8fe2b9857104aa 0x20943e58317123d 0x8fe11f882111ca 0x181a12ac4c70c99))) (q (q (w 0x202c2ba85731ec2 0x7040de87a7047e 0x289466741bd8386 0x142c4e68f668383) (w 0xd4434788b312c2 0x15d42b985770382 0x6f60de823f1016 0x20820e0c12310cd)) (q (w 0xe8c12b41bd837a 0x8fe0de839e8387 0x38c412bc53f0875 0x3bc421d42dd8212) (w 0x9ac18c8380862f 0x4dc2e2809111fa 0x1ce42b08185192e 0x1c7c00a873707e6))))) (q (q (q (q (w 0x360c1ef87330e5a 0x8bc4f9873c802b 0x1c7c671834506a2 0x9840e382ff1c72) (w 0x54483806300c2 0x12bc545811f05ba 0x57a00ac10901d6 0x33240bc8197093a)) (q (w 0x14242818d610a16 0xd441a281bd08f2 0xbfc21c805706fe 0x184143828d0516) (w 0x12bc5458bbd00c6 0x47c00a80a901d6 0x5629f82dd07be 0x3ac00a805d1d39))) (q (q (w 0x5616e84af1516 0x234401d803f11ad 0xc0c15981810c42 0x14fc23c810904c2) (w 0x204201fc4af1516 0x15e4f7865d0162 0xfc02b865b0a89 0x126c2578a8b0a7e)) (q (w 0x2174230845b0ac6 0x27429f843908be 0xb7403083f3002a 0x12bc5458e9d037a) (w 0x21343ed401581d6 0x5625b8014807f 0x3caa02bc1891dd1 0x17622f8f81010a)))) (q (q (q (w 0x1ca439b88c50e71 0x1cc44e9854885bb 0x14444e68696866f 0x65c5ce8d5e86e3) (w 0x240848dd702c2 0x361a0b0c0eb024a 0x540b080a91472 0x272c24c849d0736)) (q (w 0x58629f84af096e 0x1e1a1cfc53f1471 0x338c0548f83109a 0x58408e853f073e) (w 0x58625b80eb0212 0x140a1cfcb350dd5 0x1e1c33285d707be 0xe7c44d8511109a))) (q (q (w 0x4746bd81a90f22 0x3ac64984790212 0x12bc25b89cb0932 0xdc4663439f8a7e) (w 0x42401f81090302 0x541cf81251472 0x2d521b8c53f01d6 0x4242a5884d0d6a)) (q (w 0x1ad401f43c58a7e 0x10f41b88a73078a 0x4241cf81250142 0x12dc4e580eb002a) (w 0x2c7c0b0853f095e 0xfe25b853f02c2 0x369a0b0c84d0f81 0x2f1c4d780a51f2a)))))))) (q (q (q (q (q (q (q (w 0x3a221b8c5630a7e 0x5860b0884d19a6 0x7d40528f9516f5 0xdc629f8bab06e2) (w 0x15120facbc703e9 0xc40fa8b331156 0x10ec03080571abe 0x284c1b88477013a)) (q (w 0x4245d58031024a 0x158c0758c93002a 0x126424e839b007e 0x14fc25784b71396) (w 0x2947ca828a8063 0x338c02b8d5e83eb 0x164030843a86e3 0x4940fa80a906e2))) (q (q (w 0x127407581090012 0x12bc25b89cb0932 0x5401f80310a7e 0x1e1c2b0892880b3) (w 0x10ea030c6fb0daa 0x1e0a0fac53f0056 0x1641fc81f500c2 0x272c1cd80eb08f2)) (q (w 0x2f1429f84af096e 0x5401f85630062 0xe6c1fc831680b3 0x14fc25784b71396) (w 0x140a0fac03f00c3 0x198c55a431791d6 0x4fc1ef8063062e 0x61403e843b0302)))) (q (q (q (w 0x165432e8e9a862f 0x260c69082dd05f6 0x4fc042831700ae 0x4940548181030a) (w 0x1640fa80091666 0x127424c8031178a 0x4244e58c930ac6 0x14fc00a80eb08f2)) (q (w 0xc601f84b7095e 0x14fc01fc96d0aa9 0x15e0758031095e 0x11442188eeb0bf9) (w 0x6d40d4805708ba 0x3ac0158b3b034a 0x15e0308031095e 0x10e422e80eb0dd5))) (q (q (w 0x12dc02b80310a7e 0xa2c2e6869280b3 0x7d629f843b0a7e 0x2a44eb8f8118f5) (w 0x126c02c811d03ea 0x18402b843902be 0x12dc29f801514fa 0x61202bc1bd0062)) (q (w 0x42401f80a900ba 0x12bc01880eb002a 0xfe075822f0a7e 0x22ac2a28b3302c1) (w 0x57c22e849b0ac6 0x2945bc843900c6 0x24092803f1f06 0x14fc25b803100ae))))) (q (q (q (q (w 0x6f40758109002a 0xc60de8b60802b 0xe8201fc1bd08e1 0x6f44524057837a) (w 0x1760de885280b3 0x10b2030c1bd0e31 0x6f40af4063837a 0x57e0de853681d7)) (q (w 0x21520b0c1bd12c5 0x6f44b841f5837a 0xb760de885a8517 0x265218bc1bd12cd) (w 0x6f40094371837a 0x460de80108027 0x2af21cfc1bd12fd 0x6f442143a1837a))) (q (q (w 0xf4e0de84ee878b 0x2a721eac1bd1705 0x6f458a43d9837a 0xfde0de885887eb) (w 0x12aa209c1bd10f5 0x6f448a441d837a 0x112e0de8b0a885b 0x302a22dc1bd12d5)) (q (w 0x6f46844463837a 0x11b60de8d1e88cf 0x349a238c1bd19a1 0x6f44ab4477837a) (w 0x128e0de8be4893f 0x3762255c1bd1a71 0x6f443244af837a 0x13be0de8d46896f)))) (q (q (q (w 0x182a15ec1bd0579 0x6f44a444f1837a 0x147e0de89c48a2b 0x2d7a291c1bd1a05) (w 0x6f46584531837a 0x14de0de8c708a67 0x33822a6c1bd1d1d 0x6f45e74551837a)) (q (w 0x157e0de8f3e8abb 0xf322b8c1bd18b9 0x6f424a43cd837a 0x15ce0de85a0892b) (w 0x21722bac1bd10c5 0x6f47504577837a 0x16860de8e2a8b1f 0xf5a2d3c1bd1c2d))) (q (q (w 0x6f468543d7837a 0x172e0de8f5c8b93 0x13b22e6c1bd1185 0x6f42d744ed837a) (w 0x17ce0de8e7c8b5f 0x11aa2fbc1bd1d61 0x6f46f0446b837a 0x17560de85d48bf7)) (q (w 0x3e122fec1bd1535 0x6f44ad4601837a 0x18fe0de8dcc8c17 0x36ca328c1bd1f0d) (w 0x6f44af465d837a 0x10660de84188cd7 0x111230bc1bd0c2d 0x6f41a64445837a)))))) (q (q (q (q (q (w 0xf60de803c869b 0x3d02250c1bd0941 0x6f40c34675837a 0x5ee0de817a830f) (w 0x4b20dec29b1dc9 0x346201812b01a2 0x4ae0df847700d9 0x2db2201c2f50701)) (q (w 0x17233bc3870712 0x137c450860d081e 0x280400a8e52881f 0x84c633842a89bf) (w 0xe241c283830b8a 0x247c50187f48cf7 0x10947a6843d0bb2 0xa342db83850706))) (q (q (w 0xe0c6ba467b8cf6 0x1a26054867d870a 0x137a33dc7eb0cf6 0x1fd234bcb3d1f1e) (w 0x198c3fb8b450cee 0x16dc2b1867b0d26 0xe1c1c489288cef 0x19dc381c7d70d4b)) (q (w 0x2e2233bc67b0a7e 0x168e2d18b970b8e 0xe142f18f2f0d19 0x2c6a2e3c691070e) (w 0x1fc42e387f7070a 0x269439645c78cee 0x34645b982a3027e 0x19dc3f885c70fae)))) (q (q (q (w 0x2ed22e3c53f0fd6 0x8d41b5867b9a5a 0x1f5a385c6910ba6 0x19dc3f8870b1b72) (w 0x1fb42e383510a7e 0x1da42898a048b8f 0x171e3f683870b8e 0x1fac2e38d750f59)) (q (w 0x14ec1c283830a7e 0x2b844428a188b8f 0xd441a6470b86b2 0xc4c1c08d01051a) (w 0xe1c1c28a70869b 0x19dc51c87f08e23 0x171e35287d70b8e 0x2a8233bc67d0fd5))) (q (q (w 0x137c2f1839f167a 0xe1c1c289888e2b 0x1d1e513860e8e33 0x1f5c11a80711f42) (w 0x171c2b282ef0d4a 0x180c695802c8eab 0x8d44ff8071085e 0xbbc34886a50fae)) (q (w 0x10be3aa85c70aca 0x10be2178a390e05 0xe0c21789190f59 0x10be2e387ef0712) (w 0x1d342be8595111d 0xe0c18983110fea 0x1a962e387ef0712 0xe0c2c18cc10855))))) (q (q (q (q (w 0x10ba381c389070a 0x1a941c0442f8d4a 0x15f42ca8609051a 0xe242df85d90706) (w 0x171c3f7842f0fe2 0x138426f442f870a 0x10be21787f28b8f 0xd7a352ca190fed)) (q (w 0xe243104755898e 0x1dfe1598769870e 0x1e0e3fb86b50fad 0x1c0c04382a30e59) (w 0x1fbc29f87eb030a 0x25a43b447038fe6 0xe0c38181090f53 0x1fbc21787c30712))) (q (q (w 0x19f429f87ea8e07 0x1f5a381c7030f5a 0x1da41bf832900da 0x10bc3e18583038e) (w 0xca63f783830712 0xa3413682890f59 0x71c04c87f50652 0x60403e85830246)) (q (w 0x1f0c1c48383030a 0x1c0c3f787ed085e 0xe0c3f787a90212 0xca621787c30712) (w 0x2282381c7110fad 0x1e0a1e2c4df078a 0x42429f8719109a 0x252c3b447118fda)))) (q (q (q (w 0x19dc21787c30e22 0xe0463281848cef 0x1fcc5c2872c8e23 0x1094215844700fa) (w 0x7a43f683850706 0x19dc3d6842f0f86 0x1dfc45443858652 0x1f0c19486770f5a)) (q (w 0x9846b24719885e 0x4240c2807d178a 0x7a41c287eb0e32 0x10bc3e186770f5a) (w 0x136416e42618652 0xb7629e83b309be 0xe0432982d9188d 0x1d3419087690c36))) (q (q (w 0x131c27084e30fea 0xe2433e87eb09be 0x9841c583870f12 0x2282194c7ad0af2) (w 0x1a943eb43858a2a 0x17647a68cfb1112 0x11746f88607051a 0x20fc2ca87f304c2)) (q (w 0x1faa130c3290fde 0x75a130c2610d12 0xe0c2c1883f03fa 0x99c21780030712) (w 0x34dc3f7400384c2 0xb1436586b90006 0x1da430d82b305b2 0x1f0c1c380050712))))))) (q (q (q (q (q (q (w 0x1c0c1928261085e 0x4ac0f184ee8007 0x2340a78182800b 0xc0858d1a8257) (w 0x7f61b58d9c83c7 0x1d42130c6650ac5 0x18f43f242d9946e 0xa3c14886a28653)) (q (w 0x1e345de8df28707 0x3d540f9438780fa 0x3e3c32f438990be 0x30745b385508717) (w 0x3e2217c2351eaa 0x118405040f98902 0x8b60dc822c8143 0x136612782911391))) (q (q (w 0x3c1228ace6506f9 0x9dc0cd84030f92 0x19de0018bf3012e 0xc04a808f0d29) (w 0x26c40258dc2811f 0x2d6c04782790006 0xbdc48f80d505ae 0x395c41c8e6505f6)) (q (w 0x200c40f879d0fa2 0x55470d408f8a2a 0xb5c5ad8b651b86 0x247c3dd82fb01aa) (w 0x207c1338e570a2a 0x399441c87d10f3a 0x4241fb40958006 0x303c0fe84128a2b)))) (q (q (q (w 0x19f61a4834b183a 0xacc28082ab0689 0xaae09f861d0c36 0x131c27089c71021) (w 0x188c31288390cb6 0x15f41df864c8a03 0x18a435446898b2e 0x2a1449346278c4e)) (q (w 0x2f5c14e8e7a8d4b 0xcb235ccafd160a 0x167c153860b19b2 0x1152196cf011322) (w 0x151c221812b1b86 0x2ee2381c0030a96 0x1c663488c391236 0x150c22a83bf1861))) (q (q (w 0x110c541472d8006 0x44c213842b0d32 0x52c3a6c003030a 0x1a942ea4769829e) (w 0x2d9c1b780ce8bab 0x3d24683834b1772 0x1a4c5a782351a46 0x13a42a240cf8c7a)) (q (w 0x62c09c46a589be 0x8c23bfc0f509c6 0x341c70c423186de 0x26e41be47839eaa) (w 0x1ea61358c8c8f13 0x1ddc3f28435066a 0x3b464647ad9372 0x10d415c824503fe))))) (q (q (q (q (w 0x60419983350f12 0x1ddc3f2881f0f3a 0x166a076c0031372 0x1d46bb44358e0e) (w 0x1ec67328e4a8f13 0x9ca3dacbfd01d9 0x1eee00188ff1c26 0x1f923dec5611065)) (q (w 0xd446bc47c39176 0x32401e80c68f97 0x3aa01ec45f092a 0x3262ad85570a4a) (w 0x12563f283591af1 0x235c292c35914a1 0x2b6c18247d78fca 0x1f5e00787d7059a))) (q (q (w 0x3c00581571d49 0x2a473c81828fbf 0x3c56d88d71776 0x1c9e00187268fd7) (w 0x1843178ce90205 0xb241f38cb910e6 0x1f7c29d8a9f13c6 0x1fac393800f15b6)) (q (w 0x20ec3ef881f0f3a 0x14ec01f873b0fae 0x40e08c877e80c3 0x1144393caed1005) (w 0x14ec0b085230ab2 0x1144064872688a3 0x1843e889770a76 0x2e32064c1030e76)))) (q (q (q (w 0x14ec01f44518a7a 0x2832064c0c9007f 0x148e18882f90f96 0x15840c087cb0555) (w 0x200c26f882d0a02 0x148c332883315da 0xaae3e8849502ae 0xdcc5c08b730761)) (q (w 0x6021d8c52b02ae 0x7f4496449591ae 0xec43318a4509c2 0xec629d81570a56) (w 0xaac26384e10f61 0x360c05483b11076 0x1d6c24a818d0e76 0x1f4408189770192))) (q (q (w 0x3267a5806180c2 0x138c29d82bd0ab5 0x3244bb8109031e 0x40c52e873a8207) (w 0x40e03087771006 0x20ec28c8a770a09 0x25dc271853b0212 0x3b433188bc8557)) (q (w 0x30043bb80cd0556 0x326064810300c2 0x1f4476b80cd0f69 0x339a030c0610192) (w 0x1132064c3e51512 0x1bc4076c12b00fe 0x143422a86d91b86 0xc47e41038006)))))) (q (q (q (q (q (w 0xaf6001869a8557 0x1a7a003c003000d 0xc35043b18006 0x146600186d88a03) (w 0x1b7a1c9c0030725 0xc45845238006 0x1a6e00186e08ab3 0x1a5234fc0030d61)) (q (w 0xc34c46958006 0x1a860018b5c8d33 0x301a358c0031695 0xc0e546d98006) (w 0x1b7e001894c8397 0x3642370c00314bd 0xc6cc47278006 0x55600181548eff))) (q (q (w 0x36aa3e5c0031b85 0xc24847d78006 0x1f7e0018ca88923 0x3c120a9c00302a5) (w 0xc77647eb8006 0x1fbe0018ba08fdb 0x23ea3f8c0031df9 0xc15a47f38006)) (q (w 0x1fd60018f4e856b 0x299237bc0030ded 0xc35347f78006 0x936001824c8d4f) (w 0x3e2a2a7c0030a9d 0xc62647fd8006 0x192e001864a9017 0x2d0a410c0031441)))) (q (q (q (w 0xc04048258006 0x20fe001889c8103 0x3e6a15dc0030575 0xc73948438006) (w 0x115600184549097 0x342429c0031df5 0x395c17d40038006 0x1b7a068c7d10152)) (q (w 0x14ec1f3485586ca 0x216629d8f3087cf 0x3c2a42dc53b1ea5 0x1994217485d8a7a) (w 0x218e3318a44885f 0x224a325c56b0c95 0x14f431f48658cc2 0x18fe29f89ae8a7b))) (q (q (w 0x22fa118c1bf0461 0x357463148738a76 0x175633085d490f7 0x1fb2028c00f00a1) (w 0x22162a585490a1e 0xdfa445cb4d09bd 0x3372195c1830656 0x32dc60b488d9ae6)) (q (w 0x97403248939922 0xb0417e40658456 0x209c3f988368457 0x227c594425d8f4a) (w 0x225e34a8558912b 0x1b6244ec0a707e9 0xf9467385bf0492 0x22860f48c8a913f))))) (q (q (q (q (w 0x2ce2451c1c71901 0x113a452c1e90546 0xc7c34e48a982a2 0x2d5c1bf838106ca) (w 0xae01588669163 0x1e940c0831d1041 0x28641aa875f104e 0xd9435081b09167)) (q (w 0x1d2c3f48181063a 0xb6c45987dd0f0a 0xa3400b837f0702 0x219c08d81090512) (w 0xae0f3802b10be 0xae0158661148d 0x1eb208dc12307e9 0x1f2c34e42db97fa))) (q (q (w 0x207c3f2835307eb 0xdc37547ad8f3a 0x62409c813d01ea 0x15841aa80fe806f) (w 0x247c50c837f0702 0x3d63ce881f1066 0x125209ec10f0929 0x11c529485f8a2a)) (q (w 0xccc48b887506aa 0x22ce185830f057e 0x21d41108f510569 0x20b407a88b5922e) (w 0x22fe419879d103e 0x1a9440188b50fe9 0x20cc3ce881f117e 0xd541be48b58ac6)))) (q (q (q (w 0x44c09e875b116a 0x22d63f288d7092a 0x1cea3e1c8d70f85 0x13a4022807f006e) (w 0x60c0c081090f96 0x1e7434e88d70f3a 0x1d6a461c9b9103e 0x271a461c8c3027a)) (q (w 0x53c00148c78fda 0x221c2a3854b0032 0x134c087812d0302 0x1a5437780ec8007) (w 0x143428784550d3e 0x3b634a869c8033 0x1872096c2bb15d5 0xc2c17b80790af6))) (q (q (w 0x3e3c4f442bb856e 0x263456c469f9eee 0x161c45c46ef8b3e 0x3e3c53745878e32) (w 0x34aa470cf77119f 0x168e34885a30aca 0x1a44129825b0695 0x16346f2856284a7)) (q (w 0x29bc2588f8f0b22 0x3a6a2c8c59f0d22 0x238e1c08407134a 0x4ac4de87cb08a9) (w 0x239628887a5104e 0x9c43b58e270691 0x23c6531864e84e3 0x31ec6bd84e70071))))))))) (q (q (q (q (q (q (q (q (w 0x18e457282711db2 0x352445389a305d6 0x218c22b828d0542 0x3ae41b98ab90a16) (w 0x1fe4289876b0d22 0x118a01cc53f0a76 0x2bbc54986391b16 0xe4138cc110426)) (q (w 0x1dac1b98b810bb2 0x142c75c851308ae 0x14fc2b187f90d22 0x1a4413840398a76) (w 0x176422b853f0ac6 0x3b6434042719702 0xa846a488a715ca 0x14fc3488271051a))) (q (q (w 0x9341bf427188ae 0x5142a3854906fa 0x9c41a883730ed6 0x14fc3fc878b0ff6) (w 0x1402126c0390a76 0x6c23f869b07d2 0x6042828dc70a0e 0x1d1a138c14514b6)) (q (w 0x3dcc01285950c96 0xf6454987ff0ac2 0x132421e82710ed6 0x20142a38549099e) (w 0x14fc3fc878b0ff6 0x13dc15744578a76 0x158c3fc824d08ae 0xe429f88010a76)))) (q (q (q (w 0x19bc3158024849b 0x183430785d90b2a 0x1a6c23d85b8804b 0x3dd432d8a170c46) (w 0x94146837f0702 0x10f426383c31ee6 0x1ffc2b089ed0a8e 0x1fe43c587fb0b22)) (q (w 0x93440380391002 0x101a012c53f0a76 0x3a145148d491eae 0x32ac2ec89fb1572) (w 0x23d426e843d06a2 0x9440289ed1d5a 0x1a4401c824d100e 0x9629d853f0ff2))) (q (q (w 0x11ec5b9813f0a09 0x16dc6f4849106a2 0x188c32d8e7e8073 0x271c26383c30072) (w 0x1fec4038eb913da 0x159479b867a8073 0x174c11a89210bc6 0x9401c824d8d22)) (q (w 0x9629d853f0ff2 0x2dc4146859111c5 0x1f1448b8213050e 0x21d403e8cc31776) (w 0x943ec884d0212 0x11fc37640398a7e 0x3ae44d585050092 0x159227bc78b100e))))) (q (q (q (q (w 0x6c27b85d50072 0x16dc43a884d1b8e 0x330c3ec853b0ff2 0x18e201cc53f004a) (w 0x187227bc37507b2 0x229c311830512f6 0x139415745918d16 0x15842c8850b08ae)) (q (w 0xdd427b8a930ffe 0x20042b186911a92 0x1fec3fb876b0072 0x4243c5853b0ff2) (w 0x14fc01287d9109a 0xa1c4ee87c488af 0x225a2c8c2a11a8a 0xf0c1f4847b08fe))) (q (q (w 0x27b44e389ab0a0a 0x1e2c3fd88071d72 0xa746e5464b9b8e 0x6c2c8864b08ae) (w 0x21343b5807d0212 0x1fec34887f710ea 0x1f6429d87f90f16 0xe440080251986)) (q (w 0x9629f88030a7e 0x6c201cc31105f5 0x29445b18355192e 0x22c08587c50762) (w 0x21d44268d5b0122 0x1f64661878b0ff6 0x94013874f0152 0x1b222bc53f0a76)))) (q (q (q (w 0x9405484571746 0xa3447088028b23 0xe3a2c8c5910a7e 0x1b476b81ed03ca) (w 0x200a1c7c4570a7e 0x64c29f8069054a 0x1a629d8025004e 0x12ac63084b30cb5)) (q (w 0x7b40f2878d00d2 0x1f422b806d1dae 0x2a429f859117e2 0x214a034c38f004a) (w 0x22c2a381811b8e 0x345c28981450122 0x64e3c587fb0ed6 0xeec31985f31005))) (q (q (w 0x79622a837310c6 0x231c2a388070a16 0x42c0f188530d2a 0x1e2c3fd81811b8e) (w 0x142c0f28eb883db 0x124440341e58ff6 0x140c15786130ac2 0xea41fe880313ea)) (q (w 0x131c26584d10fda 0x1b9c44281e50a8e 0x1a8434a85010e0a 0x24404581ed0296) (w 0x796321878b0ff6 0x183c71b85ab1a91 0x2bdc442843d0c1a 0x4fc0a785011006)))))) (q (q (q (q (q (w 0x60c086810b051a 0x64c0f281850fd6 0x1fec34880690ffe 0x115c013874f0f16) (w 0x14fc3fc80250152 0x142c2a940698a76 0x2b2c1908b2f0327 0x1a4403488051d5a)) (q (w 0x94013874f0ff2 0x2822034c53f0a76 0x61418882fb04da 0x1d3c03487c5021e) (w 0x14fc01280a9004e 0x140440540258a76 0x43408587810f92 0x1a60958bf31c5e))) (q (q (w 0x604049814b0a01 0x1f2440581e3030a 0xc440f2c12b0f02 0xbec0e3871083db) (w 0x1a40f280a9021e 0x12cc777406983da 0xffc2a441e5992a 0x1a520f6c43f084e)) (q (w 0x6140c080930296 0x1e821c7c12b03c6 0xe3c0cf81a114da 0x131c77c880b0ab2) (w 0xeee26884cb09a6 0x61442680931049 0x269414c43fd8256 0xe0436281511c1e)))) (q (q (q (w 0x4340948695104a 0x187430d847f07fa 0x6b40d581af0f26 0xbbc1dd856f0ad2) (w 0x108c2be43bb8256 0xcb427e88170306 0x207c399861b1046 0x15ac2b48e1f104e)) (q (w 0xcb621e850b0ade 0x1e743918927096d 0x15641c78ee70f4a 0x10f4221832d1016) (w 0x152c7c4850b0a1a 0x3be41dd89c70a8e 0x2a4a034c02500d2 0x1a4449384f70ac6))) (q (q (w 0xa9e15388c0865b 0x182a1c7cbd519a9 0x3c0469e8cdd1416 0xd9a1ddc9910b3e) (w 0xa40c14145828a 0x14dc26d8a6e8053 0xdf21fec3bb06cf 0x108e162831905ae)) (q (w 0x7a45dd806d03c9 0x115e29d802703cb 0x1d6c69e859f1b51 0x12ae03484570cd2) (w 0x337450e8e550b91 0x23846228603060e 0x1d6c1dd8d3d0b3e 0x1a44255875f071e))))) (q (q (q (q (w 0x35021c7c06908ae 0x4fc3a58df915ee 0xa41af84850e82 0x1c7c3ad8afd028a) (w 0x36ec22184c70dee 0x190c28889ed138e 0xeee77c87430ea6 0x115e04983a70855)) (q (w 0x32409b87090d2a 0x17543ac83e50ac2 0x1d7c09587430eb6 0x1d5c77c83bb0957) (w 0x278c11743bb8aca 0x223c274887f0982 0xeec013811f10d2 0x9429d853f071e))) (q (q (w 0x2f8c7bc438f80d2 0x11141438da31ac2 0x10405980bb0312 0xe5c24e81390276) (w 0x278c31084831d3a 0xb42059c86908f2 0x234c1728e9d0a3e 0xee41cb8b7d01c6)) (q (w 0x21a415980b30982 0x14ec013853f19f2 0x9a059ce4d023e 0x2ce059853b0cae) (w 0x183c04d886f0dd5 0xa6c06380cb1ad6 0x23ac4e9818900e6 0x142c01386911456)))) (q (q (q (w 0x1cc2e4830680e7 0x6240294073925a 0xb9458688eb13a6 0x261418282c705c6) (w 0x10f4223850b00e6 0x2eec2d9854b0a8e 0x393405984c709ce 0x14ec3488027023e)) (q (w 0x12aa029c38f004a 0x1ce3ab8565138e 0x176421e8c2112b9 0x144426e89ed1716) (w 0x3be43ad84ab0cd2 0x2ce3ab85650eba 0x30fc1968f651a81 0x376c285875f0e82))) (q (q (w 0x1d6c348854913da 0x14fc012838f0166 0x314205dc05300d2 0x2ec223871f0546) (w 0x9429f80b30eb6 0x2ce034838f00a6 0x183471b8e611a81 0x2bdc71a843d0c1e)) (q (w 0x1d0409f874b0eb6 0x26c4707828d0212 0x25c3f58bf3184e 0x1d4c3a180b30152) (w 0x14e034802500a6 0x165417b81f9107d 0xa341a4860f0566 0xc4c680891f06a2))))))) (q (q (q (q (q (q (w 0x18ac33740b3887a 0x176425586f70a86 0x18342b2875700e6 0x10f477c87531322) (w 0x1ce3ae875b0886 0xa3415186770151 0x5443a580b300e6 0x3be43a18753027e)) (q (w 0x111c38f875b0e92 0x60c081802880e7 0x1cc065c1810177 0x3be43a187530886) (w 0x5ec32f40738e92 0x1d643ae8af9160a 0x1f42ac872d137a 0x26c40c187cb0152))) (q (q (w 0x3be43a187530302 0x131c246850b0256 0x1152081c5130e82 0x109c00f83bf0d2a) (w 0xb460a584ff084a 0x15242a5875f0206 0x1d0c095807313da 0x1ce34887490ea6)) (q (w 0x5ea081c12b05a1 0x223c4558c9f112a 0x1524081802485a3 0x1a4416842e38a96) (w 0x14ec013807d1cd2 0x4e40c488ea85a3 0x22ac0bd82eb160a 0xcb629d8027111e)))) (q (q (q (w 0x2c940e28a0f0b01 0xefc1e4842509f6 0x27b422a872d137a 0x140434a86fd0e2e) (w 0x60c0898111011a 0x123401282e30302 0xf420e2c54b0a92 0x2fac3468213046a)) (q (w 0xb8e285869115e6 0x187a08ac6990229 0x35423f8333124a 0x24c17187c1022a) (w 0x40c3ea81810306 0x1a440e289ed0256 0x1a40298073004e 0x152c29d853f004a))) (q (q (w 0x1e82081c5490a16 0x187432486231156 0x66c0d0878105ee 0x93440d41a1833e) (w 0x1aa441385bf0fba 0x18744f684fb057e 0x6bc1c687c90c36 0x15b41c881ad0356)) (q (w 0x684081856f0ad2 0x9c2a4854b091a 0x94034805300e6 0x452081c53b0a7e) (w 0x4ac43a884d0126 0x1f543118b868343 0x5b471e8b051156 0x1f4430685d90c1e))))) (q (q (q (q (w 0x307c27b8b6a8357 0x84c3b28fa11a5a 0x36043e782ad0f6e 0x6ac3e98d3b0faa) (w 0x18342ec860f0d22 0x1a403980270546 0x111c394853b0a7e 0x9408187d1087a)) (q (w 0x2abc0bf41ab80a6 0x6fc12c826315ce 0x1ca4151860d0356 0x1cc01386910fa2) (w 0x14ec29f806900a6 0x940818447087a 0x34ec2e98c888357 0x1f9c3f287691b96))) (q (q (w 0x21d40c18a670f0a 0x2b9c7bd8aaf0af2 0x6e412c826304be 0x17640138691037e) (w 0x7164608462835b 0x71415182a117ad 0x92c11a87ac838b 0x340448f87111ed6)) (q (w 0x2e5c0f08e650426 0x8e431781f7053e 0x10f401381c51072 0x1b1435b82ba838b) (w 0x1b1c14c883f0c4e 0x3994680891f0496 0x207c3ce862f03ee 0x93601382671072)))) (q (q (q (w 0x1de43b0876f0165 0x77c0d281350ece 0xa84307820f0d22 0x168c39540b3887a) (w 0x60c09f80b31eda 0x4241098a5b10ea 0x2da45ca807d00b6 0x10f4150860f02f6)) (q (w 0x2f5a02dc447087e 0x93402d84630546 0x10fc2218027038a 0x6b42ec812b088e) (w 0x120c072813a80b7 0x4d61cb84c10167 0x4d408e8d511af5 0x16cc47483cf07ba))) (q (q (w 0x9c15181bb005a 0x6240ba411d8a76 0x4640c28d5f00fa 0x14c03980270212) (w 0x40c21e802500d2 0x5d209ac53b0a7e 0x26e0c481b70136 0x21d449f8d3b0fcd)) (q (w 0x17424084c082eb 0x90465b807518f2 0x1f45578b85018e 0x13dc04d800f02ea) (w 0x307c2ec86910312 0x10f4307811d16de 0x6ac08181ad00b6 0x14c03980270546)))))) (q (q (q (q (q (w 0x14ec29f802500d2 0x245c616409b826a 0x108455785070426 0x26c0bacd6114ce) (w 0x6ac08180270546 0x14ec012806900e6 0x1dd204dc0530a7e 0x1d3409f83e503fa)) (q (w 0x3b9c0958a5b0306 0x3e642ac417b819a 0x3ce441a881b0032 0x24c55786950426) (w 0x3b9c0db80cd02f6 0x2dbc04d85871b4a 0xa8c307811d0af2 0x110c21e80270d22))) (q (q (w 0x16c2ec812b087e 0x1a403981030356 0x14fc29d802500a6 0x13dc54987368137) (w 0x1edc2df87210ac2 0x178c743856307ca 0x26c39e8d3b0e7e 0x16c2ec84470d22)) (q (w 0x1a403981030356 0x14fc29d802500a6 0x12e425881388137 0x1ddc0fa818901fa) (w 0x20cc2fc87b7072a 0x6ac02d81ad0ac6 0x8e4029806900e6 0x94081853b0a7e)))) (q (q (q (w 0x2ec24a411d8136 0x9c34880cf11ae 0x1cc0d5843f0886 0x14fc11c805300d2) (w 0x26c3ce881f0a76 0x2ee08e80250206 0x207c3bb886b0289 0x13242ac40cf8f3a)) (q (w 0x2fdc08ec7cb0e06 0x340448f824b0d8e 0x1e7406780bb105a 0xb4c04d8839103e) (w 0x1cc013826700b6 0x10fc221806900a6 0x940958103088e 0x16e29d853f0356))) (q (q (w 0x1a6a04dc12b0239 0x52c28080191f32 0x26c0c281810126 0x110c41c881f0f3a) (w 0x3ca200cc12b087e 0x64306828d0546 0x14c039802700b6 0x40c223843d00d2)) (q (w 0x14ec29f81ab004a 0x1cac48887208033 0xd7c46680291156 0x1ae45eb89d30e7e) (w 0xa7415187330e46 0x110c21e8027051a 0x13a457e8103088e 0x1a402980730032))))) (q (q (q (q (w 0x16e29f853b004a 0x17647b685e500ad 0x4d441481748177 0x22ac31b80bb05d6) (w 0x84c2748afd0c82 0x1cc01389911f42 0x183c2d4806900a6 0x10f402d860d0032)) (q (w 0x111c29d853f0356 0x19ba05dc0250206 0x2ec38c88370dea 0x3ce458288ab0c46) (w 0x15947d082130c82 0x183430789910bb2 0x10f40138afd00b6 0x1cc00c84e90206))) (q (q (w 0x14ec012806900a6 0x110c065405b8a7e 0x42401b40bb887e 0x235c5dc82d1030a) (w 0x1e7406780bb027e 0x13a402d8239103e 0x1cc01386910032 0x40c221806900a6)) (q (w 0x14ec29f81ab004a 0x245c1098aae8033 0x7e436340378306 0x247c43c835306aa) (w 0xa343fa40539a02 0x544404878f006e 0x14ec1518810806f 0x84c368405b8032)))) (q (q (q (w 0x2134557810900d3 0xdc3e3815110ea 0xde29d8019004a 0xdc02d8aa30e61) (w 0x14ec00c80250fb6 0x943ed815118a6 0x234201bc53b0032 0xb8440a861d0baa)) (q (w 0x108c18c837d06c6 0x43435086cd16ca 0x1d441fe8565030a 0xa4c01388110e62) (w 0x20243c7853f04ce 0x52c1778037064a 0x355a02dc53b0032 0x2a433f855f1826))) (q (q (w 0x235457b869100b6 0x60c09f80190a76 0x8a4236405b806e 0x6e42a640739aae) (w 0x32e57b869100e6 0x187413c857b03b5 0x108c31482130c9e 0x1aec3668b650696)) (q (w 0x4341be86a106a2 0x9c14887510642 0x61408480cb0152 0x23540a5805b1026) (w 0x1e3c3488183027e 0xbbc01b83251012 0x1faa02dc53b0032 0x6429d88090f1e)))))))) (q (q (q (q (q (q (w 0x33e49e88128197 0x32c054867f00e5 0x1a4409f88d515ee 0x16c29d8019006e) (w 0x23442e2405b8306 0xa2440781e907ca 0x2abc0548213046a 0x9402d807d012e)) (q (w 0x16e01b853b0032 0x24cc4568a871021 0x3e44788850b05ee 0x84c4078f390bb2) (w 0x7f446a40738f8e 0x1e446ab8073027e 0x17144688b6f03c2 0x8cc0e3880f07ca))) (q (q (w 0x2f2439882130452 0x1f40438aaf0512 0x3cec33e40738d22 0x1a440f081eb0abe) (w 0x164c1f28c348197 0x22e42b1880f0207 0x234444f40cb8196 0x32c2b28719101e)) (q (w 0x44c088876d027e 0x1cc0c28a5b0306 0x1f1c09583250152 0x38bc013875080e7) (w 0x16c3e3807304ce 0x64012853b0a7e 0x35f43f54027806e 0x20243c7853f0152)))) (q (q (q (w 0x9c146853b0032 0x2f6c46f880e80b7 0xdfc2d083511a26 0x7740f3827b0f22) (w 0x7940368565101a 0x1a4418e83191dae 0xa3401b83251012 0x4ac02d8267004e)) (q (w 0xe0429d8019004a 0xa340678027051a 0x1ce29d8019004e 0xa6c1298ec90e61) (w 0x1cc3a8811f0a9a 0xdc00c80250a76 0x3e42039c05b004e 0x2e7c19688ab1dea))) (q (q (w 0x185c48f83811026 0x1f408487310536 0x940c18181134a 0x16c013828d006e) (w 0x14fc00c80730f8e 0xb9c2ba40258a76 0xd2c1a488ab041a 0xdfc4098351111e)) (q (w 0x1a44012813f123e 0x1f1c013828d006e 0x9629d801900e6 0x1f1c0128a090ea1) (w 0x64013828d00e6 0x2bc3a840198a76 0x9e00c8472804b 0x2c1201bc6990dc9))))) (q (q (q (q (w 0x138c2ab405b89d2 0x32e26384de80e7 0x30c063820b0085 0x31e24c80568187) (w 0x104420a81730905 0x1312067c8f90736 0xa0c054411d8032 0x51605180a8826b)) (q (w 0x5ce31283590ce1 0x2a20bac6a30d35 0xa8c054417b9032 0x5de1dc8176834b) (w 0x6ae1ac85110881 0x640c08ac10a09 0x213477c809a835b 0x71604986b08373))) (q (q (w 0x7762a589970ca5 0x5425d83a3125d 0x148c29640158032 0x198c3f1850f1786) (w 0x18a431288370d16 0x133c40d87990c46 0x148a0efc50b0992 0x187a0f2c1b10a1e)) (q (w 0x79415b82f91582 0x1e640ef864f0402 0x132426784c71036 0x77e12583510032) (w 0x193c2ca860f1065 0x127a0f2c43d051a 0x1a2c2f68a93018e 0x15fc3318d291056)))) (q (q (q (w 0x2f0c30a81090fc6 0x642b1887905f6 0x189441b86450c46 0x74426f882a818f) (w 0x112421f86c71002 0x20cc06381f9107e 0x15240f286450c52 0xdf41a8824b03be)) (q (w 0xbbc40d87991122 0x3202063c4c70c86 0x17120efc01d003e 0x2d920f2c04b009a) (w 0x7fc0b341f58d42 0x7f611480a882cf 0x2a2105c3990151 0x64c2a3420d9bee))) (q (q (w 0x83e1d18f0e8327 0x2a2114c6e30151 0x10bc054424d9c86 0x9660f2818284a7) (w 0x1aea12fc5350151 0x6520ecc1d90762 0x1a5437f4195853a 0xa6658383288507)) (q (w 0x1e214dc3b116c9 0x16a429840798c62 0xab670f88228543 0x1e043e087f70ec9) (w 0x108428342bb8f92 0x14c3bc42d18a92 0x144c15f87610ede 0x4cc15d82d1185a)))))) (q (q (w 0x4240c189a51776 0x35844d881810152 0x111c452872a8577 0x5443f18c31087a) (w 0x2bec2b1820f10a2 0x393c6aa420f8032 0x1f9c1078cc70a22 0x385442881e902a2)) (q (w 0x13240498896841f 0xa3404d81dd030a 0x334c3f38381137a 0x3a7c77c87dd0f0a) (w 0x4ac42881510296 0x5c7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,36573695829037228316966937),(2,9187320822454533054599),(3,1805962143481282566),(6,1139547611097399503),(8,98967590600843),(9,98967590600851),(10,9187451440036456488998),(12,223),(18,10201333784),(19,1171591),(20,3689763189343169822746),(21,1058469619772547207),(22,8486322025807343861928),(24,8302034751047790559389),(25,139104395567159),(27,1472695771055865862),(28,30239120105494),(29,74962256289212361784475745),(30,68009715026031669142495374),(31,15100780689),(39,247610677356250354299502420008),(40,66497856892332171687223435),(41,299611714829515918423066165264),(42,16846266539),(43,14228750536),(44,139103322218696),(45,139104932503705),(46,14564294809),(47,66497856892333821558620298),(48,16107970707),(49,1013423729303707798),(50,61057284826165919385501835),(52,824252750119788570),(53,8191291231262745960587),(54,136901748514982),(56,1062978719843836079),(57,1013431976714305689),(60,16949685325883951595234815622439567394),(64,1751932692922023953),(65,74961887160650264221007992),(68,1139543210769096880),(71,9150666050928169631791),(74,1117024664419745839),(76,8486502173637977514081),(77,2454419179369075250884158616256535),(79,9335183041708808675494),(80,132505043869831),(84,1425454),(86,12281413691),(87,15100739608),(88,74961887318280648151580769),(89,7969948318972274458760),(91,19940509272580542673949471754703650850),(92,68725651243067),(93,30226724523551033238241306),(94,932341891634405515),(95,9335174021313803460781),(96,138554572505136),(97,515043508537341656271311437958),(98,481917599413035034),(99,70726625036956537220169783),(100,13429788190844796919884),(101,15503843417),(103,64080853906939484491194521),(104,8855473083362115518486),(112,116005658026043),(117,123709286916303),(118,247603725516224686323537100806),(122,8855491054322198175792),(124,7859114700806605160595),(127,2515315927595765269110981363335202),(129,8523413666836244979726),(131,927843788289073174),(138,16321753051493542756696070),(139,1135043453592666141),(141,113811735560327),(142,14094483606),(147,97318390079534),(149,647179),(150,2515283741154743727621145616498722),(151,16980385979),(152,128653330300942),(153,9150593969143265067104),(154,792727004046802990),(155,606227),(158,131953878032409),(162,113809185431598),(163,3959873565),(169,1823990286959992838),(170,1823983689890152463),(174,1116994972370288697),(175,999911280751091847),(176,15101272268),(178,114904267309070),(179,31339235852329),(180,1116995523670302840),(181,123707273224246),(182,14564114486),(183,4462655061344409536269463927890072),(185,68727597793339),(186,247613398103517349159771635746),(187,569519219192729926042830160006),(189,1085460978416574510),(191,102266795638798),(195,9187564045425740325081),(201,9335178467730839502904),(202,8892366574258851537069),(204,75264155675692297979297873),(208,2914851305713219862546),(209,91819019944070),(210,132503030603822),(211,98416089710726),(212,124804368777350),(213,68725986779162),(214,14496268314),(216,14905419600110310195234),(217,74962256293718157952106630),(218,95117554827398),(219,99515601338502),(220,299611716231576566511549472802),(222,8707705472140105195665),(224,12282355847),(225,109408588259375),(226,15089792469102850433039),(229,255045873156951779398740230154),(235,10846928735012546469894),(236,252553672137058329290067755014),(237,10847144912192706764806),(238,8892123343589384847416),(239,58830784421895),(241,1841990940970115082),(242,58830448975883),(246,53331616178190),(247,1008908581582078010),(248,1035923583082487942),(249,1035927981128999046),(250,30225064172451617707352070),(254,102815948431406),(257,1135043460572577885),(259,9150517408498885935224),(261,8892172917275247042606),(262,1121523314097201198),(263,614091105789585068394949238863),(264,1085496717980688557),(266,960671695807917995167299452962),(273,10994520702001000833034),(274,10994736874783114616842),(275,10994736881380184383498),(276,9150666051479267237934),(277,30239120080915),(278,8671005642625155195053),(279,16711835794),(280,1058448728984494237),(284,1080987069696835665),(285,76473708761182573218447534),(286,138555110105293),(287,139103321661585),(288,1053944578930204810),(294,1126002722588786734),(297,1058448727105191982),(298,119305132736616),(299,113813011087502),(300,58830448869387),(302,5111746613537520787886677678047250),(303,1121528812326428718),(304,16846184635),(306,927841582756315183),(312,264949395131644472207471820829),(321,1625818158386462726),(322,8634112156669644849190),(325,132506252378321),(332,1080964527628091471),(333,247603725700723652258024210438),(336,9187564044325758935197),(339,1085494517749325969),(340,100608535552014),(341,264949393471234821048244518918),(342,16643825752),(343,1139547611097399374),(346,2028387053914156230609478617219078),(349,9150625515231646023759),(350,1787947744971800582),(354,11289668611578937106450),(356,12282405011),(359,100067639189650),(360,436899746691629071),(364,1008889885857603610),(365,131953878859823),(366,127008694198414),(369,74962293155659120162496539),(384,8634008573885799587975),(395,136904298930380),(401,118479157797546218477649944),(405,32438814629902),(407,960671695807917995166426939415),(411,1135030261064007696),(422,1139543212647456823),(429,32439150026778),(430,563013732276854829),(435,1121528813870260369),(436,2515266397298923014271456770277404),(440,123709622419609),(449,15089887040847741313058),(450,8671010169867034296527),(451,927821796849270799),(452,71032878246906568029356166),(453,16712007884),(457,1805998431794724936),(462,75566756119536571267162321),(463,1139543212648243404),(464,8892344075504718610592),(468,1468216364308684806),(469,1468229558448218118),(471,8892330556458223648903),(472,1823976541990764550),(475,127008761045127),(482,127008425763018),(483,1837534625711849512),(485,8486502191785020367054),(486,8191349783555661750414),(489,136903761952921),(490,9187564045425740357849),(491,70729023460508926341406892),(492,139103053611165),(493,999912930488664206),(496,247613398214211335395356065798),(499,136904298872982),(501,1116992773615460380),(504,1139543211977072800),(506,247604632505755320172889169930),(507,127007485771918),(513,30239791308823),(515,1117005969499996217),(517,1139513522277163178),(518,8191349778607792300230),(519,72846304027456941967409305),(521,98968060395688),(524,72846082666534654858330288),(526,119311173279886),(529,11289668611578869784594),(532,9335174030107010637969),(534,132505379938511),(538,1837526379173314600),(549,121510599155912),(551,1135020368277659674),(552,1013430876330262673),(555,56630151036935),(556,614091105900306089425726202024),(557,121510196502728),(562,4543804506497413293108400376414352),(563,842273747646120104),(565,9187491980680044454033),(568,74962293209700666021634215),(571,842273747176317063),(574,927841588460568591),(581,13724936103170975105074),(583,1139514620849135674),(584,309520072581274047143182213192),(585,8389435484),(586,16107651094),(592,1013431976445845649),(593,71333560143779537324466315),(594,1085468127255675049),(595,131956428472400),(596,9335174027361385939125),(599,1013431976714248337),(606,4503209977636230425253699359350927),(619,7969808679346547925142),(620,37480722140563735369343010),(622,68727597793372),(623,15503917263),(629,927827290380279867),(630,1139539913442271385),(631,98967590625448),(632,76473708761179823164465352),(633,69521204404999725419536534),(640,1841990940500246534),(650,127007485706263),(652,1787984033285242952),(658,100613703032858),(659,9335178537559492665549),(660,1085497268072366281),(664,123709890822301),(665,8892389088408227872910),(667,132505379938449),(670,1013430876934668495),(674,1117024664487215311),(679,15053106169082507100239),(680,810744151738220686),(684,1747451636638908488),(686,9335137998014946705584),(687,6973711529761297465501),(689,1917155),(690,1884387),(691,131953543487632),(696,1085491220153868441),(697,9335137995815923720368),(699,116562259992721),(706,8634085146072768577628),(711,9335174030111171772494),(717,1621353597059530792),(718,14905446625006609326090),(723,9187491980682728808593),(727,1139547611097325772),(728,1080992019110232232),(729,1117020816129196200),(730,9150666051479267508390),(732,563013732277125202),(739,136904701649103),(740,98967590600871),(741,72844680538322124993282214),(742,1139547610023600335),(744,9298240006267967332527),(746,1139543212648317134),(751,1639370194860736556),(752,1639378441399271468),(755,66497856833785376934101137),(762,2028471242300489109506482273075206),(763,136904768757964),(765,1085466478256726191),(766,8523413689381267292328),(768,9335137998015416565948),(770,5030609578316264205775183522627726),(773,9187564043223227007144),(791,131953476337832),(796,76473782548150619974631605),(797,138555110105300),(798,131953946189999),(799,8892371099300633428145),(800,130304208887976),(808,74962293209700666021634190),(814,1085491219147202705),(821,626470204061668936626499461265),(826,1085491220020060364),(827,100060860121135),(828,1008906382290452540),(833,1744969739),(835,79724190720046),(836,544999333499256905),(842,1751918947952836614),(843,136905372786895),(845,1837523629186318408),(846,14315123789751604543522),(847,1121530463808970928),(848,222653386547206),(849,15089887040847405711394),(850,1080990919330226329),(851,193132550029904561722414415878),(852,72538648572195291275821096),(853,14499591230488700059682),(854,32947139636544433371283490),(855,14794739135668052885538),(857,32947139636544433706827810),(858,16980361403),(859,3186983),(862,3186987),(865,3350827),(867,247603725700719154157431570448),(868,3186995),(871,3350835),(873,2515266397298923009767857142906908),(874,1035908187906162790),(875,1135020368278454396),(876,17531121683048928624328710),(877,3285329),(878,3285353),(879,299613227610234533879222730786),(880,4021867635813772754988),(884,15101190345),(885,131951194357894),(887,1135044011470151856),(889,1116972981198831736),(890,1135035756072149085),(891,36271464338120168576712728),(892,2213875032013178019887),(893,1053922586415644778),(897,30226724555076230629834775),(901,4612163454967430438958),(904,96218407960598),(906,76473782548158868392476879),(909,1013423729370775712),(910,1117005966950203407),(914,623996742093032377856596467912),(915,14942425704640249831496),(918,117269752556264099083395151),(922,72846082666500015677177872),(930,1085494518890561743),(938,1121465032866734139),(945,9335137990867584409801),(952,8892389111500119351435),(958,100067437764751),(959,15053106169082507141192),(961,8670897558982810214547),(963,837749804301860922),(964,61964384938171274156474513),(968,1008886590141939808),(971,623996742093032377856596476104),(973,136904701657289),(975,544999333566062641),(977,1080957378722119729),(979,1135006073687965820),(980,265739319204208669),(981,58827831918639),(983,927820691297132582),(984,1135043461646827608),(985,8744756604418706219206),(986,131953878859794),(987,58830382293021),(988,136904030486741),(989,2170465433432160323809056613744658),(990,131957099651171),(991,1121528813870399686),(993,131953878073399),(997,1751930493898776586),(1003,1751932692922064902),(1007,450413292205391901),(1013,450386354170511374),(1014,15052993577442018426905),(1015,307042076919304344603996602374),(1016,170157800778008369019537714943777166180358),(1017,2170465433734650055646644197867538),(1018,3689704631551756992546),(1019,450413293010698269),(1022,54978735783953),(1029,1837523630058758169),(1038,614091105900292574227858055366),(1040,247605841136409011925196939270),(1042,143617366974359995321851920390),(1056,6980165667),(1057,309521583517174119696590716945),(1058,1085462629361762350),(1059,58827831894033),(1060,544750442739634438176733528204),(1061,309515236545922659105659748386),(1062,483350),(1063,8670969627573977489550),(1064,123157785346075),(1065,2028481147634191950828891317288966),(1066,2535600813684069037527286237528098),(1067,118761216139399),(1068,1139534415279661201),(1069,1139534414742790297),(1070,1085491219147350155),(1071,1080990918054985870),(1072,463901001410535466),(1073,1139544860908806301),(1074,1139543212648317130),(1075,100617059221639),(1076,100617059246215),(1078,131951864815675),(1080,12282380311),(1081,1139547611097473240),(1082,483342),(1083,481917598943272974),(1084,66524144877606),(1085,8633913992795529773191),(1086,132506722082992),(1088,1040455770481967273),(1089,6715177851611529822225),(1091,3691192334),(1092,1139543212648366288),(1093,127007485771922),(1094,1121523863920238773),(1095,16712007833),(1096,1117021362663014448),(1097,5111763977948659571476252773941387),(1100,8633913981795178242106),(1101,1134987379708313724),(1102,113811198754951),(1103,264948790004498734957665009670),(1104,9187564043223428407471),(1105,91816402411590),(1108,1135020368277757999),(1109,16712106137),(1110,1117015865104793657),(1111,614054529363309102598229131288),(1112,14315236417679198126114),(1113,32040223834346132827652122),(1114,1080992565912076343),(1115,824241204979908742),(1117,32989308706842),(1118,16779059407),(1119,594281949503198004282231308294),(1120,1085494517749383337),(1121,616566681975759799887528820776),(1122,481942341645951023),(1124,1040432130981970062),(1125,138550948626493),(1126,8389001245),(1127,136905372786892),(1128,1053968771675086944),(1130,123155772080155),(1131,16107651099),(1132,932347939015483531),(1133,999917878827737235),(1134,122060086124691),(1135,58830784946218),(1138,76166791184687772165660695),(1139,9298212968724331462710),(1140,132505715417264),(1141,138553498763357),(1142,1085496714558021798),(1143,623994324020014200917109104779),(1144,2454458794961231313071221856632866),(1145,8634076139426088599690),(1146,68727597662268),(1148,14228807835),(1152,1117021357562339383),(1153,68727597580338),(1154,61057211016662830317445259),(1156,32439351566358),(1158,136351656902713),(1159,9150639005139001606187),(1161,1053944577050624047),(1163,32439284351002),(1164,463924642386993199),(1165,1126029114626760843),(1166,1126029114626662539),(1167,8120623152),(1168,1139543212648317098),(1169,66528238936120),(1173,544993285849686098),(1176,1080992565912002603),(1177,1139548160517701813),(1178,103915594293390),(1179,96218677321870),(1181,76171219020329538498928782),(1183,138550948364302),(1185,1135020363916157006),(1186,1085491220020134095),(1187,131951059410991),(1191,8486502188486216564870),(1192,132506990280785),(1194,122059884912775),(1198,9150670557827942711496),(1202,13893034119),(1207,9261301471677974692040),(1209,14564352146),(1210,138001998069906),(1211,123705259122711),(1214,824256599149478032),(1216,819734300642893839),(1219,68727597629496),(1220,68725986967626),(1224,1121528813870252208),(1225,6174621755),(1228,69521019991610430659412102),(1230,9298244509318241820880),(1234,5301813265),(1235,3959660566),(1236,127007687565462),(1238,138554908549300),(1240,5301985306),(1241,75566497648920365718945964),(1242,9335178530411660304589),(1244,131953878859837),(1245,1085494518957400233),(1246,66526963687497),(1247,1035925232752582790),(1248,1130540408151400601),(1249,138555177107636),(1251,8389402712),(1252,37480722140563735033741346),(1253,122060287934662),(1254,14026547292),(1256,999913480378728583),(1258,8486502191785020342472),(1259,16712106209),(1260,136904298954960),(1263,1067476821644869837),(1264,136903694917843),(1266,136904701575337),(1269,113262180294678),(1270,8389402704),(1272,72543851211626049359200400),(1274,108807751447820059793752134),(1275,9187514500330804592840),(1276,43985767317521),(1278,544992186337779753),(1281,1121528814205984976),(1283,999917869901406225),(1284,3691380761),(1288,1053969320358043852),(1289,8634076139976448901318),(1290,1053969321230467279),(1291,15089999657227509891106),(1292,8389091376),(1293,68726658031645),(1295,8892344075504718160017),(1298,1450044),(1299,1450040),(1302,136904298856608),(1303,1171482),(1306,463914747386011655),(1307,3691200537),(1308,15772401851),(1309,481917599077490714),(1310,3154403342),(1311,563008782595235866),(1312,76171514195260714602135752),(1313,128106460143714),(1315,2048225),(1316,132506990485703),(1318,12013437026),(1319,792729753094414482),(1320,100609340956698),(1322,16442474578),(1325,237582),(1328,623994626214332394553543131192),(1329,31738066224962816346259490),(1331,12483526670),(1332,544757697290793403921059741836),(1333,75264524642109965081100456),(1334,136903693975602),(1335,136905372786904),(1337,139104932790485),(1338,1121528813467541680),(1340,8892344075503846113422),(1341,58830046773327),(1343,123709823844560),(1354,9335178533710866120880),(1355,355825054036115463),(1356,122105972343531937550663714),(1359,102266863739049),(1362,1378133375638200343),(1363,58830449516621),(1365,9261387053816064991401),(1366,76473192009122789901680778),(1369,119305132638264),(1370,9224214310052061986962),(1371,1139543212648243401),(1375,58829375660091),(1377,563016480385105980),(1378,76171182131347189529133243),(1380,14899880137),(1382,127008492945609),(1383,16443400242),(1385,9187564032779745624237),(1387,136905372664009),(1390,132505983983792),(1391,127558852821199),(1392,8389091384),(1393,139104932921525),(1394,1139547609687875765),(1396,247605539200129040543652315146),(1397,59380809392170),(1398,5301780497),(1399,8634112167667311427626),(1400,128100017422374),(1402,623997044324487282064853745838),(1404,1139539913106366621),(1405,16980467934),(1406,136905372663977),(1407,8486502186283435180166),(1408,136904298832075),(1409,76171514195260714266558664),(1410,139104932790453),(1412,1035946674974253203),(1415,824254950418817166),(1416,1058448728716075162),(1417,96768767647759),(1419,1171515),(1420,136903694917813),(1422,9335174030109896532046),(1425,9187564044322335940742),(1427,128104447197230),(1429,100610615935023),(1430,1237006),(1432,68727597662267),(1433,8486434621845811880075),(1440,9298244509318241714379),(1444,1116992771535577142),(1449,127007485812883),(1451,8389599285),(1452,8389361717),(1453,14315123789751940145186),(1457,3959857177),(1458,14905419600110645796898),(1459,1126002723327918234),(1461,819754099772031030),(1464,1085463728873414798),(1465,1058449279075868826),(1466,1134986279256711183),(1467,1085463729074946190),(1469,8486322025257252274310),(1471,896312544523829383),(1479,32947139713105627372126242),(1482,8597218666330316988586),(1483,1040428282691272873),(1484,1126003273486385299),(1487,1008925625757204537),(1490,463901001343385614),(1491,136904768684149),(1492,134702389682331),(1493,999917877820973194),(1494,8523413684425008275478),(1495,9150670557827942441133),(1496,8892384612848361922736),(1497,98416425255046),(1499,9335174030110903435477),(1500,9224214310052397531275),(1501,127005875363990),(1502,788210208669253766),(1503,936862534161784971),(1505,32439351566374),(1506,127008761307302),(1508,1058448728581857422),(1509,76473708761182573486997692),(1510,69823657391990495759155302),(1513,29922832695026112912244742),(1516,127008760782983),(1518,1121528813870399654),(1519,132503030833198),(1520,66497856869814173953056908),(1523,103916332572838),(1524,139103993340111),(1527,1126029114627170474),(1528,113259361722383),(1529,5301985302),(1530,1008892086827352125),(1532,1013431975439179921),(1533,927843788289327131),(1535,75264487744117118590107801),(1536,16107405339),(1538,68723436568618),(1540,837768498281513018),(1542,56826413423925238221193362),(1543,842269349062525062),(1544,9224218816400871252138),(1546,9335169523759611076788),(1547,9298244509318241452204),(1548,623997044324487282064853688491),(1549,9335169526511208620205),(1553,4787230567801684267853193982386351),(1555,5301985309),(1557,1130531065322496166),(1558,1008908581582118970),(1559,1139543212648366256),(1560,58829241442374),(1563,100617260753031),(1564,8670987641421523443850),(1567,9335178533709792256157),(1568,56826413423925238221193367),(1569,1053968768856514614),(1570,16711819465),(1571,31738066224962816346284066),(1572,76473782584190414391574709),(1575,96768768532615),(1577,11677589530),(1579,9224457533572756398253),(1580,9298280541413661188263),(1581,9298280541413661024423),(1583,1008923428546789520),(1585,8633913992795529773222),(1588,1139547610761617589),(1591,7600896287279835201578),(1593,69521425955103986492752072),(1594,486447590205251631),(1595,1121523315976298665),(1597,136351656902704),(1598,114363102478478),(1600,58830784872486),(1603,1080981022584717456),(1604,1135035757279961163),(1606,3959660558),(1607,8597218688323234185422),(1609,16443400338),(1613,1085491219280551951),(1617,9298280541963685331113),(1618,896308694488260742),(1619,927841582420713487),(1621,1135020366264647741),(1622,14832787611),(1625,16711803081),(1626,58830852251686),(1629,927827294809759832),(1631,623996742093032377854448730280),(1633,113262180548635),(1634,9298244509314483322985),(1635,138550948364315),(1637,8486502186283435081811),(1638,9335137998015349252265),(1641,1116994974383554617),(1643,138554170392762),(1644,136904768463029),(1645,8120508433),(1650,1116991675178483832),(1651,58830449401898),(1653,10470252679),(1654,85772310077578),(1657,62871780364736984255660168),(1659,9298212968722586370140),(1660,12282380441),(1661,15772426427),(1662,8389091375),(1663,9335178537559492362413),(1664,8120664119),(1666,124806650757288),(1670,138554908500148),(1671,138554572218485),(1673,247606446115881703097323814922),(1674,100616656707630),(1686,1085494515534741673),(1689,8892344075503913009312),(1690,12282380435),(1691,127005875388591),(1693,68727597793377),(1695,1139513522210095258),(1697,1053941280395296874),(1701,1085497266461343889),(1702,102266863665299),(1703,1008919573410086987),(1707,1008905284121591904),(1711,12483526678),(1712,12483526683),(1713,8634004068080235757582),(1715,1035926881885814886),(1716,463901001410535438),(1719,9150620988537844391975),(1720,1085495067438088337),(1721,136904768544919),(1722,43435675926575),(1725,94018513068170),(1728,1139543212648169648),(1732,58830382293009),(1734,3154329617),(1735,9298244509318174343337),(1737,68727597793340),(1738,1121523315305406631),(1739,90068884532268669761585190),(1746,842269899086766219),(1748,1135044010865778838),(1750,136905574195431),(1751,136905574064281),(1752,1085497267669303441),(1754,4027015218),(1756,4027015223),(1758,91812912316438),(1759,1008908581313708087),(1760,792729753094307879),(1763,6510190618),(1764,8855085728705661911054),(1767,999917874599133258),(1768,136905372278937),(1769,3959832605),(1770,1008908583327432800),(1774,3691102215),(1775,13282196221657587449894),(1779,68727597703228),(1780,68727262158908),(1781,481918149437308975),(1782,626472924402994984522079641788),(1783,9298212957725321977899),(1784,1085495068646301872),(1786,68727597703227),(1788,1121528812594897041),(1790,9298280541413661106343),(1791,127005875363899),(1792,1139547611030405301),(1793,110016824868412724699562026),(1794,1080992558731542542),(1795,168797834445712715574075383027014320848930),(1796,102266863779879),(1797,15053083652733704405030),(1798,2434144198313054525625848377425954),(1799,5302083631),(1800,481918149437284378),(1802,127005875363866),(1804,113259563843727),(1806,1135043453593067613),(1808,1135043453593067608),(1809,66524144853009),(1810,1135007169977983024),(1811,7600900817820719300686),(1812,9335174016363987919014),(1814,76171550850030591093735578),(1815,43434400669721),(1817,1135030261869453400),(1818,436893149621870606),(1821,69521020050158875686846614),(1822,9187527987488173162550),(1823,96768164479022),(1826,3691323409),(1827,12282380314),(1829,1135043461646057528),(1832,9224430507025914781835),(1834,1121528813870096557),(1835,1080990366620311591),(1836,211690075019395083),(1841,1040433780786364591),(1842,136355549462585),(1843,1121528812259319953),(1846,927843788289163311),(1850,68727597391927),(1855,1135043459364593742),(1860,788223397036744726),(1861,6752310067930112245898),(1868,9298276037814302588978),(1869,1116992772810154000),(1870,100615112966278),(1871,102266795638811),(1875,114363102093451),(1876,1135007165615357999),(1877,96768432914478),(1882,1040455771018895529),(1884,1135020362305347662),(1885,1139548708125892746),(1886,6862891425689420398650),(1889,842273747645841542),(1890,74962256293718160435437736),(1891,127005875372078),(1893,1135009371148746766),(1894,131955220144143),(1895,7748434236364347834515),(1897,116010692018355),(1898,74962256293718160636829871),(1899,12550856851),(1901,7637758287067730985106),(1902,136905372786913),(1904,13282407900186258718760),(1905,131951596871737),(1907,15704121379),(1912,1237135),(1913,8191291231262276198539),(1915,43985767284783),(1916,6510207053),(1919,2957639),(1920,1121528813870252205),(1921,9187564045425672847533),(1924,8633913992795529773095),(1926,842273747377504394),(1927,1040455772025577647),(1930,1117021358502240355),(1931,132503030800430),(1932,121509860958346),(1935,96768433111086),(1936,96768432128039),(1937,93469629595694),(1938,1747464832456163372),(1939,16980402398),(1942,59927343505434),(1945,76473745654651475627057297),(1948,59380809195562),(1953,3959767069),(1955,9187514500330670375112),(1960,265742617873309737),(1964,7969682573058819367055),(1965,14315236406133789261858),(1967,262473513392673069347169959946),(1971,9261351021170822717648),(1972,131951059394574),(1976,702645112874147868),(1977,58830449418317),(1978,56631425966121),(1979,1121528813870227632),(1980,1053968769124950074),(1982,3948067134974747607087),(1983,75264524664630714949877934),(1990,1135033560404377661),(1991,16711885004),(1992,8634085146068742012954),(1994,8634076139426088837262),(1995,792729752825872427),(1998,8191178623677325320289),(1999,596754201993319784273983955086),(2001,9335169526511208890573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2494671 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7661f89331a09 0x14bc1ec839f1599 0x178c2ea8ccd063a 0x26a18ec0190cc2) (w 0x1f743f387c1137a 0x1f2c39643299df2 0x208c3e988350e06 0x38425f432d8256)) (q (w 0x38600c816d0f9e 0x1c242b480c91035 0x3843e5809b06bf 0xb44194832d137a) (w 0x4240c1812b1df2 0x14a04dcee70302 0x1f6c40987c7057e 0xc74773809b1012))) (q (q (w 0x107c33482e3134a 0x26e15d820f04ce 0xe044de836511e1 0x1f9c680862516ae) (w 0x3a7c663878519a6 0x1f5215dc85102a2 0xb44101851111ca 0x2052171c1830302)) (q (w 0x1f6c40987c71cea 0x15e404d82bb05c6 0x131c503409b841e 0xb4c54b82aa841f) (w 0x1f8c6048c6f07ca 0x360446085d90bde 0xaee3ee841f0c1a 0x2b0c50b84c90d35)))) (q (q (q (w 0xaec49f8511138e 0x38d41468291087a 0x1f9c77c89bd0fd6 0x21d4428814b0fba) (w 0x28f420f89b113d6 0x26e04d80a9012e 0x1a5218ec3290fb5 0x1f3c2ac83e5026e)) (q (w 0xd7a194c12b0f92 0x26f419481b90f96 0x3be4168832d0a1a 0x24c0c0812b1dce) (w 0x6457d43298306 0x5740be8710865b 0x35841d185710856 0x640f48e151e1e))) (q (q (w 0x2bb401f872a86bf 0xe3600c857112ee 0x26944bb84af0e55 0x15cc1c68d611abe) (w 0xd7c3e0891f051a 0xcb42b187e307ca 0xaea1afc0190fce 0x52c395828d08de)) (q (w 0x2fcc3fe87eb0522 0xd7c05480971362 0x298a15dc7850fba 0x261c327836509aa) (w 0x1d2c0ae837d0702 0xd7e3f386250f0a 0xd7c2b888cb1d79 0x1f9c15d87e916ae))))) (q (q (q (q (w 0xaee00c809b0af2 0x1f4c38e823f12ed 0x11f41518db086bf 0x1dba1c6c34d0bc6) (w 0x25dc6e980530ae2 0xe3477380e1057e 0x4245dd8087083e 0x2eec1af80190152)) (q (w 0x21d44d881090152 0x54404d841f109a 0xd6445d435f8576 0xe3e3e9883d071b) (w 0x640b5857112ed 0xb0c19081148723 0x36d46dc837d033e 0x23442683911196))) (q (q (w 0x2eec1c788750126 0x21344d881090152 0x26c15d815106be 0x11bc0c68d328137) (w 0xd7e03e85148577 0xae41aa81551531 0x2a43d58e110586 0x20144008e1510ea)) (q (w 0x1fec3c587d91986 0x7a45e2438f8136 0x1d405a805e8723 0x2ec450a86051de6) (w 0x6423083b31422 0x1ff43b3872b091e 0x1f743c287db0fbe 0xe3c1c880a91376)))) (q (q (q (w 0x21d202fc32d0ac6 0x17c03ac84d06be 0x2ec202fc32d071e 0xb745e283b3097a) (w 0x17c1f8801908ba 0xcb42b1838f0722 0x20141a687c480bf 0x2adc22583c4869b)) (q (w 0xd3433084df0e2a 0xad21a6c05f0136 0x44c1aa81f90442 0x22ec48f89171786) (w 0x1f14203884d10ea 0x1f6466188051002 0xb621afc7fb0f16 0x114c2a5885100ba))) (q (q (w 0x131c0b68bb1087a 0xb662b184df0c7e 0x17b4306877d0b25 0x11741d98a130872) (w 0xd342b1835f05b2 0x17e00c809b00be 0x330c70a844f0151 0x94437042d98136)) (q (w 0x37a41e184050992 0x18944f689c71a76 0x1d43f387e90fb6 0xd362db805f05b2) (w 0xd3422e83850e89 0x151a1a6c05f05b2 0x1f6c065c5110196 0x17c16c80750fd2)))))) (q (q (q (q (q (w 0xb641a68667117a 0x39d440342d980be 0xd363ec88050f8a 0x1f9c66989870fd1) (w 0x137c2638075070b 0x26c02f82d9069a 0x26e6ff80a880bf 0xb6600c840d1425)) (q (w 0x3b521c7ce150151 0x54462980191e4e 0x26c41c743919006 0xe44454809a871f) (w 0x1c0a04dc05f0fca 0x12540dcc1b9099e 0x20e43e8879d103e 0x26c3f2880300be))) (q (q (w 0xe4602f881100be 0x2fc21cac05f0fc9 0x321c0674399807e 0x8fc56684bf08ea) (w 0x42442d84ed0316 0x12543ad886d1076 0x4f445d838d116a 0x1f940a887d11cca)) (q (w 0x6402f83910136 0x14ac0c5807280bf 0xe5403a805e80e7 0x26e00c869280bf) (w 0x33e295818d08a1 0x62e3f28b1710bd 0x15220dcc1b91099 0x153a1c8c43f0a3a)))) (q (q (q (w 0xc6435183958fda 0x2fc419543bb8722 0xf1650c8e24877f 0xf4611283b10d81) (w 0x83e00c820f0a95 0x1de21eec1db1cb1 0xfc63f387d3028e 0x1b1a107c447041d)) (q (w 0x13242a743fd863e 0x10161c889bd0d36 0x3a72198c2190661 0x602206c1e91a9a) (w 0x14020e2c185038a 0x7160e281130222 0x1f464d86510151 0x6141cc81068823))) (q (q (w 0xb5406a87f2820f 0x374c4d387c90f02 0xfac0ff8143028e 0xe66465837d06fe) (w 0xfae3ec88990fb5 0x203c3cc87f70ee9 0x5c34a8708882b 0x4ac04c80c9026e)) (q (w 0x1f047bc8ef907ca 0x1f643f387db0fc6 0x2a2212c0190f0a 0x264707810910ce) (w 0x203c4008835109a 0x70404c442b8032 0x2c40778afe885f 0x219c71d443f8032))))) (q (q (q (q (w 0x6426184bf087e 0x110455f87f88883 0x110600c84bf08f2 0x10fe00c843f129d) (w 0xc1a222cf3915dd 0x10fc005897312aa 0x24c3f7443f8032 0x21d467381370b7e)) (q (w 0x353c3fc8f91154e 0x110421f88d110a2 0x19a4215884d0212 0x10ae02f85650baa) (w 0x1f1c3e28e9f0651 0x15942ea84250856 0x1752212c66900be 0x6e2215c05f0aca))) (q (q (w 0x51c275819d0ede 0x4cc1f888bb122e 0x4ce1778d6107d6 0x27f417c82450da5) (w 0xc7448f8d0111be 0x1f8c66987e11ef2 0x1f743c287d90fce 0x4cc0b1805f05de)) (q (w 0xbbc0a883288267 0x383c4d280528373 0x21443c788091026 0x4cc15f835f0372) (w 0xb5c30e405385de 0x14a099c3690c52 0x14e33484250856 0x2a43fe80a10e55)))) (q (q (q (w 0x1e143ee80990602 0x1d9a0dcc0190fce 0x1e143ee8c2d04e2 0x58c09942718fb6) (w 0x77426484cf04e2 0x27f4680828d0496 0x6e43e08cd3123e 0x1e143ee80530cd2)) (q (w 0x3de43f087e30fb6 0x4ce02f832d0fce 0x17142df81370fdd 0x6e642688750036) (w 0x15f442983c90ded 0x10b41d1854b090a 0xfa421b843b087a 0x1f400d81b907be))) (q (q (w 0x21d442685611b8e 0x1e84417883502a2 0x9c600c805f1046 0x13c41fc83b50875) (w 0x2c5c00c8009075e 0x19a402f82710132 0x64099832d00a6 0x264c20481b8863b)) (q (w 0x1adc2ac43298b7e 0x211c66d859703ae 0x1cc42428c810afa 0x10ec230842d0746) (w 0xca41ef83e3086e 0x21d4426807d0036 0x203c4048813101a 0x24aa0ebc01911a2))))))) (q (q (q (q (q (q (w 0x15242a5857d09f6 0x10dc21d843d0746 0x1f46e381b907be 0x3a7c3e78c4302fe) (w 0x75c138831d0f9a 0xcb4029866900be 0x2a20bfc0190266 0x245c03e81b99f2e)) (q (w 0xafc0a888750f56 0x7740e380c703af 0xafc48f828d10f2 0x14c33482710626) (w 0x776099817f065a 0x88415a8cdb0d4d 0x3140ef81110432 0x203443a884d122e))) (q (q (w 0x203c3c788091026 0x17c0bf81dd10a2 0x4cc1968053083e 0x6408d809880a7) (w 0x5fe02987e48267 0x77646b89b11005 0x1f44110c019085d 0x14c41c81dd0152)) (q (w 0x1f47cb427180be 0x71c46b8183122e 0x20e448f8879051a 0xbbc15f808f0152) (w 0x204402f805304e2 0x259404c408f80a6 0x9b40dc42718032 0x5440c1891700fa)))) (q (q (q (w 0x247c43c828d038e 0x20e413887d1057e 0x14c047881100be 0x19844da405382fe) (w 0x5fe0ee80a8811f 0x271c4de84c90921 0x1f64312851113da 0x6e63ee87e70fd2)) (q (w 0x77641e81510355 0x2a41518f9d0511 0x383c0d5807d16ea 0x9c600c815110ea) (w 0x9c475c8b31100d 0xff2138c1b903ba 0x2b8450c8b571e5a 0x1fe470789a502e6))) (q (q (w 0x1e3c4048813102a 0x5ce02988510fb6 0x9c41a6815105c5 0x5ce02981730372) (w 0x5ca0dcc6b30ce1 0xc7c5c741738b6e 0x28645ab86730ce2 0x2054312835915c2)) (q (w 0x9c63ed878f1026 0xd6441e8e1d0171 0x7760ee87e68173 0x271c26484cf0921) (w 0x1fa4312851113da 0xfd2144c5b70fba 0xd4c1aa80471ea2 0xf143ea8d01122e))))) (q (q (q (q (w 0x24fc426807d0266 0x37d466388270f4a 0x9c402f81dd0512 0x4ce0b985b700a6) (w 0x1f9441d8df51071 0x4cc40880530266 0x176c421844c8267 0x101445884dd0a92)) (q (w 0x1b3c36486db0e4e 0x15220b9c6cb0d9a 0x212c26486df1ee6 0x27f41c2864f06ca) (w 0xb1417783131a02 0x1a2430e80dd02e6 0x3de4312861b16ae 0x1f9c3f187e90fc2))) (q (q (w 0x17820b9c7dd0f0a 0x1f5c1958709051e 0x27420eec9b1012e 0xf7c0ee880708c2) (w 0x31d42e2873f0802 0x8840548def0ffa 0x1e944138099002e 0x6441888370ac2)) (q (w 0xa340e381d683bb 0x1f541e283131786 0x5cc41e883703ba 0x75e02f80530266) (w 0x52415c81cb0f75 0x243c7088deb029a 0x20d43d088230152 0x5cc05c81d683bb)))) (q (q (q (w 0x2e602f80530266 0x147418d831f0371 0xd6450c8ac306fa 0x2ebc63141b98f32) (w 0x3b2110c0191f3a 0x37ac0a68149033e 0x6e411080a91c22 0x19c42ec856d049e)) (q (w 0xdf4146831b063e 0xd6404c80171432 0x1a240ba42218032 0x310c3e687c90f02) (w 0xc4c18d831f06ba 0xdf40dc851d0a36 0x88431283591586 0x5cc0eb80b90c4a))) (q (q (w 0x2e602f80530266 0x20b435485610d11 0x147428d824f1066 0x18945ab8ac30ce2) (w 0x286457081ff1072 0x5cc05c883b06b2 0x2e6099805300be 0x7fc553848902e9)) (q (w 0x23d45ab868906ba 0xd6450c861b06fa 0x204c40688150c4a 0x203c3ed878f1012) (w 0x14c09980b911a2 0x594402405380be 0x21644a285550e3a 0x647a187790a56)))))) (q (q (q (q (q (w 0x173c109839f07be 0x19842f189210a4e 0x380c2e040b98aca 0x1c3c38b848b064e) (w 0x4ce1a983550d46 0xb0c15c81510fe5 0x5963d088230c3a 0x5ce10c824f0b81)) (q (w 0x1c1c60d8f091bbd 0xb7c0b986a303ba 0x4cc1bf828d02ca 0x15843d088231eea) (w 0x20f405c882f106a 0x7e465a41658fce 0xe04099820102eb 0x5940dcc56106fa))) (q (q (w 0x208c02980b9106a 0x1f9c02f882f0f42 0x1d5a05cc839107a 0x59600c87730ae2) (w 0x11a452484391e31 0x15745e5868d04fa 0x6411b86610bc6 0xa341ce8d8083af)) (q (w 0xd4433085e306fe 0x8ec490886503ae 0x75e029805f0aca 0x42c41086830761) (w 0x1a743638081021a 0x131c25040818362 0x166414b86530e7e 0xaec39f410b8032)))) (q (q (q (w 0xa3408580810ffa 0x15c43af83210702 0x1fa4465835306aa 0x42e00c87a5104e) (w 0x3d0c13580471ebd 0x1d7c2b8877b1d96 0xdfc18d8321063e 0x209c3f4810b06fa)) (q (w 0x25dc48442198032 0x75c10c88308443 0x14c05c805f0b6e 0x15c40438a6683af) (w 0xeb416c42198032 0x3e8c1b8894500b2 0x8643ec823b88ba 0x16fa138c23f0e56))) (q (q (w 0x17642cc8aeb009e 0x318c0e38471196a 0x13e13387e30fba 0x3a245fd885d0481) (w 0x25dc51b86c715da 0xd8402787c113fa 0x1d2c3c287dd0ece 0x5741c0824b051a)) (q (w 0xb4c027424184ce 0xb5c17c404f87ae 0x1f044fe897706d2 0x306c1208163009e) (w 0x3de43f087850fba 0x5741c0824b051a 0x9a4575416384e2 0x352c2ca85d9196a))))) (q (q (q (q (w 0x39b2120c28d1be2 0x1ff43958241007e 0x5741c081630152 0x1f8c3c287dd04e2) (w 0x306c02741638fc2 0x1cac3fe82950152 0x334c0ae828d047e 0x3de40b1837d06fe)) (q (w 0x2e43ee87850fc2 0x13e02f81d700a6 0x1c8410c823b0ed5 0x8662b88163847e) (w 0xc8400c805f015e 0x5d211dc35700a6 0x1dbc3a080810b32 0x5d63ba87730ec2))) (q (q (w 0xa1c23780510155 0x16cc02a860f1be2 0x10641cb81010c72 0x642f681bb0a56) (w 0x21ec631805188e2 0x8840ba816b07ae 0x306c1338381051a 0x381a080c0190432)) (q (w 0x1dbc0bac561043a 0x8663ba87730ec2 0x5d2110c019143d 0x1ce439b87230e66) (w 0xa4410c852b0442 0xe0408080a90526 0xd5c1a983550476 0x75c05c805306a2)))) (q (q (q (w 0x1fca080c04f00be 0x1d0c0a18dd30586 0xc6c7b887590ea6 0x5d61be831f0642) (w 0x58c7a18b131919 0x1ea47a14163851a 0x58c054828f0432 0xc7c18d837f02ea)) (q (w 0xdd4028416386fa 0x306c1eb887b18c6 0x14c0b5828d00be 0x2a4149873480a3) (w 0x58c295822100a2 0xdf41bf8d010642 0x14c02f804f0202 0x13e00c81d70172))) (q (q (w 0x50c6e982c304b9 0xc7c3af85710ef6 0x42c1be831b0642 0x75c02787e91062) (w 0x6405c805300be 0xf42028c7e5009f 0x914023801b0586 0x32346e9819d04d6)) (q (w 0x26e2080cf43134e 0xc84057807380e6 0x634335410b8032 0x1cec14b808082c7) (w 0x207c3ad8163128e 0xd4c1a889b90f3a 0x1cc085838106aa 0xb0c3da40738032)))))))) (q (q (q (q (q (q (q (w 0x5aa085c7771ba6 0x1cc680810b015a 0x2e40298051065a 0x13e027883b009e) (w 0x33f419a82450101 0x28640ff835902a2 0x1d74028cb6315c2 0x286408087790ae2)) (q (w 0x6441187a10fce 0x13741ff842680e7 0x10f43ec85d9010e 0x183c6f886090e56) (w 0x13342ca86df0942 0x232c1b2828d098e 0xdf41c089870c9e 0x14c334815d0e96))) (q (q (w 0x1e140278b570c4a 0x2b600c805f0fc2 0x19c418f85210d65 0x1d9c1be837f11ea) (w 0x1e1405685711196 0x1cc5ab86250cd2 0x6402780530b6e 0x1ab42ca8840815b)) (q (w 0x93c20481650c12 0x7fc08083210bb2 0x2b8447a8671051a 0x2d5c05683591432) (w 0x13c02f80730c4a 0x15c2039c5b700a6 0xc6404040ad8032 0xd6c457408183fe)))) (q (q (q (w 0xe643bc82ef0286 0x99c040875d0ae2 0xdf40ff817303ba 0x20d41ac8a190ac2) (w 0x208c3d0882f0fce 0x13c334805300be 0x1aba040c01900e6 0x232c36586710bba)) (q (w 0xc4c18f8571058a 0x1e143ee866902ba 0x2a9c26e40b98032 0xd9424386df0bb6) (w 0x2e41be89870c9e 0x186c5ab861d01ba 0x1e143f087e31ef2 0x1e6435640b98c4a))) (q (q (w 0x15542ca82548203 0x452085c0190c22 0x1dac390814d146a 0x60c06981650ec2) (w 0xe642088185191a 0x11bc22e843d00be 0x2bc080810b0ae2 0x19c42ec8409049e)) (q (w 0xc4c18d83210a16 0xdf447a828d03fe 0xd6431286691432 0x14c03980810172) (w 0x14e00c804f00be 0xc6c0ff879d0d59 0x93c47a840906fa 0x20e431283590ce2))))) (q (q (q (q (w 0x122435440739432 0x20b42b0861b0d12 0x19c4204824f00e6 0xdf447a81ff0636) (w 0x1f941ac86251432 0x13c02f80531072 0x35415c87f2809f 0x1242029c1810666)) (q (w 0x1ce2a485470786 0x20600c842d0871 0x20343ab823f0e6d 0x40644e80a88173) (w 0x29e2085c3010151 0x117449d80190e4a 0x131c0d6415d8032 0x22c20b1c511138e))) (q (q (w 0x22c0aa869516ca 0x15b4338416596ae 0xa8c6a541738ade 0xd44622860082eb) (w 0x2224617828d06fe 0x1b5c50c87da835b 0x3ddc263828d0a96 0x311462f80570cbe)) (q (w 0x11920ebc59f087a 0x61c1e989ad05d6 0xd44465865f1b5a 0x280c14685e506fe) (w 0x6b40eb8f011322 0x233a0c3c04f0b3e 0x13a0d6ca030bca 0x13c0c381ad06ce)))) (q (q (q (w 0x3e3c5db8056830f 0xa743d780a8835b 0xa341028ae30b92 0x167c3cd81ad1eee) (w 0x335c0278bdd038e 0x6b600c81870ac6 0x3c041538ae30c15 0x136c5db41d78b3e)) (q (w 0x6b466b81d70a6e 0x61e00c804f030e 0x36fa0d6c63300ad 0x28f43f541d78a96) (w 0x75e0eb816c83bb 0x200c3ce881f0175 0xe3c401420591ae 0x8143e8821991ae))) (q (q (w 0x8160c38811030e 0x5fe5828e6302fd 0x5fc40884c70a95 0xf6457c88b482ff) (w 0x27944dc837b0c5e 0x1d6c45d87f500b6 0x1e7440f87d1027a 0x2b3446b88030fca)) (q (w 0x8140bf8019009e 0x75a02dc04f030e 0x5fc02d84c709d2 0x16e0278187040a) (w 0x20ec3f2838d0fa1 0x27b43f4413d91ae 0x16c10c813c82ff 0x24c6ee405b830e)))))) (q (q (q (q (q (w 0x88c1d38d748127 0x92438486bd0d2a 0x3be409585bf0192 0x1f8c1f281370b8a) (w 0x1e143f087d91ef2 0x61e4338cca8193 0x42421080a90a12 0x54442688751362)) (q (w 0x4cc02941d78032 0x20042b081b91eea 0x190c3ff87fb0f16 0x1a45bb4053809e) (w 0x131c5828afd0aa2 0x152c084807d0152 0x75c42688751362 0x1754064815100a6))) (q (q (w 0x1a62b2804f0cd2 0x10844ea84791311 0x271c26389ed030a 0x5c1f041d78032) (w 0x373c63983b9090a 0x42400c89d50986 0xa456b814b03ae 0x27b44e38443098e)) (q (w 0x1e143f487d90a22 0xb2457f40298fba 0x219c58786670a66 0x1f45ba80a90d26) (w 0x213443a89b10212 0x640148151100e 0x81616481b683af 0xa40a881ab03ad)))) (q (q (q (w 0x1a602d804f00d2 0x5440d5832d1075 0x206c40541ab8fca 0x11e40d08501157e) (w 0x3b9c57f894f019a 0x21d4084801b011a 0x1f941778019109a 0x200a0d0c1c11006)) (q (w 0x1f940d080a91c1e 0x1a6034805b0356 0x1f6c19685251029 0x2afa0d0c06910a2) (w 0x26c408480a9030e 0x21443fc87db0302 0x18320c3c019101e 0x6840c341ab80aa))) (q (q (w 0x3702034c05b00d2 0x245c17b828d0426 0x2a415f88b30fea 0x1f5440388270f4a) (w 0x54403e8163089e 0x16dc2ea802910ea 0x3d4446141878aca 0x1fd448b835306aa)) (q (w 0x1e7440f87d10f86 0x13c0a88187009e 0x1f9402781871006 0x1a402d804f030e) (w 0x3243348028830f 0x1cb43814029809e 0x1b0424582250ad2 0xec41a983550e2e))))) (q (q (q (q (w 0x22ec08881c50f96 0x3b9c16882bf122e 0x14c0708e0f0256 0x21d4084801b02c6) (w 0x13c3218151109a 0xd5445f40298052 0x4240a880e11176 0x200c43a884d0036)) (q (w 0x1a402d80290fca 0xcc40a4029830e 0x2bf426b8ae11aae 0x13a44088189065e) (w 0x2343b687310f96 0x21d40a38109010e 0x21443e38dd5109a 0x1f6c3c788090ff2))) (q (q (w 0xa602780690052 0x1a7c7c78d0d097d 0x1bba029c0191eee 0x139456b4069851a) (w 0x2360b68a6e810f 0x32635587ed0645 0x38632d847914a9 0x7620a3c2151785)) (q (w 0x52417e81fb0336 0x1d2a0a4c2bf1212 0xfdc274807d10ea 0x61e084810f09be) (w 0x15e426f84db1799 0x61c0c241a18032 0x10b420784f8830f 0x137c47489a9092e)))) (q (q (q (w 0x1ecc50941c58032 0x75e00c84611a96 0x6421d8b7f16f5 0x7ee0b1883083b3) (w 0x674023824707a1 0x6c45d89170222 0x196a10cc1830037 0x28c7cf42219a1a)) (q (w 0xea2051c01908c2 0x8960898111006e 0x24416082b70555 0x167211dc18505fa) (w 0x35a402582450762 0x444089817d174a 0x68665981a08097 0x12ea11fc0190985))) (q (q (w 0x642ad42498032 0x95600c8438849f 0x237212ec019097d 0x644aa42718032) (w 0x57e00c815e850f 0x272a144c01913a9 0x6435a42978032 0xa8e00c83a0853b)) (q (w 0x277a153c0191591 0x643b142b58032 0xaee00c8a128573 0x28e2018c0190061) (w 0x645d542c38032 0xb6600c8c8e85a3 0x12ba16fc019109d 0x6461142e38032))))))) (q (q (q (q (q (q (w 0x26600c80988603 0x207201dc0190075 0x6447743198032 0xc7e00c8afe863b) (w 0x1dc2058c0190161 0x646e743238032 0xca600c8bf8864f 0x31ca195c01911e5)) (q (w 0x6446d432f8032 0xd6e00c83cc869b 0xf6a1aec0190b4d 0x64235435f8032) (w 0xdc600c83ca86cf 0x1162035c01900d5 0x647ca43758032 0xe3600c8d32870b))) (q (q (w 0x27c21c7c019140d 0x11e414440198032 0x6a60d481b28733 0x2a20d9c2370151) (w 0x79c0544235846a 0x29e05380a883cf 0x2a20f5c1eb0151 0x7a405442338466)) (q (w 0x8de14080a883d3 0x2a213fc27f0151 0x9f405440a5814a 0x7860f080a884fb) (w 0x2a2140c29f0151 0x2364054427b84f6 0x7c613381f0853f 0x2a21cec9350151)))) (q (q (q (w 0x2dec054439f926e 0xebe5df80a88743 0x2a21dccbbd0151 0x99c55643c59772) (w 0xf365cb80a88797 0x2a21e8cc110151 0x30e405443d3949e 0xf8662b80a887b7)) (q (w 0x2c8a1f4cc370151 0x2dc405443eb84ce 0xfde62780a887e3 0x2a21feccf30151) (w 0x99c53543ff9192 0x104676280a8881f 0x2662180c3010151 0x1294054441984ce))) (q (q (w 0xc7618e80a88843 0x2bd2212c267137d 0x31dc054442b84ce 0xede1db80a8885f) (w 0x2a221bce8b0151 0x2e5405444398a66 0x10fe1338bfe8877 0x2a2220cf0d0151)) (q (w 0x2dcc05444478aa2 0x115658880a888a3 0x26ca22cc55f0151 0x18f4054446384ce) (w 0x1c603880a888cb 0x2a2234ce510151 0x34b4054402d805a 0x11b65e480a888d7))))) (q (q (q (q (w 0x2a21ebc3d70151 0x172c05444719a6e 0x11d66d280a888e7 0x2a2241cedb0151) (w 0x220405444898bf6 0x12461338f7e891b 0x2a224ac2670bf9 0x99c279449790d2)) (q (w 0x127e59980a8893b 0x2a2250c5d10151 0x241405440838106 0x5a60b480a8894b) (w 0x2a2103c2070151 0x303c05444ab91da 0x6560ca80a8895f 0x2a205ec0bd0151))) (q (q (w 0x6f405444b19832 0x12ce38880a8837b 0x2a21c4c3890151 0x1e0c054422d845a) (w 0x34613380d0896f 0x2a2133c8930151 0x19405444b99142 0xa6614c80a880cb)) (q (w 0x2a2015c02b0151 0x2a7c05440a38146 0x103620680a88977 0x2a20ecc1d90151) (w 0x5d405441c18382 0x5d60d6865a8153 0xb620d6c6670135 0xb6632f865b159e)))) (q (q (q (w 0x5d66598f8f02e9 0x12f62b785690c39 0x2e9a16cc4e105b1 0x11e42c0861f0b2a) (w 0x42411f825d0746 0x1f5c10c44bf85fa 0x92c1a981130d3a 0x12f41be83811212)) (q (w 0xbbc09e4219857e 0x12fa260c32d027b 0x6341b344c389d2 0x331c00d818086cf) (w 0xafc25e870b127e 0x275c24d8b028037 0x16dc00d44c587ce 0x107c047858e8037))) (q (q (w 0x133608c84d68997 0x12ce188810f0965 0xa5c09d81891949 0x1d2c1388119099a) (w 0x1e1c60480fb0966 0x215c0f983af0956 0x271c26381631ac2 0x5fc21e825f0fd2)) (q (w 0x1f6c17785650996 0x15a08cc4c1009e 0x614240807d05be 0x284025825d0f0e) (w 0x16dc6598163002a 0xc8c3f081d10f0a 0x132c3f489c7098e 0x1cac02784c10aca)))))) (q (q (q (q (q (w 0x1f743ed81190ffa 0x132c00d40158f0a 0x6e02784c10aca 0x74404587cb028d) (w 0x1e94418893f109a 0xafc25e801b19fa 0x13042b284cb002a 0x130c3af4015809e)) (q (w 0x20c40e88bc30622 0x1d544e3401b857e 0xed40af41198a22 0x2940d981d88277) (w 0xc04306414787e6 0x57e2f2845307da 0x9c409d8b170771 0x5fe5ef822c8277))) (q (q (w 0x15a051c1a50145 0xc5c4a28ad70f72 0x13c260801502be 0x644150865e83b3) (w 0x25dc01c874a845b 0x7443fe872b0cba 0xe63c287dd0fc2 0x5cc10a87cb05f9)) (q (w 0x1be40ce821b04d2 0x6c50c8c0506b2 0x132c00a8039057e 0x7642b2804f0982) (w 0x1caa00dc029002b 0x3d1c21e846f071e 0xe63ec84e1010e 0x13c00d80150982)))) (q (q (q (w 0x76415f82d883b3 0x5600d8015009e 0x66c03c401b80be 0x2f0c1aa835303f2) (w 0xafc25e837d0702 0x766271825c80f3 0x61c0fcc07d0341 0x16e00d801500b6)) (q (w 0x9720c3c05914fd 0xf5453742158212 0x130400d80150b3e 0xf7c63e401580b6) (w 0xdec45d401b887a 0x20cc07a88d70372 0xafc25e879d105a 0x13c3218669002a))) (q (q (w 0x20b202dc13d0fca 0xdec5e140f58f7a 0xafc6f581d11efa 0x53400e8148827b) (w 0xa4352875a8293 0x1e418880150ac6 0x53602d87e50af2 0xbf40c281490301)) (q (w 0x11e41f38109057e 0x2bc6d786230c3e 0x53403c8311057e 0x16c2bc87e500be) (w 0x20cc46b80c480b7 0x16e02d80150fca 0x27e202fc4e909bd 0x316403873f1912))))) (q (q (q (q (w 0x18d434785ed1f1d 0x142c12f8c09091e 0x131c2a58547087a 0x16c0278033001a) (w 0xda20a4c7db0052 0x131c0f7414d856e 0x52402d8029001a 0xa440a64149809e)) (q (w 0xdf41c082f70496 0x85c1478860829b 0x5341b080b68437 0x3de407f837d0702) (w 0x1f743c286430cd2 0x1f84027821b03a2 0x2792150c0150fc6 0x124420785ed1f1e))) (q (q (w 0x52415082d98ac6 0x13c02d801505de 0x7340dc82188293 0x12f45e180790336) (w 0x13a40064079857e 0xc443ac81cd8052 0x13c321814900f2 0x86600a805b0cd2)) (q (w 0x1584099833101fd 0xa8618782bf097a 0x1e418881cd0ead 0x19a402786430292) (w 0x1b746ef41cd80b6 0xa84245819b0e26 0xc3c10c81cd0ac2 0x190c33480790616)))) (q (q (q (w 0x1e60a482bf009e 0x10bc30586351b59 0x5403c80330ac6 0x245a03cc04f00b6) (w 0xd4c1348b6502a6 0xdf41c0819b039e 0x1e415f84bd1786 0x130c3ac41cd8292)) (q (w 0xc4415f81d1027a 0x9cc00e8152827b 0xd541bd81b110ee 0x1e5410e8a3b1bd6) (w 0xc2c187813d1056 0x5415f84bd039a 0xb6403c804f0292 0x16c00a82ef00f2))) (q (q (w 0x1384439401d809e 0x76027801d00b6 0xbe202dc07f04b1 0x7541d887cb0582) (w 0x6c434e87071bbe 0xdf41b18365142e 0x187431188aa80f3 0x19b44e6860c80ff)) (q (w 0xb41098aeb0bb2 0xdf41c0828d1946 0xe041b180b6827b 0xc3c70640b786fa) (w 0x54e5ef8ad28293 0xb612f81ab0059 0x31f41d18af11681 0x203a040c42d0102))))))))) (q (q (q (q (q (q (q (q (w 0x6941c641198232 0x285c21a41ab88de 0x5400e81ac839b 0x36a200ec7d1002b) (w 0x25941dc8121065a 0xcb418e8cb30b62 0x13c25d87e5162e 0x38412e41d5803a)) (q (w 0x5b43e0884d0212 0x540ea804f1886 0x15dc09383fc81c3 0xa12093ca69032e) (w 0x8661af83a31c12 0x65c1bb83d902dd 0x86403e814514ce 0x32cc0ba89c10736))) (q (q (w 0x12ec604809b03aa 0x5be02780e11c02 0xe6c1ec8077024d 0x5d44e080431372) (w 0x111c1ce89651966 0x12ec700887500fa 0x38404d815114a2 0x7540d6816f009e)) (q (w 0x2f605e83d68087 0x10c00a816d09bd 0x26c04f8e2881c3 0x10c07081e9009e) (w 0xffc0d9840c813f 0x49c052840c824f 0x10c0708965024f 0x7a42b18bc48087)))) (q (q (q (w 0x27c02181ac81c3 0x3aec05f80bc8087 0x31f458088bd062e 0x10c70085cd088e) (w 0x12ec0ea866703aa 0x276204fc043117a 0x173452d87670a56 0x32cc2e68186817b)) (q (w 0x21d405e40bf89c2 0x13c04f807d0086 0x10c45e8667003a 0xac093409f83aa) (w 0x38404f801d0086 0x2b82015c09f003a 0x4ec2a387490252 0x21c02b884d0a22))) (q (q (w 0x13c20f858f0faa 0x543e387c10056 0x10e0a3802b02be 0x2dac29c86371155) (w 0x97c20f858f02fe 0x1174127819114fe 0x13c051815f062e 0x54021816b0056)) (q (w 0x54046802a8087 0x220a021c04f0086 0x5b415787d502a2 0x13c00a87cf0f82) (w 0xac20f80a30e52 0x15a021c043002a 0x2360438f8f1632 0x12ec04fc15f0872))))) (q (q (q (q (w 0x15a05ec0430056 0x3860438f8f069a 0x259405e80a50f0e 0x10c015804f02be) (w 0x12ec58b809e817b 0x2f40158043009e 0x123c1ec8dec813f 0x152c21e81ef1f1e)) (q (w 0xae426384bb0fb6 0xac021804f001a 0xfbc16488b6817b 0x54c63e84b5088e) (w 0x16bc26d845306be 0x2f2085c10b0056 0x34085807d10ea 0x27c02784bb0056))) (q (q (w 0x199c02780bf0086 0x3c0a04fc09f0136 0x2f74305856317be 0xac02784b90976) (w 0xae021809f03d2 0x3aa2021c1670265 0xac20f816d055e 0x7402780150f82)) (q (w 0x23e0478174803b 0x97204fc565009e 0x42416f8f8f0832 0x1f404281810e7e) (w 0x259467e893f198e 0x27c015804f003a 0x77205ec7e5013f 0x1d405e410b80fa)))) (q (q (q (w 0x4cc19a40758fca 0x3d446b81b902ce 0x207c41689311066 0x1d402786430f3a) (w 0x1f9203ac7e50056 0x62c015807519fa 0x8742b0804280eb 0x48458483048087)) (q (w 0xc8c3c380bd95ae 0x271c3fe84c70e56 0x1e143ee87db0fd2 0x132c015801d12ca) (w 0x27c027856500ea 0x17b42548c088243 0x7bc7c78f33091e 0x142c3958e670572))) (q (q (w 0x1f743ed85470ffa 0x34263802b0f0a 0x812093c04f00ea 0x10a47c78d4300d6) (w 0x244c20a84611cce 0x49c00e89651036 0x4840278075001a 0x2f9c347406b8056)) (q (w 0x17b421286070caa 0x142c21e8f8f0112 0x744b285470a96 0x1d400684c70056) (w 0x10c7084089809e 0x203442880438372 0x1ac04488090f1e 0x13c334802b0c86)))))) (q (q (q (q (q (w 0x18ac2dc406b824e 0x11343788519090e 0x271c28883c31ee6 0x3de43f487fd13da) (w 0x1e143ee87e30fb6 0x20da044c02b083e 0x10c41841198232 0xac3d28827198e)) (q (w 0x33f4021c04f0c86 0xac09080890232 0x31f2035c04f00d6 0x35c45a0828d0216) (w 0x1f743fe872b08c2 0x1aa044c02b0f0a 0x1ae02780750d2e 0x2f2085cb4118f9))) (q (q (w 0x1cac191878709c2 0x25943c287dd0ffa 0x13c00e807500d6 0x1d9a00ec09f0056) (w 0x1cac1ae8241119a 0x1fa404487fd0b52 0x1e143ee87e30fc2 0x13c03a806b017e)) (q (w 0x20da044c02b003a 0x1ac05f8cfd0086 0x224015801d009e 0x7603a804f0d2e) (w 0x952015c3ef18f9 0x7401440438746 0x29441b3886c8053 0x1f9440188d70532)))) (q (q (q (w 0x7401480150fa2 0x251c1df406b809e 0x1d603587e5003a 0xa403a836705b5) (w 0x2d92035c06b009e 0x269436340758e4e 0xccc12281ff05aa 0xd5c7a1837d06fe)) (q (w 0x1f243e287650286 0x7400a87c10f02 0x2244e0809a8113 0x13c014806b015a) (w 0x374424e8306813f 0x7473640bd89d2 0x113a05fc06b015a 0x1ac056801d17f6))) (q (q (w 0x13d443980bf1c1e 0x1ac027809f0052 0x540b58088813f 0x14440340898052) (w 0x1f643c587fb163a 0x146270806b003a 0x1ac00e8ad71e8d 0x42418f40bf89c2)) (q (w 0xd340e0872b109a 0x2fc21e828b071e 0x1384035801d06ce 0x1ac00e80388233) (w 0x36c201cc029009e 0xfc458281a50c82 0x1f446583570e42 0x35845338a51134a))))) (q (q (q (q (w 0x4640358afd0072 0x22404f80af00a2 0xe6027802909c2 0x7400a82650f81) (w 0x3bdc21e80be802b 0x27c057801500a2 0x41c084823f0746 0xa42708039003a)) (q (w 0x21f42fb4015809e 0x1ac76e8028803b 0x1e4200ac04f002a 0xc6c26c40298132) (w 0x13e19280148073 0x52028c2c70029 0xdb400a406b8596 0x27e1b580148113))) (q (q (w 0x52057c6650029 0xd0400a40bf846a 0x46619e8014820f 0x52090c1590029) (w 0x55c00a41278686 0x4ce1a380148253 0x5209dc34b0029 0x198c00a41438692)) (q (w 0x5461b98014828f 0x520abc34f0029 0x13c1134159868a 0x59e02782c482bf) (w 0x520b7c04f0445 0x7f400a41758676 0x61e119801482ff 0x520c5c33f0029)))) (q (q (q (w 0xce400a4191859a 0x6ce1b78014835b 0x520dcc29f0029 0x2b9400a41c1853a) (w 0x7be161801483ab 0x520fecb990029 0xf1400a41ff958a 0x8661e58014840b)) (q (w 0x5210ec04f0db1 0x310400a422387a2 0x8ce6068014844f 0x2a9211ac3db0029) (w 0x31a400a4241809e 0x93e6158014848b 0x5212cc4670029 0x11dc00a426599f6))) (q (q (w 0xa160278ae884e7 0x365a14cc04f1a25 0x305400a429d809e 0xa8669f8014853f) (w 0x5215cc04f06d1 0x389c00a42bf9dae 0x93612680148587 0x52162ce2d0029)) (q (w 0x114400a42c78882 0xb3622a80148597 0x5216ccaab0029 0x118c00a42db88b2) (w 0xc6e23280148603 0x52038c0710029 0x1b400a431d88da 0xc8e239801480db))))))) (q (q (q (q (q (q (w 0x52192cab50029 0x102c00a42118422 0xcce23a80148663 0x52097c12f0029) (w 0x127c00a433590c6 0xcee02788248673 0x5219ec4a10029 0x20c00a420b8416)) (q (w 0xcfe5b380148107 0x520b4c1690029 0x12bc00a4207840e 0x6560ca80148683) (w 0x520dec1bd0029 0x1400a43439d86 0x9861308014800b 0x521a2c3890029))) (q (q (w 0x8c400a425384a6 0x5625b80148463 0x108a1a3c04f113d 0x13c0254349809e) (w 0x13e027814c8097 0xdfa0a6c39f088d 0x310c310434b848e 0xd3e08880d501ae)) (q (w 0x1b208dc0a70235 0x37f403643539a2a 0xd5e456837c86ab 0x310c3ea8b490c35) (w 0xd7678a882e86b3 0xa1a1afc0290de5 0x38fc01a82d112e6 0x1f42013c00b004e)))) (q (q (q (w 0x3dcc42a42879a02 0x27b415b864f0992 0x3a643d880f51076 0x20b43e88d0f1cca) (w 0x20e441982870f3a 0x15940e0833d1022 0xdae093809a86d3 0xdb63e688df0f89)) (q (w 0x20cc41688df1005 0x2bc48d823486df 0xdcc102823486e7 0x97453988f8840b) (w 0x13a41388b0286ef 0x27d21c4c75f1136 0x1f2c112838f8dfe 0x1a541d1838e875f))) (q (q (w 0x61403e81df0656 0x27b44e383c3075e 0x1f4407a883b1066 0x53c3ce881f105a) (w 0xce420f86430296 0xe221c7c565067a 0x4243ea8101021e 0x32cc1c7818102c6)) (q (w 0x4060e083690672 0xd1a1b4c137068d 0x3d440188330126 0xcf40b1814b029e) (w 0x4043e8883b0aca 0xd1a080c8110382 0x4ac049813711a2 0x159410243899a9e))))) (q (q (q (q (w 0x4fc0b14205815e 0xa5614a837e82c7 0xb8452d87a50571 0x193c03e856f0c4a) (w 0x32fc2ca8b2703ee 0xa3412582e1982e 0xe3e189891f1a02 0xe3a142c5dd0509)) (q (w 0x6c2e2438f832a 0xd7441a821313da 0xe3c0b48207107a 0x65421d8c168037) (w 0x70400d8100877f 0x336c351401b83de 0x133c264869b16ae 0x271c4f684490bba))) (q (q (w 0x1f4c3ea87291a76 0x6c3c087c90f9e 0x7bc0e081010146 0x328c16987a68037) (w 0xe04128828d1392 0xa521e2c7a506fa 0xf8c1e280ff04a2 0x1e943218aeb0b8a)) (q (w 0x391441b8561104e 0xe04185829884a3 0x84c1df828d06fe 0x1584722805b04a2) (w 0x209c41888370e7e 0xb404d4251832a 0xfec23d86f6852b 0xa661ef83f91312)))) (q (q (q (w 0xbcc0a78bd314d9 0x6140c1834f0226 0x124c14c8c7d00fa 0xe045048365061e) (w 0xf0c14a828d06fe 0x27b42638b59087a 0xce412889c70a22 0x70400d86430146)) (q (w 0x322128c10103de 0xa341bf8365142e 0x3dd45ac843d052a 0x271c28889ed0892) (w 0x310c3ea8729027a 0x1e043e487cd0f9e 0x6c32180a304a2 0x6e08081ef0382))) (q (q (w 0x247c1b2828d05c1 0x6544098357115a 0x1a82064c8150f8e 0x6040c28705003e) (w 0xbc41798ddf0b06 0x1e4188875100fe 0x32432188d100b6 0x205440787311c8a)) (q (w 0x1f1c40688090f1e 0x7bc05181c10036 0x31c0c9401b8202 0x2a542ec8445106a) (w 0xdf412683510426 0xd741b4401f828e 0x24041f2812b0126 0x7e00f84070626)))))) (q (q (q (q (q (w 0x84c3b281510445 0x1f3c3e2836d0f6e 0x6c0a38101003e 0x83c74d401f83de) (w 0xa340d28381080e 0x7e00d8101003e 0x24c095847f068d 0x201441a835d14f6)) (q (w 0x5ba02dc38f1c3a 0x10146f482470d86 0x1f545a4836d0256 0x1f243e787d30f8a) (w 0x6c00f810100b6 0x87446f401f83de 0x247c049812b0496 0x204c1ab8d4f026e))) (q (q (w 0x1f1c40687f9101e 0x7e0f7801b003e 0x26c043848512dd 0x131c3fd86430dee) (w 0x4f41e18f730622 0x20042b089c713da 0xda202dc7ff100e 0x20c441b8c890ac2)) (q (w 0x29ec2ef40798256 0x18ac23d83650cde 0x1a54386869b1eb6 0x2ec0a586a10a02) (w 0x14444f684930886 0x4ac77c809300f2 0xa1202dc05b1dce 0x14447ba85bf16b2)))) (q (q (q (w 0xdb409e83e50256 0x1f3c62187c50faa 0x70402d87c90f9a 0x1fe41c4880e80b7) (w 0x40400f805b0f8e 0x81a00dc1ef0036 0x2c200fc11b0132 0x7c11a83730012)) (q (w 0x34d4014405b817e 0x6c08d84690686 0x94a014c565015e 0xa411a8373123a) (w 0x6c2b2805b1026 0xe8c4514029815e 0x20d408c832b086e 0x2c40c38169105e))) (q (q (w 0x7e08d801f0132 0xe4c28b85db09b9 0x11ec23f81670d96 0x2d5c30d861d0d12) (w 0xbbc0e088150c4a 0x23444078809101a 0x6c014801f1026 0x9c78b8258803f)) (q (w 0x9e105800907d2 0x4a40db405b8132 0x33940f380798242 0x10847918083108a) (w 0x237c3db82130ef2 0x5a44178805106a 0xa400d831b00b6 0x115c1a3405b803e))))) (q (q (q (q (w 0x1fe409b812b00ff 0x203440788d11a9e 0xa400f805b018f 0x2a402a8eaa803f) (w 0x1ca014c1a5028a 0x140c2be847b0c26 0x9542ca83df0746 0x20dc40d810b18fa)) (q (w 0x4a02dc549087a 0xd4c164834d02a6 0x6141a1887080e7 0x16c054c07d014a) (w 0x54a02dc1c112ca 0xaa064c39b08a6 0x21142e4808d08a6 0xae05283531e46))) (q (q (w 0x1bd402d41018682 0x7bc18d81c11056 0x290c12a405b8036 0xac44d41198216) (w 0x114c4f680e10682 0x4f60e08965087a 0x462054c9650151 0xac36a41458ac2)) (q (w 0x271c26380730682 0x4f405481451062 0xc6c0e0896503de 0x16e00d801f00b6) (w 0x2a64b281010f21 0xb2407080c91aad 0x16c18d83530152 0xdda02dc01b003e)))) (q (q (q (w 0xd02054c1810212 0x6a002c17f000a 0x8bc14440c98636 0x271c21e84c700e6) (w 0x704043880713da 0xccc03986fa81c3 0x151c0d2843d098e 0x70437a87390a92)) (q (w 0xf942b0807e80e7 0x2624263839880ff 0x4dc03f8831138e 0x83c095807307ca) (w 0x70404381ef01c2 0x6c00f80c9004e 0x7bc02d80c700b6 0x122421d8df08037))) (q (q (w 0xb3419f8be9067a 0x159405780bf040a 0xaec1d68058803f 0x51c22e85270cea) (w 0x6c0a388bc804f 0x14f422d8c7c80b3 0x16e240841d01d6 0x1ce1a080610035)) (q (w 0x1cc05383b50709 0x291a03fc01b003e 0x57413e860d00aa 0x6c00f807f08ba) (w 0x82471f40878382 0x18ea063cc17197e 0xd4403582ed01f2 0xdfc2778d7b01ee)))))))) (q (q (q (q (q (q (w 0x5fc1468f1718f6 0x2acc15a40c9830e 0x6ac0c78797121a 0x5a470c846f1b62) (w 0x32fc06385950b5a 0x1cc064801b182e 0x21c0e0817f0682 0xdba039c01b003e)) (q (w 0x3e32070c01f0426 0x2244056840711be 0x3ae63d838106fe 0xb141a88d0102d5) (w 0xbc16789750286 0x31c1fb81bb02d2 0x384075828d197e 0x70404380730016))) (q (q (w 0x6c00f821302fe 0xbe46687d48017 0xd440ac82b31d31 0x2c0978083050e) (w 0x5b2039c01b003e 0xdd44ce8945123e 0x11f452d408788ba 0x21c48f816b0eca)) (q (w 0xefc14681a51e2e 0x2c04180730382 0x1d92005c01b003e 0x239a00fc16b005e) (w 0xdac005402f82d6 0x29c1da825480e7 0x29e0778c92810f 0xb8c1948ceb02ed)))) (q (q (q (w 0xac2063c4e3007e 0xe7c18e8ceb019e 0xd479140cf868a 0xd619c83a10656) (w 0x2c09f81ef145e 0x4bc00d40e180e6 0x1c743d1891e81d7 0x4244bb807d018e)) (q (w 0x6c01781810306 0x814039800b027e 0x33aa063c0eb01c2 0x3c5c4bb81f3015a) (w 0xfc47918eab08fa 0x6c0c0818300fa 0x1cc07080c7027e 0x14ac19a400b8016))) (q (q (w 0x7f4099815b1752 0x11f46de813480e7 0x25dc063c18500fa 0x1a1453f40e1805e) (w 0x94c16580eb8862 0x33c075807281df 0xfcc18b85eb01de 0x2fbc0388205067a)) (q (w 0x2c05780bf0bae 0x1312038c5650036 0x6142708cb30212 0x16403f803500fa) (w 0x166038800b0036 0x1ce153832f06e1 0xdc4039849b13ad 0xf3c14b407389c2))))) (q (q (q (q (w 0x1cc7a383970cbe 0x2c02c807389c2 0x138405440598036 0x164005801b027e) (w 0xd4219824880ff 0x290409380a713b2 0x138465988bd13ae 0x1c402c807f00e6)) (q (w 0x3b3a02cc00b0036 0xd040c580f700b6 0x2ca02dc27d09de 0x1f4596825d0932) (w 0x7bc00d805b006a 0x32b467683e6806b 0xc4020802d006a 0x28b40438a47045a))) (q (q (w 0x6542708cb313b2 0x117412f80a30672 0xb602c800b0036 0x291c4fb89e112dd) (w 0x2c02c84e115ae 0x4ea005c02d0036 0xafc1a0402d8426 0x106005811b006b)) (q (w 0xdf41908cf90049 0x18a02cc15906a2 0xbfc0a6806507de 0xd0c24181b9014a) (w 0x150402c80510322 0x81c005811b0036 0xc147788eaa80b7 0x5641a8837f051a)))) (q (q (q (w 0x106020805a80c7 0x138465985b10cbd 0x2c020801b06a6 0x9c11b815c8083) (w 0x61c1a1801b086e 0xc22013c00b0236 0x5744a2827f096a 0x9640ab81471ece)) (q (w 0x10841ba860f17be 0x11740058319004e 0xb2427740278036 0x46c0bf834100b7) (w 0x25f2032c00b06a6 0xac51680310686 0x117408d84e11966 0x6c032809b0052))) (q (q (w 0x7bc02080270016 0x2c09182c6804f 0xa60058187006a 0x9424b811f063d) (w 0xbfc18f40258642 0xe041468f1f03ce 0x20c02c8191004a 0x9c00d85410052)) (q (w 0x16c00240258016 0x9e005835302fe 0xd540ac8c590605 0x6c0128027025e) (w 0x18dc14540278016 0x9ec06f860d05da 0x62c0ba806d060a 0x5fc00284ef00aa)))))) (q (q (q (q (w 0x2c04d83530036 0x14031800a800b 0x29fa014c027004a 0x17fc18b80570f72) (w 0x740da84a30be2 0x6b40f38a751d56 0x644191848904b2 0x26c002802900a2)) (q (w 0x6c013802506a6 0x4fc72340058016 0x2c002809b020e 0x2e2b18544800b) (w 0x1200dc005059a 0xd0200ec5630a8a 0xb342b180050452 0x9e0ba809a804b))) (q (q (w 0x4ac04985010809 0x1e7440f88031076 0x20443e88839028e 0x33400d80270286) (w 0x6e0128061004a 0xc4c14681691d55 0x1722012c37d06fe 0x1f42013c1b3013e)) (q (w 0x6c0ac8351004a 0x6c0c5809a8037 0x760f7801c804b 0x51c198833f0825) (w 0xae73283808053 0x5a411c88791ac5 0xa34755833300fa 0x142da81c70056)))) (q (q (q (w 0x138c09c402b8ac6 0xbf44868109031e 0xccc146801f05ee 0x38408481d8803f) (w 0x7c2b380c70032 0x6a416782e50056 0x16d40e382290566 0x1ec200fc563000a)) (q (w 0x3c4074825d098e 0x9400d8029003e 0x386200fc1ef003a 0xf341678f230502) (w 0x7400f81bb03c2 0x6e012801b000a 0xecc5e282370709 0x1405f8563017e))) (w 0x9678b8d8e803f 0x2f84176823d00f5 0xae07d803f0a62 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,36573695829037228316966937),(2,1884206),(3,1805962143481282566),(5,1117024664688582863),(6,1139547611097399503),(8,98967590600843),(9,98967590600851),(10,1058459173472329774),(12,8855450581309045489808),(13,1117024661198290990),(14,136355549667374),(15,13892935726),(18,9298244509318174285870),(19,103915124482205),(20,9334872254846915117210),(21,2810231492511438415680910661924769915194204298),(22,137451571200043),(23,9298212979171302752310),(25,139104395567159),(27,1472695771055865862),(28,307045703770550163687250190370),(29,9150666050926625734753),(30,68009715026031669142495374),(31,15100780689),(33,114363101986887),(37,32040334496790677607899159),(39,307039354954547733980399288348),(40,12282405043),(41,76171514199764861233528982),(42,16846266539),(46,14564294809),(47,136904701501593),(48,16107970707),(52,1135044011470151729),(53,12148170899),(54,16711606438),(58,2535548817784198423388617460539426),(60,99516339675270),(64,623994626214494543382991134758),(68,16980091061),(70,136905372565685),(71,1139547610694828239),(73,5302050823),(74,1117024664419745839),(76,1035928528602734689),(77,250),(79,12685058205),(80,132505043869831),(86,132506251927705),(87,2056427),(88,9150620989089882620001),(91,20771621578337623568665627213303169058),(92,9335088385292863995920),(93,30226724523551033238241306),(94,75264524637582724007378991),(95,15771983918),(96,138554572505136),(97,515043508537341656271311437958),(98,9298212968721781063760),(100,5111781311224202539306447967248430),(101,127007485567073),(104,8855473083354196598806),(118,247603725516224686323537100806),(122,131957100691555),(127,2515315927595765269110981363335202),(129,8523413666836244979726),(133,76171219020335036124225678),(138,16321753051493542756696070),(139,1135043453592666141),(140,623994626214476528984481652834),(142,14094483606),(144,10537361547),(148,10537361555),(149,647179),(150,2515283741154743727621145616498722),(151,2072801),(152,128653330300942),(155,606227),(162,623994626214476528984481685607),(163,2072827),(164,19940509272580542858443936838342459426),(168,16980091037),(170,1823983689890152463),(171,137450900242586),(172,103366039781530),(174,623996742093032377857737351310),(175,1342130966025822218),(176,15101272268),(177,10402898017),(178,309521583516948913874618408966),(179,1378131176279400466),(180,136349039394862),(181,123707273224246),(182,14564114486),(185,8389435452),(186,16845873323),(189,1085460978416574510),(191,11611234350),(195,11476754478),(201,9335178467730839502904),(204,75264155675692297979297873),(208,136904701501582),(209,91819019944070),(210,132503030603822),(211,98416089710726),(212,9150666051473898553478),(214,16845873331),(216,14905419600110310195234),(217,12684992669),(218,95117554827398),(219,99515601338502),(220,113811265773614),(222,1062944630352519214),(224,253),(225,109408588259375),(226,74962293187205209953534102),(229,255045873156951779398740230154),(230,309516747887696143326615240738),(234,139104932823221),(235,8892384599653551046801),(237,10847144912192706764806),(238,54978802999310),(239,58830784421895),(241,1841990940970115082),(242,58830448975883),(244,127005875298350),(245,127004801294382),(246,53331616178190),(247,235),(248,1035920284480225327),(250,30225064172451617707352070),(252,136904701501455),(253,1135033556780458010),(255,9298240006267967471818),(257,1135043460572577885),(262,1121523314097201198),(263,6510206993),(264,132506923581613),(266,14497234967),(268,9335106441476708581423),(269,481941788668846125),(272,1135044009792266420),(274,23576710133417695477161994),(275,6936795525814429106327),(277,30239120080915),(280,129204831494301),(281,6936795525814429106322),(285,264949393581915285490501992470),(287,14497136790),(288,168229104672791),(290,139104932954293),(295,138004280434854),(298,114363102445710),(299,113813011087502),(300,100617327837352),(302,14497235094),(304,2056419),(306,1925345),(307,5111763977948659571476252572344366),(312,14295441555),(313,100616858034311),(317,97318256042030),(318,97318255845422),(321,1625818158386462726),(331,14497251526),(333,247603725700723652258024210438),(334,10994736875882827579430),(335,1139547061005811892),(336,139100369076378),(337,1085491220020101280),(340,100608535552014),(341,264949393471234821048244518918),(342,16643825752),(343,1139547611097399374),(346,130307229155533),(348,307039355139001662269479469084),(350,1787947744971800582),(351,1499283),(353,927827845304074318),(358,129204562903086),(359,100067639189650),(360,118760544723082),(364,1130540411842781353),(365,851277097871843374),(366,127008694198414),(367,1058459725644046478),(384,9224425982533620301871),(396,74962293200719307437891782),(401,8892154900677513232430),(402,1125999973810520210),(403,118757322883146),(406,2072811),(411,1135030261064007696),(413,16322417255883433553510406),(415,137451101569178),(416,94018043166766),(420,1378131176212078610),(421,3221594155),(423,1053968768855891987),(428,76171477274750966800465974),(429,995414828620832910),(430,1117021365884354659),(431,74961887327287846869483654),(435,136904298438801),(437,1400987),(449,15089887040847741313058),(451,927821796849270799),(453,16712007884),(454,1085491219214500000),(456,68725986943053),(458,123315045737123897561153561),(462,103915459821614),(468,1468216364308684806),(469,1468229558448218118),(471,19940509272580543633283750776405155850),(472,1823976541990764550),(475,127008760717358),(476,657603620183785518),(477,2535548817783681846996160531939353),(483,1837534625711849512),(489,792727003308638254),(494,5963280979563838061115823297224710),(496,9224457533572756381742),(499,136904298872982),(501,9187564044321865908271),(506,247604632505755320172889169930),(513,30239791308823),(514,15053106180627580592207),(515,1117005969499996217),(520,74962256293718160435380270),(521,98968060395688),(533,623997044324487282064853745711),(535,1121523315976249390),(543,75264487744117118589935663),(549,121510599155912),(565,1085494515199189038),(568,127005875388462),(580,1085466478256726062),(582,1040455770146414638),(586,8523413689381267243055),(594,61057026490673648194641966),(595,131956428472400),(597,1085496714423746606),(600,623997044324487282064853655598),(606,827442),(607,9187451382855408959526),(613,9335174030111171952847),(619,7969808679346547925142),(622,68727597793372),(623,15503917263),(631,98967590625448),(640,1841990940500246534),(660,1085497268072366281),(667,132505379938449),(679,15053106169082507100239),(689,1917155),(690,1884387),(706,8634085146072768577628),(717,1621353597059530792),(739,136904701649103),(746,1139543212648317134),(755,66497856833785376934101137),(762,2028471242300489109506482273075206),(773,9187564043223227007144),(799,8892371099300633428145),(800,130304208887976),(814,1085491219147202705),(827,100060860121135),(828,1008906382290452540),(835,79724190720046),(836,544999333499256905),(842,1751918947952836614),(843,136905372786895),(848,222653386547206),(850,1080990919330226329),(853,14499591230488700059682),(859,3186983),(862,3186987),(868,3186995),(874,1035908187906162790),(884,15101190345),(885,131951194357894),(893,1053922586415644778),(909,1013423729370775712),(959,15053106169082507141192),(964,61964384938171274156474513),(971,623996742093032377856596476104),(975,544999333566062641),(991,1121528813870399686),(997,1751930493898776586),(1013,450386354170511374),(1014,15052993577442018426905),(1016,170157800778008369019537714943777166180358),(1022,54978735783953),(1029,1837523630058758169),(1058,1085462629361762350),(1060,544750442739634438176733528204),(1072,463901001410535466),(1084,66524144877606),(1091,3691192334),(1093,127007485771922),(1094,1121523863920238773),(1095,16712007833),(1109,16712106137),(1115,824241204979908742),(1122,481942341645951023),(1126,8389001245),(1128,1053968771675086944),(1130,123155772080155),(1135,58830784946218),(1139,9298212968724331462710),(1141,138553498763357),(1146,68727597662268),(1153,68727597580338),(1158,136351656902713),(1164,463924642386993199),(1167,8120623152),(1169,66528238936120),(1185,1135020363916157006),(1192,132506990280785),(1198,9150670557827942711496),(1202,13893034119),(1210,138001998069906),(1211,123705259122711),(1216,819734300642893839),(1219,68727597629496),(1236,127007687565462),(1240,5301985306),(1245,1085494518957400233),(1246,66526963687497),(1249,138555177107636),(1270,8389402704),(1278,544992186337779753),(1291,15089999657227509891106),(1293,68726658031645),(1298,1450044),(1299,1450040),(1303,1171482),(1310,3154403342),(1311,563008782595235866),(1318,12013437026),(1325,237582),(1328,623994626214332394553543131192),(1335,136905372786904),(1341,58830046773327),(1355,355825054036115463),(1390,132505983983792),(1391,127558852821199),(1397,59380809392170),(1429,100610615935023),(1444,1116992771535577142),(1449,127007485812883),(1451,8389599285),(1452,8389361717),(1453,14315123789751940145186),(1458,14905419600110645796898),(1461,819754099772031030),(1487,1008925625757204537),(1490,463901001343385614),(1494,8523413684425008275478),(1496,8892384612848361922736),(1497,98416425255046),(1506,127008761307302),(1513,29922832695026112912244742),(1516,127008760782983),(1519,132503030833198),(1529,5301985302),(1530,1008892086827352125),(1536,16107405339),(1547,9298244509318241452204),(1555,5301985309),(1560,58829241442374),(1569,1053968768856514614),(1571,31738066224962816346284066),(1572,76473782584190414391574709),(1581,9298280541413661024423),(1598,114363102478478),(1600,58830784872486),(1604,1135035757279961163),(1613,1085491219280551951),(1617,9298280541963685331113),(1619,927841582420713487),(1621,1135020366264647741),(1626,58830852251686),(1629,927827294809759832),(1634,9298244509314483322985),(1644,136904768463029),(1659,9298212968722586370140),(1663,9335178537559492362413),(1664,8120664119),(1697,1053941280395296874),(1701,1085497266461343889),(1715,1035926881885814886),(1716,463901001410535438),(1719,9150620988537844391975),(1721,136904768544919),(1722,43435675926575),(1725,94018513068170),(1732,58830382293009),(1734,3154329617),(1737,68727597793340),(1738,1121523315305406631),(1750,136905574195431),(1752,1085497267669303441),(1764,8855085728705661911054),(1768,136905372278937),(1775,13282196221657587449894),(1779,68727597703228),(1788,1121528812594897041),(1794,1080992558731542542),(1797,15053083652733704405030),(1808,1135043453593067608),(1809,66524144853009),(1815,43434400669721),(1817,1135030261869453400),(1822,9187527987488173162550),(1823,96768164479022),(1829,1135043461646057528),(1834,1121528813870096557),(1835,1080990366620311591),(1843,1121528812259319953),(1855,1135043459364593742),(1868,9298276037814302588978),(1875,114363102093451),(1877,96768432914478),(1882,1040455771018895529),(1891,127005875372078),(1894,131955220144143),(1897,116010692018355),(1902,136905372786913),(1904,13282407900186258718760),(1905,131951596871737),(1915,43985767284783),(1919,2957639),(1935,96768433111086),(1936,96768432128039),(1937,93469629595694),(1938,1747464832456163372),(1948,59380809195562),(1964,7969682573058819367055),(1972,131951059394574),(1978,56631425966121),(1991,16711885004),(1992,8634085146068742012954),(2001,9335169526511208890573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2494671 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x34043ea8de70f8d 0x183413885368063 0x83c064875f0e7e 0x209c40388150006) (w 0x141db83410f4a 0xe18980bf0ac6 0xd040bf80c914c1 0x2fc2b18005076e)) (q (w 0xc0e08625006b 0x154294802b0626 0x94277818702ea 0x26c1db834102fe) (w 0x1400d85630382 0x27b2001c0bf003e 0x1f1c020c0c912a2 0x141db83410faa))) (q (q (w 0x20f202bc0bf0ac6 0x15c00188130082 0x9427781870056 0x14a40ba817f0382) (w 0xd0404d801b00aa 0x2fc2b18005076e 0xd43128cf68007 0x15447580570626)) (q (w 0x6c0e0809b0006 0x312015c0bf003e 0x18346d88625087a 0x15418980c9006a) (w 0x70404d83b70682 0x7c002801b0ac6 0x1de2015c02b017e 0x20f441a88051436)))) (q (q (q (w 0xc473802b006b 0xe05f801f0382 0x13bc03583b70681 0x1400d8563004a) (w 0x2fc0e0800302fe 0x51c01481568007 0xf842c5811c804b 0x3c407484130956)) (q (w 0x2bc166833f064a 0xc002801b08d6 0x4244868bac8053 0x117422981c500ba) (w 0x137c31f8bb102da 0xae00285630766 0xfc00880ab1e45 0x460d98027013e))) (q (q (w 0xc40088d0111cd 0x158c00283b706a2 0x5a45128eaa8023 0x11ac1a8802b0022) (w 0x289416d4011800a 0x440ac402786a2 0x1400d846b004a 0x712008c0290006)) (q (w 0x2ec40dc845d1766 0xae00283b70c7e 0x9740558add0bcd 0x89c00780e3108a) (w 0xb3c76984130912 0xbe2018c00508d6 0x289c13389750212 0x362439440418626))))) (q (q (q (q (w 0x1043e787c50f8e 0x25dc17c404182f6 0x156056816b121a 0x201439e8d891025) (w 0x5ec02a8041106a 0xc40df806b036e 0x6b4159846b004a 0xc04d802b076e)) (q (w 0xa42b18011000a 0x3c8417b40318036 0xd4189891f051a 0x94015803111ce) (w 0x44159856308d6 0x1400d80030052 0x6a2008c36b0007 0x6e00281290242))) (q (q (w 0x1ddc1c08313022d 0x3aac146801b11ce 0x140c1807d076e 0x158c0088003027e) (w 0x6e0e081ef003a 0x3aaa00ec0ab0771 0xc008813f145e 0x1400d863f004b)) (q (w 0x1de2014c1ef0ac6 0x20f441a8805147e 0x3c8a015c8e7123e 0x48400e81eb145e) (w 0xa340d2802b0252 0x7bc01481c1004a 0xc09f80050036 0x3ad476340038022)))) (q (q (q (w 0x98404d40118822 0x1400180110037 0x26ec12c84708023 0x4405f817f0ac6) (w 0x11c200ec0050006 0x440f4801d0646 0xbb2001c0050006 0x8fc08e865501ca)) (q (w 0x10bc277858d00d6 0x5d40bf80bf0ac6 0x4600280030136 0x197c17584ad01e5) (w 0x1ac00885890cb2 0x2fc2b1842f09de 0x460bf80050006 0x18dc2c68655052d))) (q (q (w 0x2fc2b1842f09de 0x76001817f000a 0xbb400e85891ae5 0x5d4035801101be) (w 0x158c21784ef0136 0x2fc001817f000a 0x221c702874e8023 0x3d6400ec0bf0fa2)) (q (w 0x10bc277865b05d6 0xc0bf80bf0ac6 0x72012c07d000a 0x35ec00e402989d2) (w 0xa403e8187004a 0x38fc1d1807d0156 0x61c00f80110b26 0xc05f85630682)))))) (q (q (q (q (q (w 0x6840014011800a 0x76002801104fa 0x6c40be830f05f1 0x14443508a7b0c32) (w 0x17740498e050176 0xf942e28f391862 0x207c41988031076 0x84c40887d10f3a)) (q (w 0xe8c00e8061017e 0xa84008827b0b26 0x13bc169834100d6 0xc05f8563085e) (w 0x12008c17f000a 0x4405f8563076e 0x1a94092401186d6 0xc94130801d9116))) (q (q (w 0x26a200fc011000a 0x6cc0ac82271da6 0xc1d9820d0026 0x9600f8011000a) (w 0x151c40a8bf50cf1 0x137c02f88eb098e 0x1400181c10b8e 0x151c33c4025804a)) (q (w 0x7042e3805f11d6 0x196c26380050006 0x5641a8809f05d2 0xc00f802500d6) (w 0x54209401f8022 0x2bc1668231064a 0x960138232802b 0x5e420b81bd032d)))) (q (q (q (w 0x3e3c270807702e2 0x6cc001825d09d2 0x5641138ed301c6 0x123401280130366) (w 0x4400280150ac6 0x6642534015803e 0x6d412d839d0d0e 0xc0e088eb06f2)) (q (w 0x30040c14025800a 0x94009839d00fa 0x9e2a38584804b 0x89c769825d098e) (w 0x704475802502b2 0x142b1848d002a 0x9600f81ef0022 0x1f400c82150309))) (q (q (w 0xde40da839d0d0e 0x6600184e10382 0x96c78f8d9505a1 0x123400c800f0026) (w 0xc27080050ac6 0x89c76983e68027 0xc012801302b2 0x7bc00a801f0022)) (q (w 0x3c7c25282b08027 0x25d40bc85890896 0x22ac7c7812500de 0x19642d28159034e) (w 0xb9c00280030cb6 0x27c0ac806b05ca 0x4c19f81bf0376 0x38cc5cf40158022))))) (q (q (q (q (w 0x196c1be84c709c2 0x9a00cc35105d2 0x196c26384e111d6 0x70400c815905ce) (w 0x4c00a833f015e 0x4e0088003003e 0x7bc2b18b530039 0x40a00ac013000a)) (q (w 0xb0c0d186fb070e 0x6600281290242 0x1f4755828d0181 0x7bc2b180190306) (w 0x4c00a813f0382 0x6c5ec40138022 0x4400981eb1e46 0x39c1e94011800a))) (q (q (w 0x39545ef8053044e 0x158c25882d90c16 0x140f7809b0382 0x561738dac8027) (w 0x3b744758cbb1f21 0x56409f80790d2e 0x29bc0d284c7002a 0x4c0df8cd9182e)) (q (w 0x158c12784b103d6 0x442cf81ef0136 0x4600280030382 0xc00881e900d9) (w 0x12c0c14003800a 0x2540014005830a 0x140478ecc8023 0x1f443ce80110aca)))) (q (q (q (w 0x4e2db8003105a 0xd3c08983610555 0xe04068837d0522 0x4b410d80ff009e) (w 0x4c07a88331902 0x207c3e8882d1cae 0x190c00186690f3a 0xc2c17b40138022)) (q (w 0xd9414e4015856e 0x55435f8b6506fe 0x7fc1ef8137057a 0x3b34048808b05be) (w 0x20ec2db800500fa 0x207c3ce87fd0e76 0x86c0a480b68033 0x6400dc0f51066))) (q (q (w 0x20b441d8e57002a 0x4c3ce881f0fa2 0x4432180030aca 0x18a42cd864e8027) (w 0x1f2c5e984cf0dfe 0x170c05c804d0326 0x17641a7810f0b82 0x9a414f81850306)) (q (w 0x20ac1a8828f04da 0xc4c7118d01123e 0x35bc0e881cf0392 0x7600181470336) (w 0x2d9443c82c102a9 0x7e3cc88351036 0xf7c09682570f15 0x32d42e283a30ad6))))))) (q (q (q (q (q (q (w 0x25c00f85611902 0x545d2886100fa 0x32d42b582aa803f 0x141a781130522) (w 0x67400a81851ad2 0x208c1ae80fe804b 0xe041bf891f048e 0x7c0ce802504d6)) (q (w 0xaac0aa8278803f 0xbec1608b650226 0xc4c43c891f03ee 0x205c417882b1ace) (w 0x7400a801f0f2a 0x7600186690066 0xd441bf803906f9 0x17142ec8401053e))) (q (q (w 0x772013c66915d6 0x1872014c26f04d2 0x45431486cb0692 0x8c003c2ab000e) (w 0x1e041358185069e 0x16642c187cf043e 0x310c3e480290afe 0x118412a402b8f9a)) (q (w 0x1fac3e2807d0063 0x160c1d1802b0cee 0x1ff439480270052 0x1f3462187d30f9e) (w 0xc00e87810f92 0x175200ec013065a 0x399c400402b8996 0x1c8a01ac7391a86)))) (q (q (q (w 0x4b42ec878b1a96 0x23146408aeb0ad6 0x25c042828d006a 0xe60e88ba510c2) (w 0x231410d856b01fd 0x9ac01a83810ac2 0x6740128097010a 0x9632181d10072)) (q (w 0x1ffc7178dd10ead 0x359c3fe87371cce 0xcc0128795102e 0x1a5479240258cd2) (w 0x2bac2e281d30802 0xe9c141403384f2 0xcc1348c811bbe 0x34c0f28291051e))) (q (q (w 0x26c45f980970cee 0x5b462187cf055e 0x19a401287810f9a 0x7401580258c86) (w 0x7600985650006 0xbea002ca3d0009 0x5448f8b5b0f96 0x25c20387fb0f16)) (q (w 0xf240e640158116 0xc4c68089870c9e 0xadc18682f68057 0x85c1fa823a806b) (w 0x32044fe812d043e 0x1e9441388370ac2 0x6c201cc1d1006a 0x23141d889fd0ad6))))) (q (q (q (q (w 0x44c10f82170ac2 0x28f45d28005069e 0x1060e88035030a 0x382a025c461066d) (w 0x44c100821f0a02 0x6146b48ba5069e 0x1c12026c1d10afe 0x193c1e4859b0d42)) (q (w 0x18940e482f5130e 0x804327404f8226 0x9dc13c82ab062a 0x59201ac04f006a) (w 0x18941a783131246 0x10a020c0410122 0x67c020404388c2 0xe418982fb05ee))) (q (q (w 0xc4402403983a2 0x1cf41d1807d012e 0x20d43fe8919009a 0xe441187a106ba) (w 0x247c148802a8063 0x205c41788310c4a 0xe600180310f2a 0x77c2ee804901d9)) (q (w 0x1065d28aeb0b8a 0x23d433884090be9 0x12606e833b05ae 0x1240e980231901) (w 0x18740c2818303ca 0x1dfc47a40498d12 0xcec28087c705ae 0x2440458ca702ba)))) (q (q (q (w 0x1a2406e804900fa 0x1f4c5a487cf0c3a 0x1f341ac87d51886 0x7bc01c87810f92) (w 0x13e00e80130006 0xc0e88f8f097d 0x15fc1e083a880a7 0x12a02ac1d11232)) (q (w 0xe2a025c43d1936 0x1cda02bc5810b2a 0x25c04287ff1cce 0x142b0804c80b3) (w 0x10c02b4005947a 0x1b9c02a85610e72 0x14c0cf82c10a02 0x1f40e880810736))) (q (q (w 0x21404580970122 0xaac02040438006 0xbf406c82d51eea 0xf041d7818105f6) (w 0x1e2c2b088c51902 0x10c40088070ff6 0x1404880970116 0x106001864303a2)) (q (w 0x972021c36303e9 0x43c3ab84e90442 0x13602081850212 0x1904119800f07f1) (w 0x31f4306839b04c6 0x359c23082a51bf2 0x21402c87ff0e6e 0x104026807d012e)))))) (q (q (q (q (q (w 0x13c00e81ef0006 0x8c3f8400f8026 0x11bc77b87c7074a 0x774146860f087a) (w 0x1ca40c2818301a6 0x329c3c087c90ffa 0x1ff43948e670f8a 0x1e041088b6b1c7a)) (q (w 0x13f4339404d8f92 0x18b430e861b05ae 0x15e3e482430396 0xf041008501078d) (w 0x320465a82770046 0x15c71e865e80b3 0x60c1a781e500b2 0x1f543c08643030a))) (q (q (w 0x1f3c62187cd02da 0x2604230814480af 0x15c02dc07d194e 0x1f343ea804d0f9e) (w 0xc00e804f001e 0xa82007c0130aca 0x17a441680530566 0x460078011048a)) (q (w 0x4441681d10031 0xc00782d30aca 0xf0411240118fa2 0x22462480948027) (w 0x6c41d4019828e 0x254321879d103e 0x20b416981d10032 0x3c00180110fa2)))) (q (q (q (w 0x66088822a8023 0x85c10f81c907e9 0x6e13a8277030a 0x1d5c07e87890119) (w 0xdfc188877306a2 0x21439b8381119a 0x1e5416980030036 0x135a00ec831102e)) (q (w 0x50427487730312 0x42408787cb0eae 0x1363ca81850306 0x13e136801902a9) (w 0x2d945ad8737009a 0xb4c01c801d0ffa 0x1e540018011001e 0x760f7882b102e))) (q (q (w 0x14e0ea835b055d 0x1184029891f105d 0x25c04287ff0e6e 0x1e54169801b00fa) (w 0xae4680401b902e 0x1343e5882f0282 0x1cdc02781850306 0x2d945ad8291051e)) (q (w 0x74334801b0ffa 0xb4c3ca88171056 0xc0f78011001e 0x15841a5815e8037) (w 0x140435f86e700aa 0x640488097057a 0x35a4023819d03a2 0xc00d801d90c2))))) (q (q (q (q (w 0x2f4c662857e808f 0x2440458291051e 0xb4c0df8019000a 0x190c023828d03a2) (w 0x7bc008800f0072 0xaba00cc0030036 0x754002809715ba 0x7c14680030c86)) (q (w 0x74400c8669003a 0x7bc008800f0036 0xd3c0e540058006 0x9dc0c2821f042e) (w 0x16c3e7401984ea 0x16414781ca8037 0x1f243c082d30c86 0xd645a48048803b))) (q (q (w 0xd3c0f2801d0fa6 0x6c0c281830032 0x1f243c082d30faa 0x6e3e78c430f9a) (w 0xe8c2e280291901 0x118463e825507be 0x6403e8ca71302 0x310c3e687c905a6)) (q (w 0x8c2c140198f9e 0xd3c0f283b10396 0x160a00ec1850306 0x74136826b025a) (w 0x19a400c828f16ca 0x1f3462187cf0036 0x7bc00287810f92 0x3c16980030022)))) (q (q (q (w 0x3e312802a800b 0x3d448c80130afd 0x3202008c1d10f3a 0x20043c588c50026) (w 0x19740fd880c8027 0x1ffc41687370eae 0x43c0018d8d1362 0xc200cc13f0302)) (q (w 0xc0f780190082 0x22c00c8011000a 0x4fc4d881810306 0x6600181ef000a) (w 0x141c28981290ee5 0x31f475383df0daa 0x2e441684610142 0x6e09f87ff0e6e))) (q (q (w 0x9200ec12d1901 0x1ce4230801f00a6 0x1c8a00fc1d10cd2 0xf0412a822508c2) (w 0x7c4628c810746 0x744009401f83a2 0x4c00f80108027 0x43c03e808b0036)) (q (w 0x6046c689b10306 0x1400c8003027e 0xfe463e401183de 0x342308ea71f46) (w 0x3634394816d0fa2 0x60c03e89b10f8a 0x7bc0018005027e 0x118408c400d8022)))))))) (q (q (q (q (q (q (q (w 0x1f1403e800d0fa2 0x36344d881830e52 0x4fc0088c430f9a 0x16001800503de) (w 0x201400a826d123d 0x100c13b400d812e 0x4e0e1823e8023 0x1e7440f800f1071)) (q (w 0x200c33b883b0522 0x1894491800e802b 0x13a4009400f8626 0x43c08488330eb6) (w 0x200c00181ef030a 0x52009c0031d9a 0x1400980030af2 0xdc1d540138382))) (q (q (w 0x35d4213812b077a 0x28f42bc80159912 0x61408981110006 0x6e15582788033) (w 0xdf200fc30b05ea 0x20d4411801f0086 0x60c0898111147a 0xc0c280110522)) (q (w 0x15e40088291001e 0x3e0018a3d030a 0xf942a384c7064d 0x62008c2031026) (w 0x158c001842b001e 0x39fc01a8804801f 0x3c3fd8801100e 0x60c51e81110226)))) (q (q (q (w 0x158c2158579030a 0x4c215800d0006 0xc2b181c1000a 0x82424a400d83de) (w 0x7bc2b18bc515be 0x360018005001a 0x101433b8b570705 0x10ac3e987c90f02)) (q (w 0x3e3ea87c50ac6 0x1f44007802f0f8d 0x34002800303de 0x340b684df0382) (w 0x285c1ca4005800a 0x452006c3bb06fa 0x34c0a785011016 0x2d5c1c18404801f))) (q (q (w 0x6613983068027 0x1b200fc3671801 0x1d6c11f888f0b12 0x207c2a787ed098e) (w 0x47c3ad40259022 0x207c2a787ed004a 0xdf450b88110722 0x20ec401879d103e)) (q (w 0x8fa012c0030522 0x13a4447811f0b12 0xac1dd875a8057 0xa3c148802500da) (w 0x200c3ce881f0006 0xc0ee88111076 0x78c1ca4025903e 0x6144d8875b03ca))))) (q (q (q (q (w 0x9407a843f03da 0x200c3ce881f0006 0x9641988111076 0x9441c80130fd5) (w 0x3b34401883b1022 0x140e0881f0f3a 0x26c2009c1ef0006 0x207c0018dc9003e)) (q (w 0x392a012c8030f3a 0x97426384e31dc6 0x59c48184791072 0x20ec5ab8b5b0d92) (w 0x26c408480d3025e 0x9441c87eb030a 0x1e7440f800305de 0x12430d40259006))) (q (q (w 0x4c76680248057 0x270a009c003000a 0x7042cf87bf111a 0x4c00281ef0ac6) (w 0x1640e3806c804b 0x9a402c402f83ca 0x34c2b081e50066 0xe440064031947a)) (q (w 0x3405e8756801b 0x42440b8831101a 0x2cac148828f17e6 0x1d6201ac097147a) (w 0x3641b880f001a 0x1d4c0f2810d0675 0x15a40d7881b097a 0x1584017403781a6)))) (q (q (q (w 0xbbc01b800d005f 0x26c45f980d30c86 0x28f45958291051e 0x42401a80bd012e) (w 0x6a006c1ef17e6 0xa445ad86b703b6 0xf0477f83a88037 0x9b46408cb51bbe)) (q (w 0x293201ac5610122 0x71c0e583090c5a 0x42406981e500b2 0xa4401a81850306) (w 0x3b8201ac561051e 0x3dd4355806d0e02 0xdfc1c0836506c6 0x201c2b080350c86))) (q (q (w 0x1ffc3fd878b1002 0x7bc321800d006b 0xd9c50d8772801b 0x7bc418882b0e6e) (w 0x1ce41b38130806f 0xdc0178003012e 0x2cac0698293147a 0x25c3218bf31362)) (q (w 0x3401a800303de 0x190c0f780250382 0x3600980050006 0x2d6c1d886b707b9) (w 0x9651e829116ca 0x25c6448a970029 0x26c406981c10af2 0xc04b8a3d17e6)))))) (q (q (q (q (q (w 0x4441a401583de 0x23d40b980748023 0x26f4623864f06f6 0x1872017c62516ae) (w 0x59c6ba82790b7a 0x6c36480230042 0x2024407803596b6 0x445ab8625005e)) (q (w 0x7042bc82ef002a 0x2fcc4d880d30212 0x7bc5958097147a 0x46002800d0006) (w 0x84017c15f04f1 0x2d6c01286bd0002 0x1de2000c28f01a6 0x3439e8a5b007e))) (q (q (w 0x28f440d8000804b 0x25c51e8034806f 0x15ac3cf8172806b 0x2d5c3128037006a) (w 0x34c1498025002a 0xbbc5f989b11656 0x7bc00180970af2 0x240a008c0050022)) (q (w 0x2440b280db01b2 0x137200ac181030a 0x187428882790b76 0x34c00d81670042) (w 0x6e5ad86c902fa 0x8606a80d70c3d 0x2d9400d81550305 0x59200dc0150042)))) (q (q (q (w 0xde3f580258122 0x2d5c00a80210036 0xbbc00181ef1002 0x250c3c587fb0af2) (w 0x44403800d100a 0x364a00dc0050382 0xe342ec818d1956 0xe623788071b62)) (q (w 0x8401c828d006d 0x1fe43fe80150e5e 0x20144a188070036 0x70400887fb0f16) (w 0x4600680130006 0x6200dc32d1079 0x84404c8bf30212 0x20542b280030036))) (q (q (w 0x6613285650baa 0x1400c85d5100d 0x442b2800d0026 0x1fac14780308033) (w 0x2fcc4118835105e 0x6e04b8a3d1362 0x86415984bd001d 0xbbc04c8009002e)) (q (w 0x4fc04b8a3d17e6 0xb446f40099362 0x203c40688d502a2 0x6c4d8813f0012) (w 0x26001812f028e 0x9a464083a7000d 0xa3c14881e50066 0x209c41b87eb0ac2))))) (q (q (q (q (w 0x34c00d80091062 0x25c5f989b1147a 0xaaa003c00305de 0xacc011861d0c52) (w 0x84c13481571902 0x79414782910066 0x60c3f5813f01a6 0x72004c561030a)) (q (w 0x32d2007c26b04da 0x187401386470052 0x33fc18082b300a2 0x3c1bf838106a2) (w 0x20040a385610012 0x1fec3c58805100e 0x1400c80070ffe 0x3400880030026))) (q (q (w 0x1fac5ab8000800f 0x651e8817105e 0x2c45ac80170535 0x208c33488130406) (w 0x11bc0c6838c8013 0x309c09587790012 0x1ff43f5873d051a 0x34c09f8a3d1046)) (q (w 0xc04b8bf31362 0x72c35e802e8013 0x28f43f5828f16b6 0x15f41d3833a801f) (w 0x3c2b58569097a 0x40048b570256 0x2fcc4d88a3d01a6 0x16dc00182ef012e)))) (q (q (q (w 0x60c0a7800e8003 0x2600a802116ae 0x39fc00a8021004a 0x1ffc3fd878b100a) (w 0x19a400185b70002 0x1874120837c8003 0xec431683630d9a 0xa3c02c81d30396)) (q (w 0x20bc1ae87eb03ca 0x25c51e8823106a 0x3e5f989b101a6 0x205c41580350fd5) (w 0x26c40698097147a 0x1584015401797e6 0x263128a3d0012 0x32d40f281d30675))) (q (q (w 0x15ac2b4881b097a 0x18945ab80170012 0x26c451e80d3001e 0x92007c09717e6) (w 0x39fc00480150042 0x1ffc3fd878b100a 0x1c3348001001e 0xbbc001800d0022)) (q (w 0x2042000c013000a 0x3da441d801f0196 0x1e0fc80030306 0x42a006c0690551) (w 0x3403e80850096 0x7bc00180070b3e 0x1e0e080050002 0xc0368c5b03e1))))))) (q (q (q (q (w 0x7c4036400d92ca 0xc154828d1946 0x42c1f5806c801f 0x3c03e80850096) (w 0xc0e08007001a 0x7bc002800112ca 0x40f7800a800f 0xf4061400b800e)) (q (w 0x3622f818d00ce 0xc14159812f1d31 0x3460081810212 0x1ba439d86eb013a) (w 0xafc40f87fd1022 0x7bc01d80030f3a 0x1400080070016 0x2e002800112ca))) (q (q (w 0x222a006ce211025 0xc8415f875f023e 0x131c32686530c4a 0x2d438d400f89be) (w 0xb740b0873d03ae 0x3c3d0800d0ffa 0x2b7c2638595055a 0x70400183b309be)) (q (w 0x1c00281ef0ac6 0x2c2006c0010016 0x3e41e881302c6 0x244010833b0c39) (w 0x245ab8625002a 0x23444068809102a 0x11400780990f1e 0x2615f82ef06be)))) (q (q (w 0x6b404e81051091 0x4fc18288b700a2 0x60c15184b509c6 0xe6c20b841b056a) (w 0x1e5c18c895d00fa 0x11740ae86e90136 0xafc4b281c10012 0x1c006800b0006)) (w 0xf780050002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h32 h45 h55 h56 h57 h59 h61 h64 h79 h92 h95 h96 h97 h107 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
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
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2494671 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4109,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),(R u34 Z1911 34),Z2898⟩,⟨(R u15 Z305 15),Z1167,(R u107 Z2094 107),Z3221⟩,⟨Z504,(R (R Z1388 u92 92) u95 95),(R u45 Z2294 45),Z3794⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4146 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,Z1962,(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185)⟩,⟨Z333,Z1215,(R u98 Z2157 98),Z3327⟩,⟨(R u107 Z554 107),(R u32 Z1413 32),Z2349,Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z4013⟩⟩,⟨⟨(R Z190 u66 66),Z1074,Z2015,(R Z3016 u121 121)⟩,⟨Z400,(R u57 Z1251 57),(R (R u107 Z2220 107) u123 123),Z3524⟩,⟨(R u15 Z620 15),Z1492,Z2435,Z3918⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4034⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1119 82),Z2047,(R u127 Z3152 127)⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),(R u107 Z2255 107),Z3641⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1512 32),(R u57 Z2499 57),Z3941⟩,⟨Z950,(R u45 Z1854 45),(R Z2779 u56 56),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1000 82),(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128)⟩,⟨Z310,(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),(R Z3225 u128 128)⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3810⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),Z2630,Z3989⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R (R (R Z1983 u47 47) u55 55) u167 167),(R u57 Z2969 57)⟩,⟨(R Z347 u79 79),(R Z1229 u96 96),Z2166,Z3424⟩,⟨Z575,Z1453,Z2370,Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u43 43),Z2690,Z4017⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1083 18),Z2026,Z3087⟩,⟨Z404,Z1264,Z2235,Z3553⟩,⟨(R u15 Z630 15),(R Z1496 u95 95),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3923⟩,⟨Z922,(R u34 Z1813 34),Z2735,Z4042⟩⟩,⟨⟨Z276,Z1130,Z2054,Z3177⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R u107 Z2259 107),Z3661⟩,⟨Z698,Z1525,(R u34 (R u18 Z2551 18) 34),Z3947⟩,⟨Z961,(R u45 Z1872 45),Z2787,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4137 u56 56),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1021 u92 92),(R u98 Z1942 98),(R Z2911 u128 128)⟩,⟨(R u15 Z317 15),(R u32 Z1187 32),(R u34 Z2132 34),(R u127 Z3255 127)⟩,⟨(R u15 Z524 15),(R u32 Z1400 32),(R u45 Z2332 45),Z3823⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1724 34),(R (R Z2645 u119 119) u123 123),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,Z1988,Z2991⟩,⟨Z363,(R Z1234 u96 96),(R u107 Z2201 107),Z3493⟩,⟨Z604,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2376 u109 109),Z3909⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1780 107),Z2696,Z4025⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1094 18),Z2039,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z411 1),(R Z1286 u121 121),Z2241,Z3582⟩,⟨(R u45 (R u15 Z634 15) 45),Z1500,Z2476,Z3931⟩,⟨Z935,(R u98 Z1829 98),(R Z2748 u119 119),(R Z4046 u56 56)⟩⟩,⟨⟨Z283,(R (R Z1150 u31 31) u151 151),Z2058,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z452 65),Z1343,Z2266,Z3691⟩,⟨Z718,Z1535,(R u98 (R u82 Z2577 82) 98),Z3954⟩,⟨Z966,Z1888,Z2795,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4142,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,(R u98 Z1949 98),(R u57 Z2932 57)⟩,⟨Z323,(R Z1205 u56 56),(R u98 Z2148 98),Z3319⟩,⟨(R u107 Z542 107),(R u32 Z1406 32),(R u45 Z2339 45),Z3854⟩,⟨(R Z829 u96 96),(R u98 Z1737 98),Z2656,Z4007⟩⟩,⟨⟨⟨Z176,(R Z4163 u56 56),Z176,Z176⟩,Z1069,(R Z2009 u119 119),Z3010⟩,⟨Z392,(R u57 Z1242 57),(R u107 Z2214 107),Z3503⟩,⟨(R Z614 u92 92),Z1480,(R Z2380 u109 109),Z3913⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z2706,Z4029⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1109 82),Z2043,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),(R u107 Z2250 107),Z3633⟩,⟨Z652,(R u32 Z1504 32),(R Z2485 u128 128),Z3935⟩,⟨Z940,(R u98 Z1839 98),Z2753,Z4053⟩⟩,⟨⟨(R Z295 u66 66),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2064,Z3209⟩,⟨Z489,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2275,Z3732⟩,⟨Z722,(R Z1552 u96 96),Z2594,Z3959⟩,⟨(R u18 Z971 18),(R (R Z1903 u97 97) u109 109),Z2802,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4110 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z985 18),(R u34 Z1916 34),Z2901⟩,⟨Z307,(R Z1176 u95 95),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3222⟩,⟨(R Z507 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3797⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4149,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1044,Z1965,Z2965⟩,⟨Z336,Z1218,(R u98 Z2158 98),Z3328⟩,⟨(R u107 Z558 107),Z1418,Z2367,Z3898⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2680,Z4014⟩⟩,⟨⟨(R Z191 u66 66),Z1076,Z2016,Z3071⟩,⟨Z401,(R u57 Z1254 57),(R (R u107 Z2221 107) u123 123),Z3525⟩,⟨(R u15 Z621 15),Z1493,Z2446,Z3920⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4036⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1120 82),Z2051,(R u127 Z3154 127)⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),(R u107 Z2256 107),Z3642⟩,⟨Z671,(R u32 Z1513 32),Z2511,Z3943⟩,⟨Z951,(R u45 Z1860 45),Z2781,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R Z2908 u119 119)⟩,⟨(R u15 Z314 15),(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),(R Z3226 u128 128)⟩,⟨(R u15 Z513 15),(R u32 Z1395 32),Z2329,Z3813⟩,⟨Z816,(R u34 Z1714 34),Z2636,Z3993⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4153,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u57 Z2971 57)⟩,⟨(R Z348 u79 79),(R Z1230 u96 96),(R u107 Z2197 107),Z3488⟩,⟨(R (R Z588 u16 16) u140 140),Z1455,Z2371,Z3902⟩,⟨(R u18 Z893 18),(R Z1770 u43 43),Z2691,Z4018⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1087 18),Z2029,Z3091⟩,⟨Z405,Z1267,Z2236,Z3559⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1497 u95 95),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3924⟩,⟨Z924,(R u98 Z1826 98),Z2736,Z4043⟩⟩,⟨⟨Z277,Z1132,Z2055,Z3194⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),Z2261,Z3668⟩,⟨Z701,Z1532,(R u34 (R u18 Z2557 18) 34),Z3949⟩,⟨Z962,Z1875,Z2788,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u98 Z1943 98),(R u57 Z2920 57)⟩,⟨(R u15 Z318 15),(R u32 Z1190 32),(R u34 Z2134 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u15 Z529 15),(R u32 Z1401 32),(R u45 Z2333 45),Z3847⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z4001⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4158 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,Z1991,Z3003⟩,⟨Z384,Z1235,(R u107 Z2203 107),Z3495⟩,⟨Z606,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2377 u109 109),Z3910⟩,⟨(R u82 Z901 82),(R u107 Z1789 107),Z2697,Z4026⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1103 82),Z2040,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z417 1),Z1288,Z2242,Z3602⟩,⟨(R u45 Z637 45),(R u32 Z1501 32),Z2479,Z3932⟩,⟨Z936,(R u98 Z1836 98),(R Z2749 u119 119),Z4048⟩⟩,⟨⟨Z287,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2059,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z455,Z1344,Z2267,Z3692⟩,⟨Z719,Z1536,(R u98 (R u82 Z2583 82) 98),Z3955⟩,⟨Z967,Z1894,Z2799,(R Z4095 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R u98 Z1950 98),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185)⟩,⟨Z329,Z1211,(R u98 Z2151 98),Z3321⟩,⟨Z546,(R u32 Z1407 32),Z2341,Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),(R Z2670 u56 56),Z4008⟩⟩,⟨⟨⟨Z184,(R Z4164 u56 56),Z184,Z184⟩,Z1070,(R Z2010 u119 119),(R Z3012 u121 121)⟩,⟨Z396,(R u57 Z1245 57),(R (R u107 Z2217 107) u123 123),Z3505⟩,⟨(R Z615 u92 92),Z1482,(R u127 (R u107 Z2414 107) 127),(R Z3914 u56 56)⟩,⟨(R u82 Z907 82),Z1799,Z2707,(R Z4030 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1113 82),Z2044,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R u18 Z1299 18),(R u107 Z2252 107),Z3635⟩,⟨(R (R Z666 u79 79) u109 109),Z1506,(R Z2486 u128 128),(R Z3936 u56 56)⟩,⟨Z941,(R u98 Z1840 98),Z2761,Z4056⟩⟩,⟨⟨(R Z296 u66 66),Z1156,(R u57 (R u45 Z2070 45) 57),Z3211⟩,⟨Z491,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2281 45),Z3756⟩,⟨Z723,(R u32 Z1617 32),Z2598,Z3960⟩,⟨(R u18 Z972 18),Z1905,Z2804,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4112,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z997 82),(R u34 Z1917 34),Z2904⟩,⟨(R u15 Z308 15),(R (R Z1177 u95 95) u119 119),Z2117,Z3223⟩,⟨(R Z509 u66 66),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3799⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),Z2623,Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1046,(R (R (R Z1979 u47 47) u55 55) u167 167),(R u57 Z2966 57)⟩,⟨Z342,Z1224,(R u98 Z2160 98),Z3382⟩,⟨(R Z559 u79 79),Z1447,Z2368,Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,Z2681,Z4015⟩⟩,⟨⟨Z194,(R u18 Z1077 18),Z2018,Z3085⟩,⟨Z402,Z1256,(R (R u107 Z2222 107) u123 123),Z3545⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z1494 u95 95),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3921⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4038⟩⟩,⟨⟨Z244,Z1126,Z2052,(R u127 Z3165 127)⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),(R u107 Z2257 107),Z3644⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1515 32),(R (R Z2538 u97 97) u121 121),Z3944⟩,⟨Z952,(R u45 Z1866 45),Z2782,(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z2909 u119 119) u128 128)⟩,⟨(R u15 Z315 15),Z1182,(R u34 Z2128 34),(R Z3227 u128 128)⟩,⟨(R u15 Z517 15),Z1398,(R u45 Z2330 45),Z3816⟩,⟨Z818,(R u34 Z1721 34),(R (R Z2641 u119 119) u123 123),Z3994⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4154 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,Z1985,(R u57 Z2972 57)⟩,⟨(R Z352 u79 79),(R Z1232 u96 96),(R u107 Z2198 107),Z3489⟩,⟨(R (R Z590 u16 16) u140 140),Z1464,Z2374,Z3904⟩,⟨(R u18 Z896 18),(R u107 Z1777 107),Z2692,Z4020⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1088 18),(R Z2034 u56 56),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z406,Z1273,Z2239,Z3560⟩,⟨(R u15 Z632 15),Z1498,Z2465,Z3926⟩,⟨Z926,(R u98 Z1827 98),Z2746,Z4044⟩⟩,⟨⟨Z281,Z1135,Z2056,Z3197⟩,⟨(R u65 Z449 65),(R Z1337 u92 92),Z2262,Z3670⟩,⟨Z702,Z1533,(R u34 (R u18 Z2560 18) 34),Z3952⟩,⟨Z963,Z1881,Z2793,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4140,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1025,(R u98 Z1944 98),(R u57 Z2921 57)⟩,⟨Z319,(R u32 Z1196 32),(R u34 Z2135 34),Z3317⟩,⟨(R Z536 u43 43),Z1403,(R u45 Z2335 45),Z3848⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1735 98),Z2647,Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1064,(R Z2005 u119 119),Z3004⟩,⟨Z387,Z1236,(R u107 Z2205 107),Z3496⟩,⟨(R Z612 u92 92),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2378 u109 109),Z3911⟩,⟨(R u82 Z902 82),(R u107 Z1790 107),Z2699,Z4027⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1107 82),Z2041,Z3111⟩,⟨(R u1 Z420 1),(R u18 Z1290 18),Z2243,Z3613⟩,⟨(R u45 Z638 45),(R u32 Z1502 32),(R Z2482 u128 128),Z3933⟩,⟨Z937,(R u98 Z1837 98),(R Z2750 u119 119),Z4049⟩⟩,⟨⟨Z288,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2060,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z486,Z1349,Z2268,Z3696⟩,⟨Z720,Z1545,(R u98 (R u82 Z2586 82) 98),Z3956⟩,⟨Z969,(R (R Z1899 u97 97) u109 109),Z2800,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z1955,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185)⟩,⟨Z330,Z1212,(R u98 Z2152 98),Z3323⟩,⟨(R u107 Z547 107),(R u32 Z1411 32),Z2343,Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),(R Z2673 u56 56),(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,Z1071,Z2011,(R Z3013 u121 121)⟩,⟨Z397,Z1247,(R u107 Z2218 107),Z3517⟩,⟨(R Z616 u92 92),Z1490,(R u127 Z2416 127),Z3916⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),Z2719,Z4032⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1114 82),Z2045,(R (R Z3121 u92 92) u123 123)⟩,⟨(R u1 Z426 1),(R u18 Z1302 18),(R u107 Z2253 107),Z3637⟩,⟨(R (R Z667 u79 79) u109 109),Z1509,(R Z2487 u128 128),Z3938⟩,⟨Z948,(R u98 Z1841 98),Z2762,Z4057⟩⟩,⟨⟨Z300,Z1158,(R u57 Z2074 57),Z3212⟩,⟨Z497,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u45 Z2283 45),Z3774⟩,⟨(R u15 Z735 15),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3981⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),Z2805,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4113,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z999 82),(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128)⟩,⟨(R u15 Z309 15),(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),(R Z3224 u128 128)⟩,⟨(R Z510 u66 66),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3800⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),Z2624,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R (R (R Z1982 u47 47) u55 55) u167 167),(R u57 Z2968 57)⟩,⟨Z345,Z1227,(R u98 Z2163 98),Z3385⟩,⟨Z565,Z1452,Z2369,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,Z2682,Z4016⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1081 18),Z2020,Z3086⟩,⟨Z403,Z1262,Z2223,Z3546⟩,⟨(R u45 Z628 45),(R Z1495 u95 95),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3922⟩,⟨Z917,(R u34 Z1812 34),Z2733,Z4041⟩⟩,⟨⟨Z275,Z1129,Z2053,(R (R Z3175 u109 109) u121 121)⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),(R u107 Z2258 107),Z3651⟩,⟨(R (R Z695 u16 16) u142 142),(R u32 Z1516 32),(R (R Z2539 u97 97) u121 121),Z3945⟩,⟨Z960,(R u45 Z1867 45),Z2783,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z316,(R u32 Z1184 32),(R u34 Z2131 34),(R Z3229 u128 128)⟩,⟨(R u15 Z518 15),(R u32 Z1399 32),(R u45 Z2331 45),Z3817⟩,⟨Z821,(R u34 Z1723 34),(R (R Z2642 u119 119) u123 123),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,Z1986,Z2977⟩,⟨Z353,(R Z1233 u96 96),(R u107 Z2200 107),Z3491⟩,⟨Z600,(R (R Z1468 u31 31) u157 157),Z2375,Z3906⟩,⟨(R u18 Z898 18),Z1779,Z2693,Z4022⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1089 18),(R Z2037 u56 56),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z408 1),(R Z1285 u121 121),Z2240,Z3561⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z1499 u95 95),Z2474,Z3928⟩,⟨Z934,(R u98 Z1828 98),(R Z2747 u119 119),Z4045⟩⟩,⟨⟨Z282,Z1141,Z2057,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z450 65),Z1341,Z2265,Z3690⟩,⟨Z713,Z1534,(R u34 (R u18 Z2561 18) 34),Z3953⟩,⟨Z964,Z1882,Z2794,Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,Z4141,Z88,Z88⟩,Z1027,(R u98 Z1948 98),(R u57 Z2922 57)⟩,⟨(R u15 Z320 15),(R u32 Z1199 32),(R u98 Z2145 98),Z3318⟩,⟨Z541,Z1404,(R u45 Z2337 45),Z3849⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1736 98),Z2655,Z4006⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,Z1065,(R Z2008 u119 119),Z3007⟩,⟨Z388,(R u57 Z1239 57),(R u107 Z2211 107),Z3498⟩,⟨Z613,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2379 u109 109),Z3912⟩,⟨(R u82 Z903 82),(R u107 Z1792 107),Z2700,Z4028⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1108 82),Z2042,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),(R u18 Z1293 18),(R Z2247 u43 43),Z3632⟩,⟨Z650,(R u32 Z1503 32),(R Z2484 u128 128),Z3934⟩,⟨Z938,(R u98 Z1838 98),(R Z2752 u119 119),Z4051⟩⟩,⟨⟨Z293,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2063,Z3208⟩,⟨Z488,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2269,Z3726⟩,⟨Z721,Z1546,(R u98 (R u82 Z2587 82) 98),(R Z3957 u56 56)⟩,⟨Z970,(R (R Z1900 u97 97) u109 109),Z2801,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4145 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,Z1958,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185)⟩,⟨Z332,Z1214,(R u98 Z2154 98),Z3325⟩,⟨(R u107 Z548 107),(R u32 Z1412 32),Z2345,Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2678,(R Z4010 u56 56)⟩⟩,⟨⟨(R Z189 u66 66),Z1072,Z2013,(R Z3015 u121 121)⟩,⟨Z399,(R u57 Z1248 57),(R (R u107 Z2219 107) u123 123),Z3521⟩,⟨Z618,Z1491,(R u127 (R u107 Z2425 107) 127),Z3917⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4033⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1115 82),Z2046,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),(R u107 Z2254 107),Z3639⟩,⟨(R (R Z668 u79 79) u109 109),Z1510,Z2488,Z3939⟩,⟨Z949,Z1852,(R Z2776 u56 56),Z4058⟩⟩,⟨⟨(R u15 Z302 15),Z1161,(R u57 (R u45 Z2083 45) 57),Z3220⟩,⟨Z498,Z1381,(R u45 Z2285 45),Z3793⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3982⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z2897,Z4108⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
