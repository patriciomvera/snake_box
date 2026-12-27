import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (lf 90119) (lf 3288719377) (lf 12765570287955625001034) (lf 3441021)) (node (lf 114909770817677) (lf 101167352135830) (lf 66528037642343) (lf 1687630)) (node (lf 981886983818403986) (lf 1630279) (lf 136355885498580) (lf 981886983818403986)) (node (lf 3288670247) (lf 62127843434513) (lf 3522871) (lf 3288670247))) (node (node (lf 13356032135) (lf 1466419) (lf 6510321749) (lf 123154966773776)) (node (lf 10403111059) (lf 136901614297241) (lf 1117024664621220008) (lf 133056342933606)) (node (lf 1288081172219478030) (lf 14027399367) (lf 1794235) (lf 1288081172219478030)) (node (lf 1342104577746755594) (lf 132505178579089) (lf 3342661) (lf 1342104577746755594))) (node (node (lf 13624369291) (lf 133602945163411) (lf 794719) (lf 136349643374616)) (node (lf 3691175955) (lf 12550824107) (lf 132507057856721) (lf 3691175955)) (node (lf 88521223381137) (lf 5436448843) (lf 3350935) (lf 88521223381137)) (node (lf 11879686315) (lf 16309248211) (lf 3318163) (lf 11879686315))) (node (node (lf 3154239499) (lf 16443220149) (lf 123709823778976) (lf 119858981978166)) (node (lf 1269787) (lf 103916332548268) (lf 134706483716307) (lf 1269787)) (node (lf 56628003266567) (lf 12322848423588720623686) (lf 3522847) (lf 56628003266567)) (node (lf 1360113478899417102) (lf 14832803989) (lf 3506545) (lf 1360113478899417102)))) (node (node (node (lf 1204363) (lf 7583703085) (lf 121510733439179) (lf 3408255)) (node (lf 7674638256168252850316) (lf 3825655861) (lf 13282160193960348811304) (lf 123159932829786)) (node (lf 85837127663781805736280084) (lf 15503794375) (lf 66527500640313) (lf 85837127663781805736280084)) (node (lf 11879653543) (lf 101553901283135817486237712) (lf 3522875) (lf 11879653543))) (node (node (lf 900812294652502150) (lf 32439284424723) (lf 123709890977997) (lf 133050571571216)) (node (lf 14161436819) (lf 1116994424494424216) (lf 1639371844329504812) (lf 2031736)) (node (lf 270365) (lf 14027399305) (lf 208914994790492) (lf 270365)) (node (lf 102266259734699) (lf 132506252353681) (lf 3457359) (lf 102266259734699))) (node (node (lf 95117487743115) (lf 1482805) (lf 1843297) (lf 119857237147676)) (node (lf 10268893331) (lf 1548349) (lf 132506990739632) (lf 10268893331)) (node (lf 88521156264080) (lf 5436448781) (lf 3547567) (lf 88521156264080)) (node (lf 11879686285) (lf 1744981) (lf 3514795) (lf 11879686285))) (node (node (lf 5301985295) (lf 31339772796951) (lf 1612345848116297798) (lf 136351656640566)) (node (lf 6107127827) (lf 4094107697) (lf 1099011914909499570) (lf 6107127827)) (node (lf 100617059377319) (lf 114912858300615) (lf 3260709) (lf 100617059377319)) (node (lf 97318524510351) (lf 1720470) (lf 3309941) (lf 97318524510351)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 14698569931) (lf 3539327)) (node (lf 3422740499) (lf 3825639449) (lf 136904835915977) (lf 133055537627226)) (node (lf 8117414157133615939732) (lf 15503777927) (lf 1693419987324829752) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 123709085573321) (lf 3473729) (lf 12416589993))) (node (node (lf 2885902347) (lf 11289668611578937106450) (lf 123709890928797) (lf 102264782405656)) (node (lf 117108257235091) (lf 11584825526706189451290) (lf 1974385) (lf 117108257235091)) (node (lf 6509830169) (lf 50033081278475) (lf 3129438) (lf 6509830169)) (node (lf 1417261) (lf 1728595) (lf 3277139) (lf 1417261))) (node (node (lf 95118293082253) (lf 7852204085) (lf 12986944728738600452128) (lf 131951865233436)) (node (lf 12282159251) (lf 499771) (lf 1085497268139327664) (lf 12282159251)) (node (lf 160532187676712) (lf 15906480331) (lf 3244315) (lf 160532187676712)) (node (lf 15906218125) (lf 6241853525) (lf 3211625) (lf 15906218125))) (node (node (lf 113809185431687) (lf 1396146674501730326) (lf 128108608413863) (lf 126456320278586)) (node (lf 85232590957988797898440714) (lf 175925887369248) (lf 7852679253) (lf 85232590957988797898440714)) (node (lf 100617059360903) (lf 114363102478478) (lf 3162411) (lf 100617059360903)) (node (lf 96768768688294) (lf 53332287332377) (lf 3408249) (lf 96768768688294)))) (node (node (node (lf 11208351879) (lf 132503030849681) (lf 53332555817037) (lf 100065222246416)) (node (lf 5570453523) (lf 8120639513) (lf 132506789159081) (lf 131956428636256)) (node (lf 1288047087359016974) (lf 5973286983) (lf 136905574121656) (lf 1288047087359016974)) (node (lf 15637881001) (lf 123709085573265) (lf 3178821) (lf 15637881001))) (node (node (lf 10403045515) (lf 133602945179827) (lf 1008927827197264028) (lf 126454038577176)) (node (lf 954862087519248530) (lf 1414162721943142426) (lf 1657386792527921232) (lf 954862087519248530)) (node (lf 2214830097) (lf 120410416439435) (lf 3219847) (lf 2214830097)) (node (lf 4094042157) (lf 1522279351851835410) (lf 3391835) (lf 4094042157))) (node (node (lf 1140973579) (lf 16443154611) (lf 123709823778976) (lf 1425454)) (node (lf 828750302635278484) (lf 499757) (lf 63228563054643) (lf 828750302635278484)) (node (lf 12081004712) (lf 14832738445) (lf 3408159) (lf 12081004712)) (node (lf 26941189349391) (lf 14832804051) (lf 3285391) (lf 26941189349391))) (node (node (lf 783705509597364358) (lf 101717107859607) (lf 1044962122311188646) (lf 136351925076026)) (node (lf 120407060603019) (lf 1679561) (lf 136905641320661) (lf 120407060603019)) (node (lf 819750800968704134) (lf 53331750412365) (lf 3522863) (lf 819750800968704134)) (node (lf 96218677297294) (lf 66526426767385) (lf 3219847) (lf 96218677297294))))) (node (node (node (node (lf 141838208024582) (lf 7583703087) (lf 12765570287955625000986) (lf 3539325)) (node (lf 6493974569610265067656) (lf 101167352037526) (lf 62129454243881) (lf 131955220676686)) (node (lf 981886983818403978) (lf 56630151028807) (lf 134706416484532) (lf 981886983818403978)) (node (lf 3825541159) (lf 62128917192781) (lf 3359035) (lf 3825541159))) (node (node (lf 92919001391241) (lf 32439284441139) (lf 6510321741) (lf 126453501706256)) (node (lf 12013723795) (lf 136901614280857) (lf 1941613) (lf 136354877866086)) (node (lf 1318945) (lf 15638012103) (lf 16242131130) (lf 1318945)) (node (lf 102816082665643) (lf 132506252353737) (lf 3162443) (lf 102816082665643))) (node (node (lf 13624500363) (lf 1089971177462849682) (lf 6376087631) (lf 100066027552796)) (node (lf 3691175943) (lf 12550824091) (lf 132507057856689) (lf 3691175943)) (node (lf 123705863938201) (lf 7315497035) (lf 3449251) (lf 123705863938201)) (node (lf 12684992683) (lf 14698569875) (lf 3375457) (lf 12684992683))) (node (node (lf 5301723147) (lf 16443154581) (lf 1884387) (lf 123157516910646)) (node (lf 3959660571) (lf 103916332548252) (lf 134706483585203) (lf 3959660571)) (node (lf 56628540137479) (lf 12322848423588720623630) (lf 3178789) (lf 56628540137479)) (node (lf 1360113478899384334) (lf 16443416725) (lf 3539313) (lf 1360113478899384334)))) (node (node (node (lf 9799024774) (lf 7583703081) (lf 14832853203) (lf 3441023)) (node (lf 7674638256168252850312) (lf 3825655849) (lf 136905372803303) (lf 126458467762266)) (node (lf 85837127663781805736280076) (lf 15503843527) (lf 1693419988130267224) (lf 85837127663781805736280076)) (node (lf 12416524455) (lf 123709085573325) (lf 3350935) (lf 12416524455))) (node (node (lf 1138699) (lf 63225878470707) (lf 123709890977949) (lf 136349106503696)) (node (lf 7748434236364146507923) (lf 1531963) (lf 132507057627309) (lf 133057014022256)) (node (lf 6509830173) (lf 15638012041) (lf 208914994790460) (lf 6509830173)) (node (lf 95669055742090) (lf 8265082710607389065360) (lf 3490127) (lf 95669055742090))) (node (node (lf 112709673787531) (lf 3825639475) (lf 53332555800657) (lf 123155772080156)) (node (lf 100615582834823) (lf 4094124085) (lf 1085497268139327664) (lf 100615582834823)) (node (lf 123156108116120) (lf 7315628109) (lf 3383707) (lf 123156108116120)) (node (lf 15906250925) (lf 5973385299) (lf 3359079) (lf 15906250925))) (node (node (lf 81605370723237347941498886) (lf 31339772698647) (lf 1612345848116068390) (lf 113262180548666)) (node (lf 3959644171) (lf 4094042145) (lf 2007157) (lf 3959644171)) (node (lf 127005338443943) (lf 114912858267791) (lf 3309861) (lf 127005338443943)) (node (lf 97318524477583) (lf 1622166) (lf 3342709) (lf 97318524477583)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 990912328639266970) (lf 83572547584016)) (node (lf 5570224147) (lf 8120639541) (lf 136904835915945) (lf 136354072559706)) (node (lf 8117414157133615939724) (lf 1035941177416278150) (lf 16712106216) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 132505178595529) (lf 3506497) (lf 11879653513))) (node (node (lf 9597722763) (lf 11289920813158069854226) (lf 123709890863261) (lf 113259898847256)) (node (lf 99516339626131) (lf 1414163272303001642) (lf 62129722695729) (lf 99516339626131)) (node (lf 270353) (lf 1486230763086635018) (lf 3162371) (lf 270353)) (node (lf 3288703019) (lf 63228026200147) (lf 3293523) (lf 3288703019))) (node (node (lf 112710479126669) (lf 7852236853) (lf 12986944728738332016672) (lf 136349911810076)) (node (lf 12282159239) (lf 4094124077) (lf 1990771) (lf 12282159239)) (node (lf 1417385) (lf 14832771277) (lf 3326235) (lf 1417385)) (node (lf 8707709976289488486540) (lf 7852466261) (lf 3342697) (lf 8707709976289488486540))) (node (node (lf 113811198713999) (lf 1396146124410372118) (lf 127008828350631) (lf 1523770)) (node (lf 102814874558611) (lf 175925618933792) (lf 8121131093) (lf 102814874558611)) (node (lf 127005875364007) (lf 114363102445710) (lf 3244331) (lf 127005875364007)) (node (lf 792729753094504590) (lf 66526963769417) (lf 3424633) (lf 792729753094504590)))) (node (node (node (lf 13355835527) (lf 132503030833297) (lf 6510321755) (lf 102264245534736)) (node (lf 10134659219) (lf 136901614297269) (lf 136904835670185) (lf 136354475212896)) (node (lf 1288081172622163990) (lf 5973352521) (lf 16712007864) (lf 1288081172622163990)) (node (lf 15637749897) (lf 132505178595473) (lf 3195205) (lf 15637749897))) (node (node (lf 11476787339) (lf 102816485367955) (lf 995415378645057692) (lf 1245208)) (node (lf 1237015) (lf 12685107379) (lf 1657386792527921200) (lf 1237015)) (node (lf 6509830173) (lf 113263389532298) (lf 3227907) (lf 6509830173)) (node (lf 3288702989) (lf 14698586323) (lf 3473755) (lf 3288702989))) (node (node (lf 1140973575) (lf 12685090997) (lf 15101296800) (lf 131953073193006)) (node (lf 828746454143238280) (lf 499741) (lf 1666395641519685682) (lf 828746454143238280)) (node (lf 1368103) (lf 15906480269) (lf 3440927) (lf 1368103)) (node (lf 26941189316623) (lf 16443416787) (lf 3375473) (lf 26941189316623))) (node (node (lf 927820697673220230) (lf 100617327796375) (lf 127558852591782) (lf 119860592590926)) (node (lf 120409073868947) (lf 1745097) (lf 136905641320629) (lf 120409073868947)) (node (lf 1035923583082487942) (lf 53331750412361) (lf 3211569) (lf 1035923583082487942)) (node (lf 1450033) (lf 12691900403601361141784) (lf 3375485) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 62125695688721) (lf 12765570287955624935450) (lf 3359103)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 66527500755017) (lf 133054732320846)) (node (lf 981886983751221386) (lf 56629748359175) (lf 2039929) (lf 981886983751221386)) (node (lf 3825606697) (lf 62128917192777) (lf 3391803) (lf 3825606697))) (node (node (lf 110511187435657) (lf 63225610018867) (lf 6510321693) (lf 1179664)) (node (lf 14161207443) (lf 136901614182553) (lf 7584194637) (lf 1966192)) (node (lf 2214830105) (lf 13490512009) (lf 7852499005) (lf 2214830105)) (node (lf 96218878664843) (lf 123709085524113) (lf 3342667) (lf 96218878664843))) (node (node (lf 7453250302387237781643) (lf 1089973376486105234) (lf 778331) (lf 102265050841116)) (node (lf 10256632912558071889926) (lf 12550758555) (lf 132506789224625) (lf 10256632912558071889926)) (node (lf 123705863938193) (lf 6241787981) (lf 3482023) (lf 123705863938193)) (node (lf 15906218155) (lf 16309182611) (lf 3408225) (lf 15906218155))) (node (node (lf 3154239495) (lf 9002857885867424759956) (lf 1982691) (lf 1490998)) (node (lf 6107144219) (lf 103916332482716) (lf 16309313747) (lf 6107144219)) (node (lf 10847144907794660253702) (lf 12322848423588720590862) (lf 3195173) (lf 10847144907794660253702)) (node (lf 1360112928808026126) (lf 14161600663) (lf 3391859) (lf 1360112928808026126)))) (node (node (node (lf 1105927) (lf 7583703057) (lf 121510733439131) (lf 3473791)) (node (lf 1204243) (lf 3825655833) (lf 132506789404873) (lf 1785946)) (node (lf 6936696433977169445004) (lf 13893165191) (lf 1693419988130267192) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 132505178595533) (lf 3375425) (lf 11342766217))) (node (node (lf 2885804043) (lf 63225610002451) (lf 121510733455517) (lf 85772107743256)) (node (lf 86321931657363) (lf 33539064487963) (lf 16108069036) (lf 136355548954736)) (node (lf 2214797329) (lf 1663051) (lf 208914994659388) (lf 2214797329)) (node (lf 102266125508746) (lf 8855378520966094717072) (lf 3539279) (lf 102266125508746))) (node (node (lf 95118293049483) (lf 4094107701) (lf 53332555800609) (lf 126454307012636)) (node (lf 10268893319) (lf 4094124077) (lf 132506990543024) (lf 10268893319)) (node (lf 123156108116112) (lf 14027432139) (lf 3244303) (lf 123156108116112)) (node (lf 12684992653) (lf 6241820755) (lf 3424615) (lf 12684992653))) (node (node (lf 96216999387275) (lf 1396146674501828646) (lf 1612345298024710182) (lf 119859250413626)) (node (lf 6107127819) (lf 175925887434800) (lf 8121131123) (lf 6107127819)) (node (lf 100616656707719) (lf 114363102478534) (lf 3326245) (lf 100616656707719)) (node (lf 96218744414351) (lf 14094483606) (lf 3252619) (lf 96218744414351)))) (node (node (node (lf 13355786375) (lf 97318524493969) (lf 1810525) (lf 85771570872336)) (node (lf 3422773267) (lf 3825541145) (lf 136905372803273) (lf 126458870415456)) (node (lf 8117414155484147122316) (lf 1646665) (lf 136905574121656) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 114912858284177) (lf 3522881) (lf 15637815465))) (node (node (lf 11476770955) (lf 102816619602099) (lf 1008927827197329612) (lf 119856968712216)) (node (lf 117108525703317) (lf 1414163272303001626) (lf 62129722499121) (lf 117108525703317)) (node (lf 6509830161) (lf 1486237360156401674) (lf 3187075) (lf 6509830161)) (node (lf 4094009387) (lf 63228026183699) (lf 3211609) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 12416622771) (lf 123709890896033) (lf 100067235512366)) (node (lf 819738705199775878) (lf 4094124061) (lf 64329148555347) (lf 819738705199775878)) (node (lf 1482921) (lf 15906513101) (lf 3391773) (lf 1482921)) (node (lf 1433647) (lf 5973385237) (lf 3244397) (lf 1433647))) (node (node (lf 113811198697611) (lf 101717107957927) (lf 127558852821190) (lf 131953878499386)) (node (lf 120407060603027) (lf 696397) (lf 8121131061) (lf 120407060603027)) (node (lf 127005338427527) (lf 113813011087502) (lf 3309867) (lf 127005338427527)) (node (lf 96768768688270) (lf 53332287234073) (lf 3449251) (lf 96768768688270)))) (node (node (node (lf 11208417415) (lf 132503030800529) (lf 53332555816989) (lf 113259361976336)) (node (lf 12013707411) (lf 101717107875993) (lf 1080992019110232232) (lf 1884262)) (node (lf 1288081172622163982) (lf 7047094345) (lf 1990875) (lf 1288081172622163982)) (node (lf 1400875) (lf 132506252353741) (lf 3227973) (lf 1400875))) (node (node (lf 13624270987) (lf 102816619585683) (lf 6510338139) (lf 131951596797976)) (node (lf 1677910023) (lf 12685107371) (lf 1657386792527724592) (lf 1677910023)) (node (lf 6509830169) (lf 119860459298954) (lf 3293443) (lf 6509830169)) (node (lf 7315267629) (lf 16309199059) (lf 3490139) (lf 7315267629))) (node (node (lf 3154255887) (lf 12416622741) (lf 123709823778976) (lf 102266795671606)) (node (lf 828750302635278472) (lf 103916399665309) (lf 16443662563) (lf 828750302635278472)) (node (lf 56628003282983) (lf 1695823) (lf 3473695) (lf 56628003282983)) (node (lf 25841409253391) (lf 14295916693) (lf 3457393) (lf 25841409253391))) (node (node (lf 88520417992841) (lf 828762948696850582) (lf 127008761233574) (lf 123159127523406)) (node (lf 120409073868939) (lf 1745101) (lf 134706483601589) (lf 120409073868939)) (node (lf 1035927981128999046) (lf 62128917192783) (lf 3162419) (lf 1035927981128999046)) (node (lf 3288719405) (lf 1794139) (lf 3391869) (lf 3288719405))))) (node (node (node (node (lf 1204359) (lf 3288702993) (lf 12765570287405265141786) (lf 3383707)) (node (lf 7674638247921714299016) (lf 1515577) (lf 66527500754985) (lf 136353267253326)) (node (lf 1286173) (lf 13893181639) (lf 66528305946681) (lf 1286173)) (node (lf 7046832169) (lf 62128917192721) (lf 3506491) (lf 7046832169))) (node (node (lf 900812294115631238) (lf 63225878454323) (lf 123709890978005) (lf 131951059927056)) (node (lf 14161240211) (lf 833265998702641304) (lf 7584194605) (lf 1982578)) (node (lf 2214830097) (lf 15638077641) (lf 7315628093) (lf 2214830097)) (node (lf 102816082649227) (lf 132505178546321) (lf 3359055) (lf 102816082649227))) (node (node (lf 86321394720907) (lf 1089973376620322962) (lf 778319) (lf 113260167282716)) (node (lf 100615582834835) (lf 846779546229620890) (lf 132506990739664) (lf 100615582834835)) (node (lf 123705863905425) (lf 7315529805) (lf 3514795) (lf 123705863905425)) (node (lf 12685025453) (lf 1089990970819895442) (lf 3490145) (lf 12685025453))) (node (node (lf 5301723143) (lf 1499191) (lf 1892455) (lf 131953610063926)) (node (lf 3959644179) (lf 103915929829532) (lf 16309182643) (lf 3959644179)) (node (lf 10847144912192706764806) (lf 12322848423038629232654) (lf 3227941) (lf 10847144912192706764806)) (node (lf 97318524510375) (lf 1720518) (lf 3424627) (lf 97318524510375)))) (node (node (node (lf 1543626759) (lf 91882494582086001678942224) (lf 14832853195) (lf 3506559)) (node (lf 1812127763) (lf 8120639543) (lf 132506789404841) (lf 131956025983066)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 1693419988130136120) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 114912858316945) (lf 3408193) (lf 15637749927))) (node (node (lf 5033287691) (lf 63225878437907) (lf 121510733389981) (lf 100065759117336)) (node (lf 99516071190675) (lf 33539064422427) (lf 15906472108) (lf 136355683172466)) (node (lf 270361) (lf 50033081294923) (lf 208914457788476) (lf 270361)) (node (lf 102266259726474) (lf 8855446076609772716176) (lf 3244369) (lf 102266259726474))) (node (node (lf 112710479093899) (lf 3825639445) (lf 12986944728738600517664) (lf 1277980)) (node (lf 12282175639) (lf 4094124061) (lf 132506722107568) (lf 12282175639)) (node (lf 123156108083344) (lf 14832738507) (lf 3211543) (lf 123156108083344)) (node (lf 15906349229) (lf 7852433491) (lf 3457383) (lf 15906349229))) (node (node (lf 113809185431691) (lf 1396146674501828630) (lf 128108608643271) (lf 123157785346106)) (node (lf 6107389979) (lf 175925887434784) (lf 66528306159701) (lf 6107389979)) (node (lf 127005875314855) (lf 936862535504150670) (lf 3162407) (lf 127005875314855)) (node (lf 792729753094504590) (lf 66526963769429) (lf 3375481) (lf 792729753094504590)))) (node (node (node (lf 10134610055) (lf 132503030849705) (lf 53332555817045) (lf 95667175669776)) (node (lf 5570256915) (lf 8120639529) (lf 136905372803241) (lf 1835104)) (node (lf 1812127759) (lf 5436416071) (lf 16712106168) (lf 1812127759)) (node (lf 12416524425) (lf 132506252353743) (lf 3547567) (lf 12416524425))) (node (node (lf 13624254603) (lf 100617462112403) (lf 1008927827197329564) (lf 123155503644696)) (node (lf 954862087250813074) (lf 1414163272302936090) (lf 62129454063665) (lf 954862087250813074)) (node (lf 794657) (lf 113813212455051) (lf 3195139) (lf 794657)) (node (lf 7315234859) (lf 1522266157712302098) (lf 3359067) (lf 7315234859))) (node (node (lf 1171471) (lf 12148170901) (lf 15101296848) (lf 119858445107246)) (node (lf 101715631349911) (lf 499765) (lf 64329148424243) (lf 101715631349911)) (node (lf 1482925) (lf 15906611405) (lf 3359007) (lf 1482925)) (node (lf 26941189349415) (lf 7852499029) (lf 3309933) (lf 26941189349415))) (node (node (lf 113811198697607) (lf 101717107957911) (lf 127558852821158) (lf 133053390143546)) (node (lf 102814874558603) (lf 178126521466952) (lf 13724918087124272185396) (lf 102814874558603)) (node (lf 127005875298439) (lf 1712209) (lf 3457327) (lf 127005875298439)) (node (lf 96768768655502) (lf 66526963769369) (lf 3187075) (lf 96768768655502)))) (node (node (node (lf 13355901063) (lf 1080961228892078224) (lf 6241869853) (lf 119856431841296)) (node (lf 14161191059) (lf 136901614297257) (lf 1117020816129196200) (lf 131956831289446)) (node (lf 1288081172622131214) (lf 7047159881) (lf 1990843) (lf 1288081172622131214)) (node (lf 1342097980676988938) (lf 123709085556881) (lf 3293509) (lf 1342097980676988938))) (node (node (lf 11476885643) (lf 133603213631667) (lf 6510338127) (lf 133051108442136)) (node (lf 3691192343) (lf 102816351084699) (lf 1657386792259289136) (lf 3691192343)) (node (lf 6509830161) (lf 1679437) (lf 3326211) (lf 6509830161)) (node (lf 7315365933) (lf 14295916691) (lf 3539291) (lf 7315365933))) (node (node (lf 5301739535) (lf 16443187381) (lf 15101198496) (lf 113261912113206)) (node (lf 828750302635262088) (lf 103916399599773) (lf 16443662547) (lf 828750302635262088)) (node (lf 56628540203047) (lf 44535523139599) (lf 3490079) (lf 56628540203047)) (node (lf 1360113478899417126) (lf 16443482325) (lf 3482023) (lf 1360113478899417126))) (node (node (lf 97317584773263) (lf 101167352135846) (lf 1908841) (lf 126457662455886)) (node (lf 981870491076804746) (lf 14228750536) (lf 136905641074869) (lf 981870491076804746)) (node (lf 1035927981531652230) (lf 53331750412305) (lf 3424567) (lf 1035927981531652230)) (node (lf 3288719401) (lf 51133398212635) (lf 3416479) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x185e10682030c2d 0x1ac61ba832106e1 0x155a359c05d03c1 0x1ad62c685578c0e) (w 0x120435bc3f70c71 0x1aee303858c8d73 0x18f235ec6b505e1 0x1afe356869907ee)) (q (w 0xdc2360c0ef0235 0x1652361c073071e 0x1adc34a45958a92 0x151c2c946b78d46) (w 0x17ca362c55f05e6 0x3bc33745f38bea 0x1b2622084528d8f 0x170a365c4810a15))) (q (q (w 0x181429846cd8aae 0x181c302454b8a96 0x14c4368c5c30d9f 0x160a36ac4530da7) (w 0x17042b545838c0e 0xbdc36bc1510b3e 0x173e2a285ce8db3 0x17ba36dc18b0501)) (q (w 0x1b7629886cf8d9e 0x128236fc2870501 0x181c2ed46e1831e 0xe3c1ca82fe8dc7) (w 0x31c1208280871f 0x9062a48560818f 0xbca2b0c15f03bd 0x183c29846e58406)))) (q (q (q (w 0x157c373c5470c1f 0x1bae16786508dd3 0x1bb617782cf0c91 0x1882377c0ef0239) (w 0x12fa378c1370266 0x17dc2be46f38a12 0x54411985630afb 0x1bd6147826c8467)) (q (w 0x1bde1918471093d 0xfaa37cc2d105d9 0x1b8c2e546fb8642 0x1b8e1c682fe8b97) (w 0x47a37ec3210626 0x163237fc131017e 0x5cc23b45838b06 0x1c0e245851a8e03))) (q (q (w 0x1c1617886b5023d 0xfea383c39708bd 0x171a1fdc5390b6a 0x16d62c985398b92) (w 0x177c2d4470988a2 0x1c2e1d1845e8b53 0x15fa2d5c5c90b55 0x1b34228470d8a86)) (q (w 0x17f42ff858e8d9b 0x2a388c2f10e1f 0x181c2db471381f2 0x16162ff85848e2b) (w 0x1c5e07980f70015 0xdb238cc39105fd 0x10a438c471b8616 0x182e30585308e33))))) (q (q (q (q (w 0x15142bb45438a86 0x40c00481008e3b 0x40e1c582fe8203 0x18321c5c70d0ab5) (w 0x156e29885770bbe 0x15242bc457783c6 0x177e0b982848af3 0x157a38fc5ff0bf9)) (q (w 0xa3c34d45478a8e 0x166417b455f8cc6 0x5442a0856c8e43 0xbdc12786d68a83) (w 0x15b62da82f0849f 0x169a36bc3c307d1 0x17fc2dc45a78c0e 0x11b626c846c8c0f))) (q (q (w 0x166a26cc5a90ab9 0x1e21fdc2f707f6 0x1e61b9836d007a 0xd3c21481010089) (w 0x166e0b981f88203 0x14c417886bb0c09 0x193a391c2db0c0b 0x1114349472585b6)) (q (w 0x1ca6240846a8e4f 0x1a5a395c6c5023d 0x95c05c472d8882 0x192c07286888173) (w 0x1cbe0d381f484af 0x1bf4267473180ea 0x1cd61df83e88e67 0x13342648327093d)))) (q (q (q (w 0x1ce6374811e8e6f 0x1a2239dc5450bb9 0xeba39ec64b083e 0xbca1d7c2fb05fa) (w 0x17d42f3473f8402 0x1d0618683728bcf 0x14b43a1c70f05dd 0x1d1e1dd82fe8e8b)) (q (w 0xbba2f8c71f0be1 0x160c15a47498b1a 0x14ca3a5c2ef0b07 0xc2b1874d8bee) (w 0x17fc2f2474f82a2 0x1d4614786a88bcb 0x9f60ad822104f9 0x14ce29a85330005))) (q (q (w 0x6b229ac4ed09b5 0xa3c32047538382 0xe4c17f4755851a 0x15262a485888eaf) (w 0x16422c4c28f05e5 0x6740fc45458a8a 0x15162a285dc8b23 0x70e0e181c703e9)) (q (w 0xaca2eec18903e9 0x17dc2d147598a92 0x117c21387188b47 0xe5c22b471988b6) (w 0x196c10086268eb7 0x1d760ea82030cb7 0xfaa32dc6170cb5 0xda41f5475f860e)))))) (q (q (q (q (q (w 0xfa417f83d908ae 0x17d42e647618ebe 0x17d636d817a8b9b 0xbfa36dc30b06e9) (w 0xc1c1b647638852 0x1d9e01083ea8ecb 0x55c10f4769803a 0x13340ca849e8ed7)) (q (w 0xf6417f476d898e 0x146c12f85028edf 0x109c3b147718a26 0x145c0cc849c8ec7) (w 0x172c23547738a26 0x65428d45cb897e 0x40e1c881028eeb 0x16622fac5f50509))) (q (q (w 0x166617b80030e9a 0x88e11182290e9d 0x116a114c3a305fd 0x113a3a6c45f06a6) (w 0xbf421c456d8ada 0x1041ba4437886e 0x17862e485e08873 0x145a2c1c58305e1)) (q (w 0x18623bbc5130332 0x156232ac65500ba 0x1b3c28747798bfe 0x1dee27686cf8a62) (w 0x18223bec6d3089d 0x14c4200877f8c0e 0x16623c0c43d0836 0x11ea197c32f0662)))) (q (q (q (w 0x47a198c3270642 0xbba1c5c26f0716 0x5141d6447b85b6 0xbf417d845708b6) (w 0x1e0e1ab84ae8b33 0x5600a83250051 0x122c2674197832e 0x16e63bc85b8864b)) (q (w 0x1e0a114c39d0451 0xe7626784c70396 0x18b23bcc0e30235 0xfb23c2c613024e) (w 0x106c20243ed8616 0x17762ee81f88f0f 0x1e26020803906e1 0xccc29f858b0b49))) (q (q (w 0x17842e3478b8006 0x9bc2a1857e8b8f 0x15fe374811a8a87 0x17860b7848f08ed) (w 0x14c23c6c37b08a5 0x10943be478f8c12 0x1e4e20d877c8f23 0x14c42fe85ff0c11)) (q (w 0xbda304c5290bfb 0xddc22b45a18b42 0x1e5e387852e8f2b 0xae43ccc5490c21) (w 0xc4c1f342b98a62 0x16062cb85808f37 0x165e1f3801f07d1 0x1e761b8801b06d9))))) (q (q (q (q (w 0x9ca3cfc01706e9 0x165c3cd47a18b02 0x1e8e14f851a8f37 0x5ea365c6dd0d95) (w 0x1e9613f8281003a 0x115a306c60d0a61 0x14423d3c35706aa 0x62c28d46dd8dba)) (q (w 0x11da3d4c49308ee 0x167417b47ab82de 0xc3e187847c8b3b 0x1b8623a86e108f9) (w 0x12723d6c48b0a25 0x167c17b47af831e 0x167e222853085ef 0x14c22e4c5c90b79))) (q (q (w 0x1aec2db47998f32 0x15602a81148b6f 0x114235dc7990569 0x167e20d859f0da2) (w 0x100a368c6d308a1 0xf9a369c5310efe 0x122c263477f8616 0x16f637385bc8f33)) (q (w 0x1b9e1a7834d08ad 0x2e23d8c05f0239 0x110437f409d813a 0x1b0622286c08173) (w 0x166237fc43d0f0d 0x10cc08045998862 0x1e1e21e87928203 0xa2cfc4410b3d)))) (q (q (q (w 0x14fc001453d8a7a 0x14de29b80028a7f 0x542001c53b0005 0x15940a8453b8ac6) (w 0x15962b381508ac7 0x5422b3c56902a1 0x184429841518ad6 0x15562ff85548a63)) (q (w 0x15c22b4c5f70add 0x17e429b456b8bee 0x158e2fc85628a6f 0x1592001c5ed0005) (w 0x17b42ce45658bda 0x159e2ec85668adf 0x14f22b8c5c10b65 0x170417b453d8b82))) (q (q (w 0x154e2c5855285ef 0x1bda29fc58b0a7d 0xd64080458b831e 0x54c24f84ce8203) (w 0x1db42cec4af0396 0x170616782ee8b67 0x1b622ecc3570999 0x121c36c45ed8636)) (q (w 0x2942fa4487890a 0x152c2c645f7800e 0xdb401e833c8bf3 0x72c25745ff86e6) (w 0x12f2308c4c7099e 0xef43bf44bd841a 0x1e4e16c85408def 0xbc23d9c4f90f59))))))) (q (q (q (q (q (q (w 0xbca3dac2d10a8a 0x122c1ce47b78bf2 0x1b7e11086de8f73 0xcba32bc4450cad) (w 0x17e417747bb876a 0x14bc25184cc8f7b 0x16a41b347bf83f6 0x135e26b852c8f83)) (q (w 0x107c16d87110a59 0x2ec1f5471189da 0x1f1600c800a8f87 0x6fc25482f70bad) (w 0x158c2e884888f8f 0x1f2601e800a8ba3 0x1b623e5c3bb0f35 0xfa2253c4a7094a))) (q (q (w 0x13ac28b47cd8762 0x1f4629682870f9f 0x12fa3e9c2d10c09 0x17da2a2c2f30a8a) (w 0x4f417745f78152 0xf9c05283c68fab 0x1f6618487d787d6 0x11d22eac5d50951)) (q (w 0x11f2246c309091a 0xbca3edc31102ee 0x33c1f547dd83f6 0xd8401783348fbf) (w 0xb44295402f86ca 0x1f8e18083ea8fc3 0x1f9617785b5089d 0x11da3f3c09d01b5)))) (q (q (q (w 0xfaa3f4c47d0646 0x1b3408d47eb8622 0x1fb62c682f28d9b 0x1fbe06680c90015) (w 0x13423f8c22908b9 0x141c29644d18946 0xa5c10582ec8fe7 0x14b427a84f3094e)) (q (w 0x129425c42ed8a5e 0xbec19087d6894b 0x13d617d87d889e7 0x1f32268c47f09a1) (w 0x10b417f47d98176 0x13ac28a442d885e 0x15942b9819e885f 0x1fd611784da833f))) (q (q (w 0x11dc23a802102f1 0xa0c12a82448fef 0x1d9c14247f9850a 0x1ff614382f28ff7) (w 0xbfa3ffc2870a29 0x34c3f54801892a 0x20161ef87709007 0x1ff2403c48b0f5a)) (q (w 0x12543b8480983f6 0xb44177480b85f6 0x203e16882f0901b 0x740c5827902f1) (w 0x11e628d83eb08f2 0x204617d83270ee1 0xa12409c4b50a5d 0x205e0688815847a))))) (q (q (q (q (w 0x144c40cc47f08d5 0x207614d85169037 0x37240fc4930f45 0x1ed425f40238046) (w 0x12740aa85028f6b 0xecc3dd48218ee6 0x15b6168856c8f77 0x184240ec4fb1039)) (q (w 0xc2c23a4823892a 0x209e27f8516904b 0x83e10785630af5 0xcca25bc4b705e5) (w 0x5ea199c7210b46 0x1f5a2b1c4970916 0xdc22bdc2fb060e 0x2c405548298076))) (q (q (w 0x20ae276852c8163 0x20b6104820b0a81 0x13da417c24b0465 0x94c1e982f70bd2) (w 0xf1406883e884a7 0x14bc129852887a7 0x17a61a884c684a7 0x208a3abc38d0ead)) (q (w 0x1d92411c2ff0726 0x64426747658726 0x16761a8859c9063 0x1db22f4c5e90c21) (w 0xd3c3b7459d8b3a 0xe341c98746869f 0x5de0bb830e8edf 0xc2c1f580a50efd)))) (q (q (q (w 0x20ce13c8516861f 0x144241ac18902f1 0x17cc2c68453096e 0x183c305854b0a72) (w 0x14462e384be896f 0x115a2e3c10308bd 0x10241f348378206 0xf9a204c30706da)) (q (w 0xf643cd4839860e 0x20f62a482b69077 0x7441fc0a50015 0x210e18683ea9083) (w 0x93a2b6c41b0ad9 0x6140dd834907aa 0x19a2084c10b0212 0x1c24407410b8532))) (q (q (w 0x1e5c40741bb8836 0xd2603a8370849f 0xf561fb82990fc9 0x19a607380eb0a7d) (w 0x1c2614982d705dd 0xb5c17782510a59 0x7f40ff853a84a3 0x3a4076853c8f2f)) (q (w 0x10cc21882fe8fcb 0xbba423c457108b 0x542424c2cb0522 0x20d2425c1fd03fe) (w 0x7d20f5c01903d6 0x84c0fa48358432 0x213e03a8374909b 0x21462ee817d03f1)))))) (q (q (q (q (q (w 0x1d4e0fb875303f1 0xcf2429c16b08ed 0x63c0be4855869a 0x216600d83ea90af) (w 0x47242dc16b03e1 0xfa242ec0e5088a 0x1c41b9485f8142 0x56c0f14071861a)) (q (w 0x218e069800a90c3 0xf0c42f486581a2 0x2016402851290bf 0x2182410c8210ee1) (w 0xc1c41048618af2 0xf9c42083ea90cf 0xdb43b286e290d3 0x21ae051800a8dc7))) (q (q (w 0x21440be81530359 0x21b6428803f0ea6 0xfa242ac85506e5 0x6d43a7486f814e) (w 0x21ce0b9828290e3 0x11d423e818f02f1 0xb3c09c82f082f3 0x11d6185847c8273)) (q (w 0xa020bcc30b02f1 0x5ec0aa818b048a 0x80c0ef48758ff2 0x5840ae874e90ef) (w 0x5861de83e882bb 0x77a43cc5e509b5 0x8ac136487b8af2 0x21fe18583ea90fb)))) (q (q (q (w 0xfaa440c33706e1 0x8443448838646 0x221e18983ea910b 0x222643a80190ff1) (w 0x222e00c801b08f9 0xfa2446c4ed0a19 0x17c4295488f8152 0x184419183728be3)) (q (w 0x122c23b43938726 0x117c21881029123 0x74e0e981589127 0x187244ac3df0a2d) (w 0x79244bc06900ba 0x1ce244cc15f0ab6 0x57c2bb489b80d2 0x19ac07186468aef))) (q (q (w 0x19d40718650913b 0x2286071864a913f 0x1d6616887590a61 0x7d40f880390f89) (w 0xb1c28f82428f8b 0x10341ec83c69147 0x17c62f8850c881b 0x13242678355095d)) (q (w 0x6440c581f0914b 0x109420d8648914f 0xdfc1c386829153 0x194c1fb862c9157) (w 0x1a4c1fb86348c5b 0x22be441849e915b 0x1912458c229099d 0x16ea459c66f083a))))) (q (q (q (q (w 0x16ee20083010f82 0x1a123e0c1710509 0x13b4353468589da 0x22de2768628916b) (w 0x1d3622d874d0875 0x22e616380a31145 0x10ea45dc2c503f1 0x1cf245ec2f905f6)) (q (w 0x165c06a473d9152 0x5d40fb48bf87d2 0x119423b48c19116 0xe9417f48c38a3e) (w 0x740fb439f873e 0x1ebc28d48c5802e 0x231e28b850305f6 0x61412683450bd9))) (q (q (w 0x14ac29484b90372 0xbf41d541b98976 0x12e60f3827e8757 0x6b225dc37d08a1) (w 0x54c45381f70076 0x13222f6c1910316 0x8a422b44c98916 0x23261d382fe914f)) (q (w 0xf1c3eb80070625 0x1124396856c9197 0x233624984768adb 0x233e1cc807306e1) (w 0xb8e171815705c9 0xb9609e828d0f6d 0x1cda468c3270941 0x2a412248d3839e)))) (q (q (q (w 0xeb2271c25909c6 0x235622b82fb05fa 0x9fa271c4e307d1 0xc8c3cd48d784b2) (w 0xec0f848d987ce 0x9fc051824491b7 0x236c0fb48dd8506 0xe5c1d4889691b7)) (q (w 0x237415d827e91bf 0x6540c781f691c3 0xe4e17c839291c7 0x239617c833d0d61) (w 0x146a473c4971149 0x197a474c3e70646 0x116a475c66706fa 0x18429f48ed8856))) (q (q (w 0x29c20648ef8b42 0x1f0606987c0881b 0x1bba3d8c4470f61 0x110430746ef888a) (w 0x239e0a988e691e3 0x12ea0ddc43d0375 0x4f41ea443d887e 0xf560b887f8827b)) (q (w 0x21ba22cc39f08b1 0x11c442b44bb8142 0x7140d648f38042 0x12ba47ac1f111b6) (w 0x11fc45248f785f2 0x23de47b849e91f3 0x128247dc03f0f89 0x2a250c4770fd2)))))))) (q (q (q (q (q (q (q (w 0xeb422b47e981a2 0x23f617d82fd07b2 0x19f247fc48b0a29 0x1aba1c0c6210702) (w 0x1aa2350c6a10902 0x13a2357c69d0902 0x28407f44fd89fa 0x236c00b807a9203)) (q (w 0xcac014490383ee 0x241e0678280920b 0x140a484c23502b1 0x145c46c890b87b6) (w 0x243e1ef8820921b 0x21a2488c4810a19 0xf042cb491391e6 0xb7411a82c6922b))) (q (q (w 0x24660688280922f 0x740b689090501 0x247641685a09237 0x247e11f82350a05) (w 0x146a48bc0f7122d 0x8f448c490d921a 0x23de47b88a49243 0x20aa491c17304fd)) (q (w 0xf6c2cb45fd8bfa 0x1bc0a445038a06 0x249622286349057 0x1bbc493c0e30c91) (w 0x3bc4934929823a 0x1fde24587f6924f 0x1882495c0e50c89 0x14c2496c12d0262)))) (q (q (q (w 0xb4438487b90f6 0xbc20efc1e303be 0xa6c06a492f8406 0x24c600480050546) (w 0x10d2499c0690cf9 0x24d6088810d00a6 0x24de100805d0e55 0x74e01d803303a5)) (q (w 0x24e6332815f0d39 0xa3c3db493b83c6 0x24f620a81128f6f 0x24fe077805d0239) (w 0x1f524a0c42105ed 0xb5c3c947d58532 0x12961c184a48f27 0x1682409c8130da1))) (q (q (w 0x14aa4a1c4230842 0xfcc3c649458f26 0x250621189408f1b 0x5924a3c4d311b9) (w 0x238c25041658026 0x1b439748e388ee 0x252603a81f48e5f 0x152c2fd87f30ef9)) (q (w 0xbbc3c685411286 0x16342a585c30e12 0xce4420494b8a96 0x1bc19c83709083) (w 0x253e0758532929b 0x1752466c16b1199 0x71445245658aca 0xea426645d58992))))) (q (q (q (q (w 0x20f641e853092a3 0x1ef622081370f79 0xe7a4a9c39908bd 0x255622f845b0862) (w 0x7da4abc37f0da1 0x30c299495980ae 0x3bc20d86cc92b7 0xca4267495d8882)) (q (w 0xe0c48e43298656 0x215e00c88568657 0x22c248ec5690a75 0x39c4a7495f892a) (w 0x256a4b0c53b129f 0x106c296495b8182 0x25961d4845e92c7 0x259e03280610a79))) (q (q (w 0x20024b4c9411095 0x25ae26684cf0956 0x25ac1d0c3a11191 0xacc04a882e9193) (w 0xdec1b0482f856e 0x16942d083350606 0x236c462886a8607 0xcd60b9887304fe)) (q (w 0x169646d81ad03e1 0x44a3d5c1990f55 0x80c3e9496d8282 0x25c603486ee92df) (w 0xa0a4b9c16911b9 0x51c22d49758176 0x25e6147864292ef 0x1546001855101e1)))) (q (q (q (w 0x212c17b83470a5d 0x7dc32c42f78512 0x25f603a85dc92f7 0x14ea4bfc0350229) (w 0x19c2a849818512 0x71c264455180c6 0x1dc0fc4983839e 0x18741be8626930b)) (q (w 0xf7c48f48ab9156 0x106c1bf867a930f 0x133a229c44f08a6 0x26261cd8497043a) (w 0x262e0d1821103e9 0x42e3aa810b0c5d 0x1812317c069023d 0x194477498d8406))) (q (q (w 0x21741da83cb0682 0xc6c1208403080a 0x1b44298877d0c0e 0x193c072841d0f1e) (w 0xa3c30c43418d4e 0x144421e43b58c56 0x106c30f43cb86fa 0x14461f1809c883b)) (q (w 0x194239fc5f90e7d 0x39434748ef85b6 0x2184141498f8ca2 0x264616d85fc90c3) (w 0x21824c9c0ef0afd 0x218639c85310176 0x1bba46ec16f11b9 0x1f4c41e854703b2)))))) (q (q (q (q (q (w 0x265607782d10c1e 0x265e0ad82870505 0xbca157c2af03c1 0x241a4cbc1e3132e) (w 0x151c42e49998442 0x14b41a387c690bb 0x1c07f43478a52 0x1e4c4a140ff800a)) (q (w 0x266e28880de8f8f 0x267600280070209 0xa944cfc4970a35 0x8e14e80229343) (w 0x1eda062c54f0189 0x247c28b429d8406 0x268e11586ba8a9f 0x4ee09d813f0c29))) (q (q (w 0x4fe20287bb0805 0x1eee15184fb0a2d 0x14f2151c2a302b1 0x25e432949a5805a) (w 0x197c147868692f3 0x26a620d868c934f 0x73617081cd021d 0x187a0e0c1c102b1)) (q (w 0x24fc30e495792ae 0x1a9448886a8927f 0x1f9c48349118d3a 0x1a433547e7819e) (w 0x1ba637489289357 0x1a1a093c1270c95 0x1b524d6c63307ee 0xfdc33c49af86fa)))) (q (q (q (w 0x109432949b18c62 0x26d621286469367 0x11444d6837d0d7d 0x184a4d6c449089e) (w 0x2da098c1350262 0x2de086811307c2 0x43644d889d0afd 0x227613c83e508f9)) (q (w 0x186a024c049010d 0x46c02e861f01de 0x3e420949b7823e 0x19ac49f867a9373) (w 0x1aae3bd86aa927f 0x1dfc27a88410e35 0xc2c41286e111a2 0x8443a48418942))) (q (q (w 0x23461f585f70ff2 0x1ab246ec15511b9 0xf6c3eb46ab8d56 0x1b724ddc30b0efe) (w 0x22cc33649bd8902 0x1914072866c9167 0x241c27383e8937f 0xf7404e49c1819e)) (q (w 0x33c48383e901b2 0x1de43608648813b 0x218602e88609387 0x5be0b7819508ed) (w 0x2412365c4ed0d95 0x10fc3c649058336 0x257e17d895e8f1b 0x1b3249bc133126d))))) (q (q (q (q (w 0x111c44d44418882 0x226e10d88c88d9b 0xc0a09fc443027d 0xdfc1b14303887e) (w 0xeae17d83aa887f 0x18d2221c1c502b1 0x1852464c61f025a 0x4b63c28125025a)) (q (w 0x12823c2c23d0015 0x1dec35049c582e6 0x23dc39b46a18dba 0xca619480268e6f) (w 0x49e09d81270c41 0x191209dc6a10d55 0x1cda350c66f0f22 0x63c2d246ab91a6))) (q (q (w 0x1f0a469c8a50e6e 0x18b432548f78602 0x25ce0aa89728c5b 0x5ea0dcc4a70371) (w 0x63c42047678ece 0x2106412847510fe 0x271e13f886b0505 0x22324e4c16911b5)) (q (w 0x1afc2f7863f0902 0x4ec2a583f70d6e 0x1b5e06886d68277 0x22c04380470295) (w 0x18e4365863e8117 0x19b20a5c2990c7a 0xb443ea46cb8a3a 0x4ea4e5c6750c7a)))) (q (q (q (w 0x17d209dc4490296 0x18ea0a5c23d01a2 0x4ee09d89cd87ee 0xa644de49cf8a3e) (w 0x147420d868b0c6a 0x152c3be858d1396 0x4ee4e7813b026e 0x11343e987091059)) (q (w 0x17ec25282ed0b42 0xb442a5873b0b1a 0x26c435f86b90c1a 0x273c09d83ef07e6) (w 0x11c4b6413b8892 0x1e4c4258604889b 0x1ae63be89431282 0x88448382871221))) (q (q (w 0xfa41d886a709b6 0x152c2f788b5019e 0x136e09d878f0bca 0xb4433b46bf8a3e) (w 0x244628384ed05de 0x25b614280a90ff1 0x1b62365c7870d95 0xe1410582090e12)) (q (w 0x1f4c2c684230842 0x1b2c2a5877d0daa 0x1afe35f84db026e 0x4dc3c3851d0d1d) (w 0x1b402380888d97 0x1afc36549bd8282 0x20b43fe44db89b6 0x12940ad85a10506))))))) (q (q (q (q (q (q (w 0x4dc38484810e52 0x16342ed85cd0d3a 0xfcc1f7854b0c16 0x136c06783eb0602) (w 0x19ea09dc6a50276 0x21d2252c66b1326 0x28400544db89a6 0x100c1e783328d7f)) (q (w 0x1b044564333880a 0x1b2e05d80cf1362 0x2692456c0250109 0x2a0a8c151001e) (w 0x4ec354414b8296 0xb4420d88128277 0x204e2a585fb0fa6 0x183c2e487cd0805))) (q (q (w 0x272e2bf80bb134b 0x221a4e7c3e30229 0x27461f483c705f6 0x193a1a0c3410cb1) (w 0x22a44e589d381ca 0x20a6021882893ab 0x80439f828710c1 0x1b4427683468e7f)) (q (w 0x152c2fd84b11352 0x452430c3f307de 0xf1c1ee82df07b2 0x17d41f480231212) (w 0x18fc02380cf0282 0x1cfc43080090c52 0x4ec32c878707ee 0x1b441a402393aa)))) (q (q (q (w 0x1cfe10981588c53 0x15c0fc81f502d2 0x1cfa430c0bb0e72 0xbec189873112fa) (w 0x21841f483eb078e 0x69c48b80090276 0x1a3428f89d50046 0x192439e89908047)) (q (w 0x245e011814a90c3 0x17e417981fb0e65 0x3441f483eb077e 0x5a44578921050e) (w 0x245c00580d1102a 0x1ae2011c0230276 0x1c242858297090a 0x182c2f984ed0ef6))) (q (q (w 0x2692242c54b0b1a 0x1b2c339841b01de 0x1e1c011860f0a8e 0x1cce10b89c88bf3) (w 0xdb417c83510ed9 0xf4c00549178bfe 0x14ac0de848692fb 0xb443e987090a16)) (q (w 0x17bc2c6842109da 0x1df41a2854b0bf6 0x5a40f849918daa 0xfcc4b449c9842e) (w 0x12143e987090bfa 0x27562a5858d05a2 0xfcc21182970db1 0xbbc29581bd07de))))) (q (q (q (q (w 0x1f4c4c887090bfa 0x17ec2c684ed05a2 0x19b4348868b0a96 0x11aa4c8c0230bf2) (w 0xc5e24386d9062e 0xc5c10389bd0c3d 0x7ec1bb88db02b6 0x81c063800a840f)) (q (w 0x1f5414382970c6a 0x108c210870905de 0x1f4c2c685cd0e7a 0x152c305877d0daa) (w 0xc5a063c2d10892 0x7f40ff882f03ae 0x1f4c384842105de 0x17342a5858d05a2))) (q (q (w 0xd1429885490c16 0x134c133877d0daa 0x250429642078d16 0x1c24177884b0a0e) (w 0x17ec2c682d10fa6 0x81c18bc3f30a96 0x132a103c66d0cb2 0x22bc25183bd0dfa)) (q (w 0x1b2c29583e907d6 0x17ec2a381fb0a0e 0x183c06387d30f7a 0x25f439982d10a96) (w 0x1a2c3368991040e 0x8e09d80230bf2 0x14aa063c94b0d09 0x8a1a2c50b09a2)))) (q (q (q (w 0x149436744878a42 0x16343be82990faa 0x275431f44cb8a96 0x132c318863909a3) (w 0x25a2265c875019e 0x1496338880f0e12 0x14b42fcc2d10ce5 0x275433946cf9222)) (q (w 0xc5e18b86768db3 0x1b3c18b86d90a49 0x152c2fd858d07e6 0x104c2fb84ca862f) (w 0x132e3be84150cb2 0x167414b83150d71 0x1c242f4847f0dba 0x4ec36a83770996))) (q (q (w 0x1964011854b0b1a 0x134435b44cb890e 0x1b5c43a80cf1362 0x112432c84cb07ee) (w 0x2512265c4870046 0xc7426389430946 0x1dec285829708fe 0x17bc1bb85fb09da)) (q (w 0xdb4063431d8a96 0xd140d888f50b16 0xa5c46984cd099e 0xb443e982ef03f6) (w 0x17ec2c6831d0cee 0x17bc36a83770efa 0x22d428540c78a96 0xddc06385e908fe)))))) (q (q (q (q (q (w 0x31e2a586d50bde 0x132a18ec76f06e1 0x31e09d8487018e 0x19ac30d805f087d) (w 0x20d40fa81fb0fa6 0xcb401e80430672 0xc7603a831c887f 0x1a0401780cf0fc5)) (q (w 0x16ac39085a30c76 0x108c209831d0c1e 0x10fc36784150896 0xfcc1f783f707fa) (w 0x16ac2a585fb0b1a 0x31c36b800b0c1e 0x4ec01184870996 0x31e2fb8874805f))) (q (q (w 0x8e011851d005d 0xd04017c8610d21 0x8c224814b01ee 0xc7636583e88297) (w 0x1e1c34584850d21 0xc7436580c68683 0x196430785470682 0x22a43be414b8296)) (q (w 0xd0601180f7063b 0xd0400580f30639 0x1c44316431d8046 0xfa406786350c7e) (w 0xfc07b87c503f6 0x52c01184490012 0xfa20a5c31d07ee 0x52e011814b0d7e)))) (q (q (q (w 0x22a422489cb005d 0x52c053800b01ee 0xbe291802301c2 0x52e07d80fd0015) (w 0xc7607c87910c9d 0x6cc11984ed0689 0xbbc12581fb030a 0xb4435d8605107a)) (q (w 0x16342f785fb06ee 0x11242a586a10daa 0xc74005808d01ea 0x8ce0a580e104ce) (w 0x5340fd87fd0139 0xc5c32c86290f8a 0x11242a5858d139a 0x2c36b80f9007e))) (q (q (w 0xbc0a582330dae 0x147c017c0230276 0x2743c38206813b 0x106c4d2414b805e) (w 0x14c412086cb029b 0xbc103802301c2 0x114a0a5c14b013a 0x170c1bb841d0f12)) (q (w 0x81e2a586d50efa 0x1b2c0a687d30cd9 0x7ec10385310482 0xe401f862903ea) (w 0x52c01180e10016 0xbc1e9809d0276 0x8e09b802f0a3a 0x1aa2017c39b1299))))) (q (q (q (q (w 0x1b7c15a409d8046 0x52e2c9858705de 0x19ea0a6c7190e59 0xc34103c445088e) (w 0x210a119c0d307d6 0x1dc3a9431781a6 0x23442cb431d82e2 0x34c00383d501a6)) (q (w 0x19121a0c521122a 0xd021a2c2d105b6 0xb442c143419006 0x10fe222868a87ef) (w 0x1d12119c3410465 0xb4415a434185a2 0x112e222868e8893 0xdca1b6c10306d9))) (q (q (w 0x249c1fb4453807a 0x121610184450cda 0x1cb41de83e506d9 0x120414c854486db) (w 0xf94229836c890f 0xdb639683bd0206 0x195a229c82b040d 0x88413d81f9090a)) (q (w 0x40421d83df09d2 0xc1c091884708a6 0x20a41f3845708be 0xdb428f80cf0e5a) (w 0x81c11980d10016 0x121611c84fc88a7 0x562263c4f90ee5 0x236c0fa8169034a)))) (q (q (q (w 0x48c24381fb0c2e 0x7ec46d86168997 0x4b4274827b090e 0x132c22d843107be) (w 0xdac24284c70e4e 0xe641c8810307ce 0x118c1b6845306ee 0x81c005844b124a)) (q (w 0x1cb406880cf087e 0x40a096c51d0466 0xcdc1a4416182c2 0xef427382ff0bea) (w 0x5841e9800b07d2 0x1cb4096875f0466 0x2a096c51d040e 0x111434641618466))) (q (q (w 0xdb622386808693 0x196221fc7cb1041 0x7ec102844583ea 0x46402e8658888f) (w 0x178c0ad824103f2 0x189422384bf0b96 0x58401f86a50902 0xda41b5841301c2)) (q (w 0xfa41f380bb0602 0xe641bb86d70776 0x1cb422d812308ae 0x58639684570206) (w 0x102c1f3830705fd 0x111e3968429084e 0x1a7422381610d51 0x111e16a864682c3))))))))) (q (q (q (q (q (q (q (q (w 0x5220b0c16106d9 0x33c1b484130e26 0x40c1dd83e907ce 0x115c36b814d0732) (w 0xf9a0a6c2330e5a 0x534213840b10ce 0x5360b0812d0e5a 0x1dc422b840b11b1)) (q (w 0x53421f82fb1022 0x4b6096872d02c2 0x5360fd81f50cb5 0xeb2096c12d0691) (w 0x17dc1f441619022 0x12043f1846a887f 0x1db41ab85b28897 0xbfa229c917060e))) (q (q (w 0x10a4213840f0eca 0x103e096872d0eb6 0x1bc0ac821b0091 0x65c14d81490016) (w 0xfa428b80d1019e 0x17fc21d83d907be 0x125442384970e0e 0xe5c119875b073a)) (q (w 0xa843f340498e5a 0x133403f80270292 0xbf437387a706e2 0x125c24a88470092) (w 0x8cc1cb8453073a 0x4b43ad8707081e 0x115c39640498e5a 0x102c46c839c80ff)))) (q (q (q (w 0x124096820700fe 0x103e1918312832f 0x12410387cb0451 0x1cb409681970746) (w 0xf4187800a8093 0x8cc38d830b06e6 0x102c1f3412d8092 0x109c17f8309032f)) (q (w 0x124396807f0852 0xdb203fc12d040e 0x4b603f872d072e 0x40a103c2030f69) (w 0x1cb43bf82338776 0xc3e1b6804900fe 0x1dfc420889d0a2d 0xc3c4dd83eb08ca))) (q (q (w 0xdb4024812d0616 0x1d4c01f8412825b 0x12437b8102861f 0x4b4396807f06da) (w 0x1fe3d588dc8093 0x462096c7430a55 0x8ac2c686550aae 0x12416883f705e2)) (q (w 0x19643ae86730d4e 0xda420980e110da 0xfa41f380bb06d6 0x40c1dd85970efe) (w 0xe643ad85210092 0x116c091836d08ae 0x352024c3490e5a 0x1474024411981ae))))) (q (q (q (q (w 0x102417f40498692 0x1241b684270852 0xc840cb43698e5a 0x124213842905fe) (w 0x1261a483690e5a 0x1d120cbc90f0ee5 0x146c289828709d6 0x6260c488e68693)) (q (w 0xda63fb848b08ee 0x1ecc1b6c3bd0f35 0x13fc153851a87ef 0x10263d687a90916) (w 0x102e1ec83df09d1 0x2142214c84508b5 0x1d8c22d4453834e 0x121e19083e6890b))) (q (q (w 0x7d432c82010c49 0x80c35244cb83f6 0x7ec0fa865909a3 0x142e024854a89fb) (w 0xc8428984df07cd 0x1edc33c4327864e 0x1243e945258cba 0x87e0e4821e8b07)) (q (w 0x181c2cbc4030d19 0x1e9c3b645a38092 0xf64272843b08fa 0xd02272c8bd07ce) (w 0x48c20a83418216 0x13a400580c909d6 0x22f4189846f07ca 0x7c4358455073a)))) (q (q (q (w 0x1e9c26681fb0a4a 0xc4c237840b0876 0x48c45e801f10d6 0x11541ce891309ca) (w 0x2a00fc0490a3e 0x10ec3d3876d0fd6 0x22f41f483c507b2 0x19c200fc455003e)) (q (w 0x160c4d5865d0aee 0xa8c0a4440b8092 0x102c32c82130432 0x137c266851703f6) (w 0x125c21d879b0f4e 0xe7400f83f70f72 0x115409188bd0a3e 0x13a42758340803f))) (q (q (w 0x11cc1f4886b0192 0x1da40058313078a 0x22f420a875310d2 0x1eda1a0c51f0246) (w 0x12433286a909fa 0x147c0918341035e 0x6142b341af803e 0x203c12881b30b62)) (q (w 0xbbc29683cf0772 0xad415b80998132 0x161438f85a30b1a 0x249c49485590aae) (w 0x19cc269834185a2 0xfaa1dcc0490a3e 0xee21e7c01b002e 0x19cc0d783f780ae)))))) (q (q (q (q (q (w 0x6be091851f082a 0x155c34689710d01 0x196426882f10b1a 0x48c1a489130ea6) (w 0xad2205c51f05a2 0xb4415b85a30132 0x155c2c6871f0b0a 0x1241a040998ab2)) (q (w 0x134c20580570683 0x7c0d786730246 0x132a00fc51f082a 0x163415b880f033a) (w 0x6be2ac85570b0a 0x102e0ce81010875 0x137c1f581190a2d 0x4663dc879b0626))) (q (q (w 0xbbc4d3805f0769 0xfa41d885a30b1e 0x249c0d789c30176 0x163a21dc04905a2) (w 0x22fc17783b10b46 0xee421d81470216 0xee6493812305a2 0xadc2c385c90b2d)) (q (w 0x10541dc443b8092 0x48c20a83f70012 0x23cc2c8843a8773 0x2ec1f483eb0762) (w 0x6bc44b89c30cb2 0x6be02482d1124e 0xec41ec840b0875 0x6bc0a388bf07ef)))) (q (q (q (w 0x105416883410692 0x2428f812309a6 0xd0402b89270772 0x19cc09184d3082a) (w 0xa1200fc51f003e 0xfa41f584e70b16 0x2c27387fa835f 0xd261e9886307d2)) (q (w 0x270c05d83f707d1 0xb441a080570132 0x249c28f84d3082a 0x7c09183490092) (w 0x185200fc51f0ce6 0x270a1a0c1330252 0x26602489270132 0x193a092c1250c75))) (q (q (w 0x2ec04c83498252 0xf641f4841509a6 0x193a00fc01f0e9a 0x7c3394099824a) (w 0x17c30f401f8a3e 0x49602489930e72 0x51405d83b98d02 0xbba1fbc123003e)) (q (w 0x165416886650eaa 0x2112205c0490a62 0x137c20585130646 0x50c1fb83e907d6) (w 0x12921fbc01f0246 0x100a092c049024a 0x1a34205c04901de 0xf9c1d8860f0b92))))) (q (q (q (q (w 0x117c42280490642 0x19cc00f841507ee 0x16e420543f78a3e 0x2ec092443b8d82) (w 0x5141ce88451106 0x8a422f812308aa 0xb4417641258862 0x1c7c2c686a90d4a)) (q (w 0xbb636085590aae 0x16fc12087b10c49 0x2ec1f483b10816 0x1a0434680ef05da) (w 0x189410686f885db 0x1b042ab858d0d4a 0xfa447480bb050e 0x144c05d888288df))) (q (q (w 0x11bc1d884df0876 0x211c18a82ed0d1a 0x10540918455028a 0x10ee28f801f024a) (w 0xbb446485bd0815 0xc9c1f380cf0762 0xeb418a83210df6 0x10ec22f839f0092)) (q (w 0xfdc2198431082a 0x19cc28f801f024a 0xb4409e401f8a3e 0x12434b86a90c76) (w 0x17ec3df86f8824b 0x4f62a582d10b1a 0x19ec07784151395 0xa840d742ed8092)))) (q (q (q (w 0x4f20d7c0cf1382 0x272a09ec0490abe 0x1a22193c04901de 0xbb4024832712ae) (w 0xeb600f86f1082a 0x4c6098892d0c6d 0x4f4168810b0f79 0x1a740348576827b)) (q (w 0x19640fd80490cca 0xd5c0d68835099a 0x10d444d8005079e 0x23641e283d90232) (w 0x50409e87b9092a 0xeb421b851f082a 0x4661ce801f05da 0x41401c89050109))) (q (q (w 0x97412d8935133a 0x10d428b8359054e 0x23641e283d909be 0x105409e87b9092e) (w 0x7c1d684370a3e 0x1ef2082c119073a 0x1984349828f05a2 0x145a08cc3270d12)) (q (w 0xf6426f889b0546 0x4643dc849711b2 0xeb420a839d020a 0x257434b4105803e) (w 0x46436886888233 0x10d41ec83e90176 0x1054082837706a6 0x1a5a082c049003e))))))) (q (q (q (q (q (q (w 0x7c0828119826e 0x4f61ec889a820b 0x5620d7c1af0249 0x125c40e88d9027a) (w 0xe7420a81af0f72 0x4f600f83ad020a 0x6be09b812f0c6d 0x1e6c06787ad0249)) (q (w 0x10d41ec83df07d2 0x41409e8353074e 0x4161d6801f082a 0x19f434188130cf5) (w 0x1f342d141258092 0x10f422085c50176 0x1a3435280ef06fa 0x1a5c09b8697024a))) (q (q (w 0x19cc00f8105082a 0x1242de401f8a3e 0x4960948648820b 0x1eb209ec0490ef9) (w 0x1c7c3f942ed89f6 0x1243c7877d0f7a 0xd5e0248898864f 0x17621acc1370d11)) (q (w 0x125c3d143a786a6 0xf161068624875b 0x1b421fbc2a1120d 0x10c61be840b8092) (w 0x10ce33d837d0d1d 0xe961d2814708bd 0x10d609b81290c95 0x1812085c10b05e5)))) (q (q (q (w 0x1243c744378092 0x110614c86348877 0x1156311815f0c31 0x562237c0490ab5) (w 0x16ea239c21b043a 0x1241f483eb0762 0x132e09b866e894b 0x11f226fc37d0d49)) (q (w 0xd92188c31102ea 0x2a26fc04909be 0x57c33344e5834e 0xf7c3b944e78d3e) (w 0x1496024860a89fb 0x1a6a296c0490f6d 0x4dc331454b826e 0x156e02486d2826f))) (q (q (w 0x7c3cd883b1195 0x161e34286868acf 0x7ec02b815b03e5 0x1604179811f04e2) (w 0x7ce02485950482 0x162e14287c10fd1 0xa1414382210e95 0x46a2c7c17310e6)) (q (w 0x12408f411b8092 0x113e024844e823f 0x48208ec0490239 0x12420241218092) (w 0x100e0248402880b 0x1142200c0490801 0x12420344518092 0xd8e0248362880f))))) (q (q (q (q (w 0xd821b2c04906c9 0x1241b343618092 0x1646024870486cf 0x1caa2cbc0490e71) (w 0x12439145a38092 0xe2e024838a8b63 0x1de22ddc0490ef5 0x1242a145bd8092)) (q (w 0x14c602485308a87 0x18322dfc0490c1d 0x12415c45c58092 0x15fe024857e8573) (w 0x1d622e5c0490da9 0x12417245d98092 0x178e024860885cb 0x17f22fbc0491251))) (q (q (w 0x12435d45fd8092 0x1826024896e8c0b 0x15da305c04910f5 0x12441e45778092) (w 0x183e02489368c1b 0x265230bc0491359 0x12414e46298092 0x18b6024898c853b)) (q (w 0x24fa31bc0491345 0x124374463f8092 0x195e02489c28c8f 0x43233bc049136d) (w 0x124011410d8092 0x4ee024813a8047 0x12da348c049135d 0x12419944b78092)))) (q (q (q (w 0x1a8602489928667 0x272317c0490c5d 0x21742df40498092 0x159e3b18566813b) (w 0x115a00cc01902f9 0x1ec0fb46b78ec6 0x104a35cc17d11b6 0x215c0fa46bb8776)) (q (w 0x1b0449546bf83e2 0x17c08f46cb8236 0x1b4647b83648d9f 0x1eb4381825f1215) (w 0x1b56023810e8da7 0xfc61f883f50b41 0xd92153c25f054d 0x62446146d98602))) (q (q (w 0x1ad440641898916 0xcd432c46dd8dde 0xbbc14381fb0dbf 0x145a373c2f1125e) (w 0x1b6a374c29b11ae 0x1ad408e46f78672 0xdca09cc0e30272 0x8dc48c46fb80de)) (q (w 0x1bf60688734846f 0x1142382c06906c9 0x1272383c3790832 0x38c08e47119106) (w 0x4c0c188708e27 0x78c0f0808f0062 0x9042bc811f023a 0xf0c1f64183849a)))))) (q (q (q (q (q (w 0x1e640e5832483c3 0xbcc0c182f08397 0x15e44cb41838b2a 0x384090424d8b2a) (w 0x1c6e12085308e33 0x10ea391c50b0b19 0x2447d47278e3e 0x1cb60fd84368e57)) (q (w 0x1aca39ac2db125d 0x1b44c546b3840a 0x261403a800a8e73 0x1d1642a83748e87) (w 0xa0c14081710f09 0x1d3618087048e97 0xa8a2dcc5b9080d 0x8ac33a42a3854a))) (q (q (w 0x6fc0db82b6854b 0x6fe28587ec836f 0x192a15bc05d0239 0x1d22325c66f0b82) (w 0x95c2bf47498a16 0x1b2c33647558816 0x1cec37946578cae 0x10ea365c5c5037e)) (q (w 0xe6c26646f390f2 0x10a638584288eb3 0x146a385c48f099d 0x7c2153c513054e) (w 0x90a00cc1f50032 0xe1c22840a98152 0x61e0c385d08ed3 0x16fa214c1430851)))) (q (q (q (w 0x7ac1b945d18b56 0x3c604a80f083d7 0x1dbe16f82dd02b1 0x78a393c7270a5d) (w 0x109420547798eba 0x1c9e16887268ef7 0x1d8a3bec4ed0bc5 0x159c22b478f8746)) (q (w 0x170609485c08f23 0x6fa3d1c1290ca1 0x98428b47a983f6 0x1eae02b859684c3) (w 0x193a3dac1290b61 0xa3c33c441f883e 0x19b409286ec8f6f 0x1a3c07786748ddb))) (q (q (w 0x1efe1a585648f73 0xae23d0c7a10a61 0xf5c27b42b98456 0x17ec16887270a56) (w 0x258408e43d78a16 0x30c144828b059a 0x165c0df84370482 0xb2c29d44f78a62)) (q (w 0x1f3608b895b056a 0x150c3e9c94f1301 0x152411187cd0afe 0x1f3603180670a62) (w 0xbcc27b82cd0516 0x13de285858d05e2 0x36236cc6d907d5 0x181203ec0db00fa))))) (q (q (q (q (w 0x24323eac2810442 0x8fc03a8277046a 0x22ac1c047e3903e 0x47c2ae873b097e) (w 0x7ec35288c308fe 0x15c05d83350e06 0x1f9e03686f100ea 0x146c24e82fb0a9d)) (q (w 0x7c23f4c2770a9f 0x1f9c3f487eb8e7e 0x9ec13b82350fc6 0x27243f547e3834e) (w 0x235448f47e7846a 0x9dc3f38517130e 0x1d43f1827b034e 0x1c3c4b147e380da))) (q (q (w 0x34c3c2470f85e2 0x1fae0d387e68fd3 0x118406f83a90651 0x37e0918099086a) (w 0x165c02e87b50c29 0x86c2628457086a 0x274c346432983f6 0x144419480df0afe)) (q (w 0x1405d8517130e 0x196428d849702b2 0x1fa413b87eb046a 0x247a06fc52104f6) (w 0xca628b8987139e 0x238406f804d809a 0x146c24b81590586 0x1fa413b8235047e)))) (q (q (q (w 0x1dd42a740df84f6 0x9dc13d859b03de 0x1f8c06f87e9034e 0xf6c1e345118fd2) (w 0x1dd628886588c2b 0x11823f1c0cf0131 0x44c027804702c2 0x145a027c0f7108a)) (q (w 0x66c02780991336 0x1f8a230c1230936 0x11842a78491009e 0x37c3f4823f0a36) (w 0x6ba027c2770246 0x1a5a027c04f019e 0xf9a1e5c6a50796 0x126c18985171216))) (q (q (w 0x146c3f480050926 0x118611f823504ee 0x1cf434084d10795 0xf2e28d847f0a42) (w 0x5641e580f70099 0x37c3f4823508c2 0x136027877504ee 0x1a021e5c8ef05e1)) (q (w 0x1e5425f44618c5e 0x155c39d858d0796 0xf2e05d84610aba 0x115c1f383770e99) (w 0x2ec317855d0b52 0x1184101868288c3 0x242c28d847f0796 0x13c06f87750a2e)))))))) (q (q (q (q (q (q (q (w 0x8d40268517130e 0x247c2cc8277047e 0x13406f82770a2e 0x13e30a8516809b) (w 0x1b52026c2bb0099 0x48c21a86f101ee 0x22ac1c086988797 0x11864d486968703)) (q (w 0x9dc28b898708b5 0x3dc02383288927 0x1fa424984350de2 0xca615d812304ee) (w 0x1eaa249c46508e9 0x18be194855d8176 0x1a5a39dc4570115 0xddc1cc846108a2))) (q (q (w 0x16fc29c80cf0e76 0x1743124461832e 0x1484230873b8b2e 0x153c0ca849b0336) (w 0x146c19487e90176 0x13411f865904ee 0x124c31780df0a22 0x13611f804d04f6)) (q (w 0x1bba06fc203037d 0x2ec3ea419b8e36 0xca610184be847f 0x1692230c51f0d09) (w 0xdca24dc15902d2 0x2a1a6c375069a 0x8fc2bf45119232 0x153e23887ae847f)))) (q (q (q (w 0x169613f804d0505 0x1692317c497099d 0x1e20b6c16d053e 0x51c4a940798df6) (w 0x131e17d84c68d0b 0x1e209cc1290271 0xba417b4079800a 0x8e282802285ef)) (q (w 0x10fa051c0a3111d 0x1af408e443f81a2 0x61a35ec05d0402 0x7ec4ac46ef83fa) (w 0x1d361c780708df7 0xfa2270c4e107cd 0x38449e427784ee 0x153a3bac4070802))) (q (q (w 0xa343a4454f8646 0x1f560b9847c8f2b 0x2623f1c3b10805 0x19823f4c1230222) (w 0x4423f5c635017e 0xa6433c4111839a 0x65442d41cd8c62 0x3bc335419590a6)) (q (w 0x11c428d47ed8cf6 0x17dc4df811c8fe7 0x1c004807a8bef 0x1fee38d811c8fef) (w 0x1ff609a837f0815 0x1ab23dbc7b70cb9 0x2032409c667051e 0x2f408f481f851e))))) (q (q (q (q (w 0x20be03486829057 0x19ea41dc0c90155 0x85c39f483d8836 0x1d0e3a181f88e7f) (w 0x214e25f837d0d01 0x52127c2d1049d 0x5604480870282 0x19d21b3c05706cd)) (q (w 0x85c317485586fa 0x196e32d84368c5f 0x113c364837b1285 0x9440de853a8d93) (w 0xbc417781850a5e 0xc40d9819e90af 0x42242ec2b50566 0xfdc0a441098636))) (q (q (w 0x218e16a863690c3 0x1e640e5878308ad 0x19942c486a88f33 0x219e49389be8b13) (w 0x60a435c1330c31 0x21b63ae86270266 0xbbc2288109089d 0x15542c685c305e2)) (q (w 0x42616785590aae 0xc922aac4d31015 0x1bc2405c4c906aa 0x6823f8c1230fe2) (w 0xe5c3ae45758aea 0x10a430948718732 0x60a43ac12f0266 0x193243cc20100ba)))) (q (q (q (w 0x17431342db85b6 0xa140cc89088c9b 0x147c232487b8506 0x21e643c85309107) (w 0x223e33786090d31 0x1ad640686b50d81 0x25521eac00707a9 0x1d5c48b4899828a)) (q (w 0xc76002831c913b 0x114e002807508a5 0x5c40d1821303e1 0x12c41480449153) (w 0x12e0378789066e 0x1c9a242c3a50909 0x12d62c1840b096a 0x172a3b5c1550ed5))) (q (q (w 0x1282365c2030d96 0x6e20ccc4770332 0x6e614982970a12 0x14261bb84570701) (w 0xbfc19084e10919 0x202c3d987ad0c22 0x13140f543218916 0x7ae185882508ea)) (q (w 0x11d40bc801d1085 0xd361a682fe89c3 0x184624b88310a35 0xe8e11483a306d9) (w 0x1e6a1b6c2fb06d9 0xc2c1a64487890e 0xd363bf83bd0617 0xf5e41685eb07ad)))))) (q (q (q (q (q (w 0x47c08d805b129d 0x4cc10681be8bd7 0x116c3c7845e8f13 0x209642489608f1f) (w 0x28c12c85a50489 0x1c0c3d2851702f6 0x1e96037800a848b 0x177a418c0bb023d)) (q (w 0x10c3a2484384aa 0x122c2ea48ab86ea 0x22be14787488bab 0x21cc14180210045) (w 0x1f0c2cb402187d6 0x20560b98814916b 0x22f60b881730045 0x22fe0fb88f306e5))) (q (q (w 0x16de40785b70dfd 0x150a37fc8bf099d 0xab62bf8749055a 0x1b46367805f0da1) (w 0x248c19a82390e7d 0xb864c182e0917f 0x16ca28fc51f0d4d 0x1db63b685b38f4e)) (q (w 0x160a464c2211245 0x236a468c20d0266 0x1f4440648d382e6 0xd4c0b047d185a2) (w 0x105c20c872082c3 0x21f40eb82b286a7 0x8ac2ec44198456 0x147628e86a691ab)))) (q (q (q (w 0x186630c805f0cbd 0x17e315805f0d0d 0x148a46bc0bf0c75 0xe5c1b8452389a6) (w 0xbec191889c91bb 0x754270449f893e 0x88e11182b289c3 0x10da44ec0570ff5)) (q (w 0x238633a86eb0f46 0x254c242801f12ed 0x156c2fd84d691d3 0x56226bc50b0c0a) (w 0x23a2176c1cb05da 0x10d404c83410246 0x1fee03487fa91d3 0x1fec33d86290cd5))) (q (q (w 0x23de0de856491df 0x4ce099812f0c25 0x1122309c6af0d49 0xa2442e444981de) (w 0x26e2357c1850456 0x1e8247dc339085a 0x77615c822b03ba 0x1a9a15cc8190a35)) (q (w 0x8e435343c18782 0x13ee27d86a68473 0x1402274c4e90d4d 0x134c232450189a6) (w 0x137626e86a688cb 0xf1a121c4d30485 0xef435343c789a6 0x91e2698246877b))))) (q (q (q (q (w 0x1dc227cc4f90d4d 0x134c3eb477189a6 0x1ece3d986a68f43 0x13d23ebc4d3100d) (w 0x134c40844f589a6 0x13ce26984f2900f 0x1a9a1e9c3d30d4d 0x134c2bd4811903a)) (q (w 0x1fe626987f88af7 0x222240cc4d31041 0x134c402481d89a6 0x1036269840c900b) (w 0x22da410c4d3118d 0x134c281488989a6 0x210626988408a07 0x1a9a45bc4d312e5))) (q (q (w 0x134c06344c7898e 0x231e269896c818f 0x1fa486c4d313a1 0x7c353407f89a6) (w 0x65e2698196803f 0x1b4a2c3c4d30b0d 0x134c46546d389a6 0x242e269890a9197)) (q (w 0x124a027c4d3009d 0x134c30a449389a6 0xe8e1d186a68c2b 0x1a9a1eac4d307a9) (w 0x134c122434d869a 0x2a626980a8848b 0x1a9a190c3210d4d 0x22fc353436d86da)))) (q (q (q (w 0x5862698160917f 0x1a9a176c2ed0d4d 0x1eec35344d391d2 0xac40d982f08d4f) (w 0xa24134853b059a 0xac62a485950516 0x138a375c6eb0ce9 0xa8428b83f7019e)) (q (w 0x1eee47e83c689c7 0x1dc2474c8f90a19 0x8ac2a148f9877e 0x243e01f897e91fb) (w 0x1484488c8cb0f35 0x106c22b86969227 0x2456290868d0efa 0x12bc17e82f91225))) (q (q (w 0x13b43f04913838a 0x19cc28585fb0946 0x19c41547e19226 0xfdc29f863b035e) (w 0x8bc21086650606 0x176439382210456 0xcfc1aa87910d2e 0xac1fe84af05f2)) (q (w 0x16ac2a381c5035a 0x1a7448986730b7e 0x1aa4251819d0d02 0x8be48985230fc2) (w 0x110c26186e91389 0x5cc380807f03ee 0x7140d4803b08ca 0xda448a86a88077))))))) (q (q (q (q (q (q (w 0x1fa436642f988ca 0x9fc05d80cf04ba 0x792393c681050a 0x1c9c0ad806908de) (w 0x196417c85e10886 0xaf416081a706aa 0x148c3c184af095a 0x7140ce84a3007e)) (q (w 0xbe6340822f08ca 0x452237c1730b15 0x17c439287278166 0x2304276800b051e) (w 0x123c26186a90886 0x128c23b889108fe 0x1e0c15e82c508ca 0x1994257835b095a))) (q (q (w 0x6ac0d682c108de 0x123e11782f9038a 0x18042f9828f0a19 0x13b4393841f0a52) (w 0x229422186a908fe 0x5ac0ba800b0baa 0x11bc332848f03ce 0x1e0c25784ad06b6)) (q (w 0x6ac16282bd0582 0x128c34682f9035a 0x199217cc22f038a 0x6b4339803b11aa) (w 0x7140ce82f90a42 0x79c2ea403b845e 0x130c23b422f9122 0x26c1f442f991ea)))) (q (q (q (w 0x134c177446f813e 0x107c29786030b2a 0x1e0c12e890f068a 0x6a42f6844304b6) (w 0xec28f81c5035a 0x249c306441f8946 0x107c336864905aa 0x110c12d825d121e)) (q (w 0x1e0c0d4819d0bda 0x147c28e81c5035a 0x8e425c42d58076 0x1ccc45f84430e6e) (w 0x12b428f81a9035a 0x1f0c1384239838a 0x23cc29885810cca 0x6a426188db02b6))) (q (q (w 0x71428f81ad095a 0xb5601d82d50472 0x7ec20fc6f90ce5 0x147c2c682d5114a) (w 0x142c01d81c5095a 0x8e4147866485ab 0x1aa401d82d5050e 0xa1c391841e8473)) (q (w 0x13ec2ea88ff03f6 0xd540d4862f0886 0x7142568239095e 0x107a16ac03b0a3e) (w 0x16540fd84c30ffe 0xb540be853111ea 0x204427d81ad000a 0x147c0d4862f0886))))) (q (q (q (q (w 0x12b411c84af06aa 0x193a01dc03b038a 0x11bc08a41a9813a 0x1e0c34687f10352) (w 0x1cc02b82fd06b6 0x1484162879d0016 0xd441b881ad057a 0x12bc1c688290356)) (q (w 0x71425681c50076 0x6a61c2832a8077 0x18f4333828d11f9 0x6b609486428357) (w 0x4dc0d6812312a9 0x211405a8458826f 0x4dc4354025804a 0x4de449845a816b))) (q (q (w 0x6b62ab85a70da1 0x4da0e2c42b003d 0x71422d42398286 0x6b42c642d58286) (w 0xcae2798910835b 0x25221a8c05d0aed 0x68c00c4355834a 0x157c325415382a6)) (q (w 0x164c29c845086b7 0x9b220fc69b05e6 0x1a220b2c26f02ca 0x2032095c6490256) (w 0x2ec126426f850e 0x1eb412f815888b3 0x85c109846f8e06 0x12b606f8698891f)))) (q (q (q (w 0x8fa257c28f05dd 0x34c1ea423f850e 0x12e60d4840a87ab 0x12f2261c41b09ad) (w 0x8141a84387870e 0x15c05d8718840b 0x12f63d286f086a3 0x134e3b988330925)) (q (w 0x135e037838f06dd 0xc5c05287a506e9 0x48c2e386f08a53 0x14a405d85970b8f) (w 0x2ec2cb45d580ae 0x48c08783408bdb 0xe4019855d0be3 0x17541ec83dd0a52))) (q (q (w 0x14a618b80a50016 0xdd22aec05d0b2d 0x3bc2dc45298a52 0x124c198834c8b73) (w 0x33c099873a8663 0x16e4360434d8176 0xb24163861b0927 0x40a2dcc61f086e)) (q (w 0x1dd408a814f07ba 0x101c2008867082a 0x2092082c1050762 0x47c08d829500b6) (w 0x14c42ca824105e6 0x41431a866d059a 0x16e09982c9058e 0xdc02d8133086d)))))) (q (q (q (q (q (w 0x7e413d85b906e6 0x10c02081f503f6 0x29418b800b0672 0x33c099834d0cb2) (w 0x2ec1d88529065a 0x14a418b80a50f92 0x41618b883e80b7 0xf6c3b980490959)) (q (w 0xe541988659035e 0x7e41cc838f0736 0xa1c067831706e6 0x41402d806f04f2) (w 0x41629481050086 0x14643dc847f0651 0x176c34b813b009a 0x9fc32c850b0afe))) (q (q (w 0xddc05d81f90662 0x12434b411b87b6 0xca63d7851903eb 0x46c19484d31081) (w 0xef423283db062e 0xe3c1cd8395035e 0x41406783730732 0x10c19c805b00de)) (q (w 0x219c2bf405b8a52 0xc5c02d800a820b 0xcc2f8405b814a 0x104087411b8072) (w 0x124c3374329806e 0x50c19443318d12 0x165c02b8374869b 0x101e0a086d4872b)))) (q (q (q (w 0x6fa02dc3e500b5 0xe64438805d076a 0x188420e8450895b 0x19b42f5872089a7) (w 0x10742a3841b0846 0x102c2df85cb07a2 0x14663d58372883b 0x5e05280170015)) (q (w 0x1892294c3e506ea 0x4d408f4205840a 0x16e631386990c9a 0x188c34a81350ab9) (w 0x2d432a8596826b 0x151c2dc8135040a 0x213c32c81790b7e 0x1b8c294800509ae))) (q (q (w 0xeec1f2805b0176 0x4d620883c108ca 0x1972102c8ab03f1 0x2522208c6610926) (w 0x5e40f580751156 0xa3c15641eb88ca 0x14c2249c4930d26 0x104424987b703e6)) (q (w 0x1046455885083e7 0x21a40f5817f00ea 0x5fe0bc817e83d7 0x21040ac89310a2d) (w 0x5fc229816b0e72 0x10d4082417f803a 0xdd4020840702fe 0x17fc0f583af00de))))) (q (q (q (q (w 0x2ec434801d01aa 0x1194052861500b6 0x1e841ec83dd05fa 0x81200ec13507ca) (w 0x101c32b410580ea 0xcc1ba417f8cee 0x22ca019c10f0652 0x4ac090840303ba)) (q (w 0x48c05a803310ce 0xe421c403382fe 0x16fc2a385c90066 0x1406a81050cb2) (w 0xf7405283b10176 0x4d41f287a107b2 0x6ba019c05b003a 0x1e7c0054039819a))) (q (q (w 0xbf40528033067a 0xce09a83e50f42 0xbf419e80bb0729 0x2d609a83e50f42) (w 0x29405a80390015 0x11ec17b85b08073 0x4f433086490636 0x163439e84010eaa)) (q (w 0x16fc2e4850b0bf6 0x2d6196857f04ae 0xdbc1bb873d08a1 0x142c2e18257016a) (w 0x2d62cb80570afe 0x17405a84070c49 0xf2c2bf859701c2 0x1422980d50cb2)))) (q (q (q (w 0x7423a80330072 0x11941e483dd07b2 0x2941d880bb0f42 0x7609a83e500b6) (w 0x2ec28c40338a3e 0x19dc20886588073 0x16fc2cb854700ae 0x107419840b5800a)) (q (w 0x213c185832d062a 0xe3c05a83b100ea 0x19da05ac3bd06ee 0xe3c05a86590e36) (w 0x4d405d80330072 0x16c1f2801d077a 0xef41c786f08067 0xbfa01cc033003a))) (q (q (w 0x135c19b8037115a 0xef401c86f100de 0x1406a83e5003a 0x16c0198123014a) (w 0x2c06681308067 0x165c02b8744806f 0xf9405280bb006e 0xef43a68033026a)) (q (w 0xcc052800b003a 0xce1198372803b 0x741f280170e8a 0x19642568596802f) (w 0x40c1ec845b0246 0x5c1f280bb00f2 0x1e201bc01d00b6 0x116a01cc01707ca)))))))))) (q (q (q (q (q (w 0xef41ec804f01ae 0xdc01c81030776 0x5c00280d5003a 0xdd201bc0a500b6) (w 0xe608d8341069a 0x145c420845303e5 0x119401c845b01ae 0xd3c1de83dd07b6)) (q (w 0xe441cc8103072e 0xcc1b9832d0086 0x35401b8075109e 0xf9400e8017000a) (w 0x2941d880bb00b6 0x764288658802f 0x13a2019c0171071 0x75c359403788c6))) (q (q (w 0x246c2d2403989ce 0x6fa02dc1570536 0x5c43f407984d6 0x1abc40740a58efe) (w 0xfaa05ac2d1101a 0x7c22b40cd84f2 0xbcc37d811e81ab 0x562082c5950482)) (q (w 0xbfa02dc05b02da 0x3b408e410f8612 0xe7c22b411b80c6 0x4ae1d084cc8243) (w 0x4ca098c6c50239 0x6bc04c81339132 0x2c61df80b0826b 0xfa2038c39b00e1)))) (q (q (q (w 0x2344337416d8e8e 0x12e20bfc6210d32 0x3440f041d785d6 0x1ab440f867483bb) (w 0x269c06f41e18cce 0x1a40c141eb8d06 0x81610181f38a62 0x1d22175c21312d5)) (q (w 0xeac3b8423f847e 0x46c4ad835285ef 0x172c09e854706f6 0xec43c0413d8b7e) (w 0xc562e887048617 0x1c4a194c6eb0e91 0x2384306854703b2 0x1bac32886750b7e))) (q (q (w 0x7542fa41d98f46 0x6140a887128663 0x23842a382270366 0x15fc302860d0652) (w 0x1bac32886750b7e 0x23428e81518f46 0x3d607a80fb01c2 0x54207dc5d30911)) (q (w 0x3241f44151913e 0xa1c09a880c8193 0x5440558919015a 0x3d4046800910ca) (w 0x142c2c683c30146 0x4d629086750a3a 0x199c31e80bf0355 0x20ec05681508357))))) (q (q (q (q (w 0x3d404681350356 0x28c28e85210cea 0x14e40a540ad8786 0x46c02c838881eb) (w 0xd4c2b7895b0b5e 0xe5c1d14059882e 0x52e15782f0826b 0x151c2ca8579023a)) (q (w 0x18920a8c5bf0a62 0x21d41a041ab8d7a 0x2072157c6f1044f 0x151c157811f0176) (w 0x2402b80750b7e 0xca6052802f0a3a 0xd362bf88a10cdd 0x7ec143872b0489))) (q (q (w 0x104c21b82ef075a 0x8c20584151366 0xd342988595000a 0xd141dd83e90176) (w 0x1d5c1dd88fb024e 0x147446e837106ee 0xce40528765005e 0x1caa093c5210652)) (q (w 0x18b40ec42458e5a 0x91432c80e1024e 0x1a1404c4245868a 0x914194c4350682) (w 0xd042428098848b 0x189a1b7c123086a 0x18b433a86510272 0x1bc03a86590eba)))) (q (q (w 0xd141b7812700ae 0xdd614d851a8273 0x19cc1c4c0e30c19 0x25221c8c19d0c9e) (w 0xe4402285dd043e 0xdbc093865b0672 0x87e1228139068a 0xd321c8c1390ded)) (q (w 0xe5605d84fd0276 0xe3c1dd84db0826 0xe4435883710732 0x147419c8009000a) (w 0x91409c836f024e 0x391843e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(10,515043206896254627164032450700),(11,14161666199),(12,8486322025807343861928),(14,8486322022506594091054),(15,121510666289266),(16,6789226074074258546785),(17,1035928528602734689),(18,68007981018575742270840969),(23,1085487920612253835),(25,13893181591),(27,1099004767009914994),(28,747788327763868519769317892113),(29,1941675),(36,1117019163707097185),(37,936862535705043083),(38,1121499123834839191),(39,9187460449436949430387),(42,4462635249165255837419295248351370),(44,3189159026009035627986054571136727715951075343),(45,1121499123834781831),(47,1117005966950203407),(56,132505043869831),(60,247724370401951767),(62,6789090952341408063631),(63,8523413677836462268531),(69,554660008236408864685138469000),(76,10470228001),(78,50029926785038),(81,1466515),(82,1892559),(84,950359589014364275),(86,131956093378672),(88,7859114700806605160595),(90,96725650642395020006899744),(91,465519862336850895076083253388),(92,1288082823433101326),(98,14462490561363849658374),(99,569516195771272647961903939699),(100,14094114963),(102,108864067788967),(106,1013429776886120562),(111,62126165450784),(120,85232590958001442349342730),(122,106694455764894935777804314),(125,15053047625036465766440),(127,119857237680263),(128,68010231737543660301041803),(129,123709286916303),(130,15975668589030485000214),(132,86744006640063546397007898),(133,11807033199947459985440),(134,7600896313664087523350),(135,127007821758663),(136,66497783078335928956305556),(140,1835041),(141,1288079526508888075),(142,157232310468622),(143,157232310435854),(144,123709823811729),(146,119857237147681),(147,1085487920612565131),(149,1085497266796888209),(150,522476934429868064),(152,252227969559511054),(153,123705595461665),(154,1085493969134690418),(155,123708950970525),(156,66196326413717609544540299),(157,1117024664419754081),(158,29319808829436374234169367),(159,856689267197407851383156326406),(165,792372901218956279758641651726),(166,1080957378722119729),(168,265738769448304654),(169,8486344547104082747565),(174,31131758528153741401669642),(176,75264487703576477149823091),(178,767611684168065468537604784168),(182,120410215088278),(183,1040455771018895529),(187,1040455772629557383),(188,8523413689381267292294),(191,1080987068354658400),(193,1950085030084870158),(195,33853797224871843798065196),(196,1121528813870080169),(202,1040455770481967273),(203,9187559539076595515507),(204,9150666051479267647654),(205,50031738748942),(207,1918668573440794230794),(212,4169401056007138213937),(213,648551334844563482),(214,1445699466152902673),(215,15033630753),(219,1414190210337841178),(220,7708226809830834997905606192988217),(221,3579078221850168655904),(223,3758489632),(224,98967926169768),(225,103915594293390),(226,1013431426018943090),(229,1121528813870252205),(230,1116994972370288697),(233,71333560143779537324466315),(235,34155733486840923138981937),(236,8855274910680699232282),(238,1040451924338860179),(239,6125438744705404038538038238920710),(240,96723216235197071279128608),(245,74962256181103973447884832),(249,43433930907680),(250,1117019166458962054),(258,62127708954656),(259,4169432579004030115872),(263,33851841631294956146851856),(271,66196326413717609544548491),(273,6368825186185023938097789209231366),(275,132506251821089),(276,132506252378321),(279,9187564043226314039467),(281,1013430326843285711),(283,101167352160403),(284,123708950945945),(287,824191721117319194),(288,3547423),(289,819754100241612915),(290,66196326413717609544638603),(291,837769598262722675),(294,130872972157180921396854798),(295,486439341250707488),(296,1711543786435682336),(297,940870701837821535947617566792),(299,1008926173768187931),(304,136901882740917),(311,175934276067360),(315,115461137555635),(318,828762946816860199),(334,544997681010171936),(337,136901614207129),(338,8855274888140710928435),(339,1121523862779265176),(342,265743168031686678),(343,16174415905),(344,1072173342002614473207792746519),(347,1288055334098911249),(348,13208990254245236752422),(362,1013423176393367666),(365,126454307012669),(368,9187564043223831101620),(369,12685099164),(370,53330005327897),(373,9187564032779745616045),(374,9187564043225106022514),(379,75264192569182096679108723),(380,72846525428928117323718822),(385,8276050093369543095791263295307786),(389,116004987035722),(391,4462672394016633341968360865579150),(392,127008761045127),(394,43985767284783),(395,13893034119),(398,932347389729431687),(400,1121528813869990002),(402,1121528813870252208),(403,544988887400284192),(404,13892812833),(405,8486484175187420495987),(407,27506161805062804009533446),(408,8486326530504804843567),(409,7018003428641322255550518705471498),(410,1040432681274704047),(416,10470162465),(418,12483526717),(419,114852233012468613651243080),(420,1277985),(422,8264979100320919715862),(423,121510196502728),(424,157240565883023),(425,1747449987975569480),(426,932341891634405515),(427,463901001343385614),(428,123159932780577),(429,792356586808438597562869219360),(432,1504246261309063238),(433,1504246261309063182),(434,1504246261309030414),(435,1504280895925338182),(436,9187564043226314096814),(438,126458133069938),(439,14698119201),(442,136904768413877),(448,1080987069696835665),(451,1657386792527863825),(452,32989308600349),(453,2066283061724913516558),(455,116562259992721),(456,66196326413717610752606347),(457,132505044328590),(458,326709292092786726354203350511804092702752),(462,132506722214096),(464,132505379938449),(466,123708548259985),(467,132505983885488),(470,136905372393641),(471,1080987070167130256),(474,1116992772810154000),(476,8043708236829399711766),(478,14295916658),(480,14698569842),(482,9664602161),(483,981901281160478835),(487,1171591),(489,12282126450),(490,837770147750010995),(491,36271980955053816499568689),(502,127007687565462),(504,1837521980254421017),(507,136901480038553),(509,4427619444241717592088),(512,1558296054712647754),(514,1558296054712582170),(516,75264524642109967161540760),(517,53332488618016),(518,121510196109427),(519,1049465170840576134),(524,6369444173129812637842476311650351),(527,614085963759079988423983235104),(532,132506251927705),(534,121510733349021),(535,136904768422005),(536,508960090381475872),(537,8855419053355559501905),(538,15033663521),(539,4026925088),(541,416),(542,12987016787981905813536),(543,126456119541907),(544,981868289771388985),(545,130304208887976),(546,96768432914478),(547,927827290380279867),(548,172629432950834),(549,13208544363248182157350),(550,66497856761726133561598091),(551,1585320401323098144),(552,1585320401323032608),(553,8486434621845811880075),(554,8486322008206566809616),(556,130872971697813208642543630),(560,927844335696650318),(562,1859699),(566,108203104070562660382826534),(567,1121528813869957288),(569,132503232192657),(572,9187523510829667893422),(573,175925618802717),(579,126457931768014),(582,132506655146185),(583,1121528813869998255),(589,6863013053119621095596),(591,74962293196215708481609896),(592,9150666051479267508390),(594,5534437603311664840718),(595,4169455099202062680104),(599,1441218405239021600),(602,508960090381312032),(603,4464621025927824343072),(605,1269907),(606,8265073670418691309601),(609,4243188036148857888794),(611,1121528264047370354),(612,1121528814205984944),(613,123157785034785),(616,16106528815),(617,106393737249296278226206736),(619,7822351843439678726283),(620,2744607),(621,569508639874179046496250413171),(622,16443531378),(623,12323505958480165519374),(624,1040455772629549103),(625,136901681406105),(626,842269349062525062),(633,119860794826867),(634,127008224387187),(635,355816809846669344),(636,136905641074802),(637,136905640812658),(640,136355885252723),(641,134702255104115),(644,1080984870673580113),(645,413),(648,828762948696621190),(654,1794162),(655,1532018),(657,14631256179),(658,420),(662,66524144861216),(664,432),(665,213856219643910),(666,1666398390298755122),(667,216055242899462),(668,3514721),(669,213308745809960),(670,222652312666118),(671,224851335921670),(672,224853617901608),(673,30790016974870),(674,4169432579003828797472),(675,3514655),(676,3547451),(677,136354475212833),(679,131957033328807),(680,27203745788116975902408719),(681,3350811),(682,136905372541043),(683,3383583),(685,50583642456090),(687,1117015865104793657),(688,11142297321521979711530),(689,9187564044322335940742),(690,4132561606655254822952),(691,1035951624186085576),(692,3186983),(693,3186987),(694,3579078226248215167008),(696,3318099),(698,1819486138248028170),(699,463901001410535438),(700,3547439),(701,119860660609139),(702,3186995),(703,2147696662),(704,3547447),(705,3959816224),(706,3416379),(707,1117005965138223182),(708,1441288232414609440),(709,824256600089084042),(711,571983612963129055019895357466),(712,270242368068960270),(714,3547457),(715,2147663886),(716,1080987619922919581),(717,1040432130981970062),(718,9150670554527931392200),(719,53332421509152),(720,224306009833544),(721,252227969559478286),(722,1121499123901980838),(723,3383631),(724,3481935),(725,3514703),(728,3221487645),(729,74962293214230107460862152),(730,2892097),(731,29319808766374983864942618),(733,66528171720760),(734,1288061931168702486),(735,428),(736,175925820325917),(738,424),(739,116562125258785),(740,3514715),(741,53332220182560),(742,3449191),(743,3481959),(748,3959832618),(750,96218677321870),(751,1040432131183337622),(752,1085494518957400233),(753,7785513052),(754,3416435),(755,3449203),(756,132506722107595),(758,10133700622),(763,10552519497145680920590),(764,1523773),(766,66528171753532),(770,32989308665882),(771,3416411),(772,62126366777376),(773,26391433527334),(775,30789479874577),(776,136905372598441),(777,136355549855849),(778,1103501769634365555),(779,871584749913088801011032358944),(780,927841588460568591),(788,50031738871840),(790,62126433886240),(791,1121528812326477993),(795,517946946456313882),(799,708167596529302821601418797088),(803,981870484633419790),(811,10552519497145680920598),(820,224854087524358),(834,123708950913169),(840,508960090113040416),(848,50031738748950),(851,136901345615986),(853,9150670554526656102568),(856,113813011112078),(858,409860005442093078),(859,123709756670152),(860,569514684466392652439331405958),(861,990912328840593562),(863,8597218666330316988586),(864,1288079525166710806),(865,932357836364963985),(867,1008908577555570715),(868,15054128484548048707616),(869,4464621025927287398432),(870,43433863675926),(871,1288072926284922897),(872,12323713114717175414801),(873,1121528813870276723),(875,14698340499),(876,1504284744283185166),(877,127007486197902),(878,409860005442093070),(879,1040432681274703918),(880,9150666051479267770566),(881,1085484072322023622),(882,1441214006924009504),(883,11806956639300933353504),(884,136901480063142),(886,11806898094157930905656),(887,33853797224871843798065199),(888,15033565217),(889,63779392602162),(890,1396182408629731366),(892,175925820325936),(894,14295687315),(895,72845455409661261185933454),(896,1044962122311065775),(897,136905372786872),(898,1504246261309030447),(899,12986944727088460570656),(900,175929981050912),(901,1085494517749383337),(902,3449143),(903,4280081524296276901920),(904,1080992019109970070),(905,1288061931168702478),(906,3383643),(907,102814874558598),(910,3481903),(911,3416445),(912,213310893555784),(914,1278013),(916,13208413754460270542886),(919,842269899086766219),(920,932347939015483531),(921,1085468127255666827),(922,1441214006319906845),(923,9150670554525783654568),(927,132503232192687),(928,114363101986951),(929,932341341542989970),(930,981898531508961418),(932,4026990624),(933,6899911046515867697290),(935,1918659564040838266886),(936,16643465271),(937,837765749099577482),(939,132505379938511),(940,1085497266461343889),(941,132506252443855),(942,131951059410991),(943,13893181590),(944,1013423729303707798),(945,123709890977992),(947,1035923583082487958),(948,12987016787981905428497),(949,131953543487632),(950,9150670554529072283848),(951,103916399558813),(952,136904768651379),(953,1121530463741853896),(955,16712106153),(956,11142914363599129722894),(957,53331682918429),(958,66528171884636),(960,53332421525578),(962,842273747645841542),(963,53332421574688),(964,7583760401),(965,2878034390303264292870),(966,12987052816778052313120),(967,132506252435616),(968,1035951623313670344),(969,27448025128),(970,32989040082969),(971,213308745850927),(972,1121528813870391504),(973,126457931743432),(976,119860996128883),(979,15906644173),(980,11878727712),(982,136905574195431),(984,1288072926284955665),(985,1121528813870293106),(986,393245),(987,1116994974383554617),(988,1080983769819512859),(989,594279228978066643760893263987),(990,6510051384),(991,4132561616001103659048),(992,100617260753031),(994,792729753094414482),(995,436900295977967656),(997,1035948325114331336),(998,23878461900911795373342735),(999,16711614581),(1000,14020966784795389943840),(1001,17833759015862354661564422),(1002,1040455772025577647),(1003,1121528813870358643),(1004,679959),(1005,127008761110663),(1006,175933739171872),(1007,13289054361),(1009,1558361475721682970),(1010,222657211752454),(1011,72844680538322124993282214),(1013,981884784526180375),(1014,981897980947316763),(1015,10268893322),(1017,1121523314164433063),(1018,13651113095329265180691),(1019,113259563843727),(1020,6863013045421294633075),(1021,43433863675930),(1022,53332488609809),(1024,1121528814004502732),(1025,15503646855),(1026,136904768725107),(1027,136903225057395),(1028,175934277034016),(1029,1121528813870227632),(1030,175925820325920),(1031,175925820260384),(1032,136901480063090),(1033,1117024661197946937),(1034,8523238035801190350995),(1035,102816619479187),(1036,9187559539075991535731),(1037,13208990287230585585702),(1039,1441218405171912736),(1040,75264487744095128156168307),(1041,1121528812595175628),(1042,792299458421976331781299970054),(1043,136903493353653),(1044,114363102224523),(1046,224857711607857),(1047,1080977167783157775),(1048,157240296472590),(1050,1085463728873414798),(1051,123709823811791),(1052,14094557385),(1053,7748434236364347834515),(1054,981897974974750798),(1056,9150666051479267827827),(1057,8523229028602338467990),(1058,123709890822301),(1059,123709018407069),(1060,1441184319908610073),(1061,222104838873135),(1062,1085463729074946190),(1063,932356186829086859),(1064,8486322025257252274310),(1065,13577731441902855397424),(1066,8855274878243026100282),(1067,14316384944985047793696),(1068,10067501191),(1069,1040428282691272873),(1070,777444480735463047443700367400),(1071,14698111123),(1072,9187302805306506182800),(1073,517946396431851546),(1074,12282159242),(1075,119859250954267),(1076,13288923274),(1078,15975961310915394396174),(1079,10403102867),(1081,1040432681274695830),(1083,1360149213027319846),(1084,3154378769),(1085,8597025012095827361942),(1086,11437499272096421175334),(1088,936862535705018507),(1089,1859771),(1090,11208310919),(1091,1035941177415876742),(1092,648584874647511056),(1093,127008760782983),(1094,1693419988063158328),(1095,8855446063958139985952),(1096,1121528813870399654),(1098,136904030462136),(1099,113259361722383),(1100,15100780689),(1101,1121528812594897041),(1102,9596829722),(1103,1080966175620202523),(1105,56826413423925238221193362),(1106,132506721845420),(1107,132506252443860),(1108,8892172917275381571719),(1111,66524480462880),(1112,1085495068646342832),(1114,13287817230),(1115,6863017558368448749683),(1116,56826413423925238221193367),(1117,842269348727054478),(1118,824254950284402785),(1119,8892371076209278574706),(1121,127558852501670),(1122,96768768532615),(1123,7785363769252576936051),(1124,1040432681274695731),(1125,69521278363136448215449715),(1126,1121523315976298665),(1127,1013423729169260689),(1128,7583784977),(1129,1040432131049119883),(1131,10200997911),(1132,128108541395150),(1133,96768768655499),(1134,1085491219147604110),(1135,1085491219280551951),(1137,74962256293718159898493070),(1138,981898531710288010),(1139,136905372336297),(1140,113647919167146770964578360),(1141,8855364996965891448886),(1142,123709756276893),(1143,8043708259918338588698),(1144,3506273),(1145,128106460790951),(1147,4132561606655254863912),(1148,1121523864725250163),(1149,8080619774019407945867),(1151,1121530463808970936),(1152,981870491076845706),(1153,7600851288121161212048),(1154,128103306305670),(1155,101167352135833),(1156,842273747646120104),(1157,134704335847539),(1158,69521278336081311319507059),(1160,8486484175187219120243),(1166,162181455118376),(1168,102816686727315),(1169,1040432681274720431),(1175,1441214007192444960),(1177,1008919572671488015),(1180,126456051392551),(1181,11142869348493644128270),(1184,222657614946376),(1185,224306882388040),(1187,6863017558368784269427),(1191,213858971246598),(1192,1085497267669303441),(1197,213858702778378),(1198,3579078221850168524822),(1199,1121528813467541680),(1200,2176950012070290743302),(1202,132506251952273),(1203,222654258888719),(1204,3579087224650907131951),(1205,9187564032779745624237),(1208,10551947481162623344672),(1210,101167352037399),(1212,1116992773615460380),(1213,96768164479022),(1217,1121528813870096557),(1220,1121528812259319953),(1221,842269349196734606),(1223,1080983767806246939),(1228,101167351930931),(1231,136905372401833),(1232,136905372278937),(1235,1117005969499996217),(1236,14630527069),(1237,927843781712404495),(1242,927827291655610446),(1250,74962256293718160435437736),(1251,828762947891314822),(1252,1085468127255675049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec209839507d1 0x1ac436d82ff0672 0x87c1c886c3119e 0xce4122836f0272) (w 0x4ec0bf4139824e 0xeec41b838f1032 0x10b400b88c702e6 0x1d4358837111f6)) (q (w 0x4e4093851d0672 0x5fe41c88fa824f 0x140bf8017018d 0x1bc3bc40178a3a) (w 0x29400b40c780ae 0x5e2908139024e 0x1b6c002803f10a1 0xfe00b80750672))) (q (q (w 0x99414385fd083d 0x10541ef83e1100a 0x23ec209834505c6 0x131437883bb02b2) (w 0x1ac40178757042e 0x24123837106ee 0x21440d284530a3a 0xce436d8017007e)) (q (w 0xbe0fd8075000a 0x10b41948345086d 0x1d40fd83390d62 0x1622093c01708a6) (w 0xeec1c788190b8e 0x14c42ca81270826 0x14741b886b1005e 0xce401f80170db6)))) (q (q (q (w 0x40a017c1fb00ea 0xdc435887630d76 0xd6a093c33900ea 0x20c20a81230816) (w 0xeec1d788fb0826 0xd41b883770d62 0x5540c58821031a 0x2294298859502fa)) (q (w 0x69442788db11e6 0x49c017800510a2 0x1b6c229803f0a3a 0xd600b80750672) (w 0x10dc177820d0769 0x78416885310b2a 0x1bc429885950ce6 0x22944108035071e))) (q (q (w 0x5f4479818b02aa 0x694093802f11b6 0x1401f851d10a2 0x1b6c2298371109e) (w 0xbe00b80750672 0xd646d88f31149 0xfe0d281c90089 0x11619c84270d75)) (q (w 0xce4022810306e1 0xebc40c8588808b 0x14c42ca86b106e2 0x5c19c86db0a3a) (w 0x19643ae80450de2 0x102c1a64083805e 0x1054216816d0176 0xddc35880450de2))))) (q (q (q (q (w 0x20c1b88521071a 0x207c35440458672 0x4e63328673024f 0xdc43ab80450d75) (w 0x102a022c3390106 0xdc41bb8697086a 0x104c47d84150ec6 0xeec1c740838672)) (q (w 0x20c022833906e2 0xbec18384d68107 0x11602283390106 0x11400480050979) (w 0x5b621583408107 0x5b4209823308b9 0x1bc19c81230106 0x11ac34e4083808a))) (q (q (w 0x14942e6893902db 0x31c01c845482ff 0x11fc0bf403980de 0x1d5c37184cf0602) (w 0x15e449d81fb0072 0xeec23281790a62 0xbc32c8017000a 0xce428e804500ae)) (q (w 0x151c41883e8805f 0x15c01780398b7e 0x1992017c083008a 0x218c3274017802e) (w 0x38428e80170ce6 0x5e01780fd01f2 0x14ea017c22d04e5 0x10dc0df82d9052e)))) (q (q (q (w 0x116285858d0e12 0xad2037c89f03b1 0x15fa041c2b30062 0x67a063c60504d2) (w 0x6dc2974179805a 0xa94333417f85a6 0x63614381be8317 0x696381825f0f59)) (q (w 0x12320dbc84310e5 0x87438541d988ca 0x474033813e83c3 0x7ec42586de827f) (w 0x8640f98658843b 0x16409f421f83f6 0xd4a02cc57f023a 0xd8c00883190a66))) (q (q (w 0x46c07483ff06c2 0x31629b80c48023 0x256c09e83ef0e41 0x4f62df85470236) (w 0xde41bd837d00b1 0x1662df85c90a8e 0x712116c1830a61 0x702119c84509e6)) (q (w 0x6460fb81f90322 0x21404481930051 0x2261688636810b 0x4de09b823308b5) (w 0x1c120c9c2d10bf9 0x7bc32c41c189b2 0xef427c803683df 0xce019875e806f)))))) (q (q (q (q (q (w 0x152a0fbc0730cb1 0x153c3fc41938326 0x33c3ef82a10a36 0x91610c86588467) (w 0x117c1a488ed026d 0x8b208cc1190246 0x1f642ad41378406 0x19c334422d8afe)) (q (w 0x9a61b583e6848f 0x1962152c0e90afd 0x68c32c42b38426 0xad645486588347) (w 0x1b9a169c2d10f29 0x213432c42e38b6a 0xc663178658860f 0x2712194c6c70d11))) (q (q (w 0x2b4005407f80fe 0x54e10981528673 0x19b2109c3850b95 0x212a1a0c61f11a2) (w 0x163405a434d8a7a 0x2d621d85850a16 0x64443943538c12 0xd8648e816486b7)) (q (w 0x21121b1c7090f2d 0x6dc1ad436f892a 0xd7c20241b782e6 0x15c0db435b8816) (w 0x151c2bf811d0176 0x1e3409e438f8b7e 0x14e438386790cba 0x106c1ad413d8b7e)))) (q (q (q (w 0xd6e2df8547023a 0xe4634d881f0cc5 0x19ba1cac2990c75 0x3bc339413d827a) (w 0xd6c1c8813c873f 0x181c1cf857f071e 0x4f629885950876 0x4f432c839f0ff5)) (q (w 0x250410e413d8232 0x1e3438482870cc2 0x16543de84af064e 0x14c42c182d10a72) (w 0xd6433686930b7e 0x61a09ec13d0d12 0x16ec28682d907f2 0x18c40e68749037e))) (q (q (w 0x19e4276850b0bde 0xc9e05d858e830f 0x15c32c81b70271 0x1a840cd89710176) (w 0x14c42a385950ce6 0x1faa1acc1190b7e 0x150c1c8c6ed0852 0x19b4330822b051e)) (q (w 0x20321d1c5310b2a 0xe3c43384290882 0xeae29885950cda 0x187c1d4814508bd) (w 0x1a443c8647075f 0xeae33683ab0cb2 0x49409784290c69 0x4941d583a2824b))))) (q (q (q (q (w 0x9be13788be825f 0x1a443c83af0bed 0xab21d1c5bf0a8e 0x9bc330828f0722) (w 0x14c42ca83a30cb2 0x19b43498125025e 0x1fe2092c13d06b2 0xa1c464412f8fee)) (q (w 0x15642c286b50892 0x3bc16883270d82 0xe3c4778658827b 0x9be05281250fda) (w 0x19ac343881f0cbd 0x9bc2988595014a 0x4f432c4125824a 0x464092413d8c52))) (q (q (w 0x9be1c78658824b 0x20f425a43278ff6 0xdf42cf43598d06 0x16fc2e4835a8723) (w 0x226444b435b81de 0xeae16886e68747 0x14c42ca868f0cda 0x14c42ca83aa875f)) (q (w 0xe7e1cf83268757 0xebc1cf813d0cd5 0x165409c4125824a 0x294092813d8a62) (w 0x4bc0db41258232 0x108c228412f82e6 0xfc436441b786f2 0x6dc1488541073f)))) (q (q (q (w 0xd1421285fc8523 0xd8c2c143af8c8a 0x14aa1b1c065129e 0x13b438485fd0f7e) (w 0x52c0ff81fd05a2 0x14c42bc859506c6 0x1b421b1c50b0bf6 0x14c42df82410b56)) (q (w 0xd8c3fd437f86fe 0x24c27787f486c7 0x253c29985a10afe 0xb342f2853b0a82) (w 0xe0c1c2806500c2 0x18b421d8293052e 0xa5e06f86cb026e 0x6e21dac37d0d95))) (q (q (w 0x82c1b041b98a0e 0x7921b0c2cd0596 0x1f320b3c1670062 0x13dc2cb82090416) (w 0xf7618083148797 0xebe33c83af0cdd 0xd141efc5fd0d51 0x19d21f8c41507c3)) (q (w 0xfe6335866f0862 0x196444787df0c2d 0x142c2e183090faa 0x10b40ec813d08ca) (w 0x76620a812507e2 0x10540ec81930995 0x1a5c1b189b48327 0xa1c19a86590d52))))))) (q (q (q (q (q (q (w 0xf7c21b874903f6 0x76625883af068a 0xb24401844d0015 0x1ff42fe86d70c36) (w 0x19e419380e10cde 0xac07885348613 0xfa4401800b0762 0xc244a185530dae)) (q (w 0x19bc08383fd019e 0x19e429285e7064e 0x14e4384878d030e 0x19bc29888f10b2a) (w 0x12c4233866b0cf2 0x41e1f288c681e3 0x10e2cd80430ea5 0xcec10c82fd0255))) (q (q (w 0xbe4021803d00f6 0x22f407081070826 0x11943ed838f0faa 0x4ae1b18680807b) (w 0x104c19683670085 0x38418081070cfa 0xe3c3ea8173007a 0x12c4354812b0cb2)) (q (w 0x16ac092819308ca 0x64c0ec80f10b7e 0x19d201ec13d024a 0x3c6335866f076a) (w 0x4ae03484d102a1 0x4ae09582970d05 0x4ac34c8933026d 0x1fc32c86a901e2)))) (q (q (q (w 0x1f1a078c03d08ca 0x1e3429684af0416 0x19bc33a865d07f2 0x142c2e1858d0cd6) (w 0x253c3fd81648257 0x30c0c0853b0ad2 0xab443e82cd0596 0x204c0c5852d095e)) (q (w 0x142c2c686830cce 0x20320b2c5250e1a 0x10f434883d10372 0x176c2e1858d0f1a) (w 0x119c0b2850b0bf6 0xbcc11583608303 0x269c32f81eb0f7a 0x1c34285858d0302))) (q (q (w 0x60623381650a4a 0x14b41158361095d 0x604331855f053a 0x1c34354812b02ca) (w 0x3c428585250b1a 0x16f201ec467007a 0x10942c781090176 0xf2078c2d101c6)) (q (w 0xfbc364403d8232 0x4260db878d0b42 0x5dc00b81dd0015 0xf2095c12508ca) (w 0xf6092851d014a 0x5c1e0886507d9 0xb3c06385c082cb 0x5de285858d01c6))))) (q (q (q (q (w 0x15fa0c0c0c3023d 0x14fa0c3c597048e 0x61e0c380c30182 0x196429e80bd0d99) (w 0x7ec1438335043a 0x19044248583101a 0x3ac07386530852 0x19e4343832701c6)) (q (w 0xf820c5c50b0b1a 0x49401e84150856 0xfa41dd82288327 0x19620dcc0cf08ae) (w 0x47c46f800b11a6 0x229c1dd83e90176 0x6fc0fd84570dae 0x1f6c0dc863b0532))) (q (q (w 0x64c2df854708ca 0xf6092803d0316 0x62e33a89ab026d 0x151c08f83a30219) (w 0x1824417410d8b7e 0x474268814a8327 0x1fc32c818b0326 0x16342a38579007a)) (q (w 0x119428585bf0a62 0xf608c81250a3a 0x49401e81650256 0xe2201ec119027a) (w 0x2264329407f859e 0x1fc0bc8712824b 0x4b2095c5bf0a8e 0xd2c47b412d8946)))) (q (q (q (w 0x17ec0c282930a56 0x142c2c187490bfa 0x19cc16884ed0962 0x9f429a414b8d52) (w 0xfa418083b10e52 0x1edc0e680cf0fbe 0x17342f3850d050e 0x142c29284810bde)) (q (w 0x59627686710cea 0x1594304899910b9 0x61429885490cca 0x1d24149828f050e) (w 0x14ac0de85fd0696 0x13b4168850b0bf6 0xa6431d85830d52 0x1aa40b282d10e92))) (q (q (w 0xd1a0a5c03d0296 0x596228844f0636 0x8fa0bcc31d0cb1 0x167446e419385a2) (w 0x1ee401283408373 0x10a40a180d901ba 0xd3432c402590ce 0xca40118021001a)) (q (w 0xa6431a80cf004a 0x160c3a482870526 0x3bc07580e70d26 0x19cc168823f05a2) (w 0xe4c0dc4021807a 0x106c1164025872e 0x1474010813c807b 0x212c02240218296)))))) (q (q (q (q (q (w 0x1c2403089670a66 0x1542022c50b0b1a 0x3662a18597012a 0x8206ec2190eb1) (w 0x122c17b40218232 0x50e143851a827b 0x4f419281fb037e 0x11ba09ec0210916)) (q (w 0x4520a5c1cb03c2 0xb8407081110102 0x97c1f1857f0cae 0xfa438187ad0176) (w 0xe842df85470da6 0x4f40a580210fae 0x184417640818042 0x1b4426941118042))) (q (q (w 0x155c2d385390c7e 0xbcc32c858d0b26 0xa1c19081fb091e 0x20408883770e06) (w 0x63428a41118042 0x7840fd815909f6 0x20424581cb064a 0xe8208ac1110042)) (q (w 0x20408881150f66 0x16434140818042 0xbca088c4330f72 0x8ac22441158416) (w 0x14c41be85490cd6 0x44647584330222 0x1ee433a80890ccd 0x4f62cf866c8113)))) (q (q (q (w 0x170c1f487150fc5 0x106c4ae84510176 0x30c3e9414b81de 0xf2c3a4820b0412) (w 0x52c330863709ee 0x19ea0c6c13d05a2 0x22409e818d0296 0x215433540898222)) (q (w 0x4441ad83588223 0xa2c08a414b8866 0x6060338180822b 0x1a340a5c14b0b3d) (w 0x1e6a040c6970102 0x167c2cb835f0616 0xf24006832e831b 0xfac25288cb0626))) (q (q (w 0x63405d81170f36 0xdec09f855501d2 0x16fc2cf85470b92 0x8da09fc66b0836) (w 0xb44261418d8536 0x4fe010813f01de 0x204425184730999 0xde41bd82530c36)) (q (w 0x1e1c3fe85fb06ee 0x19ac20d850b0b3e 0xbac0ac41b98a0a 0xa420dec8110c5e) (w 0x1c7c2e1829502fe 0x155c271863b0b0a 0x1a44b886dd0ab2 0x106c07781bd0cb2))))) (q (q (q (q (w 0x2ec07a417f8d02 0x5fc1bb895d08a2 0x3bc168841b06da 0x84040813f0372) (w 0x4442cf40f58d1a 0x5fe077803c8223 0x3d634680f50222 0x3d419481930cdd)) (q (w 0x44601d84cc81eb 0x204044813f0d19 0x5fc339408181ea 0x25840d881588113) (w 0xa2c14486a7133e 0x203431a8287018e 0x142c2c682d105a6 0x19ec2df85470302))) (q (q (w 0x52c044866d0cc2 0x3d401080810d1a 0x256c158880c8103 0x1a840cd858d00c6) (w 0xca4331850b0a62 0x204337867d0d12 0x242c1f4406381ea 0x146c13c80818f5a)) (q (w 0x122c232889106ea 0x1c0a07ac0210113 0x52e406813f850e 0x10b421e834505c5) (w 0x15c021417f882a 0x3e421685910826 0x236c05d865103f6 0x2c3fc82d101e2)))) (q (q (q (w 0x2b60b98491015a 0x16b41f482411061 0xc3a078c37d06ca 0x3c402b859b0086) (w 0xc0408380ad02fe 0x11940b983d50faa 0x1a92021c0210922 0xdf410340ad81ea)) (q (w 0x11fc0218659015a 0x10e07a867300c6 0x16b4382830108f1 0x1a941be82030306) (w 0x1194380865900d2 0x10e07a80210086 0x3d402183ab0d05 0x10e031851d0ce6))) (q (q (w 0x18941d082190115 0x15c00587330052 0x138c189837f116a 0x15543e586d707aa) (w 0xa601080630086 0x136c00688250189 0x39c05d81ff03fa 0x1b340a8858d01d6)) (q (w 0x1964034850b0ff6 0x19cc13386d70052 0x22da006c0630086 0xdf436c4029853e) (w 0x16ac2cb80bb0d4a 0x253c11f40438b7e 0x17ec2c682d110ae 0x20b44a1408b8a16)))))))) (q (q (q (q (q (q (q (w 0x18ec42483f50b06 0x163435286910466 0x10c033808b0a16 0x18c00686730dae) (w 0x18c28e86810042 0x3642bf400d8d2e 0xddc14380bb0ef6 0xc9438181a50102)) (q (w 0x19ac1bf861b043e 0x10e01083fd0cba 0xa1c275812d0991 0x1c0c3d6848f05a2) (w 0x142c2c6814a80cf 0x10e02180210117 0x2b60ea80b50cc9 0x125c207801b0029))) (q (q (w 0x190c3b883eb00a6 0xb442108856802b 0x61c4ad869d0606 0x2ec31283a1002a) (w 0x1b340fd80e301d6 0x2b432c81f30ff6 0x17ec2c683fd06fe 0x19cc2df85ab0a16)) (q (w 0x15543e582ff067e 0x18c01080430d02 0x343324015801a 0x6cc073874e8037) (w 0x18dc041828b0512 0x13dc168880d0bb2 0x14c42a4850b0b1a 0x8ac2df85470302)))) (q (q (q (w 0x1a0a021c01b0ce6 0x6c021866b06a6 0x14740314015802a 0x43a021c0150037) (w 0x14e1f483eb0776 0x2102031c4f90a2d 0xf4345408388ca 0x10f43b4806a815b)) (q (w 0xc29f854d1286 0x3161f9821280d7 0x1ce1cd80730dfd 0xc40d9853d0ae9) (w 0x30c08b83570aee 0x4d406a40318182 0x190c07187fa81ab 0xf0c06440d98cbe))) (q (q (w 0x39e2cf86608193 0x1adc22b84950739 0x5a432c40f1872e 0x3e60b8865881eb) (w 0x196203bc0770cb1 0x7c432c410782ea 0x4b610b8658821f 0x19620a5c1f90cb1)) (q (w 0x5cc32c4169834e 0x5ce0f6865882e3 0x196203ac0750cb1 0x1b432c417583d2) (w 0x5ae0b5865880db 0x19620bfc2150cb1 0x79c32c41878422 0x66e39886588327))))) (q (q (q (q (w 0x19620bdc1d502f5 0x177432c41a78386 0x6e642d86588363 0x19620dec8bb0cb1) (w 0x1f0432c41c38f8a 0x7360ea85628397 0x19620ecc8350cb1 0x166c32c41dd918a)) (q (w 0x79e380865883c3 0x19620f4c98b0cb1 0x213c32c41eb938a 0x7c64e4865883db) (w 0xda20f9c7330cb1 0x233432c41f983aa 0x8461888658840f 0x1962109c58b0cb1))) (q (q (w 0x1ae432c42158d7e 0x8660ea843e842f 0x196210ec74b0cb1 0x6432c421f8bbe) (w 0x8b624d86588033 0x1962119c9230cb1 0x1cbc32c42378fce 0x94e3a18658848f)) (q (w 0x196212fc73f0cb1 0x7543b34195832a 0x9f6229865883ab 0x1962149c8150cb1) (w 0x238c32c429589ca 0xa762478658852f 0x19620a9c1530cb1 0x8bc32c42ad86aa)))) (q (q (q (w 0x4160828658845f 0x196201ac0350cb1 0x64432c403f807e 0x1ce03986588323) (w 0x1962097c12f0cb1 0x240c32c40298052 0xb2e1ea86588563 0x1962033c0670cb1)) (q (w 0x11fc21740dd81ba 0xc041d8846b0de6 0x9cc05d83eb07d2 0x14942e685310b02) (w 0x116c4038196859b 0xf6c40c42e188be 0x1a3a171c3e90ee6 0x412175c6090c52))) (q (q (w 0x1f42146c28d017e 0x142c2fd858d0836 0x18c400851a85db 0x1ce122807285ef) (w 0xbe60a4836f054d 0xc0e2aa87cb05fd 0xddc1d486d10c35 0xc2633585550f22)) (q (w 0x16042a484190df1 0xc92185c2d10b2a 0x4f609e8377053a 0x2d608c80b50ce5) (w 0x2d4187c6090d49 0x49a05ac1190ce6 0x464339850b0b1a 0x58c182846a824f)))))) (q (q (q (q (q (w 0x88c25384b30d3a 0x8241eb8421033e 0x17342988549096a 0xa2416885830a4a) (w 0x142c2c6880d0516 0x67c28e87b8833f 0xb4440680c701d6 0x49c2828673016a)) (q (w 0x10c052850b0b1a 0xc3c33940438d2e 0x182433940438086 0x10e08c8042818f) (w 0x5dc327823905a9 0x10e0218673016a 0x19cc02182d30c75 0x7ec19040438232))) (q (q (w 0x57c16640b5837e 0x62075c2870456 0x17640fd819d11ce 0x3ac18541278b06) (w 0x1f3c29540eb8d3a 0x99c093802082ef 0x464339822b0086 0x19cc0758138824f)) (q (w 0x14c4285858d04ce 0x25aa075c119024e 0x44400c41278566 0x128c0bb40198632) (w 0x17ec17b838d099a 0x10c00d82870a16 0xb442c181fb01d6 0x19cc285858d101a)))) (q (q (q (w 0xe9c45341398042 0x7ec14382f700c6 0x4e40108583101a 0x19cc285858d01d6) (w 0xbb434640638086 0x46403140eb8d2e 0x3ee3c980fa80c7 0x4e63d982290f31)) (q (w 0x7ec05d880b00a5 0x14c42c081bf04e2 0x10c232889102b6 0x4f409f802100c6) (w 0x18c01080430cde 0x8403180430116 0x2d402140538232 0x50c045c02100c6))) (q (q (w 0x10c03180210916 0x23fa029c11900a6 0x1194045828709ba 0x18c021805303f2) (w 0x14e08c802104ce 0x69420480d70101 0xa7424587031162 0x11943eb81f908b6)) (q (w 0x18c029802104ce 0x18c01081390086 0x1994021c0530086 0x5c36b800a80a7) (w 0x22e029831700c7 0xab411640b58a46 0xd0c18d833281af 0x15b40dd870f049e))))) (q (q (q (q (w 0x1a3420d80ef0b6e 0x203c168858d0e2a 0x19cc34b802b06ba 0xf4c00580d703f6) (w 0x2d418b851d1022 0x2a05ac0530042 0x46405a40ef87a6 0x82c125812a816b)) (q (w 0x10dc30287490366 0x4ae07182cf00fe 0x4f62bd86fd1031 0x14c0bc80630a45) (w 0xbfc414810080c7 0xcc00588370206 0x18c0bc83d3098e 0x2d605a802100a6))) (q (q (w 0x2d403a817901dd 0x2d6052805300c6 0x4062aa882705fd 0x35a09fc18d02b1) (w 0x2d40f981590566 0x8418b881101de 0x31c031c05300c6 0x5c02983170672)) (q (w 0x18c1758672802f 0x19ca00bc119002e 0x22e010808b01d6 0x145c01b83bd04ed) (w 0x6aa01bc82309f2 0xdc2025c00b0096 0x155435b40b58bd2 0x18a434640c7872e)))) (q (q (q (w 0x8400b808b018e 0x12a06bc67300c6 0xcc423834510ce 0xc5c07883d3006e) (w 0xe5c010806300a6 0x29406b80170116 0xc041b940178232 0x10c00a86628067)) (q (w 0x5c00d4015802e 0x5c00680148037 0x754141400d8036 0x1c441dd8770802b) (w 0x5c340401b87d2 0x2264095864e806f 0x12c36786248097 0x14c41208673006e))) (q (q (w 0x14c014801b0176 0x243200dc021001a 0xa41f4871111f2 0x5c01080530596) (w 0x23643b840298036 0x195c44c85990f76 0x2ec0688017001a 0x14c29882410052)) (q (w 0x6e352801b0042 0x7c09040298a3a 0x6b4407404b898e 0x19cc3408625041a) (w 0x5c00f804b0a12 0x84014801b001a 0x5c0c5401b8d4a 0x1d7444b8151003f))))))) (q (q (q (q (q (q (w 0x5c00d800d1132 0x18b410284468053 0x5c014806f003e 0xa1c4a3401b8036) (w 0xac40fd876b037e 0x14c0b88017025e 0x17e4373401f8036 0x6c029850b0b1a)) (q (w 0x147444c801e8053 0x6c13787b9113e 0x6e0148053001a 0x20bc037889910d9) (w 0x6c01480170a62 0x58422d401b801a 0x3e4141401f88be 0x46400d40298196))) (q (q (w 0x92c3d8820e8037 0x181412081b3030a 0x14c403f8749086e 0x197c32180e3059e) (w 0x12c400b80430cba 0x6c21484e30036 0x52025c021001a 0x52031c2a1133e)) (q (w 0x5615083ad019e 0x5c02180d90cb9 0x3400a801b0852 0x5600d80210096) (w 0x714025c4951009 0x6c00b84570f22 0xee405d890c80df 0xeec37e82cb0c36)))) (q (q (q (w 0x8a409a84870da2 0x5c44c806f06ee 0x16a429882410036 0x5c184407f8b8a) (w 0x22e00680210036 0xc0c12287a712a1 0x6c00b878f0292 0xd1411f40cb8042)) (q (w 0x90404580cb10ce 0x1fc2e285a90a62 0x340298015006e 0x147406a40158042) (w 0x3400d8017002a 0x229c0258790802b 0x6c00b83bb0452 0x17dc1bb806e8097))) (q (q (w 0x151c01b8069062a 0x2ec1f583010b7e 0x3400a8017021a 0x12c1e040378042) (w 0x43405d83e9006e 0x3400b80150042 0xde23281e6802b 0x6c02180670cb9)) (q (w 0xde00d848b006e 0x183c08f81c10c39 0xfa41f380bb0602 0xddc1d488df050e) (w 0x1f5c22b87030da6 0x540068037002e 0x3409c801b0042 0x46400d80150042))))) (q (q (q (q (w 0x3200ac2ab001b 0x1d4444640178a3e 0x17bc33286a90c26 0x1484006401b8a16) (w 0x1da429383868043 0x170c1e28625086e 0x3201bc50b0bb6 0x8ec0064043846a)) (q (w 0x14e16e800c8097 0x32033c2c30019 0xafc006406f81fa 0x22e07b800c80ff) (w 0x32065c2c50019 0xb1c00640d581e6 0x36600a81a081af 0x32071c0150461))) (q (q (w 0x68c00640eb857a 0x3c60b4800c81df 0x32079c2c10019 0xaec00640f7847a) (w 0x43616f800c81fb 0x32090c19b0019 0x22e4006412b837a 0x4d6451800c825f)) (q (w 0x3209cc8c30019 0x220c00641439212 0x5860f4800c82a3 0x320b4c9210019) (w 0x205c00641778e2e 0x61610e800c82f3 0x320c4c1890019 0x1694006418b8ede)))) (q (q (q (w 0x136026800c8337 0x320cfc2370019 0x91c00641a188c2 0x69643d800c8347) (w 0x320d5c27d0019 0xa4c00641ad856a 0x6ee14a800c8367 0x320a9c1530019)) (q (w 0x16c00641bd8f0a 0x5600a8030801b 0x1992018c1b102b1 0x15c08e405b8182) (w 0x22743ee81ee8363 0x66a0e0c50b0b1a 0x6ea0e2c29f01ea 0x22144bd413f827e))) (q (q (w 0xc343a241d5879e 0x39e47580e683d3 0x10f20f7c1b505e1 0x9041be86910022) (w 0x16ac28585c30a62 0x1e2c3c040118b7e 0x167c1c183e90762 0xd742cb80bb0186)) (q (w 0x9ca0f9c0ed01d2 0xcb40b1878108da 0xddc1c2837100d6 0x45c3a283010b3e) (w 0x16040d581f300ae 0x173c28585c30a62 0x1a3407680e90b8a 0xf4352869d0cca)))))) (q (q (q (q (q (w 0x1ae00b80210d1a 0xf435280110d01 0x84035803d8d1a 0x2232035c6970232) (w 0x14b40fd88a508fe 0x54c28585ef051e 0x85445241178d52 0x45c035416382a6)) (q (w 0xfea08bc0170cca 0xcf43c0833f0766 0x3b43a741f3865a 0x165c08e805b0186) (w 0xa2c0f9837100ae 0x10dc0df82e505b2 0xddc18d801903f6 0x1e1c20d859f04a2))) (q (q (w 0x9042ca85050356 0x1a3428585fb0a62 0x199403581170042 0x1cc3788697002e) (w 0x12a42f1411780d6 0x168442b84f105b2 0x1f9429f85330bae 0x167c1bd805901d2)) (q (w 0x46c38381810836 0x9042ca84b10d02 0x142c2fd85c30a62 0x1a5c332868d002e) (w 0x46408b806b0042 0x1a5c18b804880b3 0x46401e404980b2 0x754096814280d7)))) (q (q (q (w 0x160d680050396 0x8403586a90046 0x8e34b804900b2 0x6a42418793086d) (w 0x56c1d9846b0b42 0xcb4180819b0f02 0x5641b883730536 0x5841bb8383070a)) (q (w 0xdc205825103ee 0x16540e2869d1352 0x1a342e785fb0a62 0xde352850b0b8a) (w 0x7dc06e803b0889 0x13540b24049848a 0xc0420084690766 0xdc41b9847f065a))) (q (q (w 0x17ec2e184b1016a 0x173c2df85c90a16 0x1ae20583770b8a 0x63437e812702b1) (w 0x1d406ec00b038a 0xc5c205837700d6 0x4041c6888080d7 0x71418381590536)) (q (w 0x1ba40ac40e980ea 0x4060e280ef02e6 0x1a7434689a900d5 0x1640118119006e) (w 0x6ea01bc6970042 0xf2006c0ef001a 0x37201ec0370042 0x102c12283770346))))) (q (q (q (q (w 0x1a041bf89a90c4a 0x8c010803d000a 0x46434b803700b2 0x2743f54023802e) (w 0xde2df8547023e 0x40c41b834f06e1 0x5d4088403d877e 0x8c00d8397004a)) (q (w 0x1ae46b864280b3 0x229439b818f12f5 0x994058850081bb 0x2bc14382c90096) (w 0xbcc21b81590fde 0x3bc0fd812d0216 0x2c6285858d01e2 0x1fdc1d485b312a1))) (q (q (w 0x229439b80dd0932 0x6ec00d80b10046 0x1aa02cc05901de 0x16fc2a3811f006e) (w 0x10a42d88978806f 0x142c2c6810b05e6 0x3740ee885880d7 0x16400d806b03f6)) (q (w 0x1d6a02cc02301de 0x1992035c49f073a 0x6c0b181fb0a5a 0x6e00b80590d52) (w 0x1dc3a040598196 0x376053861480ef 0x22641d280ff110d 0x6ac0f4801c8207)))) (q (q (q (w 0x16fc2a381b1003b 0x8402c801b01c2 0x4463dd83e88217 0x40c02f814d0a59) (w 0x47405d88d700ae 0x38401186650afe 0x16fc2a380590036 0x3fa02fc0210216)) (q (w 0x4b446b817d0852 0x7640a584450c32 0x8c2bf811d00ae 0x17c2df854701c2) (w 0x6c02c80210216 0x48c4b282268037 0x6e08c801a80b3 0x20ec1cc80550291))) (q (q (w 0xbf41ed84570376 0x65c27f83e30a06 0x15ec17087731032 0x6ac07780f301d6) (w 0x156011801b0042 0x165c2bd80bb05c5 0x6c02a801d00ae 0xf6c3b940558042)) (q (w 0x17e27984870656 0xbec40283230f41 0x17e02f879108ae 0x8400d802300aa) (w 0x115c134801c80ab 0x1dcc0cb80cb01ba 0x8c02a805f0af6 0x20ea02ac0210036))))))))) (q (q (q (q (q (q (q (w 0x6ec07980af007a 0x36a057c17502b2 0x56404f80d704b6 0xfa41ec83c70146) (w 0x2bc00e80570bda 0x24041f4401d8046 0x9c00c801d081a 0x117c03b82f9108e)) (q (w 0x54c010857b08ae 0xe5c18c80730356 0x6602a801b0046 0x85410b80f103a9) (w 0xf6c2898777098a 0x1e443cd89110752 0x8402a80190aaa 0x46400b801b0046))) (q (q (w 0x48407a89c68033 0x10dc14381fb02b2 0xb24029810d0e92 0x2cc055401b862e) (w 0x3d40b982a9007a 0x84c0b480d10af6 0x3c40118239002e 0x3cc00c83170376)) (q (w 0xe54179401d8042 0x35c0de812103f6 0x6c11c801d0d52 0x14c42ca83170046) (w 0x9740ac401b8032 0x5a401e80f50156 0x15fc47280bb0426 0x1a3404e80e500ae)))) (q (q (q (w 0x3bc07880f30376 0x193c01083170046 0x18ea00dc0190036 0x1d241438299120e) (w 0x1d8200ec0d70592 0x9ec018803f066e 0x6f4129812100ea 0x8c00e804301ee)) (q (w 0x6c3548019062e 0x9e41b581908037 0x146c27f83e907ce 0x127440c861508ae) (w 0x4f42bd8773032e 0x8401181c5002e 0x46400c801b004f 0x84c0b980248037))) (q (q (w 0xc5c07881bd0046 0x7c403540258032 0xe5c00c8021004a 0x3bc09f40258046) (w 0xc600c81c5062e 0x117c42381bd10c1 0xe5c18b857b01d2 0x8c06380310092)) (q (w 0x960128019002e 0x2264312401b8036 0xa1c23d87890c9e 0x1a9401180d3030a) (w 0x6429885950232 0x18ac22586228063 0xf444c8724807b 0x56c14387490f12))))) (q (q (q (q (w 0x6ec0bc816901a2 0x8c2e285cf0062 0x6408c80f10d4a 0xa1c05d81048063) (w 0x2a01ec27f050a 0x33c486403f81f2 0xa1c14c863b0052 0x3e413d890c8053)) (q (w 0x6fc0fd810f0093 0x46400e80f70052 0x50a00ec0170d52 0x6f2014c17f030e) (w 0xa40d1810f01f2 0x84018801c8053 0x17a00ec0190036 0x7400b80318042))) (q (q (w 0x1cda00ec01b0046 0x14e07780f50326 0x6f201ec03d0a61 0x3c4029803d000a) (w 0x64011801d00b2 0x10dc0fd86aa800b 0x1240cf403d8592 0x8401e80d701ee)) (q (w 0x16400d800503e2 0x64011801d002e 0x99427f8228800b 0xa040c9809b099a) (w 0x3cc075829b0336 0x3bc00681590076 0x3600c81c50046 0x116c1d4818b0291)))) (q (q (q (w 0x15541fb85670f22 0x8c0e280170036 0x1400680d70032 0x225422b401b803a) (w 0x74c25584c105fe 0x257c222851b0016 0x50c07e80f904ea 0x10c07b819f04be)) (q (w 0x140e2800d0036 0x1600c8023003a 0x15fa006c1cb0a21 0x16fc2a3811d001e) (w 0x6ec13c886e801f 0x640e58213001a 0x36002807f01e2 0x10dc0fd81b10889))) (q (q (w 0x4aa00dc5bf0a8e 0xb6a00ec28506a2 0x22c0f683010e52 0xc5c352800b0082) (w 0xee0ad86a90032 0x38400d801d0976 0x173c2df8547000a 0x46400680190b8a)) (q (w 0x243405d857e807b 0x1425d800501c2 0x151c002801d01f2 0x64010803d0b7e) (w 0x22c01f801c807b 0xf4094864f01aa 0x642df8547000a 0xec08c801a807b)))))) (q (q (q (q (q (w 0x3400280e104a6 0xf407b85c50b9e 0x25d42bf401b8032 0xee07c81c1050e) (w 0xec0de806f1219 0x34070857f0176 0xf400d800501ee 0x6e00b81190032)) (q (w 0x15c14088090889 0x151c2bf811d0176 0x38429885950b7e 0x3400d8059000a) (w 0x70a01dc0230032 0xec02180f704be 0x1400c800d0036 0xc400c8027001b))) (q (q (w 0x2a00dc023001a 0x5a011c85f00de 0x96012801b8036 0xc4c05380cd009d) (w 0x7407c85550f36 0x8400b85bf0a8e 0x3400d802500ce 0x2104002c019000a)) (q (w 0x6600b800d88ca 0x119400282110375 0x763a887488037 0x137c0d0402581ce) (w 0xa5c23f80570a1a 0x75a013c0050272 0x5ac0ac82490f8e 0x13d43708301004e)))) (q (q (q (w 0x45406284b707de 0x16fc2d58465000a 0x142c2f785310b2a 0x9e296828f0042) (w 0x46c0c0853f0211 0x151c013868f0d06 0x9e01085bf0a72 0x1ab434383910d25)) (q (w 0x1a5c0738025004e 0x23400c80ef0042 0x11ec32740198036 0xa3c29683c51132) (w 0x199435485310b2a 0x5c08c80190d4a 0x740c583488033 0x54416481950cca))) (q (q (w 0x66002801901ae 0x1bd4332401b81e6 0x56c29885810d52 0x88423280050942) (w 0x5fc3fb401d8032 0x5ac0dc82430296 0x14006801d02aa 0x3600b801b0032)) (q (w 0x23a200cc0a50009 0x3bc28580b10bde 0x119400282110376 0x1aa4006828f09da) (w 0x199200dc1190cca 0x35c35482c9115e 0x4bc1f4401d8036 0x2ec1c540258152))))) (q (q (q (q (w 0x111401a805707d6 0x1aa4332828f0f52 0x940ab804b0016 0x6c10880fd0442) (w 0x34232801d000a 0x32c006c0170232 0x14c414686648037 0x5dc3da864e803b)) (q (w 0x15c108844503f6 0x340708005023a 0x16fc2a384650036 0x1b7a006c0170232) (w 0x5c40f5819902de 0x6e002800d02a2 0x11942f081430425 0x6c0b880ef01e2))) (q (q (w 0x168a013c005001a 0x8cc15780bb050e 0x15c0fd8245043e 0x9c0f0810f033e) (w 0x14006801b02e2 0x1fcc1f5400d802e 0x1e8200dc005001a 0x81c0ac84ff0042)) (q (w 0x34077800508ca 0x6c04d82650fe6 0x81c0ac80eb0096 0x34077800508ca) (w 0x21a423882a68037 0x81c078801b0546 0x34077800508ca 0x2e426f86328037)))) (q (q (q (w 0x1a5c2a385ab01ce 0x9e01b88990b7e 0x56428b826300fa 0x840778465040e) (w 0xc602b8005001a 0x3c401887ef004d 0x9a018c0570042 0x15c03d80310546)) (q (w 0x6c23e897b0602 0x6ec07880210032 0x3bc002800d08ca 0x176c42986a48037) (w 0x9e0fd850b0d2e 0x1dac00e81470c75 0x176c25f837708be 0x9c35281fb0a16))) (q (q (w 0x64c23b847f0032 0x119410381590036 0x6e0778005001a 0x7623282110009) (w 0x6e00e81190035 0x35a00ec25b04c1 0x5640868025804a 0x6c0028465032a)) (q (w 0x95c008898e804f 0x69c02b811d0d1a 0x16fc2a3868102b2 0x11940ca8027004a) (w 0x8400c801b000a 0x15c3dd80388023 0xb9c00581a700da 0x21a414387f28063))))))) (q (q (q (q (q (q (w 0x5640e3810f05de 0x65416480310012 0x14c42ca800508ca 0x6c0088025001a) (w 0x4601380190042 0x35c12c82550a2d 0x6c0068011003a 0x7ec39284368023)) (q (w 0x151c08e8057088a 0x4407081770b7e 0x54444540118036 0x4200cc1070296) (w 0x1400d80190232 0x2840e14011802e 0x260c1598081025e 0x1194117818902b2))) (q (q (w 0x229200cc005002e 0x122c00c8157053a 0x46002800d0022 0x72405b8111029d) (w 0x69401480fd04a6 0x8415081b3050a 0x5c087846503ce 0x66c14d81910202)) (q (w 0x44002800d02e2 0x1340c580d68033 0x64408081c50032 0x340b8819b0536) (w 0xe0200cc011000a 0x94c0a48545003e 0x2ec0d982850052 0x11fc00c80990b46)))) (q (q (q (w 0xa1c00b846503ce 0x43c0fd80570542 0x66c14d81910202 0x1a940028171001a) (w 0x15c09840198022 0x6c09981ae8037 0x43c0fd82a1050e 0x64400c80e10202)) (q (w 0x5c4006819b0536 0x4c200dc0050022 0x64070801b0132 0x7ec02b82a1050e) (w 0xa6c0c88101021e 0x440b8800d0336 0xacc0ac4019800a 0x644080810f0032))) (q (q (w 0x5c40e2819b0536 0x16002800d0022 0x362cb80150239 0x4d2008c56b01b1) (w 0x15840ef819d011a 0xa24032869d02be 0x37c08a81830592 0x163429882030c5a)) (q (w 0x19942e2871d0a16 0x894144826c802b 0x1400a86a48033 0x151c00640158232) (w 0x268431c400d8b7e 0x1e5c4ad82708037 0x1c344d380190a5a 0x7603080690a4a))))) (q (q (q (q (w 0x1434287831f01f5 0xa3c2c685ef095e 0x19402d8044803f 0xe6c0194025801a) (w 0xa3c0128270804f 0x1aa40af85250e1a 0x14b40ff801e804b 0x12c401286a309da)) (q (w 0x5433280050a16 0x242c180881a8053 0x57c05d83e907d6 0xe6c2694031800a) (w 0xae2019c37711be 0x6a01ac5c50b9e 0x188a00dc597017e 0x1a402e867f1312))) (q (q (w 0x18940138034806f 0x173c0188271050e 0x57c292870d0b8a 0x1a04002805d00ae) (w 0x9e002800d00d2 0x1f94089842d0d15 0xb6c425814100a2 0x6fc31182c905ae)) (q (w 0x145c14388790e92 0x18e42aa83e91216 0x56405d80c3017e 0x151c00d8597023a) (w 0x6e01380050b7e 0x2448280c90679 0x74409a8087000e 0x133417e81cf0886)))) (q (q (q (w 0x86c44d8371016a 0x19fc31181590736 0x15c034805d006e 0xa400280270036) (w 0x1e08c8665002a 0x6d403080110a75 0x1b941458877001a 0x1c74285858d0c5a)) (q (w 0x182a004c15f0b8a 0x304017401182be 0x15cc0f780d8802b 0x57c00a80650006) (w 0x442bb8003805a 0x1494386850b0b1a 0xd3200dc0050d3a 0x54006806500c2))) (q (q (w 0x57c292870d0492 0x1a74003801b001b 0x1e08c8665000a 0x18aa00ac4ed003d) (w 0x77a00dc05d008a 0x80c08a828904d6 0x7e34f86e5125e 0x1a1401180ad0d29)) (q (w 0x7c311863900e2 0x1c74285858d0cfe 0xadc00787fb0b8a 0x2fc2df8547000a) (w 0x42007c0e10afe 0x94013800d0006 0x474386850b0b1a 0x16c2df8547001e)))))) (q (q (q (q (q (w 0x1429280e10afe 0x640044003800e 0x3c0af80030d4a 0x1c070857f00b6) (w 0x199400285250e1a 0x740ed852c8007 0x78a003c0690d0e 0x165c268800980f2)) (q (w 0x3600285310af2 0x1400680690d01 0x7fc00a86a8801b 0x165c28584670012) (w 0x12c42988579000a 0x1c232800503f2 0x1194001800d03f2 0x11942704007800a))) (q (q (w 0x19940018007000a 0x14c422c86cc8007 0x1e4c1cf400780d2 0x1a0410180068013) (w 0x3635280050006 0x3e12088310499 0x4600680890005 0x6dc14880090e91)) (q (w 0x1a5c31d85bf0a72 0x18c00381ff03fa 0x2634086cd0176 0x1e441f5837707b9) (w 0x1436680bb0aaa 0x1400880090d02 0x59a004c00d0006 0x212c3cb853d0ad2)))) (q (q (q (w 0x25a42fe401183fe 0x1e34377850d05d2 0x142c2f785bf0a72 0x13b429885950e12) (w 0x119c25886a90d2e 0x340048005000e 0x3640f240158006 0x15ac00080130033)) (q (w 0x7f404787970022 0x18ac04e81248003 0x2008c0090d26 0x15e410080110e12) (w 0x1b343fd80070b2a 0x1a423382670a62 0xc00a8021000a 0x25c04a85348003))) (q (q (w 0x15fc2cb8065008a 0x1bca003c5250bce 0x112008c0910126 0x4340401380ca) (w 0xf342b2877c8003 0x38c29a83b705ea 0x212c3cb85710afa 0x1c240c181fd03fe)) (q (w 0x15ac00c40158b2a 0x60c0fe879702ba 0x3b400a40198af2 0x16fc2a3811d0032) (w 0x165438485250bce 0x13b400380110a62 0x1a4354869d002b 0x1c00880128033))))) (q (q (q (q (w 0x19fc3438587002a 0x1400480010032 0x34258800304ce 0x2082003c0a50003) (w 0xa1c0cd817b02aa 0xc5c352800501be 0x14f405e863a8013 0xa843a482d71096)) (q (w 0x5ec015819b050e 0x7ec19888e7037a 0x47400780bb011e 0x16fc2a380050b2e) (w 0x76c0b6400d8a62 0xc040cd8287037e 0x2d41b9847f039a 0x3402b805d0066))) (q (q (w 0x173400380090042 0x142df85250a72 0x260018001062e 0x3600480830001) (w 0x51402386850109 0x44152400f8732 0x6c315861f1112 0x2c39a864f001e)) (q (w 0x165409b805700ca 0x1a5c2bd88790432 0x14c401080050276 0x4004800d0d4a) (w 0xc00083170006 0xe5c2bd876c800b 0x14010831703ea 0xc0008009000e)))) (w 0x170232 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h31 h32 h53 h55 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h117 h119 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z1190 32),(R Z2297 u61 61),Z3876⟩,⟨Z394,(R (R Z1390 u95 95) u123 123),Z2652,(R (R Z4109 u53 53) u117 117)⟩,⟨(R Z667 u79 79),Z1746,(R (R Z3012 u114 114) u126 126),(R Z667 u79 79)⟩,⟨(R u18 Z971 18),Z2021,Z3579,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R u62 Z2341 62),Z3909⟩,⟨(R u65 Z443 65),Z1430,(R Z2699 u114 114),Z4155⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1826 98),(R u127 (R u125 Z3166 125) 127),(R (R u15 Z750 15) u31 31)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2053,Z3641,(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R u63 (R u15 Z2392 15) 63),Z3938⟩,⟨(R u15 Z524 15),(R u125 Z1491 125),Z2897,(R u15 Z524 15)⟩,⟨Z814,(R u34 Z1906 34),Z3328,Z814⟩,⟨(R u82 Z1103 82),(R u107 Z2102 107),Z3756,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1332 82),(R (R Z2487 u108 108) u128 128),Z4040⟩,⟨Z618,(R (R Z1548 u96 96) u126 126),Z2946,Z618⟩,⟨Z936,(R Z1979 u55 55),Z3467,Z936⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3831,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1197 32),Z2307,Z3882⟩,⟨Z403,(R u32 Z1395 32),(R Z2670 u50 50),Z4124⟩,⟨Z694,(R u107 Z1780 107),Z3091,Z694⟩,⟨(R u82 Z997 82),Z2034,Z3596,(R u82 Z997 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1247,Z2357,Z3915⟩,⟨(R u65 Z452 65),(R Z1446 u96 96),(R (R Z2776 u50 50) u53 53),(R (R Z4160 u53 53) u117 117)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1838 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u32 (R u15 Z780 15) 32)⟩,⟨(R (R Z1071 u81 81) u117 117),Z2057,Z3684,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨Z276,Z1288,Z2435,Z3951⟩,⟨(R u107 Z542 107),Z1500,(R (R Z2907 u119 119) u128 128),(R u107 Z542 107)⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1918 34),Z3339,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1114 82),Z2117,Z3763,(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 Z320 15),Z1344,(R (R Z2615 u55 55) u59 59),Z4048⟩,⟨(R u15 Z631 15),(R u32 Z1617 32),(R Z2962 u123 123),(R u15 Z631 15)⟩,⟨Z948,Z1985,Z3493,Z948⟩,⟨Z1158,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3848,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,(R u125 Z2319 125),Z3886⟩,⟨(R u1 Z420 1),(R u32 Z1406 32),Z2681,Z4130⟩,⟨Z720,(R u107 Z1792 107),(R (R Z3096 u59 59) u64 64),Z720⟩,⟨(R u82 Z1007 82),Z2042,Z3617,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1256 u17 17),Z2368,Z3924⟩,⟨Z489,(R Z1468 u31 31),Z2859,Z489⟩,⟨(R u15 Z784 15),Z1867,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u15 Z784 15)⟩,⟨Z1076,Z2064,Z3703,Z1076⟩⟩,⟨⟨Z287,(R u18 Z1303 18),(R Z2459 u64 64),Z3957⟩,⟨(R u107 Z554 107),(R u62 (R u32 Z1504 32) 62),(R Z2911 u128 128),(R u107 Z554 107)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1937 98),Z3445,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R u34 Z2128 34),Z3794,(R u82 Z1121 82)⟩⟩,⟨⟨Z333,(R (R Z1366 u31 31) u59 59),Z2630,Z4059⟩,⟨Z643,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u62 Z2971 62),Z643⟩,⟨Z960,(R (R Z2008 u111 111) u119 119),Z3517,Z960⟩,⟨(R (R Z1177 u95 95) u119 119),Z2236,Z3859,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1218,Z2331,Z3901⟩,⟨(R u1 Z426 1),(R u32 Z1413 32),Z2692,Z4137⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1801 34),(R (R Z3121 u108 108) u123 123),(R (R u15 Z745 15) u31 31)⟩,⟨(R u82 Z1011 82),Z2046,Z3632,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R Z2379 u126 126),Z3934⟩,⟨(R Z510 u66 66),(R (R Z1473 u31 31) u61 61),(R (R Z2880 u55 55) u64 64),(R Z510 u66 66)⟩,⟨(R u32 Z791 32),Z1893,Z3320,(R u32 Z791 32)⟩,⟨(R u18 Z1087 18),(R (R Z2088 u33 33) u43 43),Z3735,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1323 82),(R (R Z2483 u108 108) u111 111),(R (R Z4029 u53 53) u117 117)⟩,⟨(R Z614 u108 108),(R u62 (R u32 Z1515 32) 62),Z2932,(R Z614 u108 108)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1949 98),Z3462,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1132,(R u98 Z2148 98),Z3823,Z1132⟩⟩,⟨⟨(R Z347 u79 79),Z1375,(R Z2644 u123 123),Z4063⟩,⟨Z653,(R u98 Z1735 98),Z2994,Z653⟩,⟨(R Z964 u81 81),Z2013,Z3543,(R Z964 u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2243,Z3868,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1191 32),(R Z2299 u61 61),Z3879⟩,⟨Z400,(R (R Z1392 u95 95) u123 123),Z2654,Z4110⟩,⟨(R Z668 u79 79),Z1752,(R (R Z3016 u114 114) u126 126),(R Z668 u79 79)⟩,⟨(R u18 Z972 18),Z2025,Z3589,(R u18 Z972 18)⟩⟩,⟨⟨Z184,Z1236,(R u62 Z2343 62),Z3912⟩,⟨(R u65 Z446 65),Z1436,Z2753,Z4156⟩,⟨Z777,(R u98 Z1828 98),(R (R u125 (R Z3175 u117 117) 125) u126 126),Z777⟩,⟨Z1051,Z2054,Z3661,Z1051⟩⟩,⟨⟨(R u65 Z239 65),(R Z1285 u81 81),(R u63 Z2396 63),Z3944⟩,⟨(R u15 Z529 15),(R u125 Z1492 125),Z2898,(R u15 Z529 15)⟩,⟨Z816,(R u34 Z1911 34),Z3333,Z816⟩,⟨(R u82 Z1107 82),(R u107 Z2103 107),Z3758,(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z315 15),(R u82 Z1334 82),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4041⟩,⟨(R u15 Z621 15),(R (R Z1549 u96 96) u126 126),Z2948,(R u15 Z621 15)⟩,⟨Z937,(R Z1982 u55 55),Z3488,Z937⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3832,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1200 32),(R u125 Z2308 125),Z3883⟩,⟨Z404,(R u32 Z1399 32),Z2678,Z4127⟩,⟨Z695,(R u107 Z1789 107),(R (R Z3092 u59 59) u64 64),Z695⟩,⟨(R u82 Z998 82),Z2039,Z3613,(R u82 Z998 82)⟩⟩,⟨⟨Z194,Z1248,Z2359,Z3916⟩,⟨Z455,Z1447,Z2795,Z4162⟩,⟨(R u15 Z781 15),(R u98 Z1841 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u15 Z781 15)⟩,⟨(R (R Z1072 u81 81) u117 117),Z2059,Z3686,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z277,(R u18 Z1290 18),Z2446,Z3952⟩,⟨Z546,(R u32 Z1501 32),(R Z2908 u119 119),Z546⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1922 34),Z3341,(R (R Z826 u79 79) u96 96)⟩,⟨(R u82 Z1115 82),(R u34 Z2119 34),Z3784,(R u82 Z1115 82)⟩⟩,⟨⟨Z323,Z1349,(R (R Z2619 u55 55) u59 59),Z4053⟩,⟨(R u15 Z632 15),(R u32 Z1620 32),Z2965,(R u15 Z632 15)⟩,⟨Z950,Z1991,Z3495,Z950⟩,⟨Z1161,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3849,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,(R Z2324 u111 111),Z3895⟩,⟨(R u1 Z421 1),(R u32 Z1407 32),Z2682,Z4131⟩,⟨Z721,(R Z1795 u97 97),(R (R (R Z3118 u108 108) u123 123) u128 128),Z721⟩,⟨(R u82 Z1008 82),Z2043,Z3618,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1259 u17 17),Z2370,Z3928⟩,⟨Z491,(R (R Z1469 u31 31) u61 61),Z2872,Z491⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R Z1875 u33 33) u53 53),Z3317,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u18 Z1077 18),Z2070,Z3704,(R u18 Z1077 18)⟩⟩,⟨⟨Z288,(R u18 Z1306 18),(R Z2460 u64 64),Z3959⟩,⟨(R u107 Z558 107),(R u62 Z1509 62),Z2912,(R u107 Z558 107)⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3449,(R u82 Z906 82)⟩,⟨Z1126,(R u34 Z2131 34),Z3800,Z1126⟩⟩,⟨⟨Z336,(R (R Z1367 u31 31) u59 59),Z2636,(R (R Z4060 u53 53) u117 117)⟩,⟨Z650,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u62 Z2977 62),Z650⟩,⟨Z961,(R (R Z2009 u111 111) u119 119),Z3521,Z961⟩,⟨(R Z1178 u119 119),Z2240,Z3860,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1224,(R u62 Z2332 62),Z3902⟩,⟨(R u65 Z434 65),Z1424,Z2693,Z4139⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1810 34),(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R u15 Z747 15) u31 31)⟩,⟨(R u82 Z1012 82),Z2047,Z3633,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1267,(R Z2380 u126 126),(R (R Z3935 u53 53) u117 117)⟩,⟨Z512,(R u125 Z1480 125),(R (R Z2881 u55 55) u64 64),Z512⟩,⟨(R u32 Z793 32),(R (R Z1901 u97 97) u117 117),Z3321,(R u32 Z793 32)⟩,⟨(R u18 Z1088 18),(R u107 Z2091 107),Z3738,(R u18 Z1088 18)⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1325 82),(R (R (R Z2484 u108 108) u111 111) u128 128),Z4030⟩,⟨(R Z615 u108 108),(R u62 (R u32 Z1516 32) 62),(R (R Z2935 u59 59) u61 61),(R Z615 u108 108)⟩,⟨Z917,(R u98 Z1950 98),Z3463,Z917⟩,⟨Z1135,(R u98 Z2151 98),Z3826,Z1135⟩⟩,⟨⟨(R Z348 u79 79),Z1381,(R (R Z2645 u119 119) u123 123),Z4104⟩,⟨Z663,(R u98 Z1736 98),Z2995,Z663⟩,⟨(R Z966 u81 81),Z2016,Z3546,(R Z966 u81 81)⟩,⟨Z1182,(R Z2247 u43 43),Z3873,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1192,(R Z2300 u61 61),Z3880⟩,⟨Z401,(R (R Z1393 u95 95) u123 123),Z2655,Z4111⟩,⟨(R Z670 u79 79),Z1756,Z3071,(R Z670 u79 79)⟩,⟨(R u18 Z981 18),Z2028,Z3591,(R u18 Z981 18)⟩⟩,⟨⟨Z185,Z1239,(R u62 Z2345 62),(R (R Z3913 u53 53) u117 117)⟩,⟨(R u65 Z447 65),Z1440,(R u62 Z2767 62),(R (R Z4158 u53 53) u117 117)⟩,⟨(R u15 Z778 15),(R u98 Z1829 98),(R u62 Z3196 62),(R u15 Z778 15)⟩,⟨Z1052,Z2055,Z3670,Z1052⟩⟩,⟨⟨Z244,(R Z1286 u81 81),(R u63 (R u15 Z2398 15) 63),Z3945⟩,⟨(R Z536 u43 43),(R u125 Z1493 125),Z2904,(R Z536 u43 43)⟩,⟨Z818,(R u34 Z1916 34),Z3335,Z818⟩,⟨(R u82 Z1109 82),(R u107 Z2106 107),Z3759,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1337,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z4045 u53 53) u117 117)⟩,⟨(R u15 Z622 15),(R (R Z1550 u96 96) u126 126),(R u125 Z2955 125),(R u15 Z622 15)⟩,⟨(R Z940 u17 17),(R Z1983 u55 55),Z3489,(R Z940 u17 17)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u107 Z2211 107),Z3835,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1202 32),Z2309,Z3884⟩,⟨Z406,(R u32 Z1400 32),Z2679,(R (R Z4128 u53 53) u117 117)⟩,⟨Z718,(R u107 Z1790 107),(R (R Z3093 u59 59) u64 64),Z718⟩,⟨(R u82 Z999 82),Z2040,Z3614,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1251,Z2362,Z3918⟩,⟨Z486,Z1453,(R (R (R Z2801 u114 114) u117 117) u126 126),Z4163⟩,⟨(R u15 Z782 15),Z1852,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u15 Z782 15)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2060,Z3688,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z281,(R u18 Z1299 18),Z2448,Z3955⟩,⟨(R u107 Z547 107),(R u32 Z1502 32),(R (R Z2909 u119 119) u128 128),(R u107 Z547 107)⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1932 98),Z3385,(R (R Z827 u79 79) u96 96)⟩,⟨(R u82 Z1119 82),(R u34 Z2122 34),Z3787,(R u82 Z1119 82)⟩⟩,⟨⟨Z329,(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z4055⟩,⟨(R u15 Z633 15),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u62 Z2966 62),(R u15 Z633 15)⟩,⟨Z951,(R (R Z2005 u111 111) u119 119),Z3496,Z951⟩,⟨Z1167,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3854,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1214,Z2329,Z3896⟩,⟨(R u1 Z423 1),(R u32 Z1411 32),Z2690,Z4135⟩,⟨Z722,Z1799,(R (R Z3119 u123 123) u128 128),Z722⟩,⟨(R u82 Z1009 82),Z2044,Z3619,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1262,(R Z2376 u126 126),Z3930⟩,⟨Z498,(R (R Z1470 u31 31) u61 61),Z2875,Z498⟩,⟨(R u15 Z786 15),(R (R Z1877 u33 33) u53 53),Z3318,(R u15 Z786 15)⟩,⟨(R u18 Z1081 18),Z2083,Z3726,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1316 82),Z2476,Z4017⟩,⟨(R Z559 u79 79),(R u62 Z1510 62),Z2920,(R Z559 u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3452,(R u82 Z907 82)⟩,⟨Z1129,(R u34 Z2132 34),Z3813,Z1129⟩⟩,⟨⟨Z342,Z1369,(R (R Z2641 u119 119) u123 123),Z4061⟩,⟨Z651,(R u34 Z1723 34),(R u62 Z2978 62),Z651⟩,⟨Z962,(R (R Z2010 u111 111) u119 119),Z3524,Z962⟩,⟨(R (R Z1179 u95 95) u119 119),Z2241,Z3861,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1227,Z2333,Z3906⟩,⟨(R u65 Z440 65),Z1428,(R Z2696 u114 114),(R (R Z4153 u53 53) u117 117)⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1811 34),(R u127 (R u125 Z3162 125) 127),(R (R u15 Z748 15) u31 31)⟩,⟨Z1023,Z2051,Z3635,Z1023⟩⟩,⟨⟨(R u65 Z233 65),Z1273,(R u63 Z2385 63),Z3936⟩,⟨(R u15 Z517 15),(R u125 Z1482 125),(R (R Z2883 u55 55) u64 64),(R u15 Z517 15)⟩,⟨(R u32 Z796 32),(R (R Z1903 u97 97) u117 117),Z3325,(R u32 Z796 32)⟩,⟨(R u18 Z1089 18),(R u107 Z2093 107),Z3739,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1328 82),(R (R Z2485 u111 111) u128 128),Z4034⟩,⟨(R Z616 u108 108),Z1532,(R u125 Z2943 125),(R Z616 u108 108)⟩,⟨Z924,Z1958,Z3464,Z924⟩,⟨Z1141,(R u98 Z2152 98),Z3829,Z1141⟩⟩,⟨⟨Z384,(R Z1388 u95 95),(R (R Z2646 u119 119) u123 123),Z4105⟩,⟨Z664,(R u98 Z1739 98),Z3001,Z664⟩,⟨(R Z967 u81 81),Z2019,Z3553,(R Z967 u81 81)⟩,⟨(R u32 Z1184 32),Z2276,Z3874,(R u32 Z1184 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1196 32),(R Z2302 u61 61),Z3881⟩,⟨Z402,Z1394,Z2656,Z4112⟩,⟨Z671,(R u107 Z1777 107),Z3087,Z671⟩,⟨(R u18 Z983 18),Z2031,Z3595,(R u18 Z983 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1242,Z2356,Z3914⟩,⟨(R u65 Z450 65),(R Z1441 u96 96),(R u62 Z2768 62),(R (R Z4159 u53 53) u117 117)⟩,⟨(R u15 Z779 15),(R u98 Z1837 98),(R u62 Z3197 62),(R u15 Z779 15)⟩,⟨Z1063,Z2056,Z3680,Z1063⟩⟩,⟨⟨Z275,(R Z1287 u81 81),(R u63 (R u15 Z2402 15) 63),Z3949⟩,⟨Z541,(R Z1494 u95 95),(R (R Z2906 u119 119) u128 128),Z541⟩,⟨Z821,(R u34 Z1917 34),Z3337,Z821⟩,⟨(R u82 Z1113 82),(R Z2115 u97 97),Z3762,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z318 15),Z1341,Z2594,Z4046⟩,⟨(R u15 Z630 15),(R (R Z1552 u96 96) u126 126),(R u125 Z2957 125),(R u15 Z630 15)⟩,⟨(R Z941 u17 17),(R Z1984 u55 55),Z3491,(R Z941 u17 17)⟩,⟨Z1156,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3837,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1205,(R u125 Z2310 125),Z3885⟩,⟨(R u1 Z417 1),(R u32 Z1401 32),Z2680,Z4129⟩,⟨Z719,Z1791,(R (R Z3094 u59 59) u64 64),Z719⟩,⟨(R u82 Z1000 82),Z2041,Z3615,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1254,Z2364,Z3923⟩,⟨Z488,Z1455,(R (R (R Z2804 u114 114) u117 117) u126 126),Z4165⟩,⟨(R u32 (R u15 Z783 15) 32),Z1854,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u32 (R u15 Z783 15) 32)⟩,⟨(R (R Z1075 u81 81) u117 117),Z2063,Z3691,(R (R Z1075 u81 81) u117 117)⟩⟩,⟨⟨Z282,(R u18 Z1302 18),(R Z2458 u64 64),(R (R Z3956 u53 53) u117 117)⟩,⟨(R u107 Z548 107),(R u32 Z1503 32),(R (R Z2910 u119 119) u128 128),(R u107 Z548 107)⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1936 98),Z3424,(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3789,(R u82 Z1120 82)⟩⟩,⟨⟨Z330,(R (R Z1364 u31 31) u59 59),Z2623,Z4056⟩,⟨(R u15 Z634 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2968,(R u15 Z634 15)⟩,⟨Z952,(R Z2006 u111 111),Z3498,Z952⟩,⟨(R Z1176 u95 95),Z2235,Z3858,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1215,Z2330,Z3900⟩,⟨(R u1 Z424 1),(R u32 Z1412 32),Z2691,(R (R Z4136 u53 53) u117 117)⟩,⟨(R u15 Z735 15),(R u34 Z1800 34),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u15 Z735 15)⟩,⟨(R u82 Z1010 82),Z2045,Z3620,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1264,(R Z2378 u126 126),Z3931⟩,⟨(R Z509 u66 66),(R (R Z1471 u31 31) u61 61),Z2878,(R Z509 u66 66)⟩,⟨(R u32 (R u15 Z787 15) 32),Z1882,Z3319,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u18 Z1083 18),(R (R Z2086 u33 33) u43 43),Z3733,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,(R u82 Z1322 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z4024⟩,⟨Z597,(R u62 (R u32 Z1513 32) 62),Z2922,Z597⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3460,(R u82 Z910 82)⟩,⟨Z1130,(R u34 Z2134 34),Z3816,Z1130⟩⟩,⟨⟨Z345,Z1370,(R (R Z2642 u119 119) u123 123),Z4062⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2989 u50 50),Z652⟩,⟨Z963,Z2011,Z3540,Z963⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,Z3866,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1234 u96 96),(R u62 Z2339 62),Z3908⟩,⟨(R u65 Z441 65),Z1429,(R Z2697 u114 114),Z4154⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 Z1813 34),(R u127 (R u125 Z3163 125) 127),(R (R u15 Z749 15) u31 31)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2052,Z3639,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z237 65),Z1274,(R u63 Z2390 63),Z3937⟩,⟨(R u15 Z518 15),Z1490,(R (R Z2884 u55 55) u64 64),(R u15 Z518 15)⟩,⟨(R u32 Z797 32),Z1905,Z3327,(R u32 Z797 32)⟩,⟨(R u18 Z1094 18),(R u107 Z2094 107),Z3741,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1329 82),(R (R (R Z2486 u108 108) u111 111) u128 128),Z4038⟩,⟨(R Z617 u108 108),Z1534,(R u125 Z2944 125),(R Z617 u108 108)⟩,⟨Z935,Z1962,Z3465,Z935⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3830,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z387,(R (R Z1389 u95 95) u123 123),Z2647,Z4108⟩,⟨(R Z666 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3007,(R Z666 u79 79)⟩,⟨(R Z969 u81 81),Z2020,Z3575,(R Z969 u81 81)⟩,⟨(R u32 Z1187 32),Z2285,Z3875,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
