import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100617462112403) (lf 1013430876934635680) (lf 141838208024582)) (node (lf 114908697043081) (lf 136901614182553) (lf 1990771) (lf 114908697043081)) (node (lf 7969822190145161560200) (lf 1663051) (lf 3260709) (lf 7969822190145161560200)) (node (lf 1035927981128999046) (lf 47834259308566) (lf 1490998) (lf 1035927981128999046))) (node (node (lf 13355901063) (lf 7852236853) (lf 127558852821158) (lf 13355901063)) (node (lf 12013723795) (lf 35738222026805) (lf 13724918087124272185396) (lf 12013723795)) (node (lf 88521223397525) (lf 15906513101) (lf 3342667) (lf 88521223397525)) (node (lf 102816082665643) (lf 66526963769417) (lf 136352327729216) (lf 102816082665643))) (node (node (lf 5033385995) (lf 100617327796375) (lf 1117020816129196200) (lf 5033385995)) (node (lf 5838675991) (lf 12953518240) (lf 66528305946681) (lf 5838675991)) (node (lf 123705863938201) (lf 123709085556881) (lf 105562780467216) (lf 123705863938201)) (node (lf 4094042157) (lf 9150593986187708924056) (lf 138555109113976) (lf 4094042157))) (node (node (lf 3154255887) (lf 66524816023577) (lf 16980484331) (lf 3154255887)) (node (lf 963853893275631750) (lf 127008023044231) (lf 139104597410012) (lf 963853893275631750)) (node (lf 12081004712) (lf 6241820755) (lf 136349643374616) (lf 12081004712)) (node (lf 11745411214) (lf 1135030266232471756) (lf 11745411214) (lf 11745411214)))) (node (node (node (lf 9799024774) (lf 102816619585683) (lf 133606435250403) (lf 9799024774)) (node (lf 936836693155233928) (lf 9150449853405299277976) (lf 63228495937586) (lf 936836693155233928)) (node (lf 3959660571) (lf 1679437) (lf 3309867) (lf 3959660571)) (node (lf 3288670217) (lf 14564384967) (lf 105565599039546) (lf 3288670217))) (node (node (lf 92919001325703) (lf 12416622741) (lf 1908841) (lf 92919001325703)) (node (lf 14161436819) (lf 68723570860061) (lf 139104664576213) (lf 14161436819)) (node (lf 720662262378037388) (lf 15906480269) (lf 3244381) (lf 720662262378037388)) (node (lf 129205167038635) (lf 136903762043093) (lf 128657222615126) (lf 129205167038635))) (node (node (lf 10403045515) (lf 100617260679318) (lf 130307900334283) (lf 10403045515)) (node (lf 3691175943) (lf 178126521466952) (lf 136905641238745) (lf 3691175943)) (node (lf 106113677861009) (lf 14027399313) (lf 126453501706256) (lf 106113677861009)) (node (lf 15906218155) (lf 53332555702301) (lf 15906218155) (lf 15906218155))) (node (node (lf 3154239495) (lf 106115288719529) (lf 139104127639725) (lf 3154239495)) (node (lf 396347555212083220) (lf 5973286983) (lf 3162371) (lf 396347555212083220)) (node (lf 96218610196615) (lf 14832804051) (lf 105563585773596) (lf 96218610196615)) (node (lf 35737416622097) (lf 1843415) (lf 35737416622097) (lf 35737416622097)))) (node (node (node (lf 2617434119) (lf 837769598330101906) (lf 57181517660198) (lf 2617434119)) (node (lf 1812127763) (lf 32989308665898) (lf 133605898215603) (lf 1812127763)) (node (lf 102814874558611) (lf 7315529805) (lf 3350935) (lf 102814874558611)) (node (lf 15637749927) (lf 14430036119) (lf 126456320278586) (lf 15637749927))) (node (node (lf 110512261177481) (lf 31339772796951) (lf 15638257865) (lf 110512261177481)) (node (lf 99516339658901) (lf 68723839311901) (lf 139104933028021) (lf 99516339658901)) (node (lf 990879889489035404) (lf 5369315342) (lf 3285391) (lf 990879889489035404)) (node (lf 129204361715851) (lf 136903762043033) (lf 1982578) (lf 129204361715851))) (node (node (lf 13624369291) (lf 35737953558569) (lf 129758144512202) (lf 13624369291)) (node (lf 100615582834835) (lf 14228750536) (lf 136905573990584) (lf 100615582834835)) (node (lf 1008894837687255184) (lf 1522263958689046546) (lf 100065759117336) (lf 1008894837687255184)) (node (lf 26941189316623) (lf 12839492372788570325020) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 96216999387271) (lf 136901614297257) (lf 139104127393965) (lf 96216999387271)) (node (lf 119309428007061) (lf 15638012103) (lf 3326211) (lf 119309428007061)) (node (lf 127004935774343) (lf 16443449557) (lf 136349911810076) (lf 127004935774343)) (node (lf 1466419) (lf 6510313560) (lf 1466419) (lf 1466419)))) (node (node (node (lf 10134610055) (lf 4094074931) (lf 128108608643239) (lf 10134610055)) (node (lf 10403094675) (lf 12550815914) (lf 133605831098546) (lf 10403094675)) (node (lf 102265051635850) (lf 14832738507) (lf 3293509) (lf 102265051635850)) (node (lf 1044936279962468488) (lf 48934106505241) (lf 117660629778496) (lf 1044936279962468488))) (node (node (lf 1812045835) (lf 30790016876566) (lf 16712016073) (lf 1812045835)) (node (lf 1237015) (lf 4362567736) (lf 1117027414004367540) (lf 1237015)) (node (lf 180238) (lf 6510223437) (lf 3219847) (lf 180238)) (node (lf 1053944578930204810) (lf 136904298930377) (lf 133055940280416) (lf 1053944578930204810))) (node (node (lf 95118293082253) (lf 35737953542169) (lf 1941613) (lf 95118293082253)) (node (lf 118209782161559) (lf 6912794631) (lf 68727262249052) (lf 118209782161559)) (node (lf 160532187676712) (lf 117661972979858) (lf 1245208) (lf 160532187676712)) (node (lf 25841342136334) (lf 123709890863261) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 360314359609671692) (lf 136901614280857) (lf 1933544) (lf 360314359609671692)) (node (lf 7969714099905612644488) (lf 14027399305) (lf 3244315) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 9003002018649834406036) (lf 136351119769646) (lf 127005875298439)) (node (lf 63225610002451) (lf 15101305041) (lf 63225610002451) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 1859683) (lf 1138823)) (node (lf 720655664502898824) (lf 7084382990303170461848) (lf 64329148424243) (lf 720655664502898824)) (node (lf 1269787) (lf 7181279307) (lf 3309861) (lf 1269787)) (node (lf 3288670247) (lf 14564384979) (lf 123157516910646) (lf 3288670247))) (node (node (lf 13356032135) (lf 12416622771) (lf 1044962122311188646) (lf 13356032135)) (node (lf 14161207443) (lf 35738222026797) (lf 139104933028083) (lf 14161207443)) (node (lf 121506840682651) (lf 14027432077) (lf 3342675) (lf 121506840682651)) (node (lf 96218878664843) (lf 53332287234073) (lf 138551351017536) (lf 96218878664843))) (node (node (lf 10403029131) (lf 101167352135846) (lf 1925227) (lf 10403029131)) (node (lf 47832447000599) (lf 1581216) (lf 66528238960696) (lf 47832447000599)) (node (lf 106113677893777) (lf 14027432081) (lf 117657408552976) (lf 106113677893777)) (node (lf 7315267629) (lf 1810525) (lf 7315267629) (lf 7315267629))) (node (node (lf 139279) (lf 106115288719541) (lf 15906726093) (lf 139279)) (node (lf 963870385950048390) (lf 117661167575174) (lf 16980541676) (lf 963870385950048390)) (node (lf 1368103) (lf 6241853525) (lf 138548666662936) (lf 1368103)) (node (lf 96218677297294) (lf 1008927826794610844) (lf 96218677297294) (lf 96218677297294)))) (node (node (node (lf 1006706695) (lf 133603213631667) (lf 15705358563) (lf 1006706695)) (node (lf 936836693155217544) (lf 1531963) (lf 134706483716307) (lf 936836693155217544)) (node (lf 3959644179) (lf 5436448843) (lf 3211569) (lf 3959644179)) (node (lf 7046832169) (lf 14564384919) (lf 117660227125306) (lf 7046832169))) (node (node (lf 110512261111943) (lf 16443187381) (lf 66527500755017) (lf 110512261111943)) (node (lf 10182981059645553156114) (lf 35738221977629) (lf 139104664576181) (lf 10182981059645553156114)) (node (lf 990879889489084564) (lf 5436432399) (lf 3318163) (lf 990879889489084564)) (node (lf 129204227498123) (lf 119311441764505) (lf 1835104) (lf 129204227498123))) (node (node (lf 11476787339) (lf 1515577) (lf 130307900334251) (lf 11476787339)) (node (lf 5838659591) (lf 1679561) (lf 136905641238713) (lf 5838659591)) (node (lf 123705863905425) (lf 15101206673) (lf 136349106503696) (lf 123705863905425)) (node (lf 15906218125) (lf 68725987057693) (lf 15906218125) (lf 15906218125))) (node (node (lf 122887) (lf 106115288719513) (lf 16980484301) (lf 122887)) (node (lf 396347555212083208) (lf 5973352521) (lf 3187075) (lf 396347555212083208)) (node (lf 127005338443943) (lf 16443416787) (lf 117658213859356) (lf 127005338443943)) (node (lf 35737416605713) (lf 1835222) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 4764917767) (lf 1089971177462849682) (lf 57181517430822) (lf 4764917767)) (node (lf 3422740499) (lf 32989308665882) (lf 134156727894226) (lf 3422740499)) (node (lf 102814874558603) (lf 7315628109) (lf 3178821) (lf 102814874558603)) (node (lf 12416524425) (lf 972895731106496662) (lf 128655343566906) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 31339772698647) (lf 15638257833) (lf 900812294115631238)) (node (lf 117108525703317) (lf 95509714816837451367415836) (lf 136905641074869) (lf 117108525703317)) (node (lf 1812127759) (lf 5369282574) (lf 3309941) (lf 1812127759)) (node (lf 129205167022219) (lf 136904298930389) (lf 2031736) (lf 129205167022219))) (node (node (lf 13624500363) (lf 35737953558553) (lf 129758144512170) (lf 13624500363)) (node (lf 118207768879251) (lf 1630279) (lf 136904768684216) (lf 118207768879251)) (node (lf 1008911880453062808) (lf 1522279351851835410) (lf 102264782405656) (lf 1008911880453062808)) (node (lf 216198623455920142) (lf 139103322218709) (lf 216198623455920142) (lf 216198623455920142))) (node (node (lf 79174434898054) (lf 136901614297241) (lf 1135037413930401964) (lf 79174434898054)) (node (lf 101715631349897) (lf 13490512009) (lf 3350935) (lf 101715631349897)) (node (lf 100617059360903) (lf 16443482325) (lf 138548935098396) (lf 100617059360903)) (node (lf 32439284441139) (lf 6510313552) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 11208351879) (lf 4094107701) (lf 128108608413863) (lf 11208351879)) (node (lf 12013707411) (lf 12550815898) (lf 2007157) (lf 12013707411)) (node (lf 102264984453258) (lf 15906480331) (lf 3342661) (lf 102264984453258)) (node (lf 1400875) (lf 66526426882073) (lf 1572928) (lf 1400875))) (node (node (lf 1812062219) (lf 30239925518358) (lf 16712016041) (lf 1812062219)) (node (lf 1677910035) (lf 4362567728) (lf 1135041812513849524) (lf 1677910035)) (node (lf 1745010702) (lf 6510223433) (lf 83572547584016) (lf 1745010702)) (node (lf 1417261) (lf 123709622395033) (lf 136354475212896) (lf 1417261))) (node (node (lf 112710479126669) (lf 66524816023605) (lf 68726792478797) (lf 112710479126669)) (node (lf 118209782145171) (lf 12027736550504451858438) (lf 68727262249020) (lf 118209782145171)) (node (lf 1417385) (lf 133055135768722) (lf 123155503644696) (lf 1417385)) (node (lf 96218677297294) (lf 139103322218653) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 88520417992841) (lf 106115288604825) (lf 1933520) (lf 88520417992841)) (node (lf 7969822190145161576596) (lf 15638143177) (lf 3178789) (lf 7969822190145161576596)) (node (lf 819750800968704134) (lf 1761367) (lf 102266795671606) (lf 819750800968704134)) (node (lf 11289920813158069854226) (lf 15101304993) (lf 11289920813158069854226) (lf 11289920813158069854226))))) (node (node (node (node (lf 1204359) (lf 133603213615283) (lf 63229100089443) (lf 1204359)) (node (lf 936828446616682632) (lf 9150449853405433594024) (lf 63779392733234) (lf 936828446616682632)) (node (lf 1946378259) (lf 1486246156249423882) (lf 3326245) (lf 1946378259)) (node (lf 3825541159) (lf 119311441748167) (lf 136351656640566) (lf 3825541159))) (node (node (lf 7305658333200028598407) (lf 12148170901) (lf 127558852591782) (lf 7305658333200028598407)) (node (lf 12013756563) (lf 35738222026781) (lf 136905641320661) (lf 12013756563)) (node (lf 86322065875085) (lf 15906611405) (lf 3178841) (lf 86322065875085)) (node (lf 129204361732267) (lf 66526963769369) (lf 1753174) (lf 129204361732267))) (node (node (lf 11476770955) (lf 101167352135830) (lf 59380809351210) (lf 11476770955)) (node (lf 3691175955) (lf 12953518240) (lf 66528238829624) (lf 3691175955)) (node (lf 123705863938193) (lf 15101206729) (lf 1179664) (lf 123705863938193)) (node (lf 7315365933) (lf 68725987057749) (lf 7315365933) (lf 7315365933))) (node (node (lf 3154255887) (lf 101717107974297) (lf 15906726061) (lf 3154255887)) (node (lf 1253401) (lf 126457260597382) (lf 16980541660) (lf 1253401)) (node (lf 56628540203047) (lf 7852466261) (lf 100066027552796) (lf 56628540203047)) (node (lf 35737416622125) (lf 1135030266232471708) (lf 35737416622125) (lf 35737416622125)))) (node (node (node (lf 1543626759) (lf 133602945163411) (lf 16242229475) (lf 1543626759)) (node (lf 1204243) (lf 33539064487963) (lf 134706483716275) (lf 1204243)) (node (lf 3959644171) (lf 6241755211) (lf 3309875) (lf 3959644171)) (node (lf 12416524455) (lf 14430134471) (lf 1523770) (lf 12416524455))) (node (node (lf 92919001391241) (lf 16443154581) (lf 66527500754985) (lf 92919001391241)) (node (lf 86321931657363) (lf 68723839311925) (lf 134706483601589) (lf 86321931657363)) (node (lf 990879889489084556) (lf 5436399631) (lf 3162467) (lf 990879889489084556)) (node (lf 102816082649227) (lf 136903762043081) (lf 1884262) (lf 102816082649227))) (node (node (lf 13624270987) (lf 35737953558581) (lf 130307900137643) (lf 13624270987)) (node (lf 5838921751) (lf 1745097) (lf 136905574121688) (lf 5838921751)) (node (lf 123708011454617) (lf 1008921229187940496) (lf 138548129792016) (lf 123708011454617)) (node (lf 129753983303820) (lf 68725718556701) (lf 129753983303820) (lf 129753983303820))) (node (node (lf 385039) (lf 136902151184567) (lf 16980484269) (lf 385039)) (node (lf 101715631349909) (lf 14027399367) (lf 3227907) (lf 101715631349909)) (node (lf 100616656707719) (lf 14295916693) (lf 1277980) (lf 100616656707719)) (node (lf 35737416572945) (lf 1843297) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 9597689991) (lf 1089973376486105234) (lf 56631426072614) (lf 9597689991)) (node (lf 3422773267) (lf 32989308600346) (lf 134156727894194) (lf 3422773267)) (node (lf 85772310036618) (lf 6241755149) (lf 3195205) (lf 85772310036618)) (node (lf 15637881001) (lf 1777753) (lf 136351925076026) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 30790016974886) (lf 136904835915977) (lf 900812294652502150)) (node (lf 954862087250813074) (lf 1581121) (lf 139104664330421) (lf 954862087250813074)) (node (lf 213014) (lf 4966629390) (lf 3252619) (lf 213014)) (node (lf 837765199746654346) (lf 123709622493337) (lf 2064508) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 66524816023607) (lf 129758144315562) (lf 86321394720907)) (node (lf 100615582834823) (lf 5839069255) (lf 2072701) (lf 100615582834823)) (node (lf 1008911880453062800) (lf 133605092925651) (lf 105563317338136) (lf 1008911880453062800)) (node (lf 26391433527310) (lf 123709890928797) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 95667176464522) (lf 106115288703129) (lf 15906709713) (lf 95667176464522)) (node (lf 119309428007049) (lf 14564335817) (lf 3178773) (lf 119309428007049)) (node (lf 127005875364007) (lf 14832803989) (lf 1425454) (lf 127005875364007)) (node (lf 32439284424723) (lf 6510280784) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 13355835527) (lf 7852204085) (lf 127008828350631) (lf 13355835527)) (node (lf 14161191059) (lf 12550750362) (lf 68727597867123) (lf 14161191059)) (node (lf 1286173) (lf 13758980237) (lf 3342663) (lf 1286173)) (node (lf 58827831894059) (lf 66526963769429) (lf 123158187999296) (lf 58827831894059))) (node (node (lf 2885804043) (lf 101717107957927) (lf 15638012073) (lf 2885804043)) (node (lf 1677910023) (lf 4362534960) (lf 1135043461982617780) (lf 1677910023)) (node (lf 88521223381137) (lf 6510223377) (lf 100065222246416) (lf 88521223381137)) (node (lf 3288703019) (lf 136904298930329) (lf 138553498501216) (lf 3288703019))) (node (node (lf 918828891648401546) (lf 35737953443865) (lf 68726792233005) (lf 918828891648401546)) (node (lf 118209782145159) (lf 127008023060679) (lf 68727262117948) (lf 118209782145159)) (node (lf 1482921) (lf 133055269986450) (lf 126454038577176) (lf 1482921)) (node (lf 11745444006) (lf 139103053717661) (lf 11745444006) (lf 11745444006))) (node (node (lf 114908697059465) (lf 136902151184553) (lf 1900752) (lf 114908697059465)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 3195173) (lf 7969822186296669536392)) (node (lf 1035927981531660455) (lf 48384350765078) (lf 105565330604086) (lf 1035927981531660455)) (node (lf 11289920815357093109778) (lf 15101272273) (lf 11289920815357093109778) (lf 11289920815357093109778))))) (node (node (node (node (lf 1204363) (lf 133602810945683) (lf 194621209395299) (lf 1204363)) (node (lf 936836693155233932) (lf 9150418326558640242840) (lf 63779392602162) (lf 936836693155233932)) (node (lf 1946378251) (lf 13691871370) (lf 3244331) (lf 1946378251)) (node (lf 3825606697) (lf 119311441748119) (lf 138550679928886) (lf 3825606697))) (node (node (lf 84122371432583) (lf 16443154611) (lf 127008761233574) (lf 84122371432583)) (node (lf 14161240211) (lf 68723839311931) (lf 136905641320629) (lf 14161240211)) (node (lf 121506572181645) (lf 14832738445) (lf 3211609) (lf 121506572181645)) (node (lf 102815948431499) (lf 103972048106303450790821912) (lf 123159664394326) (lf 102815948431499))) (node (node (lf 13624254603) (lf 101167352037526) (lf 59380809154602) (lf 13624254603)) (node (lf 5838659603) (lf 12953518240) (lf 66527433523256) (lf 5838659603)) (node (lf 123708011454621) (lf 123709085524113) (lf 123154966773776) (lf 123708011454621)) (node (lf 11611234445) (lf 68725987057741) (lf 11611234445) (lf 11611234445))) (node (node (lf 122891) (lf 136901614297269) (lf 139104127639757) (lf 122891)) (node (lf 252215324504653832) (lf 5436416071) (lf 16980476124) (lf 252215324504653832)) (node (lf 100617059377319) (lf 14564368595) (lf 102265050841116) (lf 100617059377319)) (node (lf 35737416622121) (lf 1135030266232406172) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 4764852231) (lf 133603213598867) (lf 16242262243) (lf 4764852231)) (node (lf 1812111379) (lf 33539064422427) (lf 134706483585203) (lf 1812111379)) (node (lf 10404224881745549475850) (lf 6241787981) (lf 3277117) (lf 10404224881745549475850)) (node (lf 11342766217) (lf 14430134423) (lf 123157785346106) (lf 11342766217))) (node (node (lf 110511187435657) (lf 1499191) (lf 16712016103) (lf 110511187435657)) (node (lf 117108525670547) (lf 68723839311917) (lf 139104933028053) (lf 117108525670547)) (node (lf 990878240020267148) (lf 5369315398) (lf 3309933) (lf 990878240020267148)) (node (lf 129205167055019) (lf 119311441666201) (lf 1917034) (lf 129205167055019))) (node (node (lf 11476885643) (lf 31339772813337) (lf 129207851638955) (lf 11476885643)) (node (lf 84023517546404981246148614) (lf 1745101) (lf 136905574121656) (lf 84023517546404981246148614)) (node (lf 123708011454609) (lf 1728595) (lf 85772107743256) (lf 123708011454609)) (node (lf 1433647) (lf 68725718491165) (lf 1433647) (lf 1433647))) (node (node (lf 96216999387275) (lf 101717107875993) (lf 15906480301) (lf 96216999387275)) (node (lf 119307817394325) (lf 14564270279) (lf 3293443) (lf 119307817394325)) (node (lf 127005875314855) (lf 14832836821) (lf 123155772080156) (lf 127005875314855)) (node (lf 11215841098488869093392) (lf 53332555800657) (lf 11215841098488869093392) (lf 11215841098488869093392)))) (node (node (node (lf 11208302727) (lf 1482805) (lf 128108608643271) (lf 11208302727)) (node (lf 5570256915) (lf 32438948806682) (lf 134156727763122) (lf 5570256915)) (node (lf 102265051635858) (lf 14027432139) (lf 3227973) (lf 102265051635858)) (node (lf 15637749897) (lf 48934106603545) (lf 138550948364346) (lf 15637749897))) (node (node (lf 1138699) (lf 30790016974870) (lf 136904835915945) (lf 1138699)) (node (lf 954862087519248530) (lf 35738222010417) (lf 1135043461982863540) (lf 954862087519248530)) (node (lf 213006) (lf 1712209) (lf 3187075) (lf 213006)) (node (lf 1053937981860438154) (lf 136903762026649) (lf 126458870415456) (lf 1053937981860438154))) (node (node (lf 95118293049483) (lf 66524279136281) (lf 129207784521898) (lf 95118293049483)) (node (lf 118207768879239) (lf 6912925767) (lf 68727329235005) (lf 118207768879239)) (node (lf 1008911880453030032) (lf 133605092909203) (lf 117657945423896) (lf 1008911880453030032)) (node (lf 26391433494542) (lf 139103322218701) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 95667176464518) (lf 136902151184565) (lf 15839592656) (lf 95667176464518)) (node (lf 6789122479188201341064) (lf 15638077641) (lf 3277079) (lf 6789122479188201341064)) (node (lf 127005338427527) (lf 16443416725) (lf 123156980039726) (lf 127005338427527)) (node (lf 63225878470707) (lf 15101305049) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 11208417415) (lf 4094074901) (lf 127558852821190) (lf 11208417415)) (node (lf 10403111059) (lf 102816283967642) (lf 66528306159701) (lf 10403111059)) (node (lf 33537051025421) (lf 14832771277) (lf 3162443) (lf 33537051025421)) (node (lf 10994736874783114616842) (lf 53332287332377) (lf 126456722931776) (lf 10994736874783114616842))) (node (node (lf 2885902347) (lf 101717107957911) (lf 136904835670185) (lf 2885902347)) (node (lf 3691192343) (lf 1581240) (lf 2039929) (lf 3691192343)) (node (lf 106113677893785) (lf 15101206733) (lf 102264245534736) (lf 106113677893785)) (node (lf 4094009387) (lf 136903761928345) (lf 136355146301546) (lf 4094009387))) (node (node (lf 1171471) (lf 66524816023593) (lf 1639370194860736556) (lf 1171471)) (node (lf 819738705199775878) (lf 118210990497927) (lf 68726725247036) (lf 819738705199775878)) (node (lf 1482925) (lf 5973385299) (lf 128653061865496) (lf 1482925)) (node (lf 11745443982) (lf 139103053652125) (lf 11745443982) (lf 11745443982))) (node (node (lf 114909770817679) (lf 136902151184537) (lf 15839592656) (lf 114909770817679)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 3227941) (lf 7969822190145161576584)) (node (lf 1035923583082487942) (lf 48384350666774) (lf 117659958689846) (lf 1035923583082487942)) (node (lf 102816619602099) (lf 15101206689) (lf 102816619602099) (lf 102816619602099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7522e1c2f505a1 0x40c14d45c580c2 0x1726204841e8b8f 0x9122e5c3af05a1) (w 0x6bc0f145cd8496 0x40c0cd829c8b9f 0x91a2e8c13703aa 0x11422e9c0d502e6)) (q (w 0x82c14c45d58916 0x176610780088baf 0x12f22edc2550469 0xbb417245dd8456) (w 0x77c02684548bbf 0x8422f0c1a508ca 0xa9c15c45e38446 0x179e1d884d28bcb))) (q (q (w 0x5822f4c4a3092d 0x10e426645eb84ea 0xb24279851a8bdb 0xf4c16845ef8a0a) (w 0x9ec2f545f187ae 0xeae1d585ca8bd7 0x45a2e5c17503b9 0xa4a08bc119000e)) (q (w 0x68c0ef411983e2 0x17d60ba82488be7 0x16ea2fbc3b109a1 0x17e62c1859d04aa) (w 0x14122fdc5130591 0x78a279c15909e6 0x8f400485058092 0x68414e8299014a)))) (q (q (q (w 0x17fe25184d08bfb 0x180614d804f0531 0x15dc301c1ad0011 0x18160d781dc8aef) (w 0x114a303c1af08a9 0x11ac23d46098812 0x183621984248c17 0x534160460f82d6)) (q (w 0x184e0ba81e28c23 0x15ce15382a50ae5 0x14160d685050539 0x11f230ac225016d) (w 0xbdc22045df8bbe 0x91230bc47b08f2 0x11f230cc0d10412 0xa1a30dc2f505f6))) (q (q (w 0xaf230ec15b02be 0xc84239461f83d2 0x654190c47d08f2 0x188e111829a8c43) (w 0x13ec312c53709d1 0x1312313c1590002 0xe94262449f893e 0x13ac27480008c53)) (q (w 0x94c12a856089d3 0x16540ce857889d7 0x15e60b281d88ac3 0x115a315c2570c51) (w 0xd32316c04f00a2 0x18be23c847b05ee 0x136025804d08ad 0xf8a318c2550579))))) (q (q (q (q (w 0x126c272463386e6 0x18de23084e08c6b 0xa4a31cc3710971 0x9a415f463b83ee) (w 0x11de21884768c7b 0x139a31fc1650469 0x14dc28f464186e6 0x168612b85a08a3f)) (q (w 0xb422b4c2a90ad1 0x56c14446438772 0x134c11584ba8c8b 0xe6c2624647899a) (w 0x9140c6817e8c93 0x144a326c2490c97 0x144e16480010c4a 0x7ce0f981f50c4d))) (q (q (w 0x9220fac34505a1 0x17bc0ac43458416 0xc601882d08bdf 0xf961f282cf07cd) (w 0x124a1f3c20b0535 0xeb4266462586e6 0x654268443f887e 0x30409a464f899a)) (q (w 0x194e10584988ca3 0x131232ac2010489 0x10242494657893a 0x196e15882b88cb3) (w 0xb0232ec42f08f9 0xed4168465f827e 0x10a423e43b58776 0x198613084c70777)))) (q (q (q (w 0x7d2321c3b30c85 0x89c14c41f5867e 0x199603181368cc7 0xd2333c1090269) (w 0x19a60458087002a 0x1252335c06d026d 0x18c09c466d8416 0x19c619b847c8cdf)) (q (w 0x1082339c0cd0269 0x19de0b786758866 0xdfa33cc33b07e9 0x9bc123467b85ae) (w 0xb2233fc16d0cfb 0x5c433a451b8a36 0x17c09c417182c2 0x1a0613884d28ceb))) (q (q (w 0x912341c46305a1 0x63426946858146 0x1a2621b84210d0f 0x1a2e25382030929) (w 0x8da28bc5170591 0x8c171468d819a 0x1a4620f868f8842 0x1382349c42f0999)) (q (w 0xe541f846958946 0x1a6624d84dc8d2f 0x1a6e2538203092d 0x12f228cc5190591) (w 0x1a762498499044e 0x138a34fc34308f5 0xcdc23d46a18946 0x114402983068d47)))))) (q (q (q (q (q (w 0x10bc34846a588a6 0x1aa616983328d4f 0x1aae122801f0485 0x1852356c26d09a1) (w 0x35433f46158136 0x13be27780008cff 0x2278c4f10001 0x13ec0ac400189da)) (q (w 0x13ee27e815889db 0x56227ec4ff02b1 0x140c0ac44ff8a02 0xb2628a82c882b3) (w 0x13ea280c5370a59 0x14e416444fb8a72 0x629a80008593 0x145a27ec53509f9))) (q (q (w 0x14c427f45038a6a 0x13be29584ee89ff 0x13c228ac52b0a31 0x8fc2f144f18a22) (w 0x145e00b817e8a23 0x95c28cc0bf046d 0x14b6192847a8a57 0x14c61ac80a90929)) (q (w 0x17ba29ac46b09cd 0x6da215c42b085a 0x13bc286442d809e 0x14e6060866e8a6f) (w 0x1262312c3690c49 0x13ca357c49506d6 0x129434944f3855e 0x28e05183588d63)))) (q (q (q (w 0xb02359c179048d 0x13c429146b58496 0x1ae625184e48d6f 0x173235dc2570989) (w 0x33409c45cd83e2 0x1afe1d986b08d7b 0x1b0613b827d02c1 0x22361c45908f5)) (q (w 0x145429746c58036 0xcca0e2c1c508be 0x119423c445f85ae 0x92c24d84d08a5f) (w 0x26405a46c789ba 0xb6a364c131025a 0xf7c16846cb801e 0x1b3e27386cd87ba))) (q (q (w 0x19f2351c6a307e5 0x127426c467d82de 0xb74218841e8da3 0x1b5636184d88da7) (w 0x107a36bc2270535 0xbdc23c46d985ba 0x1b2c19746db88f6 0x102434e432f8662)) (q (w 0x1b7620484508d97 0x1b7e25483550925 0xb1a370c6350989 0x12ac24a46e38286) (w 0x1b9e0a182c28dcb 0xf46281852907a1 0x662281c46109cd 0xbc42104199805a))))) (q (q (q (q (w 0x175431b4529884e 0xc6435245d588c2 0xa7231bc4090dba 0xa9c15d46e98226) (w 0x1bb6218847c8dd7 0xa72377c4c109b9 0x82c12146f18352 0x1bd619b83f28de7)) (q (w 0x13f627e8507033d 0x5ea283c26d057d 0x1bde210841f0046 0x92412382230429) (w 0x92c1ca84d08df3 0xb4237dc2b907e2 0xea416846fd8872 0x10d436c46ff875a))) (q (q (w 0x107c17786908db3 0xefc1db82d08e03 0x1c0e0818134876f 0xb12382c34f06f9) (w 0xc7c2e1470784fe 0x10e432345c386de 0x119c1684709859a 0x11c623884e68e17)) (q (w 0x84a386c4b109c9 0x1c3e14c829d014a 0xbde16682f70c8d 0x1972323c2090491) (w 0x106c1c94711866e 0x134c268824706d6 0x1342389c27301b2 0x7fc14d471584ce)))) (q (q (q (w 0x1c661c4841e8e2f 0xa6238ac4a70e29 0x1aca38dc20b0352 0x81424b46b381aa) (w 0xab415c471d894e 0x1c8623684e28e3f 0x124a391c46109c5 0x7240da45318a62)) (q (w 0x7bc27d850a8e4b 0x13ee1b582d083df 0x11ea285c46909c5 0x127426e472788ca) (w 0x1cae16683e28e53 0x1282396c103026d 0x8841b285150a66 0xd54252849286cb))) (q (q (w 0x137c1b284d88943 0x1456219847886cb 0xd6a299c207092d 0x176414d472f86ce) (w 0x1cce25884d08e63 0x1392270c46709c1 0x10bc20f47358956 0x1ce60d6829c8e6f)) (q (w 0xa7a39dc2610b09 0x102422b473d835e 0x1d060cd81de8e7f 0xfca3a1c3a50b09) (w 0xe941f84745867a 0x42c08684f08e8f 0x1c7e12d871e8e93 0xab415c821d09b9))))))) (q (q (q (q (q (q (w 0x7940f384ec843b 0xf641ea82d08e97 0xa8412c82b88e9b 0x7940f381588e9f) (w 0x1d4e19e853c8ea3 0x1d561b883670925 0xa723abc07103c1 0x10640f04759835e)) (q (w 0x1d761b383588eb7 0x28a3afc16b0841 0xc6c18340a386ce 0x1d8622b836788a6) (w 0xb023b1c27b0589 0x264098476584ea 0xbf43344767825a 0x602334c08b032e))) (q (q (w 0x5ac0ee47698322 0xa7405282988ed7 0x1dbe0ad86168edb 0x8423b8c0a10011) (w 0x1dce24c8493044e 0x91a3bac1bf0c4d 0x72423c477782ea 0x109c0c8817a8ef3)) (q (w 0xa9415d477b883e 0x115c39284508efb 0x138c19283e28e4b 0x74213477f89ca) (w 0x10bc21047818036 0x1e1619b83ba8f07 0x5fa341c61b0d05 0x101424247878836)))) (q (q (q (w 0x1e2e251866c8f13 0xc6e229831b08ad 0x14c23c6c06d0271 0x1e3e24987550706) (w 0x6a4229c46508a5 0x178c11181610f23 0x2a43c784d10c9e 0x1b123c7c4950926)) (q (w 0x1b160ef81dd0092 0x6843c9c29d0eda 0x138c1b984b88f2b 0x1abc2ee479789ce) (w 0x8f41424799892a 0xb8a3cdc18d0446 0x1024213479d8a52 0x1e860c681dc8f3f))) (q (q (w 0x12e23d1c36906b1 0x11b43b746418c82 0x1e9e0d0829c8f4b 0x12da3d4c2230531) (w 0xb3c1a644b78c82 0x16cc1d285588c83 0x1eb60fa847c8f57 0x9223d7c46108f1)) (q (w 0xcf41fa47b182e6 0x15b41e585b48f67 0x1ede23081b68f6b 0x1d823dcc18d03c1) (w 0x1ed42d547bb835e 0xb1613e82c48f6b 0x1ef60ee81af0641 0x7823dfc3e906b1))))) (q (q (q (q (w 0x1d5a3e0c78102ee 0xd1c16847c382d2 0x7c0f043418682 0x1dc63b883478032) (w 0xf8a3e2c2470486 0xdcc366831f0be2 0x1f260d284528f8f 0xa6a320c2cd0c81)) (q (w 0x198e1138663009e 0x6e23e5c1c903b9 0x1bb23e6c1e10096 0x139a376c2cd03ea) (w 0x11e23e3c4e30f8e 0xd2416847cf885e 0x1f4e0ca82468fa3 0x1f56171800506b1))) (q (q (w 0xb423ebc2470421 0x1f6e23187d98862 0x154a20ac4050829 0x8523eec5950736) (w 0x1f7e113848f0152 0x7723f0c2270485 0x28410a404b8096 0xe4a3f1c2470486)) (q (w 0x12c0f047e585ca 0x10c194805c8097 0x1f9e095813109ce 0xc8426783710d05) (w 0x6440f0437189a6 0x1fa621d83208d07 0x1d92051c3870145 0x6940ef4387827e)))) (q (q (q (w 0x1ec606e87b08fd7 0x1fa23e9c1910fa5 0xea438947e982b6 0x1d400180768e27) (w 0x1abc25e849480eb 0x1fb60b986f880ef 0x1a3e2e484090d1d 0xafa3f7c4050821)) (q (w 0x7240dc47f184c6 0x5823f9c1dd0096 0x11ca3fac26904c6 0x58c0f044738596) (w 0xc1a3fcc05f0fef 0x1fcc23c47fb862e 0x5d40b386168ffb 0x12c03981e08fff))) (q (q (w 0x200e00c82469003 0x1262239c4730881 0x68c0044805814e 0x201e101820d02c2) (w 0x2d2404c04f0d89 0x1e74213480b86ee 0x203604f81148f3b 0xa6a407c2fd0069)) (q (w 0x10b414d4811813e 0x204e06c8244885b 0x139a40ac44b08f1 0x12dc390481788da) (w 0x72414c481988da 0x20760ff81609037 0x452287c4ff0a1d 0x207e3b6829d00a2)))))) (q (q (q (q (q (w 0x13c2410c1af0f25 0x13c2411c107020a 0x7c1224825817a 0x912413c20b0de6) (w 0x20a600f816d103a 0x20ae20582e10849 0x12ea401c01b1005 0xc82416c20b03fe)) (q (w 0x36c122447388e6 0x91c0b7881c905f 0x7dc11b4831848a 0x99c13881609067) (w 0x20de14184d0906b 0x20e61378167048d 0x15b241dc2010485 0x20fe09b883d8212))) (q (q (w 0x16b2267c4a3099d 0x11b40b04841880a 0x210e15f827704fa 0x1c82360c6c1057d) (w 0x1b0415f84790996 0x2fc2ab48439086 0xc7c1a64557819a 0x4ac021805c908b)) (q (w 0x6e40ef48478262 0x162a424c0030036 0x15fa2c5c5530182 0x155e2ab85510182) (w 0x15fe0b280bf0ab9 0xcd2425c3f30b55 0x1b92426c2d700da 0x94c15c46e5840a)))) (q (q (q (w 0xa4c01f819e909f 0x35c004419f8522 0x2044004485181a6 0x90c122801f0cc6) (w 0x1e32331c2270456 0x196c2b748538172 0x426084829290ab 0x1f617c807d0065)) (q (w 0x125a42bc14f0585 0x57c32248598416 0x216e0ba87ca8c8b 0x111a279c2ad09e5) (w 0xf1428d485d8336 0xe8433c43c5878e 0x217e24087e28cf3 0x218620f82ed0d21))) (q (q (w 0x22431c1ad0531 0x6c40ef48658222 0xb8a026c04d10cf 0x14a629484270f02) (w 0xfc2434c17303c1 0x13a2377c2b90dde 0xef4268486b821a 0x21be05c813890db)) (q (w 0x11ea438c7db08f5 0xf0c20048738696 0xa4c118813490eb 0x1264357835890ef) (w 0x21ee35f81f490f3 0x1d0614a805f0e81 0x78243ec13f0585 0x58c0ee487f80be))))) (q (q (q (q (w 0x129c13b84d09103 0x221606484e89107 0xafa084c2a90211 0x1b6c36642a98446) (w 0x2226236888789ce 0x11f2445c24b0571 0x1da2446c2fd05f2 0xedc269488f8036)) (q (w 0x584140846b0876 0xd04200489188da 0x184613a86109127 0x4e244ac3fb0585) (w 0x43427480690192 0xaec43b874b0216 0x93415c40698572 0xc94168406980d2))) (q (q (w 0x4e243bc47b0c36 0x4cc11d48978466 0x42c435489983b2 0x221244dc4ed10d7) (w 0x6741484885818a 0x227e0548210913b 0x762450c46108f5 0xdbc43b48a380da)) (q (w 0xb2429383a690ef 0x11f423786fc8593 0xd0c3e8452788f6 0x222a3e8c5270dfb) (w 0x1a6437d48a5854e 0x90c02587708d33 0x1f1237dc1750eee 0x1f160b387718096)))) (q (q (q (w 0x22453c4050911 0xd2423b48a981a2 0x10c41a4847c88ef 0x22b623086a09157) (w 0x134a23bc4770d9d 0xefe1398435077e 0x4dc09c801110d5 0x11e2367c06d03b2)) (q (w 0x10f416848af832a 0x1f8e0b387e29163 0x17121b8c37108f1 0x14dc0fe45c583d2) (w 0x14de00b80fc83fb 0x18c2459c37b07d5 0x58c0e948b583d2 0x2e414e82470336))) (q (q (w 0x74e09b81390206 0x1ba245bc1730ee1 0x19d40f046e9835a 0x427c810e8ceb) (w 0x58c0cd81d88003 0x13e6081866a821f 0x196a45cc1c90539 0x16f42ce856f0bf2)) (q (w 0x22ee0f085748bf3 0x74602f816303a2 0x15d204ac09503f9 0x143c15941fd8f1a) (w 0x143e01780848567 0x22f60d0866b0ae9 0xa6245fc43b06e1 0x1a5c26848bd917a)))))))) (q (q (q (q (q (q (q (w 0x230612684ec8d2f 0x15d2461c1d10475 0x6bc0fe48c58f4e 0x1ac00048c7853a) (w 0x1ed41f948c980ce 0x1d4e3a983f29197 0x15d22a6c7450a99 0x48c14d48cd80da)) (q (w 0x23460e4847a919f 0x1542469c1a103bd 0x155239dc4eb0e76 0x155a275c4eb0b42) (w 0x3043c6455586f6 0x23560b381e08b43 0x48c38686b90425 0x9e426848d78222))) (q (q (w 0x119c02e44b18962 0x1c05681b7025e 0x1ae427382130392 0x185405080fc91b3) (w 0x193c2ff84af0426 0x84e258802d0502 0x58246dc4a30a61 0x3f2109c4b10426)) (q (w 0x58246ec02d0502 0x14d416848df8c9e 0x12bc21c86cd11c3 0x187a471c4d109a6) (w 0x74e0f481d30496 0x2396137826502c1 0x912473c66309c5 0x1840e948e991ca)))) (q (q (q (w 0x236646c829a80c3 0x14f2216c42d0531 0xae2475c54b04aa 0x10f423e48ed84aa) (w 0x118440d81b691df 0x1e5a478c2990c02 0xa6c0b0820b1172 0xcca3cbc26f04ca)) (q (w 0x13e42ba48f380da 0x2144354839291eb 0xd3416784bb091e 0x1b421c847b066e) (w 0x13441f583b10aea 0x7241f583b10bce 0x57c14e829b034e 0xddc30a44bb91ea))) (q (q (w 0x1ed435185aa8d53 0x23d425d88b9027a 0x1b6c422847a8977 0xa740e3812f108b) (w 0x12ec07688f51172 0x12408a48f782aa 0x7240e5876d010a 0x23e61f9833708f6)) (q (w 0x1ed447c88b90d45 0x16f442a859c91f3 0x3cc47b813d11f2 0x582079c4bb0496) (w 0x4dc08186d70876 0xec4268857500da 0xa040b044bb8bce 0xfac25d885584f2))))) (q (q (q (q (w 0x225c0eb40f381e6 0x58225dc1e90c3e 0xcf42a248978dae 0x160247cc3f311ef) (w 0x15140f485b30c62 0x95432d48fb8b36 0x23fe2d9856d11fb 0x1614480c2b10ddd)) (q (w 0x166c2da88ff0aca 0x23ec09e85f90f6a 0x1522079c57501e6 0x66c0ec81650cba) (w 0xcdc09b8103053a 0x15962ba84bb07e6 0x1d4a0dfc1bf0565 0xace2ba806d0aca))) (q (q (w 0xace15987450a81 0x23c22b2c8d90539 0xf0c273856511ae 0xec425881550566) (w 0x1512159c0f307d6 0x96c0df45658976 0x187c15d81d504be 0x159429e858503d2)) (q (w 0x1b408e859b09aa 0xacc2ba828b02aa 0x224444341bf81e6 0x169c0aa83b10962) (w 0xace07988b3037e 0x151c15988b50b75 0x15d40df859d0b06 0x34c04c88dc837f)))) (q (q (q (w 0x180414d811502c2 0x2661d884b10426 0x84e23d834307c5 0x205c390846d095e) (w 0x4f41f580998132 0xaae15582b88567 0x11b440b83730425 0xd0c31942138e42)) (q (w 0x118445084e709c6 0xa743b681148687 0xaac276453d836e 0x32429e803709d2) (w 0x10b40f88237018a 0xaf40f281e70686 0x15d42b685b304aa 0xaae2cd85810426))) (q (q (w 0x3cc0df813d0566 0x2cc29b817e81e7 0x91c0c883b10e26 0x6fe13985e701b2) (w 0x1862cc80610a85 0x55426881bf1059 0x22cc03088130762 0x1862ba80f304e6)) (q (w 0xfac1d888e302a9 0x186079827300c2 0x6fe20d835b0725 0x3f4013817f0e26) (w 0x134412381910d52 0xec406c85e70416 0x18409e83eb1026 0x18607982730c32)))))) (q (q (q (q (q (w 0xd12159c853048d 0x15121a1c5d7021e 0x74e2ba806d03a6 0x3ca1a1c0d90685) (w 0x16d20e9c59b03a6 0x1ca229bc56d1202 0x16e42de856f0562 0x1b42d983430a6e)) (q (w 0x64433843438f6a 0x207413782471096 0xe4a29bc21311d2 0x3f416882e506da) (w 0x64423e83ab0692 0x9bc33f82471062 0x14d4474881d005a 0x36429b83c3102e))) (q (q (w 0x14f640e88e88a6f 0x1842ba85370685 0x74c09e80f307d6 0x21ac3a540618b36) (w 0xa3c0ea40f3826e 0x1bac2da41d3826e 0x12ec2c0434383d2 0x1e1a25dc06d0a8a)) (q (w 0x1f7c0c883930046 0x204c2f384d1048e 0xec425d80d904e6 0xe741e844bb8aea) (w 0x58c12582468a6f 0xfd418a85368acb 0xcf403c867907e6 0x7a42d9834309aa)))) (q (q (q (w 0x75c2b282bc862b 0x12ec18a85448687 0x1842ba806d0b1a 0x16ac1f58155023a) (w 0x12ee036883e862b 0x15be2ba85378b1a 0x166c18a813d00c2 0xc5621784d280c3)) (q (w 0x16942ccc0cd0b01 0x91c087829c8b4f 0xc440e2410f8206 0x13420e2c4d909ba) (w 0x69c14e43118dae 0x16e6089886489b3 0x4522dec0590259 0x4a22fcc003000a))) (q (q (w 0x58230fc29d038e 0x1408d4633844e 0x10ec269467f8006 0x1c4e1ef84708daf) (w 0x1392394c18f048d 0x15842df47538c66 0x15d403685d08ac3 0x59417382da8b7f)) (q (w 0x1040ec83350662 0xa74000851d0336 0xa2c1bd82b109e6 0xfc00042db8206) (w 0x8c411983cb1132 0x4dc16d82b90d32 0xa2c09c80c50192 0x1c44198423180da))))) (q (q (q (q (w 0x40b280410b5a 0x2640cd811d03b2 0x40c2c0828b053a 0x31406485b5026e) (w 0x16042a281390462 0x7a42ba806d07d6 0x2662ba85bf03ce 0x82c1bb81bf02fd)) (q (w 0x3fc07d8191002e 0x91430c85e709a2 0x26406c8273048e 0x2661f580610762) (w 0x16ca0dfc43308f9 0x9bc41840998132 0x222410942318a7a 0xdc3db84768797))) (q (q (w 0x4740b280010b5a 0x66c1e582ab03b2 0x40c16d829d0b6a 0x1e3406280c9026e) (w 0x15d4036828b0572 0x79c0f485450b02 0x15d42c082550c62 0x5961f58099097e)) (q (w 0x13dc2da82ad09fd 0x4412380cf0f2e 0xa740cd81d902c6 0x79c09b81030122) (w 0x3942e8878d03ca 0xdec25f822f00da 0x4da067c57501b2 0x36415c824b021e)))) (q (q (q (w 0x5942ba806d019e 0x3ca04cc3eb0132 0x1b43c681d30192 0x1a42c685750542) (w 0x1a62c0858d0aea 0x64400b87870725 0x134412380ff0fbe 0x36413985e71026)) (q (w 0x1a62d983b100d2 0x33e13282031025 0x2641f5806100d1 0x4dc14786ce80c3) (w 0xa8403681d30e96 0xccc185830480d3 0x4340ce8013066a 0x4dc28f86cf10d6))) (q (q (w 0x1e3415d825b0e96 0x1634034806d0572 0x4e04c80610aea 0x18630086ab0011) (w 0x1a612280d110f1 0x1082009c0130b55 0x1b5a04cc195031a 0x129c26840f38502)) (q (w 0x118c34f410f84f2 0xf601e84ee82cb 0x12520c7c18f0a2d 0x3fa0e9c493113e) (w 0x166a147c26f0e52 0x2e40fe40138026 0x131424d87208557 0xb6e0cd8296855b))))))) (q (q (q (q (q (q (w 0x4a19ac83f0b19 0x21f429b43cb8586 0x205a23bc0130aea 0xafc2f5846d108a) (w 0x13fe39688b889ef 0x4c161814909ed 0x145e13a82be89ef 0xafa13fc27f057d)) (q (w 0x16fe0b0851f84f6 0xfcc19b84ff08f5 0x145c09f85bf0f6a 0x15d400983cb00da) (w 0x4e2d5847709ee 0xb1a09fc26b057d 0x52416142c78292 0x91435588a88797))) (q (q (w 0xa6c300811488ef 0x13fe38c868889ef 0x584161821302a1 0x98c1f681cf0026) (w 0xb0a109c2bf04d2 0x11b431745178246 0xfb40b087130dce 0x17461d285948b7f)) (q (w 0x84c13182690b7d 0x152c1d2853a8427 0x14ee1f883f3067a 0xfd2109c213057d) (w 0x84c2cd454b8ce2 0x16fe13387328427 0x18662b183a50b81 0x18be1f687b507e1)))) (q (q (q (w 0x15122e8c5d10aa5 0x18bc3d986718dce 0xfb40e780130f56 0xfc2136c2bf04da) (w 0x9b42cd43ed8f56 0xdd405a42138426 0x1a02136c129025a 0x57c40c462f8876)) (q (w 0x1a7e00c83448d33 0x1aae2a287ab0f65 0xf8215ac2b50425 0x37400446cf863e) (w 0x4242b846d781b6 0x582084c5950b82 0x10cc190457184d2 0x34432a471182b6))) (q (q (w 0x199e333856c8cab 0x20c04382f90069 0x65e0cb880e806b 0x155203ec01500f9) (w 0x44c26c42f9845e 0x136621b84fe8227 0x22fa27fc0a11021 0xbd417b45559086)) (q (w 0x1c4e0e4816085ef 0xafa131c2630581 0xb5c2d645718ae2 0x824004471986fe) (w 0x11ce23986168e53 0x1f8a396c88d0065 0x9a437d476d82ba 0x1e5e3e681dc8f0f))))) (q (q (q (q (w 0x12a104c209105d 0x83441747b782ce 0x1f7e03788668f9b 0xd60ef81c70069) (w 0x192e105864b0689 0x125a3f1c7290535 0x984262480f86aa 0x4a609e81289023)) (q (w 0x4dc0ac800d0079 0xa5412d825f037a 0xa9409a877d0572 0xa4c05c85cc801b) (w 0xb4201ec1350572 0xc64183425f8c16 0x17361308648852b 0x1dba305c16703b9))) (q (q (w 0x1ce43f1477d88ca 0x1a1605486849033 0xbbe17782f301f9 0xbce21e803105fd) (w 0x175a416c157108d 0x2944024831809e 0x211631283e0900b 0x203a433c2b10acd)) (q (w 0xd5c24c480f8952 0xb92446c20d110f 0x6742e2489185e2 0x17162178700833b) (w 0x15f2380c4610d49 0x1fcc23d489989d6 0x22a60318544913f 0x190436748b38272)))) (q (q (q (w 0x156405f866e916b 0x179245fc5810a8a 0xb341f048d784aa 0x6742a248d98596) (w 0x1c41068008833b 0x1024192884491bb 0x1b1c15c48458c6e 0x14b618f852c91c7)) (q (w 0xa9c37788e30b65 0xfa41e185ab0b36 0x197435886ce91c7 0x1fd63fa82be8d9f) (w 0x2843f248e98efa 0x21f43d547e5800a 0xf942d583c307e2 0x11fc383866891e3))) (q (q (w 0xc9c192831f0286 0x1894193c3e111f2 0xf0c47886cf0816 0x14ea23fc5ab07ca) (w 0x178c10886e3070e 0xda41b984970fca 0xf0c474852d07c2 0x11fc42288d907ca)) (q (w 0xa2c1f488e30b56 0xcec361836488ff 0xfcc1f883370672 0x16ac23f84bf06cb) (w 0x16d41f484810786 0x13443f285e288ff 0xda41b984970d5a 0x178e1ab82108a77)))))) (q (q (q (q (q (w 0x204a288c0a10a21 0x105c249466984e6 0x9dc2f146c3899a 0x1ab42688493092a) (w 0x1ab62e188768bc7 0xfb42d5447f88fe 0x2b406980f88dc7 0x4d4049829290ef)) (q (w 0x15b441e82a5001a 0x22049c5b3001b 0x227c045884900aa 0xbc09e88771112) (w 0xcf43d585450026 0xa2c1f983f1066e 0x212636683e90b56 0x11fc1e1859b0126))) (q (q (w 0x1b6e23086da8127 0x102419286df07c5 0x1b6c36646378c6e 0x238e1f485aa90ef) (w 0x166a395c2cb0e55 0x13b2006c5b3001a 0x1f1c23d48f184b6 0x1b6c168446188c2)) (q (w 0x21dc00643dd87ba 0x1dfa006c09308fe 0x1b7c3bf409386d2 0x10e436648fb8816) (w 0xe3c28885e891ff 0x24c36183928a23 0xa2c2ff85110946 0xfa425188fb07d2)))) (q (q (q (w 0x3425184cd11fe 0x11fc00688ad08fe 0x105c20e87fc801b 0xaa410880a10726) (w 0x14b41f18625101e 0x12ec2ba409387d2 0x1262049c28b0126 0x24c20587730fca)) (q (w 0x24e1f4872b0516 0xda425dc52d07c5 0xfa423f800d0126 0x17a63f282108127) (w 0x1cac23f84610125 0xf0c424409387d2 0xf7c1ee847f0126 0x227a049c47f0126))) (q (q (w 0x5d40b087cb0f8e 0xf8c312840b0f0e 0xfa439587f10a5a 0x15d415a85aa87bb) (w 0x11fc14583dd056b 0x1cac23f846107d2 0xf76049800d07d2 0x18f43f8888902c1)) (q (w 0xf74049800d08fe 0xda428883928127 0xc9421a841705a2 0x58428586a10816) (w 0x133432785e304ee 0x3404984a30bfe 0x12ea006c47f0516 0x24e00683f706de))))) (q (q (q (q (w 0x24c1ef83ab0dc5 0x3423f83c307ee 0x11fc366809287bb 0x3600683dd075a) (w 0x15e2049c8570a89 0xfa41f243ad80da 0xdbc32e83c087bb 0x6840b043e591b2)) (q (w 0x233c14e8417840a 0x1ba439844618246 0x142e29686fe88ff 0x105e14e84170535) (w 0x11fa288c1770ead 0x15e6288847f8b72 0x15e42d583c311f1 0xf7400683e90b1a))) (q (q (w 0x16e6376874c8af3 0x170e32e85c30d9d 0x3760bc80dd0689 0x175c1f3804f10c9) (w 0xf9231ec0dd0bc7 0xdbc1d883e1063e 0x8742f743e58d9e 0x7941ce83a10672)) (q (w 0x18c41f883f303ce 0x163431e85b30b02 0x16e42d585c30aea 0x341e185b50b36) (w 0xf820f2c57907ba 0x18941f481e78a5a 0x7960f283a18816 0x15e6216820502c1)))) (q (q (q (w 0xafc09183e70c39 0xfa400985790586 0x118416145798e22 0x16341d087110af2) (w 0xe861ee81e5001a 0x16aa1f2c5b907c9 0x102c31283e9064e 0xf0c0f283a107ca)) (q (w 0xe3c1a241e587ba 0xb840bb8426864f 0x44e08981608743 0x197a1f2c0bf0f19) (w 0x60c208427b84f6 0x140427982bd080e 0x7142fd851b0982 0xce4157839d0856))) (q (q (w 0x19e437783f10e3e 0x21142c7859107e6 0x12041e1858907d2 0x165c2ca81e50886) (w 0xaa42f441c5801a 0xdcc1b788e9092e 0xf8446c884506d2 0x7940e2852d07d2)) (q (w 0xc9418c8606838b 0x1bc45a847c8553 0x77c0b480090ed2 0x83c3be816103ba) (w 0xdcc42c8497040a 0x211415483e106d2 0x7140f281af07d2 0x8dc2bf8234880f))))))))) (q (q (q (q (q (q (q (q (w 0x15443a183f08823 0x104639d84110b06 0x167c2be88990c7d 0xdcc24b81f10822) (w 0x4c29683e106d2 0x211420383c30aea 0x11ea203c1e507d2 0x50c14e88b50896)) (q (w 0xf8431282c30246 0x7141ee84070a5a 0x2162091c1e507d2 0x79c203c36906e6) (w 0x7141f481230823 0x165c1b2858e8247 0x584362861e838b 0x125c327820f08c2))) (q (q (w 0xda41ba83730e3a 0x6bc15483e10dfe 0x1c74327883686cb 0x79c215c36906e6) (w 0xf741b280130a16 0x48c25f83e9038a 0xf0c240800d03ca 0xf8437f853a838b)) (q (w 0x79442288d90246 0x79e29681c507d2 0x237a1b2c5170de1 0xf841b483730e3a) (w 0x79c1b286ad0a5a 0xfa409183dd038a 0x119435141c583ca 0xf0c38a862f02c2)))) (q (q (q (w 0x48c285800d0b1e 0x10441f481c503ca 0x1632091c1c507d2 0xdcc39141c5801a) (w 0x796091852d07c6 0x1bfc2f641e787d2 0x12c2ec43658d9a 0x10cc37a847c86d3)) (q (w 0x203c102872102c2 0x16ac29683e306e6 0xfa40e281230786 0xc7c395825e87bb) (w 0xf7420586df07c6 0xfa40f283e90246 0xe84218882a87bb 0x15121f0c47f02ee))) (q (q (w 0x1cec15e81e91156 0xf861f085750026 0x10f423e83371095 0xf0c3d281610823) (w 0x1b341f0840b0dca 0x7141ee812307b6 0x16041f2855887c3 0x11862ba80130863)) (q (w 0xf7436686db07c1 0x13da1f0c59b0246 0x15d2279c357091e 0x1fc16981e111e6) (w 0x63423e8425066e 0x203c10281610866 0x18740a8852d07c6 0xf841f482c3057e))))) (q (q (q (q (w 0x97a280c123038a 0x102c36f83e3063e 0xfa439581230a02 0xafc3ca85ea84bf) (w 0x7141f0825f0026 0x1044143425f87d2 0xb0c4678205057e 0x97c36683e90786)) (q (w 0x21f409181c507c2 0x79c12fc3e104be 0x79e091825f10ee 0x128c3bf836f0855) (w 0x1e540b0425f87d2 0x12c4009864f063f 0x7141f4825f0762 0x210c09181e70946))) (q (q (w 0xd9212fc12303ce 0x79c251825f07be 0x20c41f341e78246 0x6dc009864484bf) (w 0x175c12f87b1104e 0x82c1ee83db0bc6 0xd960f38123038a 0x48a0f2c3e903ca)) (q (w 0x48c0f286cd0db6 0x5b432541e586ca 0x6cc0b086d7068a 0xc64154845511ce) (w 0x101c31b83e3064a 0xfa409181e70e36 0x4fc2e883f08553 0x341e183e90b1e)))) (q (q (q (w 0xe4a006c1e703ca 0x9ac205841d0782 0x82406d888d0c8e 0x1dfc39584f709e6) (w 0xb0a09fc4070416 0x7941f4813f119e 0x79c006820b0246 0x233c1318570827f)) (q (w 0x82c09f871b0552 0x360f381e5001a 0xd5c06e825f0011 0x91206ec4a310b2) (w 0x1c6c41a85ff0146 0x82c42c80dd0816 0x1a82051c4a30f16 0x28c0e240dd864a))) (q (q (w 0x3609181e7001a 0x9243d880db0011 0x20743d482448147 0x77c2ba40db82c2) (w 0x4fe252864e8247 0x6020a3c1470585 0x60440041c58036 0xcfc23a86a483cb)) (q (w 0x77444781de83cf 0x16b422f85a48413 0x6bc40f845684c7 0xc6622587a08553) (w 0xc961cf83a30a35 0xd9613387e109a1 0x13ea100c201105d 0xdbe26984d10872)))))) (q (q (q (q (q (w 0x13c21eec0bb09e1 0xcc41e283e18082 0x11ac37f43e387e6 0x9c4317847906e2) (w 0x144a203c15b0876 0x1dd21b0c361012e 0x24401f8011030a 0x4e409b81d703aa)) (q (w 0x9bc0cc40118436 0xaea0c2c16f0866 0x4d2008c2bd0022 0x23e05d80e9011e) (w 0x202209dc05f0275 0xed42004199800e 0x218a10dc14b03ab 0x5d42134411847a))) (q (q (w 0x84e109859c8857 0xaa2279c2650489 0x22ea154c7bb0dd2 0x11f227dc05f00da) (w 0xedc07945018876 0x142e3bc81de876f 0x2262289c7a90e1d 0x199c2c645178e76)) (q (w 0x114418b86a48a5b 0x3d43a68400862f 0x3d602c808b005e 0x194229dc4090551) (w 0x138432145718b8e 0x228a270c4d107ee 0x9c044457982c6 0x1d3410d457d80e2)))) (q (q (q (w 0x21c0448329005e 0x49400c80f8810f 0x15fe013808b0112 0xb8a2c7c05f026d) (w 0x74411c459d803a 0x1abc053835883a3 0x16e6102829b0932 0x7160ef81c503b9)) (q (w 0x78421182ed0b39 0x108e219816b037e 0x5822cec1a10d81 0xe400045158a2a) (w 0xe60df81608003 0x11f2008c0650021 0x6bc20540658dfa 0x87c31345c38532))) (q (q (w 0x3a40c4800b0382 0x4e407582bd011e 0x7ac0f688f08017 0x1d82047c2bb0572) (w 0x2c15c40e98812 0x3ae30881608017 0xd4a10fc1f7052d 0xa5e1bf838106be)) (q (w 0x944151889b026d 0xaf415d80c9049a 0xa8427645c78272 0x174609988850526) (w 0x4d411b886b1181 0x19c03581f30ba2 0xaf42e382a304a2 0xdb409741f38576))))) (q (q (q (q (w 0x3f403d80fa84a3 0x8fc45b87288b8f 0xaaa2e8c0b903fa 0xaae2e882410a0a) (w 0x17462d887890b5d 0x150e2a4867b0a85 0x109a1b5c36b06b5 0xdac26845e98722)) (q (w 0x18b414e436b8e5e 0x17fe31285308bdb 0x9a60b382690ee1 0x12ea303c7f102c1) (w 0x138c27383731112 0x13ca1b9c7f508da 0x9ac1f644bb8406 0x1f2c30b44f38df6))) (q (q (w 0x18763cc85b08c23 0x1df422c840b0da2 0x13cc2da823d0ffe 0x9a42798611057e) (w 0x1aaa279c3730b66 0xafc13587b50dce 0x16ac283837309e6 0x9ac134860684d7)) (q (w 0x2e408c824484d3 0x9a613482b48233 0x5d43ce878103c1 0xad62ce81de84d7) (w 0xdce0b081670f2d 0x91a08cc1190269 0x6c34f42ab8556 0x13fe27f800889e7)))) (q (q (q (w 0x2283c8b10f59 0x1e404880cb023e 0x633280630cde 0x9c403cc2ab0485) (w 0x342ff411f82da 0xaae13286548487 0x155212fc25f09fd 0x2a43f2427d84fa)) (q (w 0x13fe09e857e8153 0xd2179c2cd05e5 0x56c13e403582b6 0xbce1a482f284fb) (w 0x3d2043c13d010d 0x37427240f5827a 0x376251843505a2 0x139a1a4c0750049))) (q (q (w 0x4f404145558e26 0x16c1d580f88107 0x9c14d8083024a 0x199402f8545027a) (w 0x1512041c0d7026e 0x5342d285590a72 0x49613483e9029e 0x17c03687eb0ae9)) (q (w 0x49609282c2829f 0x1d82134c83d0b19 0x1b413145398352 0x16bc0ce859a8aff) (w 0x6c43ed8608833b 0xe842cec5c90012 0x10241ab838d06aa 0xe342ce45ff8cb2))))))) (q (q (q (q (q (q (w 0x12b425586cb06ae 0x1d7a2cec4090742 0x181e3e481610866 0xc6423c46098812) (w 0x18463fd84548633 0x11940d285e108f6 0x176440782d08bc3 0xb843f9804b08d6)) (q (w 0x5ac23c871105ba 0x11ea307c4330c1e 0x23ca18bc463062e 0x172416981bf066e) (w 0x11942ba81610866 0x6fe16786a50c0e 0xc17288530725 0x6d2303c76105a7))) (q (q (w 0xb4e0e7860705a6 0x2411f801d0725 0x59c3db81e10ee2 0xd5410582d30aea) (w 0xb3435781bf0152 0x1a9423281610eaa 0x2fc2c0423f859e 0x17b43b042d38ab2)) (q (w 0x1dcc15484608bdb 0xfa40df80a9047e 0xd543578755059a 0x16cc3158580837f) (w 0x14ac2dd423f8ab2 0x8fc295c5830ab6 0x7401181e0847f 0x181e06b83930b77)))) (q (q (q (w 0x24313c1ad0f25 0xfa405480130c0e 0x12840f88773047e 0xd54249849b07d2) (w 0x1d5416686af0152 0x1eac408859a8c0f 0xb92317c5b30ab2 0x4c06c83930b76)) (q (w 0x181c09285ab0c5e 0x12843aa82cd07d2 0x16ee1aa84930936 0x181e0ba804b0011) (w 0xfa400983a1111a 0x654142462f8b76 0x10840f080730b8e 0x1bbc2b98866850b))) (q (q (w 0x4242cd86378b6a 0xcc09e87b50213 0x5ac3cd80fd01f6 0x1dcc00380a1050a) (w 0xb3400983a10c5e 0x128435781f10eaa 0xd54249837707d2 0x4ba142c5bb0dbe)) (q (w 0x7c411f462f80b2 0x126c1f484a10d5e 0x8fe14283550926 0x46c08b80430261) (w 0x154c13085948087 0x163413085e4822f 0x84e10985b50ab2 0x84c2ba83a10c0d))))) (q (q (q (q (w 0xa1411f888d0b66 0x16ec25086df07d2 0x1c4414382be847f 0x1b7c2dd81bf0942) (w 0x11e2142c23f024a 0x7840ef841b0e26 0x56c00983cb00e6 0x5840dc876a8797)) (q (w 0xe4c14280130796 0x1dcc00280070142 0x1d541f4823f024a 0x16ec0df83550d5e) (w 0x176211fc3e90b56 0x8fc2dd83a10c4e 0x13e414e42858d5e 0xe4a0d3c1a70797))) (q (q (w 0x12861708427003e 0x5820bdc71102f5 0x5ec2108433034e 0xa142ba84a10bb2) (w 0x6fc2dd823f0416 0xd543aa86df0d5e 0x1dec0b5831e82f7 0x5ec34e838d084e)) (q (w 0x205c0b041a78416 0x6fc0b58368837f 0x205c2358514847f 0x8fc3bd82dd05a2) (w 0x69c105817b001a 0x124c2648392834f 0x10bc3ca86f6847f 0x82c0d384d902c2)))) (q (q (q (w 0x160c1f2855a834f 0x82c1f28580850b 0xe8400985750ab2 0x139a0d3c3e9034e) (w 0x10bc25e43699036 0x109c0c8816106d2 0x126424a838d083e 0x69e0bd800d034e)) (q (w 0xe8624c838d0e6d 0x58420f84710fb1 0xe34213841f0322 0x3424c83a100ee) (w 0x4bc29b43a182f6 0x124042815688e3 0x11d42b7812f0262 0xfa4009800d0396))) (q (q (w 0x13c0e64085824a 0x15c0068085025e 0x5ec05a81970ade 0x5bc0b081790012) (w 0x84421381750026 0xe841c6841f06ae 0x205a027c3e9034e 0xe441234085801a)) (q (w 0x65e21084270996 0x11d61c4841b09a5 0x11d411fc23f083d 0x124c0cb8241047a) (w 0x5bc2f48246832f 0x12f404281610132 0x124c1d0817b032e 0x1b4c4704085809e)))))) (q (q (q (q (q (w 0x3a204cc17b001a 0x11bc23c40e9834a 0xb4411f87830836 0x1a7426c86d902c2) (w 0x2143b980a10132 0x5ec0d383a1009e 0x16dc1d68582809f 0x5840d281c4810b)) (q (w 0x1aa444380b68133 0xca418e84508143 0x2408f84bc832f 0x232a0d3c88d0cda) (w 0xbfc0ab8337108e 0xac16f808505e6 0x2d413e82d10dfe 0x4c027800d000a))) (q (q (w 0x69c0cd857507d2 0x10ec0bd8761036a 0xc5c352846502c2 0xd5c10784988057) (w 0x21417986aa841f 0xb4434e82df0706 0x69c10780090056 0x5ec3b081b50336)) (q (w 0x1a942328161009e 0x15d41f48013062e 0x69e41685368057 0x340d9804508e1) (w 0x1c05a862d0aea 0x5ec01583e90026 0x11f419b83308057 0xb4421e857500da)))) (q (q (q (w 0x1a94232816102f6 0xac22b8301062e 0x19fc13688ca8057 0x1cc02e8157000a) (w 0x1bf42d581b103c2 0x14043d0818d066e 0x186c1db827d09a6 0x74c16884bd087a)) (q (w 0xac154817b07d2 0xc5c352846502c2 0x1c435585aa808b 0x101c3b8800904de) (w 0x7843db888d07d2 0x584015804502ce 0xae18b86a508ca 0x1a741c787d30641))) (q (q (w 0x194a022c15b0fd2 0x5ec02241b3864e 0x1fcc00940458056 0xcd20dac2890c2e) (w 0x17c0e3823f825e 0x12c0f081dd0236 0xbfe021812a85bf 0x1f440ab806d066a)) (q (w 0x9cc05a82df0aea 0x5ec0068161036a 0x22341f4802b009e 0x91c0d98045024a) (w 0x126024811a836b 0x49409887d102ad 0x55c08d812a85bf 0xb7c180c05900ae))))) (q (q (q (q (w 0x6cc092800d07d2 0x1140b0888d016a 0x3640bd838f0d3a 0x21fc19a41b5836a) (w 0x6cc0da82df8ade 0x9041c784988367 0x5cc2f98008836b 0x11444681610ade)) (q (w 0x90619a805f0366 0xae422c84c109b5 0xcf4153876f07ea 0x16340b085450b36) (w 0x77c03785b50b66 0x8f42fb85ab100e 0x223402784950012 0x4c0b98045024a))) (q (q (w 0xe4a11ec1b307d2 0xec42f3848f1122 0x8f425e82730cd2 0x5ec1f4801302e6) (w 0x6d60d981b5009e 0x77c09781a30235 0x8f603780088347 0x55c11e83010345)) (q (w 0x49418081730262 0x5fc33f812e863b 0x340b08301063a 0x11409283e9009e) (w 0x6d405a82410366 0x15d20dac88d02f6 0x175c0b9819b1146 0x9060b181130012)))) (q (q (q (w 0x4542fc886302fd 0x6d410583e70482 0x13c44680450366 0x16ac0d188ca808b) (w 0x141f4800d016a 0x149c19b81df038e 0x6c3ca81d3097a 0x13c0ad817d0302)) (q (w 0xb220bfc17b008a 0xd8c2d6841305d2 0x16ac21483f307ea 0xcdc0bf80e50347) (w 0x132c1b785270612 0x12f41c184bf0a16 0x6c3ca81d30ee6 0x58c0be8181000a))) (q (q (w 0x13c0bd83e906f6 0x68a0bec15b008a 0x8cc2f2417f897e 0x4e42c0858d0b36) (w 0xafc184817f0b6a 0xdec21c82d109f6 0x132c0be804f07d2 0x5ec02281d3097a)) (q (w 0x13ec169813882ff 0x5f40bf80e50347 0xfd42d5417f808a 0x6d640280488367) (w 0x68a119c17d05bd 0x1140e984bd04fe 0x1ca0d1c17d02f6 0x2d4120c005000e)))))))) (q (q (q (q (q (q (q (w 0x126213fc1570256 0x8f41ab812f0136 0x6d4006805900e2 0x5fc19b889e8593) (w 0x4b409780ed0bce 0xb2413f81dd038e 0x341f481e1036a 0x74c25e817d0056)) (q (w 0x68c119817b008a 0x2d404d888682ff 0x4ac4028042836b 0x68c119800d02ae) (w 0xfa40bf8013036a 0x74c25e87d102f6 0x54a021c04502f6 0x5420a9c1570c5e))) (q (q (w 0x71c143812f0fa2 0xfa40a9829d057e 0x10c0ad8045001a 0x2120a8c17b036a) (w 0xa742ba819b0d46 0x187c3da815b082e 0x13c1f488b902a2 0x5ec0da8043008a)) (q (w 0x15d40d081e2810b 0x40c09b805f00da 0x216021817d010a 0x21400981a10389) (w 0x13c1f4815b0086 0xb641f14043808a 0xccc04882e90b5a 0x18c332866f0f66)))) (q (q (q (w 0x2162da88f70a8a 0x5461f4804f0b56 0x7840ee80710aed 0x1c40044153839e) (w 0x4c0bec1e10096 0x546107815107d2 0x5f40bfc4310ae9 0x2140228151041e)) (q (w 0x54c2ba4085809e 0x2fc337878d0a8e 0x54404285830ab6 0x216107804507d2) (w 0x2140b081910641 0x582042c0430056 0x2140e984bd0fd2 0x5ec01580450086))) (q (q (w 0x82403282408057 0x1c0dc804383be 0x221418185fa808b 0x111c032c67906c6) (w 0x11641f983f51166 0x11f423c83370dfa 0x6e401b804b0322 0x19419840858336)) (q (w 0xcdc45983f307ea 0x17c23e803700de 0x77c10481690012 0x4c022808503ba) (w 0x16042d9862b0ab2 0x5842d583e90b5e 0x74c251817b07d2 0x3440b804f0056))))) (q (q (q (q (w 0x1a5430b40458056 0x13c006815b08da 0x1bf447740658056 0x340d3408585a2) (w 0x2141f48013024a 0x6d4273846b02c2 0x341b980130aea 0x1941f4802b02f6)) (q (w 0xac0068635008a 0x19600684e4808b 0x36441c40bf8056 0x1c020a8c3e90026) (w 0xac0228153862e 0x5f600686b8808b 0x1b1414f41a38056 0x3e40388154834f))) (q (q (w 0x240b48029004a 0x5ec05081a7035a 0xe341c78045041e 0xfa400980bf091e) (w 0x962c7802480e3 0xa6c0b480290206 0xe341c7807108fe 0x123c02283e90026)) (q (w 0x9ec27b4029817e 0x123c022820f0052 0x83c27b4029817e 0xbcc4164071808a) (w 0x2860ad846b05a2 0x64c01241a789ce 0x240d382bf031a 0x1c414d86010206)))) (q (q (q (w 0x341f48029036a 0x114107802b02f6 0x2fc247838d071e 0x1bf4176834c804b) (w 0xa623c847d08d6 0x1c6015817b07d2 0x15d40a981b70795 0xe4c0158045068e)) (q (w 0x114107800900e2 0x141400980de817f 0x1c41c980bf0006 0x83c1f4818d032a) (w 0x114012865302b6 0x12642ec804480e3 0xfa400980d70c4e 0x203205fc045004a))) (q (q (w 0x56c0db829d0142 0xafc0f084e702a6 0x1c4015800d07d2 0xc0bd81b50722) (w 0x2fc06f8019003e 0x11410780250ca6 0xb4421e8028803f 0x341f484e708d6)) (q (w 0x9400f83930056 0x18fc2a8401f82f6 0x18a42c240258aba 0x14ac28b80250a32) (w 0x139c23583aa804b 0xa600f800d0056 0xfa4014861b0781 0x7e00f81a302f6)))))) (q (q (q (q (q (w 0xafc272849b0049 0x7c410582870aea 0x941b48160804b 0x82c0e240258026) (w 0x940b083690342 0xac02281a3003e 0x7e00683e9009e 0x5843ca88f50539)) (q (w 0xa63d583f4804b 0x1f3c23d852b066e 0x6840e4840b0026 0x5841f480250352) (w 0x9600f820b03e2 0x9414d81031179 0x1064285402582c2 0xcd4015c05f03c2))) (q (q (w 0x7c2058161004a 0x1b9c43e88be808b 0x262022c125008a 0x7c022804f8812) (w 0x4942184045824a 0x114038c0130aea 0x340df404587d2 0x28647685b28133)) (q (w 0x16342cd82a70f9e 0x2205fc5b50b02 0x1643b3812d0332 0x2fc20540d7827a) (w 0x5dc06b833481bf 0x102c00680df0f96 0x35e02f83e90026 0x16342cd88d70b65)))) (q (q (q (w 0x3bc26985b50b02 0xcd4097812d01da 0x17c06b82410d8a 0x72c3e581df0832) (w 0x102c00680df0e26 0x9402280130132 0x17841f4801f02c2 0x2660b083e90026)) (q (w 0x90419a86c504d9 0x1c4c0e581df00be 0x2fe027840b017e 0x15d206bc0990861) (w 0xfa40ab80d7017e 0x114012801f02c2 0x1fc23e40bf8132 0x72c00683350ece))) (q (q (w 0x77c11e87cb0832 0x102c28880250e26 0x2fc00f8161009e 0x2403f876681af) (w 0x16420c875b0096 0x144419a847908f6 0x9400680d70816 0x7c05f8161009e)) (q (w 0x584027840b0056 0xae04c817f003e 0x15642d983a50559 0xac0b086b90a2e) (w 0x16ac00680450132 0x1bec0fe402b87d2 0x2e427384690816 0x1914272848d048a))))) (q (q (q (q (w 0x4da027c00d0d72 0x7ec0cf407f829e 0x13bc3a585090a1a 0x53c09c80bd09d2) (w 0x42c08684430376 0x1fc37582a70e9e 0x15642da858d0b36 0x102c027822f0902)) (q (w 0x5d4452877080ff 0x1f441d486b08133 0x166c04c8575033a 0x16d4204858d0b66) (w 0x1bec10985748133 0xfa404c84bf0c8a 0x8fa027c04f00fe 0x71c170839301e2))) (q (q (w 0x12402581dd0012 0x784248820d00be 0x340ba85f50eee 0x12606c83e90026) (w 0x4c02485e10815 0x94022802b009e 0x9600f816107d2 0x235436b88dd0491)) (q (w 0x139a015c02502ce 0x7c00681dd0896 0x1140c887ae808b 0x112c1044045804a) (w 0x145a024c47b08fa 0xde42f280d3094a 0x16d42c6859b0726 0xd5c00683f5072a)))) (q (q (q (w 0xb941f485ab015e 0x943e18085059a 0x1fe1d4813e809f 0x1cf42d5804f1195) (w 0xfa40548393013e 0xb94022800906ae 0x12419b87c3059a 0x7c2048165010a)) (q (w 0x11601287df0056 0xcdc02283950365 0xac20483e90092 0x1c2a015c7df003e) (w 0x128c34a807f087e 0x1d62022c025001a 0x112c457404f8206 0x2160b3860b0ee2))) (q (q (w 0x95404cc5e50b19 0x17542c085b30b6a 0x341fa83950726 0x742d581af0153) (w 0x113c039859b068e 0xfa40ee804b03c2 0xe4c05c823a815f 0x2a205fc1f10922)) (q (w 0x2fc39e8497071e 0x1b1417a85ab0b02 0x11242318043069a 0x177c2cd84bd0896) (w 0x6440b487af08f2 0x12432080af02c6 0x7c2048025010a 0xdc2015c3e90056))))))) (q (q (q (q (q (q (w 0x7c21d80450632 0xaa021c02502b6 0x2140248043066e 0xae00f8409004a) (w 0xac00980290b55 0x21bc1c9404387d2 0xb4432782ed0916 0x11e4231806d0dfe)) (q (w 0xac2ba801f08fa 0x10c012807f0876 0x6440ca82b28087 0xcdc015857508fa) (w 0x1182021c0250086 0xae02183e90056 0x92424684e50e21 0xac205816f001a))) (q (q (w 0x1832021c025003e 0x940b780430722 0x10e00f802b0816 0x9430783e908c1) (w 0xac00f840b0086 0x102c30780708057 0xac00f802507d2 0x1160ca847c8087)) (q (w 0x7742ba80290509 0x11e423e844b066e 0xfa415f818d032a 0x7c012827d0086) (w 0x9428f802b024a 0x1fe409c401f8056 0x106419040258472 0x129c25585c08057)))) (q (q (q (w 0x12627285b48087 0x1ed42a64071801a 0x1aea03fc3870292 0xb0403f85630c32) (w 0x8ac25580430b0e 0xfa4038849b094e 0x1ed2021c8e3003e 0x13541d283f10dce)) (q (w 0x1c635585b30ab2 0xb4c3da81431165 0x9dc1ca82c107e2 0x7c1f480711106) (w 0x1c602184d511c6 0x238c3a282c70a89 0x7c1c387b504ea 0x1c402183e909aa))) (q (q (w 0x3dc1c581008087 0xe0c1c780fe80e3 0x1c41168225092e 0x5743964071803e) (w 0x540f0407f803e 0x1c43968017802e 0x554009801f02ba 0x1fa038c04307d2)) (q (w 0xe0c1c780f9002e 0x8ac1118229092e 0x554009801f00e2 0x12a00bc04307d2) (w 0x102c28880090056 0x112c30b402b82be 0x7c0ae85ff038a 0x14ca038c3e90026))))) (q (q (q (q (w 0xaa03fc01f06ae 0xfa4009801f00e2 0xae03f8065002e 0x12540f882050211) (w 0x10c471801f0056 0xae1f480650f6a 0x7c01582790bed 0x166c31b85b28057)) (q (w 0x171c20e81e080cb 0x83c069840b0726 0x5c03284f706ae 0xe54116822b044e) (w 0x4c25387b507e2 0xfa400f802b0956 0x782032c8e30086 0x3f42e380270302))) (q (q (w 0x1942ce87df10a2 0x12ac3da83f1072a 0xac253822b045a 0x7c0ae8013002e) (w 0x1ed437183e911c6 0x7c006873507d2 0xe0c44584d0802f 0x5c00f84a7092e)) (q (w 0xac11186968057 0x1ed400f84a711c6 0xae1f4801702fa 0x15cc2b382b10b2d) (w 0x19410284f680cb 0x129c03f817d0056 0x10c2cd801f002e 0xae0508580802f)))) (q (q (q (w 0xac2fb884f0ab1 0x166c2da858d054e 0x3439a80430b02 0x7c1118205044e) (w 0x4d404182d280e3 0x20e330856280ff 0x444300807f0011 0x5c038829b0206)) (q (w 0x129c2fb8558802f 0x1794015884f0496 0x166c2da858d054e 0x10c00687350b02) (w 0xfb200bc017003e 0x7c1c18715019e 0x20a015c8e3002e 0xcdc1f784c509ae))) (q (q (w 0xac2d982b90052 0x8ac272824b019e 0x34101838f048a 0x5c00f83830e2a) (w 0x5c092859b11c6 0x154381812e8053 0x2e436b86ab0a5a 0x8b43e6824500c2)) (q (w 0xa424b869b0456 0x238c00b8203019e 0x115a006c00d003e 0x2200bc4510e26) (w 0x7e13282ab0ba6 0x1e3a014c64309a5 0xf12015c4a70d16 0x10e1f883f50676)))))) (q (q (q (q (w 0x137c10e81c309d9 0x15615d82b9030e 0xa4401f81bd09f9 0x9cc43640618526) (w 0x1fe0a682c280e3 0x1a62000c0010575 0xa3c1f3853d0a4e 0x4dc05c85a70206)) (q (w 0xf4c1ed83350272 0xfa41fb83fb07f2 0x222042c0630107 0x1514017808300be) (w 0xfec1fc85f1010a 0x2161ed852c8107 0x4d408187a704d1 0x1564060878d0aea))) (q (q (w 0x20c1f485a502c2 0xc404440a187b6 0x4e402f80630a8a 0xfa42d285590182) (w 0xfec1fc83d707a6 0x1562018c0a10106 0x2a609a80a18182 0x1602057c5a504d2)) (q (w 0x2fe0f88517046e 0xa6c05f86230e65 0x2fe2ab81350206 0xa6c08180a90b49) (w 0xfdc1f480bf03fe 0xc60188083112a 0x214054c0a10b49 0xc6018808307d2)))) (q (q (q (w 0x20fa041c6510b49 0x15b42cd82a50e82 0x2162c682690ade 0x2fe02f806d0245) (w 0x86a067c3410435 0x11ac28340d38696 0xafc1ff804481af 0x1fc04240df8586)) (q (w 0x1fc1f480ae80ff 0x1394116812a80ff 0x51446a85bd02c2 0x4e42ba854500be) (w 0x40c2c085a10cde 0x1fc1f485a50062 0x16940508559026a 0x19242d9408587d2))) (q (q (w 0x1ae424d84eb0ab2 0x1694042803109ca 0x28603f814707d2 0x2be11b81f70b61) (w 0x3b62ac82530b35 0xfa42d282f9015e 0x1fc0a380a1010a 0x4e40e882bc810b)) (q (w 0x1c340b040a184a6 0x14fc0a285bd11aa 0x15d4081805f00c6 0xc43c681350272) (w 0x1624050857b00fe 0x2141f485530b16 0x143 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3210093792533672230929),(5,3246919721736663646218),(6,1990871),(8,35737349513233),(9,15033811097),(11,1058470170803470504),(15,824258249356419210),(18,96211025977366),(20,1121523865665241272),(21,1121529913650462901),(24,16980386013),(26,52896887902249042893193350),(28,127007553126572),(30,824194469963718682),(33,224308761469016),(34,13960159401),(36,16376365180),(37,11745411211),(38,129207784300683),(39,129205167054875),(42,1747465381071036476),(48,262461424392744853085664690216),(50,1135009371148263485),(52,73450582433781526690152601),(56,1121530462734835865),(58,11678122127),(59,9298276039463032750258),(60,102816686727334),(62,114910240563337),(63,15101018268),(65,14361509913),(66,1139534413266354235),(67,71637156783834992324255886),(71,1747463180235800593),(73,15101075472),(74,34456525915544701768908806),(76,102262970523704),(80,9335174021312192921752),(81,7932924208295196278922),(84,14362542103),(95,1392655),(103,8302025741649243742353),(105,1013430876128878737),(107,1139541012953858217),(109,6899906536868590977174),(110,9335174031210549403860),(111,15101075625),(116,8966176092740612628618),(117,1013416030574543001),(118,105563317280823),(121,136903694557337),(122,68009752032118603607384209),(135,1121529912375025817),(137,842272097640358027),(139,9150422813657874776121),(140,828762940777127962),(143,1121499123834757255),(146,1581239),(148,5792971277609987088524),(157,9596780566),(163,15101075613),(168,118209782292633),(172,222104838832168),(184,1040455770817527943),(194,1040432130579177617),(199,126455515504777),(203,129207784546445),(217,15033106512),(232,252231818991026191),(234,8302025739450220544153),(242,8486322025257118072966),(243,1058474020705149137),(247,1918682085339255078928),(249,35738087776304),(250,15101231313),(254,1425430),(256,968375087236817043),(260,1049465169229766826),(271,517946396431958042),(280,8523238035800989048982),(288,9866182799),(289,134156727894237),(296,8117526775161846710412),(303,1094477526070386822),(305,126458199146510),(308,12483526683),(309,1040455773099319471),(310,54407565547911714012545164),(330,14832722058),(331,12470512452018630737938),(340,129207784399023),(341,100617461899411),(346,1121502422638125198),(354,136902151053472),(355,106115221364881),(361,12215058455),(365,94012204007450),(375,7416487435122425118868),(379,1135044011537080521),(383,8117405149934361149586),(392,9187451429043555442842),(394,136904701575352),(397,129207784546474),(399,102816418226344),(402,1837521980254421017),(407,12027736550504988753992),(417,6752183906659150979086),(418,1094477526070509718),(419,11745288327),(420,59848248285541806252294279),(432,28110587807869520008265734),(434,1121515066753458342),(435,1058470170870497418),(437,1121529362283692178),(474,123709622419609),(477,1704041),(479,1121523314298642585),(482,1837537373954220104),(488,4575211411229903487004),(494,1841985993033465862),(496,1842013481092661254),(498,3691372569),(499,133603213631642),(520,6899915550115495207051),(522,517972787932479526),(523,1094477525533655194),(529,1040455773099253929),(533,1040455772025577647),(534,1053945129088696492),(553,129207784284330),(559,56630687957006),(569,9298276034515498795176),(571,828762948696744074),(591,544998782736703544),(600,1139547609419391129),(603,1117027414004564148),(605,1094475326912929942),(615,1139547611231748280),(624,9335174031760439386296),(628,213856219643910),(630,213308745809960),(631,222652312666118),(632,224851335921670),(633,1094477526070321287),(635,102816283852946),(637,1359887),(639,65289668811875002524770439),(640,16711811241),(641,16980467932),(645,127555094290574),(647,7674750842310646415500),(649,1089973926577488042),(651,1116998272919207993),(653,224306009833544),(660,1040455773099180175),(662,12483526678),(663,15772483757),(664,1099011914909532372),(666,16980345037),(668,1058470169796780170),(669,1094503917570973871),(670,6899906536868456636566),(673,8486466123397393989648),(677,15570051160),(682,1139531664084787368),(683,117659959230487),(688,9150639005139001606187),(690,100615380738087),(692,7084252354570109820987),(696,102816283287577),(700,11207565354),(702,7674633752569162375303),(703,126458199146543),(716,12214525975),(720,5838856217),(723,14362787863),(732,1094498968627798197),(735,1139547609419407541),(737,1035952721415782575),(738,1121523315976642774),(739,65288783350142316842197135),(740,1094503917638443206),(741,127005875364010),(742,544999332425244697),(743,1058448728514674830),(744,1089999760469581874),(745,828762948495417479),(747,133603213631658),(749,544971292731129894),(750,1135043461982617785),(751,127558785491078),(752,15772016813),(753,1094477526070435974),(754,68723839295544),(755,1121523864993988761),(757,106115288629401),(758,129207784399018),(759,3099395317540793450536),(761,96218878427275),(762,1040432131183337622),(763,1121530462063755417),(764,10470252679),(765,213310893555784),(766,6899915550115495256198),(768,12550815883),(769,842269349062525062),(770,129205167055014),(772,1094503917570916527),(776,1062978718702846090),(777,1040432130981970062),(778,116560246309013),(779,136355281420456),(782,9298276030114432434290),(784,1135035761374363817),(785,102816753819802),(786,133605831188693),(790,129207784136843),(792,66524816007216),(793,134702188298408),(796,1117027414004408500),(797,517946946456313882),(801,136904298930380),(802,1116998273120706712),(805,73450729886136376067539078),(806,8486326530506415587462),(807,136905573990569),(808,5838684185),(809,1094498968359362743),(811,563016481593032760),(812,1099011915513651410),(813,68723839270941),(814,16711999696),(816,936815248852656153),(817,134702725259445),(818,213009),(821,385050),(823,180241),(824,12953296912),(825,5838921754),(826,11745411094),(827,127008761110697),(828,8120967241),(829,56630755123222),(830,1040432130579177622),(831,12483518599),(832,1121523865061089449),(833,128104850071694),(834,116010826260627),(835,1121523865060974759),(836,1121523315976634537),(838,47832514355250),(839,8966176093294126874824),(840,1044962122311319752),(841,136905574113496),(845,1121529911972389045),(850,129758144512204),(851,1121523315976618184),(855,133605831123122),(857,1040432681274515591),(858,12953321529),(859,186368428949510),(861,544999332492271641),(862,5838921742),(863,1121529913382019285),(867,9187451394952519974969),(868,66498742309027761852973196),(869,76171477315286115515269330),(874,114357598847068),(878,1094504467595583690),(880,1139531660124684344),(885,68723839295536),(886,15503990985),(889,1094477526137757862),(892,8929061901822569136274),(893,127005942538415),(895,136903762043084),(898,116004383023126),(899,136902150979737),(900,1135044011537137865),(902,139104932823221),(905,130304208887976),(906,1121529912375042229),(907,102816619602074),(908,126449743486998),(909,1094503914618151085),(911,68727597441077),(914,8670987639222433071242),(915,15772287149),(921,1139547609419415733),(924,102816082509963),(927,1094503917571096746),(931,66526963793945),(932,224854087524358),(933,1747432393037717551),(934,123709890822301),(935,35738087759897),(936,1819489987075645487),(937,1139531664017686696),(939,96218408689799),(942,119311374639250),(944,129207784259722),(945,106114214789273),(946,106115020095641),(947,990879889489027212),(949,127005338452137),(950,8929061902373466005673),(951,136355281420461),(955,1040432681274695830),(957,8523413684433464967302),(958,136355214311597),(960,127008760782983),(962,860241),(966,385046),(968,129207784399021),(969,12550791338),(970,12550791341),(973,1116998273120755879),(974,1040455773099180166),(975,1094503917571063974),(977,121510397894802),(979,102816082665626),(981,136349643186265),(982,15571099860),(986,138553498763357),(988,101716571005070),(989,1058470169796796554),(990,9298203951079246626982),(991,123709286932626),(992,127008761045127),(994,101167352111273),(996,129207784300717),(997,130303873360038),(999,16712040679),(1002,963886882651439303),(1003,56221839824645732097507474),(1006,9150422813659485626426),(1007,129204361502859),(1009,842273745968119942),(1011,76472675432724834878128272),(1013,129204361732238),(1014,73146875099735434166681735),(1015,517972787999858726),(1019,11745214503),(1020,11744370703),(1021,14027415690),(1024,96218408681606),(1025,101167351849095),(1026,133605830647955),(1029,1103480874954039442),(1033,968375087236792473),(1034,129208187379883),(1035,16980345005),(1036,842273747377537158),(1038,842273747646120104),(1040,15772115119),(1041,224852074258438),(1042,1841985993033531402),(1044,6899911046515666509959),(1049,517946396499173398),(1052,824254950418882710),(1053,828762948898177171),(1054,10469466139),(1056,126451555590243),(1059,66498447125093785481150608),(1062,56630687907887),(1063,35738154885145),(1064,118207768879242),(1065,1237039),(1066,136901614207129),(1067,15101075601),(1069,1067480117562171565),(1070,94015492808778),(1071,6863017558368784269427),(1072,1044962122311319761),(1076,100617059156103),(1077,213858971246598),(1078,1121530462734844057),(1080,1058474021040586960),(1081,15839535249),(1082,1013428677374115933),(1084,1094498968627724434),(1085,1121529913382019281),(1086,12953297049),(1088,11745443879),(1096,128108541304966),(1097,8302025743848803926161),(1099,1103484724587069594),(1101,2176950012070290743302),(1102,481918149437308975),(1103,1053956674497667238),(1104,16980467920),(1105,3154460710),(1107,517972787932577842),(1108,1179663),(1109,15503794321),(1113,1179670),(1116,130304678666394),(1117,11141234734),(1121,247725470584586255),(1122,102815948292142),(1123,129205166882838),(1124,261224173362364431),(1126,1425423),(1128,13960061099),(1129,102816082665614),(1130,100617059377294),(1133,9335174031210079502548),(1138,101717107900569),(1141,9150404794861318774800),(1142,66524816048183),(1150,563016478237319197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1f742ca81170dc1 0x169401885890142 0x1fc0a383e9010a 0x3e40168160810b) (w 0x1c04f81cb00ba 0x2cc17f812b0262 0x27e25c8639059e 0x4c43f3805b019d)) (q (w 0x1fc04281410062 0x11ac0fa81d48143 0x50427284a909ce 0x27c03f8031010a) (w 0x2140a084e709ca 0x28204fc03100fe 0x57c05884e5096a 0x28603f80850062))) (q (q (w 0x5041de81f50801 0x1394257807f010a 0x1fe050809f0062 0x1e3402f86830ae9) (w 0x1e42ab80858272 0x1fc1f481950322 0x28627d8138813f 0x1a042ab84d3031a)) (q (w 0x58407983e9013e 0x28204fc0310e1a 0xfa4138818d0aae 0x37420540a1877a) (w 0x128c46d84cf09c2 0x155c38c40af87d2 0x10dc0c880790b4a 0x2a438c85a4819f)))) (q (q (q (w 0x2a61f48395077a 0x1a443218467081d 0x2bc06783b90152 0xe541de80a10766) (w 0xc427383e900fe 0xc43868161013e 0x8ac3dc8286813f 0x13dc42b82bf0482)) (q (w 0x1d4a050c125085a 0x282054c03101be 0x2a415f85eb028e 0xc4272809f00fe) (w 0x784066813a8143 0x9bc0c685a50b02 0x1602054c22b02c2 0x11dc057c5a50ce6))) (q (q (w 0x10b430081030152 0xc4272807f0536 0x19dc2d3407f87d2 0x15142e8866f0b5a) (w 0x7c43a980d3081e 0x139424d853500fe 0x156203fc3e90062 0x16942cd85b30b9a)) (q (w 0xc4272849b0153 0xfa404f80a100fe 0x1e3203fc0310a06 0x12342f6409f8b4e) (w 0x35c27340a18532 0x139425581610952 0xc440b807f0062 0x1fe13986b28063))))) (q (q (q (q (w 0x1c22067c8390a79 0x10142c840d78902 0x7a400840dd8b26 0x16a4328855e8023) (w 0x46008854881bf 0x91c12481951039 0x3c600287ec81df 0x194c43c80a707cd)) (q (w 0x6840ee40a78416 0x19415c40f782e6 0x44606a80f08213 0x226a08bc20310f1) (w 0xa3404a41238e9e 0x4ee13982448257 0xfd409c832d06fd 0x1dac2198814827f))) (q (q (w 0x88c2fa41438846 0x53e1ee8324828f 0xbac1ce82210bdd 0xae426384c30382) (w 0x9540e8863082a7 0x55e092859a82ab 0x6e400480d10c89 0x1b1c2f240d1824a)) (q (w 0x13a402a4165854e 0x16c20b3c13900d6 0xe6c2d941698f3e 0x5ee24c85b082df) (w 0x1cca0bec00d0b61 0x1dc2d8417f8dfe 0x64e35785b080ef 0x134a0ccc8d30a79)))) (q (q (q (w 0x16320cec2810d06 0x4642ba88d50332 0x2e42d3805f00da 0xa5a08cc135026e) (w 0xf34291851b05aa 0x4cc03581671046 0x41e08281070562 0x41c09c83e70b4d)) (q (w 0x41e240810304d2 0x169432881190ab1 0xf3c22d84de8233 0x196c1258119020e) (w 0x342d285b50562 0x166c2d7856d0062 0x15d40ba81e0820f 0x4620b3c05f00da))) (q (q (w 0x3408cc2b90496 0x23f42c0419f8b36 0x67c081826907ce 0x15b42cd82b10b66) (w 0x1fac46a8632833f 0x1b4038813b0aea 0x30409b854f00be 0x4ee2b581350172)) (q (w 0x3409d82b10231 0x4660cf81070b36 0x9a2057c00d015d 0x169c0578103118e) (w 0x9a2057c00d020e 0x4ee057810307ce 0x2bc08381af0bad 0x67c12f864a833f)))))) (q (q (q (q (q (w 0x67e05783e70bf2 0x67c032803d0b2d 0x2bc018859b0232 0x9ac2ba40af8276) (w 0x3405382690cd6 0x46608380af0812 0x2209dc4090f81 0x1824103819f809a)) (q (w 0x79c43841a38812 0x4ec0d186af0f5a 0x1024134866b0aea 0x1e4421981608277) (w 0x69e204800d0b72 0x14ec2ba800d013d 0x41c05781190276 0x9e4259886c801b))) (q (q (w 0xfa44548262815f 0x71c0984119866e 0x9cc071413183be 0x1f407c81010032) (w 0x4c40b0407d8482 0x38c2bf857481c7 0x46203ec0b300fa 0xb341f4840f0d4e)) (q (w 0x1afc03e810681c7 0xfe419b83e901c6 0x1c1c1fe80f3015e 0x442cf407d87fe) (w 0x1f3c03685a508be 0x5842f084650aea 0xcdc1f4870700fa 0xff407980af07fe)))) (q (q (q (w 0xcdc1f4857e8023 0x4600881f480fb 0xcdc1f4805f04c5 0x461a58010815f) (w 0x46a071c2c30505 0x1d9c0e6812d0356 0x71c02b86108203 0x494006871b0202)) (q (w 0xffc1fc846501c6 0xff432781610022 0xffc161800c81c7 0x14402b812c8203) (w 0x72c22a40518ff6 0x40402886c9038e 0x282028c3ff07f2 0x4402840578352))) (q (q (w 0x1c05a4051894a 0x1b24191884700ba 0x584162800d00bb 0xfe407184a500a2) (w 0x1461a5801107fe 0x341fc83ff00b9 0x584162864f094a 0xd2c00883fd07fe)) (q (w 0x29c43d840a8143 0x14400883e90506 0xffc16180a102b6 0x38e1ff82c28143) (w 0x124c106836d05fd 0x129435f840b0d5e 0x28402883ff07f2 0x56c0718283001a))))) (q (q (q (q (w 0x172028c1f50022 0xb14327800d094a 0xfe41a5805102c2 0x14600883fd07fe) (w 0x1761fe86930231 0x2bc131850b1199 0x103a050c3e9066e 0x132c05088610a5e)) (q (w 0x1761f4805100ba 0x211c01881090b35 0x1740b0864f06ee 0xffc1fc81f5059e) (w 0x7f202ec24b07fa 0x63434085570f7a 0xff41f4815b032a 0x28602e80310022))) (q (q (w 0x1a9c3e78465081d 0xcdc1f485750afe 0x1ca057c03105ee 0x3dc0ef81dd0822) (w 0xa0c0b080af0342 0x144008805d0142 0x15d2008c34b01c6 0xd7403e800503ca)) (q (w 0x7d44238379001a 0x99c1a5833f0d26 0x57c13b822b0452 0xfe41f4801102ba) (w 0x462008c3ff07fa 0x441fe83150696 0x32c435808e8023 0xa9c33285b31166)))) (q (q (q (w 0x1514092859b0b4a 0xc41f480110b6a 0x1af42c040518b1a 0xfa42d2806300bb) (w 0x1462a2805100fb 0x15c203ec07d0a89 0x13ba050c5b10416 0x199419881590082)) (q (w 0x7b406380cb0e3e 0x18c000813903d6 0xc42d985b50a8a 0x44028828b066e) (w 0x4942cd83e90b4a 0x1962000c34b00fa 0x182008c6cb095a 0x1460c381f7049a))) (q (q (w 0x852030c26f0f89 0x80c2d8407d8902 0x38e10285b0815f 0x16c2080c2070b61) (w 0x125c2d841078926 0x46620485b08213 0xd6a08dc481081d 0xd542d841318902)) (q (w 0x61e1ab85b08277 0x10320c6c20d0b61 0xd142d841958902 0x6ae34d85b08353) (w 0x16c20dac6cb0b61 0x17242d841b98d7e 0x6fe31285b0837b 0x16c20e1c6dd0b61))))))) (q (q (q (q (q (q (w 0x1c542d841c58a62 0x73624086f88397 0x16c20e8c481096d 0x175c2d841d38d1e) (w 0x79637985b083c7 0x16c20f3c8790b61 0x1a42d841eb8e7e 0x7b6240876c80d3)) (q (w 0x16c20fac8050b61 0x105c2d841fb8bc6 0x81624085128407 0x16c2103c5b90b61) (w 0x12041b5420b8486 0x83e27985b0841b 0x16c2074c0e90b61 0x45c2d8402b8056))) (q (q (w 0x3c624080f0822f 0x16c2088c4810221 0x43c2d840a7814e 0x84e25d85b0821f) (w 0x16c20d1c1a30b61 0x342d841a7834e 0x15e02b85b0801b 0x1502008c0110b61)) (q (w 0x56c310421591d6 0x6c408d879c8437 0x87620284448363 0x224a110c8410889) (w 0x752059c0b3024e 0xbc3a6805b0102 0xb60168088805f 0x16c1da80b301f1)))) (q (q (q (w 0x2061de810e80b7 0x22a044c1f10211 0x2740bd408b80b2 0x22624d8088813b) (w 0x108a059c68302c1 0x2207cc1430236 0x9c07f41098362 0x6bc08d8528804f)) (q (w 0x35a087c1dd03c2 0x168a06bc6a70b8a 0x1622093c0650ad2 0x11ca032c12700ca) (w 0x185c237861708c6 0x50e10d8472824f 0xd7c04b86b706a5 0x1ac16b867b0702))) (q (q (w 0x25e09c81350076 0x57c133882900f1 0x1944146868c835f 0x8420d8c253109e) (w 0x756113863300ae 0xb3c18381a70e49 0x5f40f381d5038a 0x5e40de81910232)) (q (w 0xc002816902ee 0x4640d181e682ef 0x4040c988708347 0x68c00380e902c2) (w 0x4643bd817d0002 0x5dc0b481bd0322 0x7d404e812e81d3 0xa540048197031a))))) (q (q (q (q (w 0x5f40538725060e 0x1efc3d18250813b 0x4bc0a0880a814f 0x10d425e4101825a) (w 0x41c08081bf0e9a 0x45c00b8047014e 0x3404e80070c5a 0x64408c817d0062)) (q (w 0x5d40928177037a 0x6d2023c16901d2 0x1c1ac80310cba 0xb4417682dd060e) (w 0x11c08c831b03d6 0xb8a04ec1b9000f 0x7ac09d83070006 0x1c16680470636))) (q (q (w 0x5f417140a78232 0xb34023845302e2 0x29c0088119000e 0x1f52003c031013a) (w 0x13240e94011870a 0x4408381b507d2 0x4601880470232 0x8c01084cb0fad)) (q (w 0x74c02b817b000a 0x5840e287d505c6 0x464015868907d2 0x22008c011008e) (w 0x6d43ea82e1030e 0x46435282cb0022 0x70c0298031008e 0xb3c3524021800e)))) (q (q (q (w 0x1c92010c1190042 0x1e0401181a703c2 0x5f417181d30006 0x8422682cd008e) (w 0x1f52003c119000e 0x11c00881b502fa 0x1eb2008c0070062 0x44003804705e2)) (q (w 0x4605d8824800f 0x3fa010c16b03c1 0x8e05b80b50242 0xfaa015c11f02c1) (w 0x5cc0ed404782fa 0x4dc02f806d0aea 0x15e1b0837c80a7 0x78204ec0010a01))) (q (q (w 0x27402340a78d0e 0xae0d7802a813b 0x2d62f287950b19 0x1e205bc1490e0d) (w 0x2ee13886810322 0x19ca074c83b10bd 0xbc02d404f809e 0x13140448236805f)) (q (w 0x2260be820680b7 0x1a207fc11d04d1 0x5e40e6406982fa 0x99c342875c8203) (w 0xdf2083c1cb0356 0x30c35d82370906 0x227c03a40c384ae 0xa240a0808b022f)))))) (q (q (q (q (q (w 0x92411180150002 0x6c0e6800d1006 0x56c09280050032 0x742058425085e) (w 0x51413640158036 0x408b808b80b2 0xdd42ee820a822f 0x46602c8129025a)) (q (w 0x46403a87cb0edd 0x109c08b814104e6 0x7433f8031002a 0x3440182490446) (w 0x1400c801b039a 0x407a4015824a 0x1d62f0807481eb 0x924111828901ea))) (q (q (w 0x540ad800d1006 0x1400c801b039a 0x22c03a40f5824a 0x19fc00a80f504e6) (w 0x3440182490446 0x1400c801b039a 0x1140b04015824a 0x200c1248223002a)) (q (w 0x56000801b0032 0x7c400cc89d0b5d 0x3540808249000e 0x169400285a10ab2) (w 0x166c153817907d2 0x163401885b5024a 0x6e00a81791176 0x23940f887270031)))) (q (q (q (w 0x104a00cc2470492 0x35400c81630776 0x21a42ba85a10ab2 0x166c2d682a705ae) (w 0x169400a81250b6a 0xc400d800107d2 0x7a42a240158b1a 0x100c21484208033)) (q (w 0x12740f884850986 0x1acc2d982490496 0x16842ac807f01aa 0xfa401885b50b4a) (w 0x43c2ba401b82f2 0x5e400a83e90036 0x5e41a381a88037 0x1912022c01b002a))) (q (q (w 0x35402281b70cba 0x6a40f2800703c6 0xc09281790036 0x228a00dc0150002) (w 0x6a40f181630336 0x11f2022c853002a 0x214c00a800101de 0xc3b0819b0af2)) (q (w 0x1d600d8045032a 0x36c0b68143048d 0xc40018075036e 0x6c42981cf002a) (w 0xbf427f834880eb 0x11041da811505e2 0x11ec23e81271172 0x401880050006))))) (q (q (q (q (w 0x19140e7801502b6 0x214c0928075048e 0x8c07e407f8036 0xb3417d879b01be) (w 0x110414c81030fde 0x11ec23e88b90852 0x63c03681d90336 0x4942d6807f02c6)) (q (w 0x73c00a8001000a 0x6c02283e910a6 0x14e403a815b02be 0x65400a800300ea) (w 0x2342002c01b008a 0x54002802b0002 0xa740818052800b 0x15d2002c005002a))) (q (q (w 0x8e00a800501ee 0xac43481431005 0x6c00a80310046 0x83a011c0050aea) (w 0x8c3dd85cf032a 0x6c002857502e6 0x16d2001c003002a 0xf7c0bf40058132)) (q (w 0x106430240158e1a 0x21442e3401b8552 0x1160a387768047 0x6840d6881d0145) (w 0x44a029c5cb02ea 0x19c407640758e2e 0x39416985810cde 0x17c15a85b280ff)))) (q (q (q (w 0x14b412b80ed0aea 0xb4c2c0878d0272 0x15d203fc07f01ca 0x1e3409c82390ff2) (w 0x39403f82d30b02 0x62405580e680ff 0x42c435812309ea 0x20642c680ff0e9e)) (q (w 0x19d41cf81c102e6 0x166c00582bd0572 0xf12045c103024a 0x16d402a80430746) (w 0x15b446480150546 0x1ac03384f109d2 0x15439c80fe80ab 0x6ec0b082010012))) (q (q (w 0x235408184ef02b2 0x97412c824b00be 0x1ac04582610b66 0x166c09a813900ce) (w 0x1e342ba8173024a 0x1d42c6405580fe 0x41408580090ada 0x40c0b98055011a)) (q (w 0x4e402f88d5026a 0x15603f878d0aea 0x1d642f838b06c9 0x16cc02a8079048e) (w 0x1ac045824b04c2 0x4e409a857500ce 0x1fc092859b0f1a 0xf4202ac3e9008e)))))))) (q (q (q (q (q (q (q (w 0x19e4045c49f0672 0x3fc153874707ea 0xae42d987ab0b1a 0x39412582670c46) (w 0x26608181250b36 0xfd433c86570115 0x16cc3d582610e8e 0x10c2da408b81ca)) (q (w 0x22c2688015072a 0x163413480ff0e92 0x26412281ff0c66 0x4942cd815d02be) (w 0x2e41f4804700fe 0xfca00ac055017a 0x22e19c8331061a 0xcdc23d88b90055))) (q (q (w 0x1042c683310fc6 0x1eac0a78037021a 0x4cc08180bd01ca 0x16343a480428057) (w 0x58423688b90b6a 0x16cc23d847d0876 0xac1fa83370cc2 0x40c09980150116)) (q (w 0x2f403f81250b36 0x8842d7401580aa 0x5d40cd84590057 0x7840ef847b1142) (w 0xfd402183370b6a 0x16d42df85548087 0xfcc1e183c7017e 0xe543d5814f0672)))) (q (q (q (w 0x15d446a80110086 0x4dc335805f00ce 0x39402a80bd002a 0x461f4804700fe) (w 0x5d43bb807900e9 0x4c13983e9008e 0x56008855907d2 0x22441c986850419)) (q (w 0x9cc2e985e70762 0x542ac801301b2 0x5600883e9008e 0x1f7c13482db01b9) (w 0x1ec09e819903be 0xdb407d80fd0066 0x12240988009059a 0xce2e9834f0d0a))) (q (q (w 0x894004811300f9 0xb34177809b0c2a 0x7c4019839305ca 0x4c02388130ba6) (w 0xce0a880d907d2 0x177a021c5fd0a79 0x740f040559122 0x76009805502e6)) (q (w 0x364009831f01e1 0x1561f4804702a2 0x16342d7828d114d 0x4dc2cd82b90b5a) (w 0x166c05a85b480eb 0x2fc38981d109c6 0x11c0b0834f00ea 0xd9a03ac1250026))))) (q (q (q (q (w 0x1d400b81a5009a 0xe4c02a804302c2 0xcc1258265003a 0x4c00a8047032a) (w 0x5e0a880d907d2 0x19405680a50251 0x71c08881cd00e6 0x78402581d109c6)) (q (w 0x11c15c85cb00a6 0x92c0ba8157024a 0x17d40b0885b0eee 0x4c06c804502a2) (w 0x5e00a801707d2 0x10ac0b085e10235 0x11042a5401d808a 0xe541c483af003a))) (q (q (w 0x4c06c8151002e 0x156400a83e9008e 0x60c0a940158022 0x11f40f88429046a) (w 0xcdc12a86310536 0x58c12a8238802f 0x15b443e81e10b36 0x14942fd83a70792)) (q (w 0x2144013401d86c6 0x1ce4301824b027a 0x163414e82370ada 0x21ac04681f9020a) (w 0x4cc2a2801d09d2 0x17c031806700d6 0x11c00885590026 0x40c1ca83e906f6)))) (q (q (q (w 0x3141f0851a803b 0x4e404583310192 0xfcc1fa8363003a 0x7dc46181f2803b) (w 0x17dc3418896804f 0x16343d388550bce 0x151405b859b004e 0xccc02f80630266)) (q (w 0x7433c82e90b66 0x442ac80130206 0x761fa83e9008e 0x12c407d813d0f69) (w 0x179c2fb80b3045a 0x234c42a83e90026 0xcba013c3e90026 0xc4c0cd85af043a))) (q (q (w 0x146c3c98821061a 0x4c01385b30cf2 0xdec02380110ab2 0xe541f9836307d2) (w 0x122013c51d07ea 0x18ec24384d70936 0xd44013858d03ee 0xfa4023837b0a8a)) (q (w 0xfd41f983630786 0x4d406280b90cca 0x13c4291813700be 0x4dc06480c500ce) (w 0x542c0801d026a 0x9e00a8580803b 0x824154819b0055 0x166a015c459032a)))))) (q (q (q (q (q (w 0xe43118017058e 0x19742d9847b1172 0x2fa00bc3370a8a 0x40c09b832b10ba) (w 0xac00d85af002e 0x11ec22c847d0672 0x2fa00bc337067a 0x6e09b821f0336)) (q (w 0xa84151818303dd 0xae47686310bb6 0x78402580b10045 0x60438981c910aa) (w 0xec4079865d0412 0x166c015857d0b66 0x6c41e887d027a 0x11f400b858d03ee))) (q (q (w 0xcf4013854508f6 0x4c0e7801d066e 0x11c00880150ab2 0x461f485ab07d2) (w 0x4e13081570a2d 0xc4200ac01107d5 0x198c26840178c46 0x442d2401b84ce)) (q (w 0x1e3408188c4803b 0x5bc2d24023826a 0xae2ac80278022 0x13b422e82af09b5) (w 0x1412e84e90bf6 0x4e42cd803b00d6 0x2342da81250ca2 0x91405c80e10036)))) (q (q (q (w 0x99c268849b0c66 0x440ae815f042e 0xc0158031072a 0x741cb8399002a) (w 0x5940a28874800b 0x166c031858d0a8a 0x406081390a5a 0xc41ca85b5024a)) (q (w 0x6e00e80150056 0x304011c02302c1 0xe54002801b0176 0x162ac801d0056) (w 0x20cc0a286b50b35 0x16042c685450362 0x169409c852d00c6 0x1400a85570022))) (q (q (w 0x44041401b8022 0x15d404280a68067 0x17c2c083e50046 0xcc08180170272) (w 0x155c01583950036 0x162ac8011000a 0x30432e80970b59 0x54002801d0002)) (q (w 0x1602002c559004e 0x2a00dc5b30186 0x1ac09140238076 0x4e409a818b0382) (w 0x98426382bd0572 0xae382805a804f 0x155c2d28005027d 0xe612b802a8067))))) (q (q (q (q (w 0x4942da849d0151 0x742d980310036 0x6e0088005002a 0x166c01380a10b19) (w 0x9c0158580804f 0x1400e85b30026 0x4e00e80c10036 0x16cc00d80390b01)) (q (w 0x4942ab8005003a 0x4e2ac80110026 0x3c01d830f00ad 0x4d409c83f105ce) (w 0x3e0d985ab06fe 0x5d4084807901d1 0x1c6412585750c26 0xec02f800b0b42))) (q (q (w 0x3c09a81390006 0x7406080110b36 0x3b4011400b800a 0x166c2c081350272) (w 0x1400e80c10016 0x3e00881068017 0x15d42a181450069 0x17c036806302ce)) (q (w 0x58400180050272 0x4c04e8011001e 0x740608015001a 0x25411b400f8016) (w 0xec03581b104a6 0x30409a81390b36 0x8c2cd40138b02 0x4c09a8139049e)))) (q (q (q (w 0x160400e80c1000a 0xca002c00b001e 0x16ac0028011024a 0x155c33780928017) (w 0x1409280110016 0x5d433a40058ab2 0x5c3d381608017 0x20cc15b8050801f)) (q (w 0x1840b040138dd6 0x7b200bc005003e 0x104a00dc00504de 0x7e16b845f0f0a) (w 0x104c02f84290a15 0x1052011c2d7003e 0x40c00740278fee 0x17c0ce400f826a))) (q (q (w 0x1406686bd001e 0x11405c800a801f 0x4407c85e102c2 0x2e400c83428017) (w 0x66036859b0f1a 0x1e3405c87270461 0x642ba402b800a 0xbc09440338016)) (q (w 0x40c13480b90162 0x15d4335878d0056 0x439381610296 0x2c0198005030a) (w 0xaac0cf400b802a 0xc002801b02c2 0x2c0ca82a90f92 0x1484182401b802a))))))) (q (q (q (q (q (q (w 0x117c02084f10616 0x24400e884d0196 0x16b4335878d00da 0x6c2ba800b0886) (w 0x1445c82308017 0xae27787508037 0x16d42cd80cb0e3e 0x11ec00d85a50ac2)) (q (w 0x75c0ec80b9007e 0x1b43c681030122 0x5d42ba80110cd6 0x443ce80d702c6) (w 0x5400180310002 0x9a00dc00b0236 0xb5c09c85af00be 0x10542b285e4804f))) (q (q (w 0x166c16b85af0b1a 0xc400585ad0b6a 0x2204011402f802a 0x2e401780cf0342) (w 0x16b4002801d004e 0x3ba005c01b0016 0xbc00f88b902c6 0x2e423d847d003a)) (q (w 0x19ac036878d0206 0x6c2d6800b0aea 0x21ca005c0150002 0x17c009853f010e) (w 0x19bc2c0859b0b6a 0x400281390a5a 0x73c00580150062 0x4400585a50b32)))) (q (q (q (w 0x4c02785808027 0x110c008800b0b4a 0x6e036805c8027 0x2c009809f0ae9) (w 0x55435e401d8022 0x16942c385a3019a 0x9542cd40238022 0x8c24e84c30b02)) (q (w 0x54018800b0b66 0x1bb406b86910852 0x44018801d0236 0x4404f401d802a) (w 0x16b42cc80268047 0x169401185750026 0x2e00e80110016 0x49415f81a10409))) (q (q (w 0x21f429640138016 0x4942d28581019a 0x2c00ec0050022 0x8e0118574804f) (w 0x1d943b1801302c1 0x2c002814d004e 0x2c0928023002a 0x4e03080048017)) (q (w 0x9e005815d0405 0x2c04480e30b85 0xce0058202805f 0x24068818d0be9) (w 0x1bec3ab804b0b96 0x5a01ac1750016 0x58200bc77d0fbe 0xe603788d50be6))))) (q (q (q (q (w 0x5d400a80031001 0x2c00a8007006a 0x9412a85b2800f 0x442d280cd0b36) (w 0x1e00380258b02 0x11ec3a6846f01a5 0x6400680011156 0x2e433e821302c2)) (q (w 0x15d400a800b0f1a 0x15d400d8005000e 0x1e00885a5000e 0x19c03582190255) (w 0x137435e86730d1a 0x1334125849b0b6a 0xefc21a85810052 0xf0c1ea83d905a2))) (q (q (w 0x400383bd0802 0x50401880110b4a 0x54002800b001a 0x17841098160800f) (w 0x14fc33780b90026 0x23a009c00b000a 0x16cc2a280cb09d2 0xf4459810b021a)) (q (w 0x166c2da8013054e 0x5401880110b4a 0x16d2009c007002e 0x1d2a00bc0150062) (w 0x1b427483430e3e 0xaa00cc5890b2a 0x179437585b304b6 0x5c00c859b0037)))) (q (q (q (w 0x19340c68009006e 0x1e3405c80c70196 0x1c2d280130aea 0x54001800b0022) (w 0x63401c80088027 0x7c2d64029815e 0x92c123813302c6 0xa9c2f280b9007a)) (q (w 0x1c2d2859b1166 0x2c014401f8022 0x1a2014c0150006 0xc400580050c3a) (w 0xa400f402b802a 0x6c00c401f8b1a 0x1e3405c80c70196 0x5c00f85750b36))) (q (q (w 0x2401b80110b4a 0xac0c680150006 0x2c00380130816 0x33401281fc800f) (w 0x1c2c080110b4a 0xc436a85b4800f 0x41de84010786 0x126c005800d0282)) (q (w 0x54003800500e2 0x14fc02c850e8013 0x18c2cd85b502ca 0x584018813900be) (w 0x1d341e1809d0102 0x400383bd0802 0x33400680050282 0x242c080110b4a)))))) (q (q (q (w 0x1e00e80150016 0x54005800303f5 0x9c01081608007 0x4d402f81030f4e) (w 0x16942c080cd0272 0x3400380110006 0x27a004c00b002a 0x242ba80138006)) (q (w 0x5400680070022 0x19bc10a40098016 0xb403b81f1046e 0x40c02780330816) (w 0x409c813500be 0x160406680050282 0xbc00880030b4a 0xc40048007001a))) (q (q (w 0x3a000c00b002a 0x16940028001077a 0x5400680030b02 0x600880070016) (w 0x2c00a80130019 0x42ba8011000e 0x1d8c3ca80ea8003 0x8c00a8005029a)) (w 0x38001024a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h88 h94 h95 h109 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u47 := (R u111 Z2382 111)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1264,(R Z2487 u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z392,Z1440,Z2912,Z392⟩,⟨Z617,Z1852,Z3493,Z617⟩,⟨(R Z967 u81 81),(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R Z4040 u45 45) u109 109),(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1306 18),(R (R Z2642 u119 119) u123 123),(R u65 Z129 65)⟩,⟨(R u65 Z446 65),Z1501,(R Z2989 u50 50),(R u65 Z446 65)⟩,⟨Z698,(R u98 Z1943 98),Z3670,Z698⟩,⟨Z1051,Z2240,Z4077,Z1051⟩⟩,⟨⟨(R u1 Z212 1),Z1381,(R Z2697 u114 114),(R u1 Z212 1)⟩,⟨(R u15 Z519 15),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3087,(R u15 Z519 15)⟩,⟨Z816,Z2052,Z3903,Z816⟩,⟨(R u18 Z1087 18),Z2275,Z4167,(R u18 Z1087 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1413,(R u120 Z2781 120),(R u15 Z308 15)⟩,⟨(R Z560 u79 79),Z1792,(R (R Z3224 u125 125) u128 128),(R Z560 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2122 34),Z3938,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2376 u109 109),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1273,Z2525,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z404 u88 88),Z1446,(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z404 u88 88)⟩,⟨(R u15 Z621 15),Z1905,Z3524,(R u15 Z621 15)⟩,⟨(R u18 Z982 18),(R u111 Z2201 111),Z4050,(R u18 Z982 18)⟩⟩,⟨⟨Z175,(R u82 Z1328 82),Z2647,Z175⟩,⟨(R u65 Z452 65),Z1510,Z2997,(R u65 Z452 65)⟩,⟨(R Z718 u94 94),(R u98 Z1950 98),Z3745,(R Z718 u94 94)⟩,⟨Z1058,Z2252,Z4119,Z1058⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),Z2732,(R u65 Z231 65)⟩,⟨(R u15 Z529 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3111,(R u15 Z529 15)⟩,⟨Z820,(R u120 Z2056 120),Z3912,Z820⟩,⟨(R u82 Z1109 82),Z2344,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1425,Z2788,(R u15 Z317 15)⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 Z1801 34),Z3317,(R (R Z588 u16 16) u140 140)⟩,⟨Z949,(R u98 Z2148 98),Z3946,Z949⟩,⟨Z1190,(R u127 (R u111 Z2414 111) 127),Z1190,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1282 u81 81),(R (R (R Z2616 u55 55) u59 59) u179 179),(R u1 Z102 1)⟩,⟨(R u1 Z417 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2958,(R u1 Z417 1)⟩,⟨Z650,(R u34 Z1917 34),Z3613,Z650⟩,⟨(R u82 Z1000 82),(R u111 Z2214 111),Z4059,(R u82 Z1000 82)⟩⟩,⟨⟨Z186,Z1344,(R u120 Z2679 120),Z186⟩,⟨Z497,Z1516,Z3004,Z497⟩,⟨(R Z723 u94 94),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3823,(R Z723 u94 94)⟩,⟨Z1065,Z2259,(R (R Z4130 u45 45) u109 109),Z1065⟩⟩,⟨⟨(R u65 Z238 65),Z1399,(R (R Z2747 u119 119) u125 125),(R u65 Z238 65)⟩,⟨Z541,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3120 u123 123) u128 128),Z541⟩,⟨(R Z825 u79 79),(R (R Z2086 u33 33) u45 45),Z3923,(R Z825 u79 79)⟩,⟨Z1135,(R Z2354 u45 45),Z1135,Z1135⟩⟩,⟨⟨Z332,Z1429,Z2799,Z332⟩,⟨Z607,(R u98 Z1828 98),Z3327,Z607⟩,⟨Z953,(R u98 Z2157 98),Z3959,Z953⟩,⟨Z1235,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1293 18),Z2624,(R u65 Z125 65)⟩,⟨(R u65 Z437 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R u65 Z437 65)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1936 98),Z3639,(R (R Z668 u79 79) u109 109)⟩,⟨(R Z1021 u88 88),Z2232,Z4068,(R Z1021 u88 88)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u120 Z2690 120),(R u1 Z199 1)⟩,⟨Z512,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R Z3015 u114 114),Z512⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z2013 39),Z3868,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R Z1074 u81 81),Z2266,Z4138,(R Z1074 u81 81)⟩⟩,⟨⟨Z287,Z1406,Z2753,Z287⟩,⟨Z548,(R u39 Z1765 39),(R (R (R Z3198 u61 61) u64 64) u190 190),Z548⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2112 u97 97) u109 109),(R (R Z3930 u45 45) u109 109),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2370,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1436,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R (R Z377 u16 16) u136 136)⟩,⟨Z613,(R u98 Z1838 98),Z3445,Z613⟩,⟨Z963,Z2166,Z4032,Z963⟩,⟨Z1251,(R u111 Z2463 111),Z1251,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,Z2488,(R u65 Z24 65)⟩,⟨(R Z400 u88 88),Z1441,Z2922,(R Z400 u88 88)⟩,⟨Z618,(R u39 Z1855 39),Z3495,Z618⟩,⟨(R u18 Z971 18),(R u111 Z2197 111),Z4041,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1316 82),(R Z2643 u119 119),(R u65 Z130 65)⟩,⟨(R u65 Z447 65),Z1502,Z2992,(R u65 Z447 65)⟩,⟨Z701,(R u98 Z1944 98),Z3706,Z701⟩,⟨Z1052,Z2241,Z4078,Z1052⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1389 u95 95) u123 123),Z2700,(R u65 Z225 65)⟩,⟨Z522,(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),(R (R (R Z3093 u59 59) u64 64) u188 188),Z522⟩,⟨Z817,(R u120 Z2053 120),Z3907,Z817⟩,⟨(R u18 Z1089 18),Z2329,(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1421,(R u120 Z2782 120),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z564 u79 79),(R (R Z1794 u97 97) u103 103),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z564 u79 79)⟩,⟨Z917,(R u34 Z2128 34),Z3939,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2377 u109 109),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1274,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u1 Z89 1)⟩,⟨(R Z405 u88 88),Z1447,Z2946,(R Z405 u88 88)⟩,⟨(R u15 Z630 15),(R u34 Z1906 34),Z3546,(R u15 Z630 15)⟩,⟨(R u18 Z983 18),(R u111 Z2203 111),Z4054,(R u18 Z983 18)⟩⟩,⟨⟨Z177,(R u82 Z1329 82),Z2655,Z177⟩,⟨(R Z484 u2 2),Z1512,Z2998,(R Z484 u2 2)⟩,⟨(R Z720 u94 94),(R u39 Z1962 39),Z3756,(R Z720 u94 94)⟩,⟨Z1059,Z2253,(R (R Z4124 u45 45) u109 109),Z1059⟩⟩,⟨⟨(R u65 Z232 65),Z1394,Z2733,(R u65 Z232 65)⟩,⟨(R u15 Z530 15),(R u98 Z1735 98),Z3112,(R u15 Z530 15)⟩,⟨Z821,(R u120 Z2057 120),Z3916,Z821⟩,⟨(R u82 Z1121 82),Z2345,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1426,(R u120 Z2793 120),(R u39 (R u15 Z318 15) 39)⟩,⟨(R (R Z590 u16 16) u140 140),(R u34 Z1810 34),Z3318,(R (R Z590 u16 16) u140 140)⟩,⟨Z950,(R u98 Z2151 98),Z3950,Z950⟩,⟨Z1196,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1285 u81 81),(R (R (R Z2619 u55 55) u59 59) u179 179),(R u1 Z103 1)⟩,⟨(R u1 Z420 1),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2959 u123 123) u125 125),(R u1 Z420 1)⟩,⟨Z652,(R u34 Z1922 34),Z3632,Z652⟩,⟨(R u82 Z1010 82),(R Z2220 u123 123),Z4060,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1349,(R u120 Z2680 120),(R Z190 u66 66)⟩,⟨Z498,Z1525,Z3007,Z498⟩,⟨(R u15 Z735 15),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3848,(R u15 Z735 15)⟩,⟨Z1069,Z2261,(R (R Z4131 u45 45) u109 109),Z1069⟩⟩,⟨⟨(R u65 Z239 65),Z1400,(R (R Z2748 u119 119) u125 125),(R u65 Z239 65)⟩,⟨Z542,Z1746,(R (R Z3122 u123 123) u128 128),Z542⟩,⟨(R Z826 u79 79),(R (R Z2089 u33 33) u45 45),Z3924,(R Z826 u79 79)⟩,⟨(R (R Z1150 u31 31) u151 151),Z2367,(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1430,(R Z2804 u114 114),(R (R Z348 u79 79) u103 103)⟩,⟨Z608,(R u98 Z1829 98),Z3328,Z608⟩,⟨Z960,(R u98 Z2160 98),Z3960,Z960⟩,⟨Z1236,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1299 18),Z2630,(R u65 Z126 65)⟩,⟨(R u65 Z440 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2965,(R u65 Z440 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1937 98),Z3641,(R (R Z670 u79 79) u109 109)⟩,⟨Z1023,Z2233,(R (R Z4069 u45 45) u109 109),Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u120 Z2691 120),(R u1 Z205 1)⟩,⟨(R u15 Z513 15),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R Z3016 u114 114),(R u15 Z513 15)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u39 Z2016 39),Z3895,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1076,Z2267,Z4139,Z1076⟩⟩,⟨⟨Z288,Z1407,Z2761,Z288⟩,⟨Z554,(R Z1770 u33 33),(R (R (R Z3199 u61 61) u64 64) u190 190),Z554⟩,⟨(R u82 Z906 82),(R (R Z2115 u97 97) u109 109),Z3931,(R u82 Z906 82)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2371,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨Z384,Z1437,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z384⟩,⟨Z614,(R u98 Z1839 98),Z3488,Z614⟩,⟨(R Z964 u81 81),Z2170,Z4034,(R Z964 u81 81)⟩,⟨(R Z1259 u17 17),(R u111 Z2465 111),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1268,Z2499,(R u65 Z25 65)⟩,⟨(R Z402 u88 88),Z1442,(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z402 u88 88)⟩,⟨(R u15 Z619 15),(R (R Z1877 u33 33) u45 45),Z3496,(R u15 Z619 15)⟩,⟨(R u18 Z972 18),Z2198,Z4048,(R u18 Z972 18)⟩⟩,⟨⟨Z139,(R u82 Z1322 82),(R (R Z2645 u119 119) u123 123),Z139⟩,⟨(R u65 Z449 65),Z1503,Z2994,(R u65 Z449 65)⟩,⟨Z702,(R u98 Z1948 98),Z3725,Z702⟩,⟨Z1053,Z2242,(R (R Z4114 u45 45) u109 109),Z1053⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1390 u95 95) u123 123),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u65 Z226 65)⟩,⟨(R u15 Z524 15),(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u15 Z524 15)⟩,⟨Z818,(R u120 Z2054 120),(R (R Z3908 u45 45) u109 109),Z818⟩,⟨(R u18 Z1094 18),Z2341,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1423,(R u120 Z2783 120),(R u39 Z310 39)⟩,⟨Z565,(R (R Z1795 u97 97) u103 103),(R (R (R Z3226 u94 94) u125 125) u128 128),Z565⟩,⟨Z935,(R u34 Z2131 34),Z3944,Z935⟩,⟨Z1184,(R Z2378 u109 109),Z1184,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1277,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u1 Z99 1)⟩,⟨Z406,Z1453,Z2947,Z406⟩,⟨(R u15 Z632 15),(R u34 Z1910 34),Z3560,(R u15 Z632 15)⟩,⟨(R u82 Z998 82),(R u111 Z2207 111),(R (R Z4055 u45 45) u109 109),(R u82 Z998 82)⟩⟩,⟨⟨Z184,(R u82 Z1334 82),Z2656,Z184⟩,⟨Z486,Z1513,Z3001,Z486⟩,⟨(R Z721 u94 94),(R u39 Z1965 39),Z3765,(R Z721 u94 94)⟩,⟨Z1063,Z2257,(R (R Z4127 u45 45) u109 109),Z1063⟩⟩,⟨⟨(R u65 Z233 65),Z1395,Z2736,(R u65 Z233 65)⟩,⟨(R u15 Z531 15),(R u98 Z1736 98),(R (R Z3118 u123 123) u128 128),(R u15 Z531 15)⟩,⟨Z822,(R Z2059 u103 103),Z3917,Z822⟩,⟨(R (R Z1126 u88 88) u94 94),Z2348,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1427,(R u120 Z2794 120),(R u39 (R u15 Z320 15) 39)⟩,⟨Z603,(R u98 Z1826 98),Z3321,Z603⟩,⟨Z951,(R u98 Z2152 98),(R (R Z3951 u45 45) u109 109),Z951⟩,⟨Z1199,Z2435,Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1286 u81 81),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u65 Z115 65)⟩,⟨(R u1 Z423 1),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2960 u123 123) u125 125),(R u1 Z423 1)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1923 34),Z3633,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),Z2223,Z4063,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2681,(R Z191 u66 66)⟩,⟨(R Z509 u66 66),Z1606,Z3010,(R Z509 u66 66)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3854,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R Z1070 u81 81),Z2262,(R (R Z4132 u45 45) u109 109),(R Z1070 u81 81)⟩⟩,⟨⟨Z275,Z1401,(R (R Z2750 u119 119) u125 125),Z275⟩,⟨Z546,(R u39 Z1751 39),Z3177,Z546⟩,⟨(R Z827 u79 79),Z2093,Z3925,(R Z827 u79 79)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2368,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1432,(R u120 Z2897 120),(R (R Z350 u79 79) u103 103)⟩,⟨Z611,(R u98 Z1836 98),Z3412,Z611⟩,⟨Z961,(R u98 Z2161 98),(R (R Z4024 u45 45) u109 109),Z961⟩,⟨Z1247,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1303 18),Z2636,(R u65 Z127 65)⟩,⟨(R u65 Z441 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2966,(R u65 Z441 65)⟩,⟨Z671,(R u98 Z1938 98),Z3651,Z671⟩,⟨Z1038,Z2235,Z4070,Z1038⟩⟩,⟨⟨(R u1 Z206 1),Z1369,(R u120 Z2692 120),(R u1 Z206 1)⟩,⟨(R u15 Z517 15),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z3017 u114 114),(R u15 Z517 15)⟩,⟨Z814,(R u39 Z2020 39),Z3901,Z814⟩,⟨(R u18 Z1077 18),Z2268,Z4140,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1411,Z2773,(R Z296 u66 66)⟩,⟨Z558,Z1780,(R (R (R Z3200 u61 61) u64 64) u190 190),Z558⟩,⟨(R u82 Z907 82),(R (R Z2116 u97 97) u109 109),Z3934,(R u82 Z907 82)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2374,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z386,Z1438,(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z386⟩,⟨Z615,(R u98 Z1841 98),Z3489,Z615⟩,⟨(R Z965 u81 81),(R (R (R Z2193 u47 47) u59 59) u171 171),Z4035,(R Z965 u81 81)⟩,⟨(R Z1260 u17 17),(R u111 Z2466 111),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1271,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z28 65)⟩,⟨(R Z403 u88 88),Z1444,(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z403 u88 88)⟩,⟨(R u15 Z620 15),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3521,(R u15 Z620 15)⟩,⟨(R u18 Z981 18),Z2200,Z4049,(R u18 Z981 18)⟩⟩,⟨⟨Z172,(R u82 Z1323 82),(R (R Z2646 u119 119) u123 123),Z172⟩,⟨(R u65 Z450 65),Z1504,Z2995,(R u65 Z450 65)⟩,⟨Z715,(R u98 Z1949 98),Z3726,Z715⟩,⟨Z1057,Z2247,Z4115,Z1057⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1392 u95 95) u123 123),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u65 Z227 65)⟩,⟨(R u15 Z525 15),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u15 Z525 15)⟩,⟨Z819,Z2055,Z3909,Z819⟩,⟨(R u82 Z1108 82),Z2343,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1424,Z2787,(R u39 (R u15 Z315 15) 39)⟩,⟨(R (R Z586 u16 16) u140 140),(R u34 Z1800 34),(R (R (R Z3227 u94 94) u125 125) u128 128),(R (R Z586 u16 16) u140 140)⟩,⟨Z948,(R u98 Z2145 98),Z3945,Z948⟩,⟨Z1187,(R Z2379 u109 109),Z1187,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1280,(R (R (R Z2539 u81 81) u97 97) u114 114),(R u1 Z101 1)⟩,⟨(R u1 Z411 1),Z1455,Z2948,(R u1 Z411 1)⟩,⟨(R Z643 u45 45),(R u34 Z1916 34),Z3602,(R Z643 u45 45)⟩,⟨(R u82 Z999 82),(R u111 Z2209 111),Z4056,(R u82 Z999 82)⟩⟩,⟨⟨Z185,Z1341,(R u120 Z2678 120),Z185⟩,⟨Z492,Z1515,Z3003,Z492⟩,⟨(R Z722 u94 94),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3816,(R Z722 u94 94)⟩,⟨Z1064,Z2258,(R (R Z4128 u45 45) u109 109),Z1064⟩⟩,⟨⟨(R u65 Z237 65),Z1397,Z2745,(R u65 Z237 65)⟩,⟨Z536,(R u98 Z1739 98),(R (R Z3119 u123 123) u128 128),Z536⟩,⟨Z823,Z2064,Z3918,Z823⟩,⟨Z1129,Z2349,Z1129,Z1129⟩⟩,⟨⟨Z329,Z1428,(R u120 Z2795 120),Z329⟩,⟨Z604,(R u98 Z1827 98),Z3325,Z604⟩,⟨Z952,(R u98 Z2154 98),Z3952,Z952⟩,⟨(R Z1205 u56 56),Z2446,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1288,Z2623,(R u65 Z117 65)⟩,⟨(R u1 Z424 1),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2961 u123 123) u125 125),(R u1 Z424 1)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1932 98),Z3635,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),Z2227,Z4064,(R u82 Z1012 82)⟩⟩,⟨⟨Z194,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2682,Z194⟩,⟨(R Z510 u66 66),Z1617,(R Z3013 u114 114),(R Z510 u66 66)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2011,Z3866,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R Z1072 u81 81),Z2265,Z4135,(R Z1072 u81 81)⟩⟩,⟨⟨Z281,Z1404,(R (R Z2752 u119 119) u125 125),Z281⟩,⟨Z547,(R u39 Z1763 39),Z3196,Z547⟩,⟨(R Z828 u79 79),Z2106,Z3929,(R Z828 u79 79)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2369,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1433,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R Z351 u79 79) u103 103)⟩,⟨Z612,(R u98 Z1837 98),Z3427,Z612⟩,⟨Z962,(R u98 Z2163 98),Z4025,Z962⟩,⟨Z1248,(R u111 Z2462 111),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1305 18),(R (R Z2641 u119 119) u123 123),(R u65 Z128 65)⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2968,(R u65 Z443 65)⟩,⟨Z679,(R u98 Z1942 98),Z3661,Z679⟩,⟨(R Z1046 u17 17),Z2236,Z4073,(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),Z1370,Z2693,(R u1 Z211 1)⟩,⟨(R u15 Z518 15),(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z3071,(R u15 Z518 15)⟩,⟨Z815,(R u120 Z2051 120),Z3902,Z815⟩,⟨(R u18 Z1081 18),Z2269,Z4160,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1412,(R (R Z2776 u50 50) u56 56),Z300⟩,⟨(R Z559 u79 79),Z1781,(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z559 u79 79)⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z3935,(R u82 Z910 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2375,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z388,Z1439,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z388⟩,⟨Z616,Z1850,Z3491,Z616⟩,⟨(R Z966 u81 81),(R (R (R Z2195 u47 47) u59 59) u171 171),Z4039,(R Z966 u81 81)⟩,⟨Z1262,(R u111 Z2470 111),Z1262,Z1262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
