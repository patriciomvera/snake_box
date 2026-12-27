import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2575812 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7315267629) (lf 1777753) (lf 3227943)) (node (lf 122887) (lf 102816619585683) (lf 1843423) (lf 95667712540696)) (node (lf 1946378259) (lf 68723570860085) (lf 58830516477995) (lf 126455514972206)) (node (lf 1876149) (lf 7315497035) (lf 68727597867093) (lf 16912449622))) (node (node (lf 4764852231) (lf 97318524510351) (lf 136904298930389) (lf 3260741)) (node (lf 1204243) (lf 16443154611) (lf 1013431976446263456) (lf 95667980976156)) (node (lf 33537051025421) (lf 12953460897) (lf 1062978719843958954) (lf 136351656640566)) (node (lf 127004935774343) (lf 5369315398) (lf 9298276040562678857908) (lf 16912449637))) (node (node (lf 110512261111943) (lf 4362477615) (lf 14966939803) (lf 3309923)) (node (lf 7748434236364146507923) (lf 16711688375) (lf 1876195) (lf 11678277678)) (node (lf 180238) (lf 1745101) (lf 16040943847) (lf 12885606464)) (node (lf 15637815465) (lf 123709085556881) (lf 68727262249020) (lf 15637815465))) (node (node (lf 13624369291) (lf 864788446778294416) (lf 15101305045) (lf 100065222246416)) (node (lf 47832446984199) (lf 33539064422427) (lf 1071984270166769830) (lf 15704809578)) (node (lf 352291) (lf 14564270279) (lf 63779392733234) (lf 15436636262)) (node (lf 102815948431499) (lf 14564368595) (lf 3285391) (lf 102815948431499)))) (node (node (node (lf 1597575) (lf 15906218155) (lf 66526963769431) (lf 3309867)) (node (lf 96216999387271) (lf 6863008549520194945170) (lf 6510313560) (lf 10201096216)) (node (lf 3959644179) (lf 68723839311925) (lf 58830449360938) (lf 138550143057966)) (node (lf 56628540153895) (lf 6241755149) (lf 139104933028083) (lf 128657893703776))) (node (node (lf 11208302727) (lf 131403384971407) (lf 123709622395033) (lf 3244363)) (node (lf 5570224147) (lf 3691397158) (lf 106993846205060452603936802) (lf 10469531676)) (node (lf 121506572230797) (lf 680003) (lf 7315742797) (lf 13087752250)) (node (lf 127005875298439) (lf 1712209) (lf 8121122920) (lf 136354877866086))) (node (node (lf 1812045835) (lf 35737416572945) (lf 122060556288154) (lf 3285391)) (node (lf 1237015) (lf 12953493657) (lf 1892455) (lf 12483584058)) (node (lf 123705863938201) (lf 1630279) (lf 7315726417) (lf 126456722931776)) (node (lf 32438747504683) (lf 63227757764691) (lf 16980541676) (lf 32438747504683))) (node (node (lf 112710479126669) (lf 63225878454323) (lf 16980353237) (lf 9664380944)) (node (lf 100065759912082) (lf 32989308600346) (lf 7047274569) (lf 16644333688)) (node (lf 1400995) (lf 15638077641) (lf 134706483585203) (lf 16241942642)) (node (lf 129205167055019) (lf 16443449557) (lf 3211529) (lf 129205167055019)))) (node (node (node (lf 1335443) (lf 1433647) (lf 66526963769429) (lf 3277107)) (node (lf 360297316978098184) (lf 8929061901273685835922) (lf 123710025212113) (lf 10201374744)) (node (lf 10537361555) (lf 68723570810909) (lf 130307900334283) (lf 13087719478)) (node (lf 56628540137479) (lf 13758980237) (lf 139104664576181) (lf 15435874405))) (node (node (lf 13355835527) (lf 1071953480082833550) (lf 1117012018828214424) (lf 3293523)) (node (lf 10403094675) (lf 12282388647) (lf 8634112179769926238370) (lf 10469810204)) (node (lf 990879889489084564) (lf 1728707) (lf 8389500973) (lf 15369453626)) (node (lf 8486322021408760414342) (lf 663625) (lf 16712114409) (lf 138554169589866))) (node (node (lf 5033385995) (lf 106114751783085) (lf 68725987057749) (lf 3252619)) (node (lf 5838675991) (lf 16711688361) (lf 57181517660198) (lf 704547)) (node (lf 106113677861009) (lf 126457260597442) (lf 7248609360) (lf 138551351017536)) (node (lf 58827026554891) (lf 16309199059) (lf 139104597410012) (lf 58827026554891))) (node (node (lf 1140973579) (lf 63225878437907) (lf 16980353181) (lf 126453501706256)) (node (lf 48380189523988) (lf 12550815898) (lf 8121032777) (lf 102266258800686)) (node (lf 1384611) (lf 7181262859) (lf 134156727763122) (lf 16913031292)) (node (lf 8633859947400709554314) (lf 48934106587207) (lf 3178789) (lf 8633859947400709554314)))) (node (node (node (lf 1006706695) (lf 26391433527334) (lf 53332287234073) (lf 3350935)) (node (lf 7674566190327676371080) (lf 4094074901) (lf 1013431976714764496) (lf 133051108442136)) (node (lf 12550627475) (lf 4362567728) (lf 129207851638955) (lf 15369420854)) (node (lf 100617059377319) (lf 15906611405) (lf 139104664330421) (lf 16241279077))) (node (node (lf 7305658333200028598407) (lf 3288719405) (lf 14832787611) (lf 3342685)) (node (lf 14161207443) (lf 12282405017) (lf 827491) (lf 133051376877596)) (node (lf 1812127759) (lf 1745091) (lf 130307900154029) (lf 136351925076026)) (node (lf 7046832169) (lf 6510223437) (lf 68727329366077) (lf 7046832169))) (node (node (lf 13624254603) (lf 106114751783057) (lf 68725987057693) (lf 85771570872336)) (node (lf 47832446984211) (lf 1116998272785121432) (lf 131407143526567) (lf 1876003)) (node (lf 864779649611399312) (lf 5973286983) (lf 1990771) (lf 15033983072)) (node (lf 90068884532266470469812234) (lf 5973385299) (lf 3187075) (lf 90068884532266470469812234))) (node (node (lf 3154239499) (lf 100617462112403) (lf 123709890863261) (lf 138548129792016)) (node (lf 10805780629) (lf 35738222026805) (lf 136904835915945) (lf 11677646894)) (node (lf 1482921) (lf 1053954476615417994) (lf 66528306159701) (lf 15435874390)) (node (lf 3288703019) (lf 48384350765126) (lf 3309861) (lf 3288703019))))) (node (node (node (node (lf 1138823) (lf 7315365933) (lf 53332287348821) (lf 3309863)) (node (lf 3154239495) (lf 133603213631667) (lf 1843297) (lf 100065759117336)) (node (lf 1946378251) (lf 68723570860077) (lf 59380809351242) (lf 128654538260526)) (node (lf 1026919682631073954) (lf 6241787981) (lf 68727597867061) (lf 15033213024))) (node (node (lf 2617434119) (lf 131403519221931) (lf 123709622493337) (lf 3293509)) (node (lf 1812111379) (lf 2007221) (lf 1013430876934635680) (lf 100066027552796)) (node (lf 51131384569883) (lf 12953452704) (lf 1071985919098699946) (lf 138550679928886)) (node (lf 100617059360903) (lf 5369315342) (lf 2039929) (lf 16913309820))) (node (node (lf 92919001391241) (lf 3288719377) (lf 122060556353738) (lf 3342691)) (node (lf 86321931657363) (lf 12282306713) (lf 1908965) (lf 12214255651)) (node (lf 1745010702) (lf 1876173) (lf 16040943791) (lf 123158187999296)) (node (lf 1384585) (lf 123709085524113) (lf 68727262117948) (lf 1384585))) (node (node (lf 13624500363) (lf 1466419) (lf 15101305037) (lf 102264245534736)) (node (lf 100615582834835) (lf 32439015923739) (lf 1071983720075411622) (lf 16241279011)) (node (lf 417827) (lf 15638012103) (lf 63779392602162) (lf 15704342595)) (node (lf 129205167038635) (lf 14832804051) (lf 3293443) (lf 129205167038635)))) (node (node (node (lf 1204363) (lf 11879686285) (lf 53332287348761) (lf 3326251)) (node (lf 79174434898054) (lf 8929061901273753084066) (lf 6510313552) (lf 13087473688)) (node (lf 3959644171) (lf 35738221912093) (lf 131407546245347) (lf 102266795671606)) (node (lf 30239724199943) (lf 14027432139) (lf 136905641320661) (lf 133055940280416))) (node (node (lf 13355786375) (lf 792729753094504590) (lf 136904298930329) (lf 3342667)) (node (lf 3422773267) (lf 3691397142) (lf 106994141352965631956762658) (lf 13087506460)) (node (lf 121506572181645) (lf 811075) (lf 7315742765) (lf 12482953274)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 8121122904) (lf 138553901154406))) (node (node (lf 1812062219) (lf 4362477609) (lf 120960373571738) (lf 3178869)) (node (lf 1677910035) (lf 16711688373) (lf 57731273482279) (lf 12885426211)) (node (lf 106113677893777) (lf 5839069255) (lf 7315726385) (lf 128655746220096)) (node (lf 58827831877675) (lf 63227757748243) (lf 16980541660) (lf 58827831877675))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 14832803997) (lf 123154966773776)) (node (lf 100065759912070) (lf 32438948806682) (lf 7047274537) (lf 16912449571)) (node (lf 1466531) (lf 15638143177) (lf 133605898215603) (lf 16643981379)) (node (lf 129204361715851) (lf 14564368533) (lf 3326217) (lf 129204361715851)))) (node (node (node (lf 1597587) (lf 26941189349415) (lf 53332287332377) (lf 3309875)) (node (lf 360314359609671692) (lf 1482805) (lf 123710025212065) (lf 15369175064)) (node (lf 102814874558603) (lf 68723570745373) (lf 130307900137643) (lf 12214517814)) (node (lf 88858040197222780681601030) (lf 14832771277) (lf 134706483601589) (lf 15436914790))) (node (node (lf 11208417415) (lf 1071952929991475342) (lf 14967087315) (lf 3342675)) (node (lf 12013707411) (lf 100617327796375) (lf 8929260084949279064226) (lf 15369207836)) (node (lf 990879889489084556) (lf 1859779) (lf 110016824868412175078228012) (lf 126456320278586)) (node (lf 1384489) (lf 794705) (lf 136905574121688) (lf 136355683172466))) (node (node (lf 5033517067) (lf 97318524526737) (lf 53332555767837) (lf 3187075)) (node (lf 47832447000599) (lf 16711688345) (lf 57181517430822) (lf 1335382)) (node (lf 123705863905425) (lf 109964519030918) (lf 7248609328) (lf 704579)) (node (lf 58827831861259) (lf 16309182611) (lf 1958111) (lf 58827831861259))) (node (node (lf 3154255887) (lf 92484965266054652776169490) (lf 139103322218709) (lf 128652524994576)) (node (lf 48380189523976) (lf 12550750362) (lf 8121032745) (lf 105564793733166)) (node (lf 1417379) (lf 12175328511995280900106) (lf 133605831098546) (lf 15033172054)) (node (lf 8633913990596238000266) (lf 48934106587159) (lf 3195173) (lf 8633913990596238000266)))) (node (node (node (lf 4764803079) (lf 26391433527310) (lf 66526963769369) (lf 3178821)) (node (lf 7674638247921714299016) (lf 7852236853) (lf 8302034753247350751392) (lf 136349643374616)) (node (lf 12550627467) (lf 532540) (lf 1071986469458690250) (lf 126456051843126)) (node (lf 96218610196615) (lf 15906480269) (lf 9298276040563618513108) (lf 16242221170))) (node (node (lf 9740205152083657170950) (lf 35737416622121) (lf 14832722075) (lf 3318163)) (node (lf 12013756563) (lf 16711606453) (lf 860261) (lf 136349911810076)) (node (lf 1745010702) (lf 1679561) (lf 139104127393965) (lf 138550948364346)) (node (lf 1384615) (lf 5436448785) (lf 68727329235005) (lf 1384615))) (node (node (lf 10403045515) (lf 106114751766673) (lf 68725718556701) (lf 9663963152)) (node (lf 3691175943) (lf 1531963) (lf 1071984270166999238) (lf 15435874339)) (node (lf 1008894837687255184) (lf 7047159881) (lf 64329148424243) (lf 1876035)) (node (lf 102816082665643) (lf 7852433491) (lf 3195139) (lf 102816082665643))) (node (node (lf 122891) (lf 133602945179827) (lf 139103322218653) (lf 85772107743256)) (node (lf 119307280490633) (lf 35738222026797) (lf 1049465172316979368) (lf 123156980039726)) (node (lf 1876137) (lf 1679437) (lf 66528306159669) (lf 15704342614)) (node (lf 4094009387) (lf 48384350765078) (lf 3326245) (lf 4094009387))))) (node (node (node (node (lf 1204359) (lf 11879686315) (lf 66526426882133) (lf 3326247)) (node (lf 385039) (lf 133602945163411) (lf 53332555800657) (lf 102264782405656)) (node (lf 3959660571) (lf 68723570860061) (lf 59380809351210) (lf 133052584837166)) (node (lf 1368103) (lf 7315529805) (lf 112434676543674628493180980) (lf 15369764960))) (node (node (lf 4764917767) (lf 97318524477583) (lf 136903762026649) (lf 3342661)) (node (lf 1812127763) (lf 1499191) (lf 1859683) (lf 102265050841116)) (node (lf 121506840682651) (lf 581699) (lf 1941613) (lf 105565599039546)) (node (lf 127005875364007) (lf 5369282574) (lf 66528306077785) (lf 128658296356966))) (node (node (lf 110511187435657) (lf 4362477613) (lf 999920077649821850) (lf 3309929)) (node (lf 99516339658901) (lf 16711606441) (lf 1941733) (lf 12215148598)) (node (lf 88521223381137) (lf 1876181) (lf 16040911023) (lf 12885729344)) (node (lf 1908905) (lf 114912656949392) (lf 68726725247036) (lf 1908905))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 16980386013) (lf 105562780467216)) (node (lf 100615582834823) (lf 32989308665898) (lf 1908841) (lf 16241680498)) (node (lf 811043) (lf 13490512009) (lf 63228495937586) (lf 15705071722)) (node (lf 129204227498123) (lf 16443416787) (lf 3326211) (lf 129204227498123)))) (node (node (node (lf 1335435) (lf 15906250925) (lf 66526426882121) (lf 3178801)) (node (lf 95667109314694) (lf 8929043885775664726162) (lf 6510280784) (lf 10201251864)) (node (lf 10404224881745549475850) (lf 68723839311917) (lf 131407546245323) (lf 105565330604086)) (node (lf 56628540203047) (lf 14832738507) (lf 136905641320629) (lf 136354475212896))) (node (node (lf 10134610055) (lf 1071953480082866342) (lf 136903761928345) (lf 3162451)) (node (lf 5570256915) (lf 3691298838) (lf 106994141370980030466244642) (lf 10469687324)) (node (lf 720662262378037388) (lf 1630403) (lf 68726792478765) (lf 123157785346106)) (node (lf 8486322024707362447522) (lf 663629) (lf 8121024600) (lf 133056611369066))) (node (node (lf 5033287691) (lf 4362477585) (lf 122059885199514) (lf 3309941)) (node (lf 1677910023) (lf 16711590041) (lf 57731273252903) (lf 12886237248)) (node (lf 123705863938193) (lf 6912925767) (lf 7315529777) (lf 133053792796736)) (node (lf 32438747488267) (lf 12470386349580669698066) (lf 16980476124) (lf 32438747488267))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 16980353229) (lf 9664503824)) (node (lf 1253401) (lf 102816351084699) (lf 66527500755017) (lf 16912769148)) (node (lf 1859747) (lf 1663051) (lf 134156727894226) (lf 16644595832)) (node (lf 129205167022219) (lf 16443482325) (lf 3244315) (lf 129205167022219)))) (node (node (node (lf 873787397950750854) (lf 26941189316623) (lf 66526426865689) (lf 3326259)) (node (lf 360314359609671688) (lf 4094074931) (lf 123710025179345) (lf 126454038577176)) (node (lf 10537361547) (lf 95509714816837451367415836) (lf 131407411962027) (lf 123157516910646)) (node (lf 88859811084653856798556166) (lf 15906513101) (lf 139104933028053) (lf 15704342629))) (node (node (lf 13355901063) (lf 1450033) (lf 14967087307) (lf 3211609)) (node (lf 10403111059) (lf 100617260679318) (lf 8929278099347788546210) (lf 126454307012636)) (node (lf 990878240020267148) (lf 11953940565911115726914) (lf 139104127639757) (lf 128655343566906)) (node (lf 3288670247) (lf 6510223377) (lf 2072701) (lf 138554706460786))) (node (node (lf 10403029131) (lf 106114751783081) (lf 68725987057741) (lf 3219847)) (node (lf 3691175955) (lf 16711491737) (lf 56631426072614) (lf 15033172003)) (node (lf 123708011454617) (lf 1646665) (lf 7248412720) (lf 1597526)) (node (lf 90067113590792198824411146) (lf 1089987672217763986) (lf 1949918) (lf 90067113590792198824411146))) (node (node (lf 139279) (lf 92487031319405306755432466) (lf 123709890928797) (lf 133050571571216)) (node (lf 10268893333) (lf 102816283967642) (lf 108807751456828358694338600) (lf 11677491246)) (node (lf 1482915) (lf 15772262603) (lf 2007157) (lf 827478)) (node (lf 8633913991695749628042) (lf 48934106488855) (lf 3227941) (lf 8633913991695749628042)))) (node (node (node (lf 1543626759) (lf 26391433494542) (lf 66526426767385) (lf 3195205)) (node (lf 7674638256168252850312) (lf 1482931) (lf 1013431976714764448) (lf 138548666662936)) (node (lf 837755303000948874) (lf 4362567728) (lf 1071986469458690218) (lf 128655075131446)) (node (lf 127005338443943) (lf 5436399631) (lf 9150688575524852891828) (lf 16643981413))) (node (node (lf 84122371432583) (lf 3288719401) (lf 14967005387) (lf 3162467)) (node (lf 14161240211) (lf 12953510057) (lf 893029) (lf 138548935098396)) (node (lf 213014) (lf 1745097) (lf 1067481769849749676) (lf 12885450816)) (node (lf 15637749927) (lf 6510223433) (lf 68726792364093) (lf 15637749927))) (node (node (lf 11476787339) (lf 106114751733905) (lf 68725718491165) (lf 10939924496)) (node (lf 5838659591) (lf 33539064487979) (lf 1071984270166999206) (lf 15436374118)) (node (lf 1008911880453062800) (lf 5973286921) (lf 63228563054643) (lf 1876163)) (node (lf 96218878664843) (lf 6241853525) (lf 3227907) (lf 96218878664843))) (node (node (lf 3154239499) (lf 102816485367955) (lf 139103053717661) (lf 10200834072)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 1117020815994978472) (lf 11677769774)) (node (lf 1482925) (lf 5436448843) (lf 68727329415253) (lf 16241279062)) (node (lf 7315234859) (lf 48384350666774) (lf 3162407) (lf 7315234859))))) (node (node (node (node (lf 1335431) (lf 11611234445) (lf 53332287348809) (lf 3162411)) (node (lf 96216999387275) (lf 133603213598867) (lf 53332488683600) (lf 105563317338136)) (node (lf 32437539397643) (lf 35738221977629) (lf 59380809154602) (lf 136351119769646)) (node (lf 30239724216359) (lf 7315628109) (lf 112434676557187076642734132) (lf 126458870415456))) (node (node (lf 4765048839) (lf 131403384971431) (lf 136904298930377) (lf 3162443)) (node (lf 3422740499) (lf 30239992635415) (lf 63229100089443) (lf 105563585773596)) (node (lf 121506572230805) (lf 614467) (lf 8389501035) (lf 12482797626)) (node (lf 127005338427527) (lf 4966629390) (lf 66528238960728) (lf 133056342933606))) (node (node (lf 1138699) (lf 3288702993) (lf 122060556353690) (lf 3244397)) (node (lf 117108525703317) (lf 16711606425) (lf 2007269) (lf 12482723875)) (node (lf 106113677893785) (lf 1026937276964864194) (lf 131407344877742) (lf 15369502784)) (node (lf 1400875) (lf 1728595) (lf 139104597410012) (lf 1400875))) (node (node (lf 95118293082253) (lf 63225610018867) (lf 15101304989) (lf 13087408144)) (node (lf 83573018345606) (lf 32989308665882) (lf 8121032807) (lf 16643981347)) (node (lf 1368227) (lf 14564335817) (lf 134706483716275) (lf 16241279043)) (node (lf 102816082649227) (lf 14832836821) (lf 3350935) (lf 102816082649227)))) (node (node (node (lf 1597579) (lf 15906218125) (lf 66526426882073) (lf 3244337)) (node (lf 1187857) (lf 8929061900174174208146) (lf 123710025212121) (lf 123155503644696)) (node (lf 102814874558611) (lf 68723839311901) (lf 131407546245291) (lf 12214362166)) (node (lf 56628003266567) (lf 15906480331) (lf 139104664576213) (lf 138553498501216))) (node (node (lf 11208351879) (lf 1071953480082866318) (lf 1008925627771322520) (lf 3277139)) (node (lf 5570453523) (lf 30239925518358) (lf 133606435250403) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 1663171) (lf 8389501005) (lf 12483076154)) (node (lf 8486285992611741450374) (lf 6510223433) (lf 136905641238745) (lf 136355146301546))) (node (node (lf 2885902347) (lf 91880723694654925561987088) (lf 1810525) (lf 3342709)) (node (lf 3691192343) (lf 12953395353) (lf 57181517660230) (lf 1597603)) (node (lf 123708011454621) (lf 5839052807) (lf 7047094321) (lf 136352327729216)) (node (lf 58827831894059) (lf 12470512450370236071954) (lf 139104597410012) (lf 58827831894059))) (node (node (lf 1171471) (lf 63225610002451) (lf 14832738461) (lf 15369109520)) (node (lf 48929945346057) (lf 12550815914) (lf 66527500754985) (lf 100067235512366)) (node (lf 10773348927599370633250) (lf 7181279307) (lf 134156727894194) (lf 16912449603)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 3293467) (lf 6862972516324592599178)))) (node (node (node (lf 1105927) (lf 25841409253391) (lf 66526963769417) (lf 3277117)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 123709890961569) (lf 128653061865496)) (node (lf 12550643867) (lf 1581121) (lf 131407411765419) (lf 12214640694)) (node (lf 88859811120682653817520134) (lf 14027432077) (lf 139104933028021) (lf 15705350250))) (node (node (lf 13356032135) (lf 35737416622125) (lf 14967087259) (lf 3244381)) (node (lf 12013723795) (lf 12953510069) (lf 1876069) (lf 128653330300956)) (node (lf 990879889489035404) (lf 1679555) (lf 139104127639725) (lf 133053390143546)) (node (lf 3288670217) (lf 663569) (lf 68727329366109) (lf 138555109113976))) (node (node (lf 11476770955) (lf 97318524493969) (lf 53332555702301) (lf 83572547584016)) (node (lf 5838659603) (lf 1116992775226982552) (lf 128108608643271) (lf 15033720928)) (node (lf 123708011454609) (lf 5436416071) (lf 6979977264) (lf 15033172035)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 3162371) (lf 90068884478223274941366282))) (node (node (lf 3154255887) (lf 102816619602099) (lf 139103322218701) (lf 136349106503696)) (node (lf 10805780631) (lf 102816283967642) (lf 136904835915977) (lf 13087653934)) (node (lf 1417385) (lf 15772246155) (lf 68727597867123) (lf 1876054)) (node (lf 1417261) (lf 47834326425623) (lf 3260709) (lf 1417261)))) (node (node (node (lf 2617368583) (lf 25841342136334) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 1013431976714698912) (lf 10469269532)) (node (lf 1286173) (lf 532528) (lf 1071986469458493610) (lf 133053121708086)) (node (lf 127005875314855) (lf 5033746447) (lf 9298262528114529304756) (lf 16644874360))) (node (node (lf 92918464454791) (lf 35737416622097) (lf 14967005339) (lf 3228003)) (node (lf 14161436819) (lf 12953510041) (lf 958565) (lf 11677319203)) (node (lf 213006) (lf 1876169) (lf 1135037413527748780) (lf 13087801408)) (node (lf 1450153) (lf 6510223377) (lf 68727262249052) (lf 1450153))) (node (node (lf 11476885643) (lf 797232803100295312) (lf 12839492372788570325020) (lf 95667175669776)) (node (lf 5838921751) (lf 33539064487963) (lf 1044962122311188646) (lf 15704342563)) (node (lf 319523) (lf 14027399367) (lf 63779392733266) (lf 15435874371)) (node (lf 129204361732267) (lf 7852499029) (lf 3260675) (lf 129204361732267))) (node (node (lf 3154239495) (lf 133603213615283) (lf 139103053652125) (lf 10939990040)) (node (lf 1269787) (lf 68723839311931) (lf 1925227) (lf 15369355310)) (node (lf 1876141) (lf 6241755211) (lf 68727329415221) (lf 16643981398)) (node (lf 4094042157) (lf 47834259308566) (lf 3211559) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee633582430df5 0x1eee121824d0de5 0x1eec32f82410cc9 0x1ef61d983a08f77) (w 0x155a3dfc367068d 0x1cc10d47c18f76 0x1e1c273878c8f87 0x1e1c20d86948f8b)) (q (w 0x3fc17847c78f52 0x1f2e126831e8f93 0x169a3e6c4af09b5 0xefc33847cf89ce) (w 0x1f4e0de84fc8fa3 0x191a3eac38b0f7d 0xcd4299861f0ca2 0x191e0f482328a67))) (q (q (w 0xbca3ebc18d0431 0x4fc10d80ff038e 0x1f6e14182ee8fb3 0x1f023eec241063d) (w 0x73c10d47c189ce 0x1f86204848c8fbf 0x1f8e395872d0e72 0x1f960b582870029)) (q (w 0x16823f3c2ff0631 0xc042e047e98546 0x13cc2a947eb8b06 0x139c2d647ed847a) (w 0x1fc606781408fdf 0x17223f9c29d0511 0xbfc18d47f58412 0x51c0a487428fef)))) (q (q (q (w 0x1d0c23287508ff3 0x127c1f087d48ff7 0x12042248447093a 0x1ffe16481828ffb) (w 0x20063aa86d30029 0x52401c2e3055d 0x52402c6ed0ee2 0x52366c73f0d9a)) (q (w 0x5236bc6d70eb2 0x1892364c7290d92 0x17ec19a88078bce 0x11dc23983469013) (w 0x203610683229017 0xb3c3ff480f8b9a 0x20460d2822c8fff 0x204e26284c70b91))) (q (q (w 0x47600780130239 0x205619783310885 0x205e26284c70b8d 0x1b1638886c50029) (w 0xad240cc2510645 0x11b41a3481b834a 0x1c4c2048720903b 0x1784308481f8e2a)) (q (w 0x60a2f0c5f704ea 0xcd2308c7770da6 0x5ac17746d38c36 0x204c3ff482182d2) (w 0x1bb40c147ff9042 0xb3c3ff86ed8f46 0x179c2fd48218592 0x16c11945e782de))))) (q (q (q (q (w 0x1304263856e8bf7 0x20960f4822c9047 0x1472413c5890add 0x16242d94829895e) (w 0x6942a284e09057 0x20be0d28232905b 0x20c617f82fd0d79 0x1ad2419c30f0639)) (q (w 0x1cda41ac73305fa 0x1c2241bc6b905fa 0x138a41cc6a1061e 0x134a41dc32d0666) (w 0x17ec17944d389ce 0x522fdc5d303ce 0x1e2241ec6c10dee 0x131c2b6483f894e))) (q (q (w 0x59c0d748418982 0x66412a8230835f 0x1ccc08286b49087 0x211e13b82ee908b) (w 0x212637c84090e0d 0x212e26283950a7d 0x21360bb817d05ad 0x6b2427c23f063d)) (q (w 0xa7417841ad8376 0x214e0df861090a3 0x17c442ac6530bad 0x16a242bc16f0002) (w 0x15e42d5485989ca 0x21760e7821e90b7 0x175e2ec85d70001 0x158a2ecc5750b81)))) (q (q (q (w 0x8140f9485f8aee 0x218e0c6821e90c3 0x12ca432c18d09a9 0x1cb2259c16d0982) (w 0x15d42e5486784da 0x2076234881c90d3 0xaaa435c3e90b39 0xa842e5486d819e)) (q (w 0x21c621c82f290df 0xb9a439c44f10d1 0x14942e6487584da 0x21e60c682a890ef) (w 0x21ee19783310899 0x16aa316c6530c59 0x194c313487d8aea 0x220611a855490ff))) (q (q (w 0x1552441c5270b89 0x118c1a348858a4e 0x222618286a6910f 0xd1a445c4e70b51) (w 0x109c1a3488d87d2 0x22460bb82d8911f 0x167a449c1cf0e49 0x221a2cfc5b30546)) (q (w 0x103c2d5489588c2 0x1d24253874a912f 0x226e2ba85b29133 0x13ee2d981c509f5) (w 0x212a44ec4cb0aa5 0x6ec0d7480d901a 0x52425c2b5035f 0x186a33fc68b0cfe)))))) (q (q (q (q (q (w 0x215619a800110aa 0x227e2a285430961 0x2286132826b10ad 0x167a0b8c1710029) (w 0xad2451c5b3098e 0xe4c24e48a58506 0xd0421888a78942 0xa0c17b48a98676)) (q (w 0x2026404816e9157 0x22b624f83670939 0xd4a258c4c10961 0xefc24648af86c2) (w 0x22ce14182f09163 0x16ca45ac4650b95 0x1cc33048b7838a 0x17840b748b98dde))) (q (q (w 0x20a62a088288bc3 0x111a45dc0ff0279 0x4f21c6c44d071a 0xa0c2b948bd81a2) (w 0x55c1e0849e917f 0x230e2bb85aa9183 0xde2462c4af0ad9 0x186223844300c2)) (q (w 0x1672463c30f0635 0xf12464c2a10ad2 0xcf424c849d029a 0xb8c2b248cb8682) (w 0x149c28148cd8a12 0x133c2758192919f 0x108c1a348d189aa 0x108444748d38852)))) (q (q (q (w 0x235615082ee911f 0x4f246bc075027d 0x106c2d648d9820a 0x21409f48db89ce) (w 0x237e3dd831e91bb 0x1542470c5350a35 0x122a471c4e9077a 0x162c27e48e58766)) (q (w 0x23a61d9855091cf 0x174c475c3770a45 0x103c1fe48ed895e 0x23c603a814091df) (w 0xff421280d30d01 0x37c1fe48f3869a 0x23de1a6884911eb 0x3fc47cc0df0279))) (q (q (w 0x7942c7853e91f7 0x1bfc25788ed0ada 0xebc24641e58682 0x23f61d9848c91db) (w 0x162c27d83e70895 0x122247fc1e50dfe 0x21242258901889e 0x241624086fa9207)) (q (w 0x1a0247fc8ff1206 0x13ec2128903917a 0x79407f86ff0b16 0x18cc1e783f8920f) (w 0x35c00085e50c32 0x4f435f86f501ba 0x1be41a680ff008e 0xf5c2ac89051092))))) (q (q (q (q (w 0x23fc48381e50e02 0xff2023c3770df2 0x100447941e5869a 0x1be425784fb0e02) (w 0x23ce37f858b0ada 0x241447fc84911f9 0x242622c8488920f 0x7ba479c8f3120d)) (q (w 0x15cc29187e50412 0x23bc340490b8ba6 0xa1406080c901c6 0x23be36086f7002a) (w 0xd3447780b51095 0x162c1f787070df2 0x23cc37782850ae2 0x5448584af0e02))) (q (q (w 0x212e36086f7008e 0x1bbc38088f70df1 0x1bec3608015050a 0x15b42b9858b0902) (w 0x11c42586f70a22 0x138c0de88e6808f 0x15b4023835309b6 0x1bdc37f884b0a22)) (q (w 0x3fc45e40478ba6 0x1a0437c844b1097 0x162c27d842507ce 0x189419a48ef8dfe) (w 0x23ce2ba87ce8c4b 0x241a47bc4e7099d 0x23cc38348ef91de 0x2124483c56d0b16)))) (q (q (q (w 0x15b42c584810df6 0x23be38088ef0a22 0x136c485c03709b9 0x163c29f817711ce) (w 0x23bc1a084af0ada 0x11e37f85d3008e 0x1752473c06f0281 0x23be2b6850b8a16)) (q (w 0x1f92486c4e711d1 0xd3447a490f83da 0x244e0a983c49223 0xfb448ac499093a) (w 0x54c25049178682 0xa2400581ee9233 0x247606f81409237 0x241e3808567120d))) (q (q (w 0x11c483850b0ae5 0x13ea285c04711de 0x1004424858b0dfe 0x103c48b8680920f) (w 0x23bc200858b0e0e 0x241c37d80470df2 0xfc04d450b8a16 0x23be17681ee807f)) (q (w 0x142c2a080470ba9 0x142e2008486808f 0x241e34080d107f9 0x245e2c682c50305) (w 0x148c477c05f11dd 0xb1c377491f8ae6 0x13ec200842f11ea 0x248637c86ff0ace))))))) (q (q (q (q (q (q (w 0x1a02491c4e50aa1 0x1bbc47a840b05aa 0x15c42c689170306 0x247c48687071242) (w 0x120437c86fb069a 0x1b04221844b0ba6 0x14e41cc838f0a4a 0x1bdc02383470e02)) (q (w 0x243c48d491f8dfe 0x136c26e8037033e 0xa840c185a109f2 0x15042b685730a46) (w 0x14d429c891f095e 0x1b040238347071e 0x1a02023c6f70dfe 0xf9427d490f858e))) (q (q (w 0x247e48687069237 0x60a490c34d07f1 0x13ec340858d05aa 0xfe420089258816) (w 0xf1c37f86c1069a 0xd1c29c8701008e 0x1be437f86f707a2 0x1bec48f86fb008e)) (q (w 0xfe2493c7010a4a 0xe5424c89298802 0x24ae37c83c70732 0x246e1a3888f1235) (w 0x246c37c834d1255 0x1bfc37b8047124e 0x1fbc383492b8e02 0xe541cc84990802)))) (q (q (q (w 0x24b6380892b124e 0xd1c1f083e30931 0x249c49686ff0dee 0xea42a84927808e) (w 0x14942738927125b 0x249e380892b0e0e 0xfe420089251091 0x1bfc3608539069a)) (q (w 0x1be43808047078e 0xf9427d891e924b 0x1bfc492834707c2 0x1c0402385250dee) (w 0x197a482c927120a 0x6ec26e491f82a6 0x1372493c4f9124b 0x9ec2b7419f833e))) (q (q (w 0x243c377492b8b1a 0x148c4778448921f 0xd1c1c783990a72 0x23be2a084af07a2) (w 0x2414497c5410ba9 0x187e30f83349263 0x136a499c0df0555 0x14941fc83491246)) (q (w 0x24142a084af078e 0x60a49ac3b3008e 0x102c4938681059a 0xd1c37d8539126a) (w 0x24c41e884810df2 0x11c37b86ff0d82 0x249e4828541095e 0x136c26e803706a5))))) (q (q (q (q (w 0x136c3e984e29263 0x1be442483f88fa7 0x1f4c1a48047078e 0x24142578541124e) (w 0x13f448549358dfe 0x168402f8179002a 0xe642b785230892 0xd1c477838f0a6a)) (q (w 0x1bec1e883d30902 0x1b0449387d3126a 0x12bc02386f70dfe 0x171a023c9050a82) (w 0xecc28548ef8b12 0x241616086f28a17 0x2392485c44f0a15 0xdd42218927889e))) (q (q (w 0x24d637f86f7068e 0x170c49bc8390de5 0x118c221493982ae 0x24d437d893b86ea) (w 0x24d637f86f7068e 0x12b4468801f09a9 0x188c31d86410c06 0xe942038403066a)) (q (w 0x1bf435f86f5090e 0x121a468c3b3069a 0x100437d893d8766 0x23bc27d844f08ee) (w 0xdca49fc7090b12 0x1ef41d28627009a 0x100c19a861b0ca6 0x1bd41d988f5080e)))) (q (q (q (w 0x1c041a684ff0dfa 0x78c48b85708c37 0xbfc48246278506 0x113c22580ff05d2) (w 0x1bbc31386f111a2 0x1bec28f81c70c36 0x1564360848106ea 0x1bdc1a3837b09fe)) (q (w 0x1c0402386f90dfe 0x11c49f89350ba6 0x186e37f86f7068e 0x15b2313c6230669) (w 0x1f3c2678575094a 0xa842d046c189ce 0x1812468c56d0ae6 0x133a302c335100e))) (q (q (w 0x1c02403c4e7069a 0x5543e0490591ee 0x14ce10085328f83 0x18ec32084ad099d) (w 0x103420283350c46 0x1afc37a834d0d82 0xdec27f85590dfa 0x1be4380870709ce)) (q (w 0x1bfc37b83470c36 0x188e2c485c88c37 0xdb41da80750745 0x245e2e687088d83) (w 0x113249ac0750749 0x1094483493f8236 0xd3437f84fb0802 0x186c2c586f90e02)))))) (q (q (q (q (q (w 0x25063e78700920f 0x1be44a1c34d0f79 0xfb4380844306da 0x103c2d349458c36) (w 0x251e48a868109ce 0x250420787c10d01 0x20e418d47c18e02 0x1bec4a386f89293)) (q (w 0x241c3838341128a 0xfb41f485750e02 0x14bc2a849458c36 0x1c0440386f8928f) (w 0x241c2b684a50e0e 0x1f3a4a2c9451297 0x253649e890d0b6e 0xea41db891f0935))) (q (q (w 0x247e2e387088937 0x2416380834d1209 0x1bec424894d0e01 0x252c2c787090902) (w 0x241c30d8707128a 0x241e227848a8c37 0x251624f83e70941 0xd1a4a5c4810ba9)) (q (w 0x15044a5494d86ea 0x1ef24a8c61b129f 0x1bfc3e9834906da 0x146c2b686fb0b16) (w 0x186c2a08047095e 0x1bfc37b894d12a2 0x150402384af0a36 0xd3449a461b8c36)))) (q (q (q (w 0x197c1d48701129b 0x24a423184990782 0xf4437c8347069a 0x186c1e386f70dfe) (w 0x12ca494c5d30e02 0x5b425844b38666 0xa3e0b5828e8963 0x166a0d5c1670355)) (q (w 0x131c2ce459b898e 0x12d60b684b48b3b 0xd4a1a8c32d06a1 0x5ac1464353865a) (w 0x7be0b481ee851b 0x7c20f9c16903e5 0xcc41ea41f182d2 0x6c60b381b087ab))) (q (q (w 0xa2a148c16b0521 0x5ac144428b82d6 0x1fa626387e88513 0x7d22d0c4c70b41) (w 0x131429e41f582d2 0xde619783788a7b 0x13f23eac32f0fa9 0x131429f44fd8986)) (q (w 0x1fce0b587f28a7f 0x6b24a8c3170f75 0x131c43541ad82ce 0x21860b4886090d7) (w 0x22ba44fc16d113d 0x131c46448af865a 0x75e0b081d69193 0xdca2c2c4bf0b09))))) (q (q (q (q (w 0x5840ec4373864e 0x13d625d84f483b3 0x9d22c3c4bf0b0d 0x58c139427582c6) (w 0x64e0af819284e7 0xf321e7c329079d 0x5840ea43cd8652 0x65e0af819683ab)) (q (w 0x12aa0cac15f0329 0x59425444ab82ca 0x12b60b284ac8953 0x2465c4751195) (w 0x179400045e38bc6 0x176e2ed80008bcb 0x22eec5dd0001 0x17c40b740018bbe))) (q (q (w 0x17c62f9816e8bbf 0x5ba2f9c5f502dd 0x17e40b745f58bee 0x17de30e833482df) (w 0x18f219ac6210669 0x194c2fe45f98ca6 0x181e32986068bfb 0x17c22edc6550bb5)) (q (w 0x19542fb45f18caa 0x1876328863e8bef 0x1772300c6510c01 0x19442f945dd8ca2) (w 0x187e328861e8be7 0x17d2000c6490001 0x192419a45f58c92 0x17be31d85ee866b)))) (q (q (q (w 0x178a310c63b0c61 0x18ec31345e38c76 0x17ae30c85ea8c4f 0x1852305c6190c15) (w 0x18642f246158c32 0x59e0b380148bcb 0x520bac1750029 0x5a400a416d82da)) (q (w 0x5ae0b5801482d3 0x520b9c1730029 0x1b9400a46198dba 0x18ee37480148c63) (w 0x5231ec6e10029 0x1c0c140158cba 0x360068182800f 0x60a008c0110305))) (q (q (w 0xcac25541838d9e 0x12a619584a88957 0x12aa256c32b0959 0x12e425444ab8972) (w 0x12b625c84ac8953 0x12d2258c3330961 0x130444f44b58982 0x19261f288c88c7f)) (q (w 0x60a0b6c33302d9 0xe5429e41838eba 0x18663b086188ca3 0x18ea318c7690c61) (w 0x1d9431e463b8eda 0x5633380148c7b 0x194e20684050c4d 0x120449789291295)))))))) (q (q (q (q (q (q (q (w 0x197616086ee8cab 0x199e006800702d5 0x2022367c2fd0635 0x170a36ec4ed09de) (w 0x7c2370c6a1060a 0x2f417846e580be 0x19542a385d48dd3 0x184e2f18612913f)) (q (w 0x197c464c0d111e1 0x15bc1f285729253 0x227e240889e92a7 0x1bfc1a3846100c1) (w 0x1c0a4aac6550dee 0xf444aa4957919e 0x255637b86ff068e 0x50406e80d70bc9))) (q (q (w 0x256e18685e692b3 0x25524aec58f0b95 0xedc2aa49558902 0x53432f87bb12bf) (w 0x258e494868092c3 0x259625585e50c85 0xf044b3c14d093d 0x34c155496988f2)) (q (w 0x25ae13182830dde 0x18ca4b6c0ff0265 0x1c41e496f8bca 0xc7a4b8c00d0022) (w 0x16242e5497392a2 0x25de1ca85cc92eb 0x1d44bcc3b70745 0x25f6441870292f7)))) (q (q (q (w 0x6a445280c90275 0x3fc08d883d00ea 0x25fe03a891c907b 0x16aa377c83d0dde) (w 0x5bc31286530b02 0x91c0dc84f10bce 0x149c3f585550aa2 0x1bf437786f1122e)) (q (w 0x195438186bf0dea 0x2554231837b113e 0x11241e986f90cbe 0xf041c583950886) (w 0x255423184810752 0xdb44bd42478e0e 0xd040aa84308ddf 0x12042318499093e))) (q (q (w 0x20e44a8831c907b 0x54c4b949178de6 0x126424f83410862 0x20f4379848108c6) (w 0x1972123c955048e 0x10ac1fd868101a6 0x240a32ec8a70802 0xf1c07f865d02aa)) (q (w 0x118c1c584430892 0x2324340465d8902 0x197424f883d82aa 0x118c24088c10cbe) (w 0xf044a888848cbb 0x229e38487030752 0x3fc481c3c7088d 0x254606888bd07f6))))) (q (q (q (q (w 0x118c24c84010902 0x126421586810902 0x120432e86f3114e 0x212c340465d88c6) (w 0xe5422484990856 0x1be432e88ef071e 0x19542408463048e 0x8d4191424792aa)) (q (w 0x1bfc23083468cab 0x33c09e465d8dee 0x229e29385be9097 0x25c24aac5270aa1) (w 0x25ce37f82cb05a2 0x25ee20780d107f5 0x14fa4c0c3e50b95 0xfea4c1c5230412))) (q (q (w 0xbc0b3498581a6 0x19163138644930f 0x4ea4c4c3c50931 0x244c340498b80ea) (w 0xf1c1fd4913881e 0x54c4a88680931b 0x126437c8913078a 0x244e32e8481093a)) (q (w 0x1c1a4a8c5270b81 0x3fc46b49139226 0x15dc4978940931f 0x250445a87089283) (w 0x120437b80610902 0xf841f484011323 0x1bdc37f83471226 0x91c38287070cba)))) (q (q (q (w 0x247e292891e9227 0x1a844c9c10511ad 0x26560ab814f0cbe 0x265e298852f1011) (w 0x12724ccc34d0749 0x108432e899b8902 0x1bdc37f83471226 0x12042108988933b)) (q (w 0x267e06881409313 0x246c45e80ff088d 0x1be448a85410d02 0x197448984210902) (w 0x175437b86ff068e 0x231c48f49158902 0x55c35086f30aa2 0x12641d48989029a))) (q (q (w 0x16cc272865d0902 0x1bfc1a389130842 0x245403083e50dee 0xd1c32e8481133a) (w 0x243a32ec6f70dfe 0x237c379490f91f2 0x98c17848df829e 0x172a48dc0ff122b)) (q (w 0x1bc1d1491f889e 0x267622785cc9313 0xd1a4b8c6ff12e1 0x20442a495d92ba) (w 0x11f423f83469343 0x268e2bb85be88fb 0x1f324d2c4f30b51 0x12bc46847cd8a82)))))) (q (q (q (q (q (w 0xff400e83a6934f 0x12bc28d49a9869e 0x16aa4d6c5411357 0x16442b749af90d2) (w 0xe0c1bf83a09363 0x13400e85e49367 0xf3a4dac3a50742 0x26de1fc83fd0152)) (q (w 0x2a41e789b50c65 0xde24dcc3f907fa 0xd2c4dc49bb871e 0xd5419a49bd875e) (w 0x26dc1e3862f0c36 0x1c1437a86fd07f2 0xd1c1e8861a866b 0xc8a30dc6ff0dee))) (q (q (w 0x1fac0ea49bf8296 0x187c31b845e9383 0x157c05783cc8c6f 0x1341b949c38ac2) (w 0x4f24e2c3a50742 0xe1c29949c78192 0x139c299c5510aae 0xe1c1bf85029393)) (q (w 0x186e1ba861a9397 0x17924e6c577114d 0xddc22449cf80f6 0xddc22549d18236) (w 0xcec29f49d38236 0x26ac29180470412 0x1372023c541095e 0xbc21b1c4e306c6)))) (q (q (q (w 0x1ec42a49d5822e 0x276608982f293af 0xf52060c0c30181 0x24ec4edc449017a) (w 0x12041a0846306ea 0x23fc4c886fa9277 0xc0c2e049918e0e 0x190c32985e70a5e)) (q (w 0x158c25482690c82 0x26941a683f10abe 0x103c340849b0742 0x1afc37a86fd0802) (w 0xdb44c8849b8aee 0x13fc38386f90886 0x264647f86fb0902 0x1b8622784670dc1))) (q (q (w 0x23fc37d87070aee 0xdb424d85aa93bb 0x26441ea80bd0892 0x244c19e859b13ba) (w 0x23fc37d84811276 0x1c2438285770df2 0x110a24dc4ff0e0e 0xe2c088834107aa)) (q (w 0x22b424f87fd0cba 0xbfc35086f3029e 0x1bdc29385c1060a 0x1c1c38285770dfe) (w 0x23fc37d84810e06 0x15dc47f86fb0dc2 0x1c2424d87070e0a 0x166e44083228937))))) (q (q (q (q (w 0x1bca24dc49b0de1 0x23fc37d89950fee 0x139426d87008dc3 0x152c2d44881869a) (w 0x1b8637088ac9227 0x154425283491101 0x22061d689cb1366 0x1bec24086e1048d)) (q (w 0x24bc48246e191fe 0x16043138641095a 0x13fc2e285c30a5e 0x119c350830512fa) (w 0x1bf424086e1089e 0x1be438487070dea 0x91c1aa85590de2 0x126e47f86fb0936))) (q (q (w 0x1b8625084010b55 0x24da4bec3c707f1 0x1264218814902aa 0x4641ea4937893e) (w 0x24dc1c584430892 0x24ec38185270b82 0x1c24382857708c6 0x1bec32e83410e0e)) (q (w 0x1c0a49bc49b11fe 0x113c20089cd1282 0x264638488ad0942 0x12644eec4011185) (w 0x1a04207894093bf 0x20e438186f302aa 0x113c23389cd0b86 0x1c242bb899113be)))) (q (q (q (w 0x1ba605f86e89073 0x17542a0806107aa 0x1be437b88ad0f82 0xcf419d87050aee) (w 0x265c329885a8f83 0x80c188852f02de 0x119c2e185bf0d42 0xf0c4d287c1089e)) (q (w 0x1bd437e88390752 0x1c142bb86f90d7e 0x1bec49b83550e12 0xc46383849b11fe) (w 0xc6c35085b912c1 0x1c1c37985ab118e 0x24a22dcc8ff0df6 0x10a434085b902ae))) (q (q (w 0x1be447f86fb0802 0x237c41e89168b73 0x16e424c83c30cbe 0x91c37c8709115a) (w 0x16e647f86fb0622 0xc8c17882050dc9 0x26e23e0c96b05de 0x1c041a68335075a)) (q (w 0x16042ea87c10a82 0x1a044a486f30dc2 0x1bd425084010852 0x1be438487070d7e) (w 0xc4412385590936 0x23fc37d85b908ce 0x166e293859a8937 0xe0432946e18e06))))))) (q (q (q (q (q (q (w 0xe842a885ad0c82 0x24141a684e7095a 0x1b8427f87cd0e02 0xf0c1b4835f122e) (w 0x1bd437e849b0752 0x156437c87090e0e 0x16e42338311048e 0x1bca188c8ff0df6)) (q (w 0x55c4b1449b9292 0x119c188849b02aa 0x16e437c88ff0df6 0x126e3e687008623) (w 0x14fa2dcc24502dd 0x1204188465383c6 0x146a188c8ff0df6 0xbca329c5230ca6))) (q (q (w 0xeb44a346e183c6 0x20e61e385628f83 0xdb42244905888e 0x24a60648140922f) (w 0x22b424f89770cb9 0x23fc37d831108ca 0x189c2bd85b8926f 0x13c442d85ab063e)) (q (w 0x1bf437985ad09e6 0x197a2dcc6bf0dea 0x10042dc815711ae 0xe54224849901fe) (w 0x1bec18885cd071e 0x24dc383870511fe 0x23fc37d865d06f6 0x155441e87ba8b73)))) (q (q (q (w 0xea41e1883d8cbe 0x173429289370932 0x16e447f86fb0622 0x216e1bc84488b73) (w 0x1841ea800b017a 0x251e2ba88b49283 0x23fc37d87070b56 0x16e44a4c4010622)) (q (w 0x1bec18884650df2 0x23fc37d848111fe 0x1bec24089368b73 0x21dc41e493791fe) (w 0x12641d483c30df2 0x24dc2dc82470622 0x252447f86fb0902 0xc4447f86fb08ca))) (q (q (w 0x16e622c848a8623 0x11ae237846b068d 0x11be4e2887f0da5 0x250c203834d06fe) (w 0x13d247fc3dd0766 0x114422a84f58c8a 0x122c24681b906b6 0x6aa322c5510aaa)) (q (w 0xde26e84db006e 0x24de15a829d051d 0x25261e580d707fd 0xf241d783ab13ad) (w 0x25241fc83a1074e 0x122a4b0c34d1352 0xecc27f848d11fe 0x27141f8855e92c7))))) (q (q (q (q (w 0x1b4c2fc887f0952 0x122c20184070b6e 0xecc322852f091a 0x1144201848687e3) (w 0x1bd437e83f08b6f 0x1c2427f86fb0b46 0x1c1437c83110992 0x136c1b0893087e3)) (q (w 0x10b4212834692d7 0x25de20088fc884b 0x1be437a86fd12c5 0xfc61f887010df6) (w 0xe9c201807b1341 0xebc1a6894912c2 0x115424549618756 0xf9c1c987be92c7))) (q (q (w 0x1efe27b859e8727 0x110a4c8c8e50df5 0x14dc2e649a193b6 0x165c16a89709353) (w 0x1a0429984e50b66 0x12341ee840b080e 0x16d437a86fd0916 0xecc27f86f91352)) (q (w 0xfc437d89770622 0x5021f8c6fb124e 0x13d2077c09501de 0x149c32244f58372) (w 0x1bd437e84c90766 0x1c2438183110b46 0x15fc13485608a67 0x1bf430585e703aa)))) (q (q (q (w 0x15f42df46458d7e 0x13ac322862508a2 0x14142a8855503f2 0x149c1b8836f11c6) (w 0x1bd437e89570766 0x14cc3808703094e 0xfc437d87050e12 0xd344b083a08a67)) (q (w 0x3fc45e890e8afb 0xf1c2be836d0896 0x13942d985750abe 0x1bd437e834d099e) (w 0x129c18886f90d7e 0x21dc2a8457d8e02 0x1732322c3b309ca 0x25c44a0890f8a76))) (q (q (w 0x16cc15182d50b2a 0x1a0418886f70c8a 0x191637d86f90816 0x15442aa888109e9) (w 0x101c32285d310ee 0x168c37a86fd0df2 0x122c1ee83110992 0x1c0c29983b3091a)) (q (w 0x1c142be86fb07e2 0x25dc1f887030df6 0xfc637d89270df6 0x172a299c37511c1) (w 0x2ec146457d8b2e 0x2206177864585e6 0x167a470c5410965 0xfc24abc33d06d2)))))) (q (q (q (q (q (w 0xdb44d0494f929e 0x19741d0833d12c3 0x120437c893b069a 0x12641d4894f0e02) (w 0x253e1f884811277 0x19741a089230b3d 0x12641d486ff12ae 0x253c38185270622)) (q (w 0x253e1f884810e12 0xc3c419854d0b89 0xedc32f81570de6 0x2042f2862a9067) (w 0x25241d289c500f6 0x20cc37c8971869a 0x167c25084e50f82 0x120435f86f512ae))) (q (q (w 0x119c350844f0e12 0x19743df87010e0a 0xfc44a7846108c6 0x1efe27f86ff0622) (w 0x275e2ef860703a9 0x128441985271245 0x120438189570b3e 0x119c350844f0e12)) (q (w 0x253c23084630cba 0x1efc37f831107e2 0x167c232893a8b3f 0x26823dfc3f10902) (w 0x119424c83410716 0x20ce1f884810b3e 0x20cc32e833d1281 0x1bdc2cf84650f7e)))) (q (q (q (w 0xe322cfc3f10902 0x4f41fd80ff078e 0x1a04200848101a2 0x1bdc37f888f0856) (w 0xfc4188859f0df2 0x167e14082b487e3 0x1c0c32ec3b312a9 0x100447e86fa8def)) (q (w 0xa0c0f182ee8dff 0x13dc30d80468f7f 0x20ce1e985728c37 0x15b2105c20b026d) (w 0x11444dc492392fa 0x24ee1d9834d127a 0x253e2c6827f0ae1 0x155422a89bd09e9))) (q (q (w 0x197449d893d0b6e 0x1c0227ac3b30a4e 0x18a44e2834d0c36 0x1f042db84070c3e) (w 0x1bf427f83b3127a 0x1c2437d83110dea 0x1f0627286f907e2 0x1bda4bec3090635)) (q (w 0x1c2437d84e50f82 0xd241a6849a8def 0x16fc297846e8937 0x16dc20385b30aea) (w 0x1bd437e83b3127a 0x1c2437f86fb0622 0x1be437b849b09fe 0x226c2df47c187e2))))) (q (q (q (q (w 0x1c2437f83110a4e 0x1bde3e087030dee 0x186c38088ff1275 0x1bd437e865d0e06) (w 0x1c2437d85590d7e 0xfc418886f70df2 0x101c30f461b89ca 0x126c4e283350c52)) (q (w 0x156437a86fd09fe 0x7fc18485e6866b 0x15d416985c10de6 0x18940dc86810b66) (w 0x13d41ad85550816 0xcd4381865d0a4e 0x1afc37a86fd0766 0x115422885590b46))) (q (q (w 0x1bdc37c86fb0e12 0x186c37f83f10622 0x13d60338096866b 0xcd42c4891f1321) (w 0x1bc219ac31107e2 0x25cc381852103c6 0x149c1b684a5132a 0xe8426786f30a4a)) (q (w 0x1be41a688c70aa2 0x128424c84670d42 0xda427287090902 0x91c21384f70e02) (w 0x186e18883f1066a 0x55c35088c70de5 0x197c24084a1029a 0x1c24213861b076e)))) (q (q (q (w 0xfc419a824706d2 0x2942f1461b8622 0xa5406c82aa8c3f 0x7c2f981930bca) (w 0x12b426784d509d6 0x11c30e86010e02 0xdb402686290c56 0x126c1d083a5138a)) (q (w 0x14c429387030df2 0x1bf42df85c30a5e 0x1c242ac86bf0dea 0x109c30d85b30aea) (w 0xc441f88335048e 0x12840a68938808f 0xea41db865f0902 0x16cc2ba8709008e))) (q (q (w 0xcd412384270c36 0x237a023c31107e2 0x16fe24c849d0786 0x16fc237845b0d41) (w 0x1bd437e883d070e 0xea424e870906aa 0xda424d84ff0786 0x113c37c84810932)) (q (w 0xfc41238427008e 0x20f21aac311066a 0xf0c1aa87030a4e 0x126424e86f90752) (w 0x1c24023844f0902 0xcd41f88247084e 0x119424c40478622 0x109c2c485b306d2))))))))) (q (q (q (q (q (q (q (q (w 0xcd418883f1048e 0x120419a4047808e 0x8240f74047808e 0xcf42ca84fa848f) (w 0x159414b85868623 0x14dc2e442978abe 0xd562058984866b 0x25621f8c3690b65)) (q (w 0x173a22dc13f0206 0x15dc2e1449b8c92 0x91412585e689f7 0x13bc0c484d08b7f) (w 0x170e07f813e89df 0x175a300c58b0ad9 0xd0429e461b80e2 0x16b42a7831e8c3b))) (q (q (w 0x139c2ab454f891a 0x18ae3f282f08c53 0xf5232fc5910b95 0x8342e44681817e) (w 0x1afe1b689428d43 0x1aa37bc3b30aad 0x12bc3e943918722 0x1bfe0f382f28dfb)) (q (w 0x148a380c1e905ed 0x71c1174703895e 0x1f061da848a8e13 0x1f4e27884f3132d) (w 0x20f6084810b0bc9 0x8de11b823b0bbd 0x226e23c8475068d 0x1b1246fc2f90635)))) (q (q (q (w 0x23fe38c8011001a 0xbca48fc3b50cc1 0x1c47f4939822e 0xfa41f0856c91ff) (w 0x24ee044823087c3 0xf824b9c1e905e5 0xf9c4434985895e 0x8c4430823287cf)) (q (w 0x221e13f82ee90c3 0xc8a47fc71911fd 0xa1c178499184b6 0x4cc0588136932b) (w 0x26ac25789828163 0x9fc2c6856e9307 0x26ae0ce822c932f 0x26e617980bb05dd))) (q (q (w 0x26f616482cf11fd 0x15824e2c81d088d 0xa8414649db84da 0x2de05b816a93bf) (w 0x15cc2b682a10511 0x14b629685c093c3 0x1caa4f1c24d0fcd 0x8ca4f2c2ff05e2)) (q (w 0x6aa4f3c16902ce 0x27a626d84e3037a 0x146a4f5c3990a7d 0x154a123c523048e) (w 0x9b415449ed89ca 0x27c615085c893df 0x27ce19584b910ad 0xc6017803109c5))))) (q (q (q (q (w 0x24fc1ea83e30891 0x27d60c68786927f 0xcf423489811389 0xc04172498190f6) (w 0x17fc0cb49c584ca 0x129c2b049f78bb6 0x143421e85d493f3 0x21c643885ca93f7)) (q (w 0x17544fec4330b95 0x1fcc2e488710a1e 0x16242b7856d017e 0x14741c785228a1f) (w 0x27fe1db893490e3 0xe2500c0770281 0x280e21580e906a2 0x502502c3b70aad))) (q (q (w 0x28260678a07810a 0x1c52505c18d0439 0xedc33549f593ea 0x283e120831c941b) (w 0x280c508c06f027d 0xdd423184489407 0x34c1574a138902 0x1e4c3498777031a)) (q (w 0x70c5014a158e32 0x5ac2908539000e 0x284c4e880ff05da 0x285444783e706ea) (w 0x17542a181ad113e 0x98c21384810856 0x2fc3f9829d0662 0x14820d6c56d0ade)))) (q (q (q (w 0xb54333853903c6 0xcec1a18375085e 0x240422443e7853a 0x14842e982ed085f) (w 0x247244fc4c50a36 0x27460238901810a 0x227c21e85d50a86 0xd1c38c87770f0a)) (q (w 0x2fc3f983e70802 0x1004490489f8662 0x284e04283a29407 0x280c38988790df1) (w 0x1c6c1aa86949407 0x150c50187790f0e 0x98c21e85d506ab 0xd543294a03878e))) (q (q (w 0xf9c44f842d1406 0xcc4131850f035a 0x2fc3f983e1078e 0x1c520d6c56f0ada) (w 0x22bc4f4435591fa 0x1dca1f0c1ef0006 0xf9e27288e911ea 0xd241f388e90e29)) (q (w 0x7ac0b581a709c6 0x13e4333827f07c2 0x1314292853909ca 0x26b44c1852312d6) (w 0x24bc2a0843d0902 0x15b405f83310a1e 0x6b60d684010ade 0x148c28e89fb0ad9)))))) (q (q (q (q (q (w 0xa7433387f303c6 0x6b42d984c3116e 0x15bc2b68331017e 0x3fc46e804687c3) (w 0x78c2a187f305e6 0x22dc14e86670fe6 0x15bc2b68331017e 0xf840d685b30986)) (q (w 0xf861d983a2835b 0xb921f3c34d074d 0x178c304442d85fe 0x1d3244fc1d50a73) (w 0x18c2457c67504b2 0x18c63cd800d000e 0x22de12a8251000d 0x25ae12a82510ccd))) (q (q (w 0x1cc400680070d91 0x5a40b3822c9307 0x27ee0c1800d000e 0x8bc116805b130d) (w 0x260e0088982930f 0x27ea501c9b9130d 0x280c17949fb8022 0x221250bc1db142b)) (q (w 0xfb42ce4a19876e 0x286e2e683ed8b92 0x1c00680110d99 0x39415a4a1d8e8e) (w 0x254c3f44a1f8346 0xd8c1a947e98ade 0x288e25784e29443 0x28963a4834d0e81)))) (q (q (q (w 0x15c2513c4af09b9 0x6ec1164a29817a 0xfb44d44a2b837e 0xe341bc43ed8a6e) (w 0xe6429e4a2d889a 0x28c62e585c9145f 0x82429e4a338fea 0x8cc0ef8860946b)) (q (w 0x28e629b851c946f 0xbca51dc54303be 0x150c2ea4a3d83b6 0x290614e82ee947f) (w 0x15ba521c1670569 0x6ec0d84a458c7e 0x292632184aa948f 0x15042704a4b8bce))) (q (q (w 0x214414682f0949b 0x19e42bb8674949f 0x294e253871a94a3 0x25c04e839700d9) (w 0x17240f48a2e872f 0xa8c5208a2f8b96 0x191e2a1864694ab 0x28aa52bc1e90a45)) (q (w 0x28a44ca4a5983d2 0x113c200849c9453 0xc40d3823094b7 0x297e0cd893a94bb) (w 0xd1a530c0890455 0x8c2531c3c10786 0x16aa019c02d0066 0x8341164a658812))))) (q (q (q (q (w 0x7ca533c5d30412 0x28ac534c23100ba 0x29ae0df81bb02ee 0xea2a9c4e70aa5) (w 0x12341d2835d0036 0x173200dc3b5012a 0x12040304095903a 0x2904372885086bb)) (q (w 0x29be0e7850494db 0x1f32538c117088d 0x13721b0c36b06c2 0x15c036436b89f2) (w 0xd9404e809b0296 0x129c26a43658676 0x212642486fa94e7 0x29d639c840f0d09))) (q (q (w 0x29de390840f0d05 0x29e633f840f0c75 0x29ee204840f0d1d 0x29ec34d840b0f19) (w 0x1dcc20d868c94fb 0x15a405f828e94ff 0xd041e24a818542 0x2a1624c8a83867a)) (q (w 0x2a1e53e8a7f0efd 0x1a5a417c545105d 0x1e2a544c7890816 0x8b2545c6990816) (w 0xea424c405d80ba 0x11cc29e85d0951b 0x1741184a8f8682 0xe6e1cd806a80bb)))) (q (q (q (w 0x6f60e081bd0461 0x1752548c24d0aa9 0x14c10d4a938a8a 0x16dc369887f06e6) (w 0x155425d852f064e 0xe8c1d2834b0aae 0x21dc2aa43738766 0x119c3fe45b7889e)) (q (w 0x2a56531825e90ff 0x18fa25ac3330969 0x834328463f8666 0x16602c83908ca3) (w 0x29fa1c8c2bf1379 0x4433349bd94f6 0x26ae2a289aa8ccf 0xfb24f9c16513e5))) (q (q (w 0x205403043ed82fa 0x234642088d080c3 0x227a188c3450621 0xd144c0489f82c2) (w 0x29560be8a549303 0x1b723e9c4bb0fa5 0x20544a046dd8976 0x3a400280ea9283)) (q (w 0x3ae0c1866681d3 0x1bf2143c2871451 0x1cc44c146678a82 0x254c2d0856e8dfb) (w 0x1bc646e86f09307 0x111a514c1a3126d 0x129c2684a7b889e 0x2a5e013819294ff))))))) (q (q (q (q (q (q (w 0x196254cc3b50cf1 0x8240f94a9b876a 0x1b3254ec22d00ba 0x12b254fc00f0026) (w 0xd343d54aa18c86 0x2f605e85729547 0xa1450e81dd02e5 0x13f254fca9f04f6)) (q (w 0x20b227ec4dd06c6 0x1eda552c4e50692 0x7ba553c7ab09ce 0x2aa628e851b00c6) (w 0x1992555c5ff0325 0x21c429f4aad876e 0x139c3d9453f8a3a 0x444f34aaf8f4e))) (q (q (w 0x60c45b800d1563 0x1862559c25104aa 0x94445b800d0022 0x1e4c3a482b704aa) (w 0x34008863a916f 0xb0455ac79f000e 0x2ade0df8251056e 0x1e02510ca2109c5)) (q (w 0x2a4a55cc77d0aee 0x12042244abb8902 0x1b9637282f0957b 0x1fa255fc4650b99) (w 0x8241774ac18506 0x2b162738a049587 0x1e7c3cd85770f45 0x20142bb8630958f)))) (q (q (q (w 0x1c00680110c76 0xac41774805958e 0x440b64ac98456 0x2b2e2608007001a) (w 0x59a566c27701d5 0xedc33a4acf8022 0x7ee0fd89d695a3 0xde22fac5f50c2d)) (q (w 0x29dc38946178716 0x7a42a18a1495a7 0xcbc19b865295ab 0x4042f243378666) (w 0x3342f246538206 0x2b6608b844895af 0x148256dc0890465 0x23861b6851f11c2))) (q (q (w 0x167256ec2a30add 0x18765188a1b0c3a 0x68c1194adf8546 0x2b8e2a1852295c3) (w 0x2b9630e820d1435 0x2b9e29f820d0a39 0x29ea574c36d0899 0xd3426a4a7b878e)) (q (w 0x2bb606982ac95d7 0x2b2a577c26d0555 0x2b2a578c2d10596 0x19fa579c2bb058a) (w 0x1c349800d0022 0x3fc175467f8d26 0xdb428088390896 0x34003863c9073))))) (q (q (q (q (w 0x26e231ec7970022 0x1c0b44af583b6 0x2b2c4c14af78022 0x2bee16082bd15f3) (w 0x1a3257ec0770fbd 0x1c7257fc0df019e 0x1b5a580c70b039e 0x2c0e0068011000e)) (q (w 0x4dc098805500d5 0xbc0f9822e80ab 0x3443954b058006 0x3443894b078d0a) (w 0x52584caff0d06 0x1e145814b0b801a 0x4400386189607 0x27ba586c793001a))) (q (q (w 0x73c3eb4b0f831a 0x18c600886309623 0x141a589c0731415 0x1f7a58ac52506da) (w 0x2141d34b17810a 0xab258dc34d1633 0x4144254b1d81be 0x2c8613f89b0963f)) (q (w 0xaba51cc1e31471 0x2c960528b2384d6 0x1dca593c0790bc5 0x132c4f74b2981be) (w 0x11c42e544cb8b52 0xb9a595c7810d5a 0x130c2d94b2d820a 0x149c5374b2f898e)))) (q (q (q (w 0x2cce12c83229663 0xac41164b3582ae 0xcc419c88d0966f 0xa0c2b848d18666) (w 0x2cee1f484309673 0x4f2448c17d1121 0x6945334b3d9612 0x2d06039813e967f)) (q (w 0x256a5a1c4510c4d 0x2724245495b8612 0x104420b86250772 0x16142df864e968b) (w 0x16b42d484110536 0xecc4424b478636 0x115422886249693 0x23b620b88ec9697))) (q (q (w 0x65a5a1c4551685 0x2d3610c821b003e 0x6525a7c27d05e1 0x6f427e4b518046) (w 0xddc4004b5389ba 0x2d5e0f382ee96ab 0xd1a5acc10f1001 0x17f45a64b5b86c6)) (q (w 0x2ae44ed4b5d8bbe 0xecc3b949db8efa 0x23dc54b84d096bf 0x17f40ca4a9789ce) (w 0x7ac1174b618bbe 0x138c018835296c7 0x1164356435386c6 0x2d9e08585d696cb)))))) (q (q (q (q (q (w 0x1d025b4c31b0e81 0x6741b54b6b8fee 0x2db62a184af06d7 0x1ab25b7c5431295) (w 0x149c2824b71820a 0x2dae5b5872a96e7 0x12bc29285d90359 0x11d453145d99052)) (q (w 0x234c5bac4a1093a 0x15d44a84b7792d2 0x2dee1268a0496f3 0x1ab45bec4590f81) (w 0x235c59a866896ff 0x29145bc877a9703 0x1c225bcc7550a86 0x1c2609f82e900de))) (q (q (w 0xc8a5c1c2cf0c21 0x1bc1184b85828e 0x119c0a787fc970f 0x1ddc07f81050d5a) (w 0x2de42ea47fd8eaa 0x2e26584814096f3 0x19a430880750592 0x2e2e12a825904a2)) (q (w 0x26fe03a89bf0cd1 0x2e2c5c28b090282 0x2dac39581050d5a 0x96446b8668971b) (w 0x2de42e98b8d0e12 0x5ba5bcc72b16d6 0x26fc09f4b8f9686 0x1ab45b58b8d1716)))) (q (q (q (w 0x26fe5bc872b060a 0xb2412a82510c21 0x182c0eb4b79970a 0x11541ad85310c4a) (w 0x155c2aa82e507ba 0x42c246848b110a 0x1d4c3b982e7077e 0x1ff41734b8b8eea)) (q (w 0x9643348b8b171b 0x1c4c1368211046a 0x8aa5c5c72b0efa 0x1fc4157806f030a) (w 0x2de40e3868d1612 0xb9c08286ad05ca 0x2e2c389877d04da 0x2c241554b8b8e56))) (q (q (w 0xc143568b791723 0x1c4c3be826d1716 0x26fe5b589bf0e56 0x16aa5becb7d0ee5) (w 0x3fc43f4b8b950e 0x2e5653184a09727 0x1ab25cbc0db0bad 0xc145964b99965a)) (q (w 0x2c2415587129737 0x98c5cd86ad16f2 0x26fe5b5872b137e 0x954128829d0c21) (w 0x8d418f4b6b8646 0x21625cec7411737 0x1f2c33448598aea 0x1de25cfc741028a))))) (q (q (q (q (w 0x2e8e2a28ba19116 0x83c09980b1130e 0xd8a058c7550412 0x222c3bc819d095e) (w 0x1d543bb8535068e 0x2c4308858f14d6 0x17342ba85890efe 0x26fc3c085cb0b22)) (q (w 0x15d42c4877f1746 0x11c44df87810b96 0x26fc3c08b9f173a 0x2e7e03a86688163) (w 0x1dfa384c1050e11 0x209c3bc85751116 0x1c2431f8545148a 0x2c435682fd173a))) (q (q (w 0x26fc3c0872b0eaa 0xb7c15540b18e82 0xc6c5d1c13d0e13 0x2e9e5848713174b) (w 0x2c639587410162 0x16a25d4c39511a5 0xf6c2c34bab8372 0x17f62fe85de975b)) (q (w 0x2bbc01181b516c1 0xbe417d826d0552 0x241607f890496c3 0x132c5b04baf85ce) (w 0x1b443ba877f063e 0x1df413685610e82 0x15143bc4b618e26 0x261a5d8c4a70baa)))) (q (q (q (w 0x110c22385130222 0x1d545d8877b0a86 0xecc41c89889767 0x14dc104877b045e) (w 0xb5430848398ac2 0x1dca41cc8391313 0x2ecc2e988390902 0x158c1e38b610b2e)) (q (w 0x15d42e682110ac2 0x1c4c3be826d0b96 0x2da439589bf0f02 0x173241cc0b1173a) (w 0x9b45964b618412 0x1d0417e87130efa 0x1cac05888390d5a 0x17440a2839a9073))) (q (q (w 0x5f41508131026a 0xa2c00580bb0166 0x83c1cd428b8522 0x2cc0988135028a) (w 0x2a044f0800b0176 0xa2c2e585cd0ace 0x2da417e86ad0517 0x26fc3c0872b1072)) (q (w 0x2c43be42918e82 0x1c4c395826304da 0xa445d387408163 0x120422342918e56) (w 0xe6e2388b988543 0xe6c17e84710d59 0x1cac05882910e82 0x4da058c9bf0f02)))))))) (q (q (q (q (q (q (q (w 0x108c531413787d6 0x22c2148c49d093e 0x9643348b79150e 0x1bbc4d0439b8ee6) (w 0x18442e585910b32 0x964334825104aa 0x19a43b983bf120e 0xa8c2e5442384b2)) (q (w 0x94412a86110b33 0x26fc3c0842308ca 0x21a45c544238162 0x1dfc4df878116f2) (w 0x186c36946ef8162 0x35406d8457027e 0x4f424584170822 0x54433483bf091a))) (q (q (w 0x1b443ba875305ae 0x4143bf87730e26 0xb3c425868c8c37 0x4142cc87130c36) (w 0x26fc3c086ef0d5a 0x166605883230e56 0x212c38946ef8846 0x4140aa88398d1a)) (q (w 0x108c191814f0d5a 0x1bbe39586ef0162 0x2cb62278a870911 0x186c3564b998ee6) (w 0x2e645bc82c9059e 0x2c4395861b8646 0x1bbc23286ef0846 0x1ab2211c9bf0f02)))) (q (q (q (w 0x964334839b1326 0x2c421185990902 0x1ff45c0439b8e56 0xe6e058872b0736) (w 0x19a422787c10ee5 0x186c2ccc48104b2 0x1cac05884230736 0x186c24983228c37)) (q (w 0x2c4211839b0b32 0x108e5848aee8737 0x1c4c4ba82d30efa 0x26fc3c0839b0e56) (w 0xb4c59e44938162 0x11c446c86ac8b33 0xe6c39582d31612 0x26fc3c084930162))) (q (q (w 0xe6e06d81408163 0x1e043a082410fcd 0x124e058872b0df2 0x186e1358b2505cd) (w 0x177c32084ad09dd 0x1582377c5d70bc6 0x190c0b784a90afe 0x61c05285e50bc6)) (q (w 0x9b44f78aef0316 0x1de425787e88aff 0xb9410f8263031a 0x50c06d86ee937f) (w 0x186c154826505c6 0x186e0e481cd031a 0x27a409f80171079 0x17141ab83491696))))) (q (q (q (q (w 0xdb429283a3074e 0x150425787031052 0x26fc0e3861b0ef2 0x1b443ba8753010a) (w 0x1dcc3bf86f90e26 0x171627f85590f02 0x86c30dc2351709 0x1bbe24980b10df2)) (q (w 0x177c4dfc1870551 0x50c06a80db0bae 0x1bbc0e682e105ba 0x1ab404287f10d1a) (w 0x171418283030602 0x1c4c36887750ea6 0x1cac3c080b10df2 0x87c09c82ac8b8b))) (q (q (w 0x2c963bc818d0ddf 0x177c255820114dd 0x61c41e85d70c86 0x2143ef821f0316) (w 0x4240858b250992 0x1b443ba875305d2 0x1dec0e789c50ab2 0x195410c4b258f02)) (q (w 0x9ac1754b81839e 0x2e143464b998212 0x1ab43ef87f1046a 0x61c5c04b9d860a) (w 0x175c33485df0296 0x2e7403c807f00e6 0xc1418186ad1732 0x1dec0e789c5164a)))) (q (q (q (w 0x1b443ba87530b8a 0x124c05886f90e26 0xaba2e2c72b0f02 0x27ca592c21f0272) (w 0xc0c592818b030e 0x2e6417582e50216 0x174c28e49f3938a 0x17042278525175e)) (q (w 0x61c4f74b8189f6 0x132c25486430bce 0x1dd427f8b810602 0x7240e384a50da2) (w 0x1dea265c26d13e6 0x9b44f984cb039e 0x17143be8ab913b6 0x2c437c87130efe))) (q (q (w 0x177a265c7810e56 0x62c0c385d70472 0x42c042821b043e 0x171636887750ea6) (w 0x21410f82a70285 0x2c437c85c505d6 0x1e0438989c51732 0x4245b345c58e56)) (q (w 0xaa4171813e93b7 0x17643bc8085031a 0x73c3bd81c70e26 0x27ce17088dc8bb3) (w 0x1cac2e287810bb2 0x177a2e2c0b10df2 0xc0c0c5818713b6 0xbac17289c5164a)))))) (q (q (q (q (q (w 0x1ab430d821c8bb3 0x15fa30dc875020a 0x1fc4346861b031a 0x7240e68875010a) (w 0x1b4413685d9039e 0x17644f987530eea 0x132c2e2877d04da 0x1c4c36887750ea6)) (q (w 0x1cac3c080b10df2 0x1ff446e44cb8926 0x171606a8b968aff 0x124c265857f0df1) (w 0x223a249c72b0162 0x61c45044cb88c6 0x15fe0e481cd0316 0xb9230dc1570645))) (q (q (w 0x2a8427749c5839e 0x27ce13588a10bca 0x127c2508479111d 0x1dec13189c488f3) (w 0x2d9e12082189543 0x2e062b08bad0ac9 0x179c2fc864f0952 0x12bc2874b978bbe)) (q (w 0x2e6603c88a08a1f 0x87c10c801d0476 0x2e7615482ad05ba 0x2e725d3c2fb031a) (w 0xbec36887750ea6 0x15bc42c84dc973b 0x1f7a42cc541095e 0x1dec284804d0482)))) (q (q (q (w 0x98c16e88a110b2 0x1b4417d87750ea6 0x16b41458a86975b 0x13741b184e508fa) (w 0x1ddc2a084af10b2 0x2da417e86ad0eaa 0x124c3bf87410e56 0xbac028861e8517)) (q (w 0xa2c3bd81cf0a12 0x17e42558bad0556 0x62c0c3816f0bbe 0xbec2ac8b9d030a) (w 0x1dfc5d3877905f2 0x2c437c874116d2 0x1dd4368872b0e26 0x2a41e6428b8ea6))) (q (q (w 0x15842b285790c3f 0x276c17546218c42 0x17e431084a9039e 0x26fc0c5816f0bbe) (w 0x1df413682ab13de 0x1dd43a98ba70516 0x2c437c87130da2 0x1cac5b482f905f6)) (q (w 0x25d2145c77f0e82 0x15d45954b9d88e2 0x27bc3be4b2b8ac6 0x1ab40c68b9d174f) (w 0x11c443b4bad85fa 0x2caa5d7c0510a0e 0xbac5d785e3015a 0x193c5c084a9039e))))) (q (q (q (q (w 0x5bc2ef85e70bf2 0x9b44f7818b030e 0x1d4c5d68b9d0efa 0xbec2da86d10eea) (w 0x168c17e86ad05f2 0x1cac3a08b690516 0x124c05886f90e26 0x1bbe37782e88517)) (q (w 0x942694b2b831a 0x7340e489f3055a 0x1b443ba87531656 0x73c3774025831a) (w 0x21e4136802493e7 0x2d52012c18d13e6 0x18441b181a107a6 0x1c0c4388537068e))) (q (q (w 0x254c37781c71052 0x1ddc13189b10ae6 0x1dec25785410eaa 0xaa4012877913e6) (w 0x12ac2958a6e8343 0x2ebc2f188a10c82 0x2164174877b16e2 0x1d4c131826b0afe)) (q (w 0x1de42ac86d10eea 0x14ae0c3818b030a 0x15fe26e852513d9 0x1bbe2a084af1052) (w 0xb943bd81c70426 0x6840c2852b138a 0x15820d0c0250ef2 0x19040b784a90af6)))) (q (q (q (w 0x21c408485e290e3 0x7340e489ef0316 0x21d44e282e5137e 0x940d0877d04da) (w 0x1cac36887750ea6 0x124c05886f90e26 0x7445041a18efe 0x1d4c156807910eb)) (q (w 0x27243cc6d10eea 0x20c37c495382a2 0x87c10c82391732 0x1cac36887750ea6) (w 0x27b605886f90e26 0x188c41385370961 0xb44154861104c6 0x1c4c0c684c90596))) (q (q (w 0x2cae389818d174e 0x129453785250c45 0x2da640e85ca96ab 0x1cac249850f1541) (w 0x209a550c0b10df2 0x143c3bd8aa116aa 0x124c1458b2b0ef2 0x68439580b10df2)) (q (w 0x172429b8af09543 0x1dec25285610aea 0x2bc42bf851c95e3 0x71c4f781850426) (w 0x27143bd82e50a82 0x1de4550877d04da 0x1be4389872b1656 0xa2c24981a10162))))))) (q (q (q (q (q (q (w 0xb9603f8b268343 0x15fe0ff81c90431 0x16b432684110b09 0x1e40dc85e30b52) (w 0x864156801d10f2 0x99413582dd043e 0x15642da86d10ea6 0x6342bf87730efe)) (q (w 0x184203cc18d0552 0x161629b82cb05a2 0x5f4326c0bf0511 0x21e629e88270ada) (w 0x25d41cc85850962 0x1cac03c85890c46 0x13240d0828b0926 0x2e9c05886f90e26))) (q (q (w 0x1be4389872b031a 0x6e44f640798162 0x12bc2b785750b52 0x2c437c821904c6) (w 0x22842ba8baa8b0b 0x1424292804d0b92 0xb9432049c594de 0x1dec4e289ed8956)) (q (w 0x864156801d0b0a 0x1d4c13582dd043e 0x1dfc2bf86d10eea 0x1e43bc89ef0efa) (w 0x1c4c05886f90342 0x1c4c15484930e56 0x29bc02689648aff 0x7fc10187df0a0e)))) (q (q (q (w 0x244e2ba891292cb 0x149402685c90fbe 0x17e42558a6f0a12 0x1dec4b288a10bbe) (w 0x99413582dd10b2 0x1b443ba875304c6 0x61c0c581850ef2 0x20744ae49658ab2)) (q (w 0x150425783630a66 0x1722299c7550eee 0x244e53785251226 0x41e0838baf0d59) (w 0x1f7c2f28a491225 0x1d4c1558139014a 0x14cc3bd81070da2 0x14ce2ac877905d6))) (q (q (w 0x73c10986ef0ef5 0x1de44b28533038e 0x178a109c18b030a 0x86c0ff88710216) (w 0x1dd43a98139014a 0x1c2413682eb0da2 0x14ce13682eb09fe 0x16ac2b184110799)) (q (w 0x7fc31985df0536 0x2943ef85e50bae 0x1dd43a98aef0272 0x1dec083826d0da2) (w 0x1df413682eb0a66 0x190c2bd85e6820f 0x188405484a90ac6 0x21c42f1814310e2))))) (q (q (q (q (w 0x7340e482e1042e 0x1df41368107039e 0x15fc0c581870426 0x1b443ba87530efe) (w 0x2c437c87130e56 0x1e40d087730926 0x209c5aa877a820f 0x98c136877d0a1e)) (q (w 0x2d5443c42178e26 0x188c4ba877b0732 0x1be4395850f0b12 0x1de408384930162) (w 0xb4c58442e180f2 0x85c38982eb0e12 0x2a457745338ef2 0x158c25486430bca))) (q (q (w 0x7245cb829b0ac2 0x61c29981cf039a 0xb843be82a90316 0x1b443ba8753042e) (w 0x6842da87130e56 0x1be403c85a30ef2 0xa2c24981070162 0x13411d887480f3)) (q (w 0x141c10c821f055a 0x63416e8b668153 0x41e0c682a9141e 0x2c437c8a0f0e81) (w 0xd8c0c285848343 0x15042578535068e 0x1de416e87550eee 0x2c437c877f020e)))) (q (q (q (w 0x11ec2e5858f0b9a 0x1e43a082fd0d5a 0x1c4c136877d0342 0x2a210bc4930e56) (w 0x2a636887750ea6 0x177c2fc84ab14dd 0x85c3bd80a9030e 0x9b416e85cd0a4a)) (q (w 0x1be408386d10eea 0xbe417d87130162 0x68417e86ad08f6 0x1e424987410e56) (w 0x12bc2c78b5a8153 0x15843be42178a82 0x177c2fc84a9042e 0x1dd41548185030e))) (q (q (w 0x1de43aa86d10eee 0x172c29a85750ef6 0x11ec083877b0b9a 0x2945d785e2820f) (w 0x1b443a982ab05d6 0xaa40c5818702de 0x1ab40548107039e 0x68417d82fd05f2)) (q (w 0x1cac36887750e82 0x124c05886f90e26 0x20c5cc40a980f2 0x87c10c8239047a) (w 0x20e36887750ea6 0x6140c688590ef1 0x6ec30841078efa 0x216441489b10a6e)))))) (q (q (q (w 0x1df40128779095e 0x41c04181c70e26 0x1c4c13682630ef6 0x9b4295877c804b) (w 0x1c4c01289f3031a 0x20e042821e804b 0x20c083c18d0425 0x9b401282dd0efa)) (q (w 0x1be4395877f0e26 0xaa2012c4930162 0x1cac5c68713020e 0x1e424980b10df2) (w 0x41e01280a90efe 0xaa42f1818d10e1 0x73c0e681c9137e 0xaac17580db01aa))) (w 0x1b443ba87530ffa 0x61e3be877f0e26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,79792682979110599140712462),(18,1116994974383783987),(24,1071983720074961031),(25,1071953480082710663),(27,71939646596776408078729384),(31,62870636635062723996123271),(35,1425454),(42,66498447125093785481150608),(44,111611974123661),(46,1071953480082833547),(48,1053964373361049804),(60,123157786050646),(65,3154460710),(74,1139540463399272642),(84,1116998273187889238),(88,102266796630102),(91,873796744135131270),(94,1094498966211616915),(96,63475173277808086433841299),(116,12215058583),(117,1026919683100868776),(119,3283880759480446754830),(131,1117026310734397526),(142,107214867234971),(155,8117544790660069171340),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(195,5030636812693827005429727600459823),(201,10846928735012546469894),(202,10847144907794660253702),(203,10847144912192706764806),(207,8781695141208057634985),(213,819750800968704134),(214,9187577560622870315190),(215,126455515504774),(216,1035927981128999046),(222,1071984816164249742),(234,10994520702001000833034),(235,10994736874783114616842),(236,10994736881380184383498),(242,56630755123222),(247,837765199746654346),(248,1053937981860438154),(249,1053944578930204810),(250,1053944579064422538),(253,2028392006581302911773276692037642),(261,8117364624684741795988),(283,117269494144196338226946082),(291,71939757254709658328088714),(313,11289668611578937106450),(314,11289920815357093109778),(323,134156727574675),(324,837769598330101906),(326,1089971177462849682),(327,1089973376486105234),(328,564568668182831995553506861201),(331,112434676557185976996888658),(336,123709823795354),(370,14942159963120948363279),(392,1139547610359202005),(410,139104597401773),(411,1135037963753251003),(424,15436677319),(425,1071983720075149455),(426,123157516845110),(430,8634089657372602106050),(432,1094503917571219657),(433,1071983720075436198),(434,4219238909606520932819894937985166),(437,9187550532427431927977),(441,37782843009597783966867470),(444,128656552321162),(454,122059885224090),(456,106114416058422),(457,1026942225639678146),(459,435806883542358030672054009992),(461,3691102215),(486,1522263958689046546),(487,1522279351851835410),(490,133055135768722),(496,6510166030),(499,56630687907854),(502,1139547061408850093),(504,1121530462131069129),(529,819738702783143991),(530,9187505488733100589209),(534,562985691509047338),(535,999910178286215256),(557,15089828501748160110606),(565,1026942224498704541),(567,262473514573404318147650568258),(572,616563056637872157411526312093),(574,9335079443521531822237),(585,138550948839510),(589,9335169523761758757043),(596,194620672491619),(597,194621209362531),(598,194621209395299),(600,15705358563),(601,16242229475),(602,16242262243),(613,9187505493132288139458),(617,66527366266918),(631,544992186337779753),(634,53199119357155448965939336),(637,563016481593065532),(638,9150657044280012767398),(645,14563418204),(647,9335174031210683621558),(662,563013732276863021),(668,11031450212346624032774),(670,130307833036972),(671,9298230999068712468650),(679,66526963761217),(681,66527702081584),(702,139104932823221),(707,13724936103172250435636),(716,136902151159834),(717,869282697402212432),(718,1117027414004367540),(719,842273746773524627),(720,1135043461982617780),(731,139094462693424),(732,68725986951197),(735,15089887047994768236578),(737,1269774),(738,14351864157160289263626),(747,14351864145614343323654),(748,2535548808413768866215935795871778),(749,14499438098204019736582),(750,14647012050793696149510),(751,14315123789751604543522),(752,2312442300355490579888528234397714),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(757,3350793),(759,3318043),(760,14499591230488700059682),(761,14647165183078376472610),(762,11695686131284848214050),(763,14499591248083033849922),(764,3187043),(765,1004405532986228875),(766,10884029392041627942946),(768,1121529913046376658),(770,10884029409635961733186),(771,3186987),(773,3350827),(776,98967590600790),(777,11326598117525976858630),(778,3350835),(779,128656887865482),(780,1035908187906162790),(781,123708011577489),(782,9335169527061232910508),(783,1522263958689046551),(785,139104933011692),(786,15052993570294320398402),(787,14942313105852063088706),(788,66527366348848),(789,8965991420965225054342),(790,3187027),(792,8929251051358054056050),(795,307039356319737415769300418588),(797,1116972981198831736),(798,1053941280395296874),(799,16040878255),(802,8929066404873380454570),(803,1058448728514674830),(804,136355885244595),(806,950361788171845811),(808,130307833077937),(809,15089733908563463725062),(810,12953321521),(814,68726658236513),(815,139104530170037),(819,74962366992199753001402566),(831,810742502202212376),(832,133055135768755),(848,139104596926637),(863,111607343226967),(864,13623894033),(866,819735405792378934),(868,837749804301860922),(870,864771402066083904),(871,4362559517),(873,14315123807345938333762),(875,1008886590141939808),(878,2454431560583041301546289728946210),(880,129205167038618),(882,8633918497494601662635),(884,14161502355),(886,1135006073687965820),(888,102266258800666),(891,6980116528),(894,837768498281513018),(895,102816082509963),(896,1058448728716075162),(897,8966189605742276329642),(988,1008901983707070513),(989,105564794388529),(990,6510166086),(991,1094503914618151085),(992,6510313489),(993,26391433527313),(994,1117019166458323040),(995,9150621011629736509529),(996,12550815771),(997,532497),(998,1094503917638443206),(999,66528238952536),(1000,1035907085978312785),(1001,309521583849251543470790049826),(1002,1026940026280878283),(1003,463901001410535466),(1004,102807558807566),(1005,133603213631658),(1006,532527),(1007,481917598943272974),(1008,66526963753040),(1009,1117015865373098042),(1010,8965991420966902775942),(1011,68723839295536),(1012,1135043461848514738),(1013,563016481123033141),(1014,66527701622825),(1015,8121016408),(1016,3691192334),(1017,102266796662930),(1018,139104596893867),(1019,8389140539),(1020,725165861937872960),(1021,995401079087431744),(1022,1013416024802287643),(1023,1139516821147582617),(1024,80273610948694),(1025,2176963522319282823190),(1026,76171477310752275358351477),(1027,66527366496343),(1028,2028448957264014187371642338213922),(1029,9335079445721964413122),(1030,1135037412252590240),(1031,1139531664957218976),(1032,8781690611216795689130),(1033,2072805),(1034,14899970243),(1035,16980418780),(1036,106114617548960),(1037,1040432131183337622),(1038,1139536064882999490),(1039,1117015865104736310),(1040,869297543963680892),(1041,16309330098),(1042,8781708627814328426662),(1043,1139547611231699122),(1044,1094504467595583658),(1045,1139547611231748312),(1046,1044962120432017583),(1047,1040432130981970062),(1048,1134992872366907451),(1049,133605830836371),(1050,8486340029205837258813),(1051,8929061886975671803965),(1052,100065759379482),(1053,130857387450534),(1054,15089733922307694616582),(1055,8634085096041432768608),(1056,16309330130),(1057,8781519474430888452238),(1058,1035930179346415643),(1059,102816619602090),(1060,1117015864567865390),(1061,3691200537),(1062,136351657074840),(1063,4362461201),(1064,12550840474),(1065,98967926177878),(1066,2028448957264014187361744988487686),(1067,2028404384168011861222355525255174),(1069,8634076146573316931722),(1070,481917598876090382),(1071,563016481592983602),(1072,71939720181062681064751242),(1073,463901001343385614),(1074,463924642386993199),(1075,8264979077780931534899),(1076,16980344949),(1077,1117027414004408500),(1078,3691397145),(1079,139102986346675),(1080,67128468243458542767206983551720685602),(1081,16979501149),(1083,16980344941),(1085,14899765402),(1086,16442663000),(1087,8412728714191080497306),(1088,1089973926376145066),(1089,68726658138172),(1090,68726658039856),(1091,133603213615274),(1092,7084252354570109820987),(1093,8121122919),(1094,9039931536143424225474),(1095,9187505493132019597506),(1096,136352328163480),(1097,7084387452663326171179),(1098,1026944424931295426),(1099,66528238821401),(1100,8634112159971199967296),(1101,8412728729037172129949),(1102,486445391249014823),(1103,163425616307353245215308726278),(1104,16616688732438838669006218255830958086),(1105,9298280542513307254996),(1106,1094477526070509718),(1107,68727262240860),(1108,9150598492535645274264),(1109,1094477526070542490),(1110,1013431976714641568),(1111,8929021365024385925136),(1112,6510280721),(1113,133603213631642),(1114,16980541665),(1115,8486326529956726489152),(1116,819750799357165583),(1117,1269782),(1118,5838684185),(1119,1094498968359362743),(1120,8302034753246612430993),(1121,68727597850712),(1122,1099011915513651410),(1123,8389140509),(1124,5838675985),(1125,1013431976446304413),(1126,34760565358550211042435099),(1127,68726658187338),(1128,138555110088899),(1129,8412728726838417309849),(1130,134702725243050),(1131,213009),(1132,3959660566),(1133,66527366488089),(1134,385050),(1135,4362559541),(1136,1090000867967713355),(1137,59380540907593),(1138,794716),(1139,1171478),(1140,7248609377),(1141,1071985919098437771),(1142,8120967241),(1143,1139547611231781084),(1144,180241),(1145,134698295418968),(1146,48384350666807),(1147,66527366496326),(1148,5838921754),(1149,10402586679),(1150,794712),(1151,819754099772031030),(1152,5838921775),(1153,122060555894867),(1154,8191345224424454766619),(1155,14831853648),(1156,68725987016733),(1157,14832836705),(1158,66527702081633),(1159,139102986543277),(1160,56630755123255),(1162,12550619187),(1163,122060555894859),(1164,8302034751047790174353),(1165,12549775387),(1166,5838921742),(1167,819734303528853558),(1168,56630755123282),(1169,9003105606930432450630),(1170,1071984270166999209),(1171,1810529),(1172,1237006),(1173,1121529913046130869),(1174,14026637416),(1175,15772475614),(1176,8781695141208057774274),(1177,5838921778),(1178,5369282577),(1179,8929061901822569136274),(1180,12550750365),(1181,8781442908838572466311),(1182,6510313560),(1183,73148203350883731512639627),(1184,8929278096048784048332),(1185,56631359103050),(1186,1013431976244936864),(1187,16980385909),(1188,63227757641747),(1189,1949921),(1190,56630687957009),(1191,1121529911972421813),(1192,68727262240828),(1193,62871263855890825760325768),(1194,68726658236496),(1195,76171514204266814009647305),(1196,15089828501748159987722),(1197,123617277192009961460531234),(1199,7248150545),(1200,1089993170380030027),(1201,68725986951245),(1203,8302034753246813462673),(1204,1013431975707648145),(1205,564559297937638673671957897362),(1206,990879889488969755),(1207,12507189738243388162054),(1208,284758249370278387237243076642),(1209,129205167055002),(1210,139104933011676),(1211,1777761),(1212,4966195214),(1213,66526292623385),(1214,8389140533),(1215,5838921745),(1216,139103120826522),(1217,9298276039463032750258),(1218,1094503917571219669),(1219,71938244396500788295458962),(1220,1121495274805731414),(1221,1745010705),(1222,116004383023126),(1223,1269777),(1224,106114483224721),(1225,3959660561),(1226,133603213394067),(1227,1121529913046163637),(1228,56630687957006),(1229,123709823844512),(1230,16980475997),(1231,5838675982),(1232,1089993170380030154),(1233,563016481593196636),(1234,8121122857),(1235,623996742166823858302160109778),(1236,139103993299117),(1237,1040428282691272873),(1238,1094504467595583690),(1239,139102985855064),(1240,1139544311555596466),(1241,6241755206),(1242,123615616849935886723506194),(1243,12470512452569527910470),(1244,12550750355),(1245,130307833028746),(1246,123155503849561),(1248,6044467583472009910183531433517066),(1249,12470521474612927840340),(1251,1237018),(1252,20605488368702659740253697723727413314),(1253,58830449516621),(1254,563016481593188444),(1255,15089733908562725429254),(1256,11677655095),(1257,1058466872805515403),(1258,12550815901),(1259,2028384577127457100133599765872650),(1260,102815746990219),(1261,14351864159359312551942),(1262,119305401213043),(1263,1103514961828012178),(1264,8966135548799832473746),(1265,68723839295505),(1266,6567734513308464062525),(1267,71938244391981243870298246),(1268,71939609680754869359984774),(1269,138554371711148),(1270,282281160218219465731658104847),(1271,63225878470694),(1272,139104060088499),(1274,8486511180284925698087),(1275,2068969203979630533421375311396870),(1276,522480785875066930),(1277,71939498793112749145948328),(1278,139104597303507),(1279,573457),(1280,3154296849),(1281,71938244446040934288015515),(1282,6979715089),(1283,385046),(1284,3691372569),(1285,463901001410535438),(1286,123154966773841),(1287,4362567727),(1288,1171482),(1289,5369315375),(1290,8781523980229606236330),(1291,8781523980229606236333),(1292,68726657777681),(1293,1139547061408858292),(1294,864790096045736000),(1295,824256600088977543),(1296,1071983720075149446),(1297,8966189605742276296870),(1298,126456722677824),(1299,8966189605742343676070),(1300,73146875099735434166681735),(1301,130853629149353),(1302,1053964372689502346),(1303,9335151482422194176171),(1304,139104597393580),(1305,139104597393579),(1306,130307833036971),(1307,71937949244090909535092874),(1308,9335124487216131694765),(1309,1139539913509036205),(1310,102816082665626),(1311,15772401839),(1312,12550840490),(1313,58639654561363699512197254),(1314,9003105614084372316335),(1315,126456052375686),(1317,282281160255261575416230772770),(1318,1058473471284658342),(1319,1089973926375932050),(1320,9298248963432396005392),(1321,8486321992267675230262),(1322,139100771754159),(1323,8781708649256550097071),(1324,1071985916481233065),(1325,1013431972687224921),(1326,8781690634856295686279),(1327,8781442908838773792903),(1328,6494042137350181625991),(1329,8412728724089973784721),(1330,66528238903383),(1331,1067475718978773158),(1332,589330187723269991831885406374),(1333,1071985366658310313),(1334,1053945129290023084),(1335,486447590205251631),(1336,999920077649698973),(1337,517972787932479526),(1338,9150422813659485626426),(1339,9150404799260976144438),(1340,74959009283906837427200087),(1341,122056126210131),(1342,1117015863091470423),(1343,517972787999858726),(1344,134704335896755),(1345,14295900304),(1346,8302034753247350792336),(1347,136354475475033),(1348,8634085116382599127127),(1349,8929233021562488823895),(1350,1013431976714764369),(1351,9335151508264073207980),(1352,59378997141521),(1353,15503966383),(1354,4624946526731039330177480918401192),(1355,88860512317665723365572648),(1356,1134986279256858705),(1357,702640713217220636),(1358,71939831077705953421156518),(1359,4929100957977402469016370397888576),(1361,1135033558256771143),(1362,1040432130981437511),(1363,1135043460975263849),(1364,71939794188743396533059756),(1365,14462490573459618586630),(1366,105562780606528),(1367,1117025763930816617),(1368,39549157744366023161490262293113553030),(1369,71939498851661743459262606),(1370,1116991675178483832),(1371,869295345276149880),(1372,1135040155125456982),(1373,15503990959),(1374,123709823729818),(1375,16980476129),(1376,9298276039463032807607),(1377,130304678707373),(1378,66527366086673),(1379,1135043461781430389),(1380,6899906539067949793422),(1381,124806650757288),(1382,8412557571359201657000),(1383,564559297457987292910505246854),(1384,133050571571281),(1385,1116992773347287094),(1386,1058452577610760367),(1387,123615100178949695544115210),(1388,999920077112828061),(1389,8781438402490166026375),(1390,133605830860978),(1391,9335169528711037665452),(1392,8781474434036232470663),(1393,1058470170803429546),(1394,9335169527061232910513),(1395,9298230999068712509610),(1396,122059884806219),(1397,56631426211878),(1398,47832447107097),(1399,63225878470678),(1401,136904432869548),(1402,102816082665619),(1403,68915929865476964667949194),(1404,76171477315255875388407976),(1405,76171292622636806326075564),(1406,481917598943272977),(1407,10200997911),(1408,8633913996085943459883),(1409,1008905284121591904),(1410,589330187723269991831885373575),(1411,102264782405655),(1412,12215058455),(1413,564555065922452710034360025104),(1414,1035926881885814886),(1415,517970585956311087),(1416,3948067134974747607087),(1417,463901001410535441),(1418,130305751867434),(1419,58827831902255),(1420,4966629423),(1421,56630687907887),(1422,5838921766),(1423,32439284244505),(1424,1139544311555645621),(1425,265742617134940179),(1426,2029367053930761338907),(1428,123151745212439),(1430,1117015867722498145),(1431,16711983320),(1432,563008783870550063),(1433,106114617442449),(1434,123708011569297),(1435,8781474436235658649770),(1436,1099011913835569335),(1437,1117027412326547608),(1438,12215058458),(1439,8744797145060078903469),(1440,3154329617),(1441,122408351372412926619615298),(1442,8275530163993541524290556178145346),(1443,2515318406800537426793541226864674),(1444,68726658179120),(1445,123315045737123898500644930),(1446,88859811120687052400967720),(1447,102816485163155),(1448,10847144907794660253719),(1449,74962182506741865060286606),(1451,102816284008587),(1452,6899789433930282745942),(1454,16949685320931284596141119062757670946),(1455,15033090129),(1456,139102986281131),(1457,8781708621766947094667),(1458,702630267856855126),(1460,1139544861445783746),(1461,869293146118553686),(1462,9187573052624927580329),(1463,15772426415),(1464,85767678812187),(1465,68726658187306),(1466,564568668182813981154997411985),(1467,564568668182714883271296229521),(1468,869290945887281238),(1469,6979854353),(1470,1008875041779326993),(1471,702630267856797713),(1472,112434676557185976996626482),(1473,869293695672983638),(1474,106114684526745),(1475,1071953480082833423),(1476,12215058446),(1477,1117015863091732596),(1479,20771215915288153484462606280588328994),(1480,100065759125554),(1481,8412728714191080497179),(1482,564568668182813991052883787921),(1485,1450049),(1487,9664380943),(1488,126451958317142),(1489,33539064520726),(1490,35738087776278),(1492,71637267540893617354195097),(1496,8191142561890930810966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575812,get4 s2575812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c24e8ba90b99 0x61c37c418b88ca 0x1cac0548025020e 0x1ab2012c0790162) (w 0x2a617e897508f6 0x266a058c7410636 0x2e4423d842b0292 0x9b418d82fd0d5a)) (q (w 0x1cac058877d0e26 0x1d0401280790926 0x41e3fe85988163 0x61e52684b509bd) (w 0x1cac01281070161 0x1fdc395402580f2 0x12bc51040b18f02 0x6860e78b5c820f))) (q (q (w 0x72615d82c50c21 0x84e2fb8635083d 0x85e102820d0a3d 0x1d0211dc4a716e5) (w 0x2cb42e540b18162 0x1dcc01282a30572 0xb865a3831e8517 0x91417c85e71689)) (q (w 0xc7c18d85ad0496 0x1dd43a9877909ce 0x16d43b9872b0da2 0x23f220fc77f09fe) (w 0x1844161852b950e 0x69411681df0516 0x945cd8773083e 0x107e07188008517)))) (q (q (q (w 0x17242b382b5143e 0x13f40f984b51122 0x69402e822d153a 0x2a5a299c02514d6) (w 0x92c12282f90bfa 0xb8418f831b094e 0x1b443ba877909ce 0x1cac3bf8025054a)) (q (w 0xb845cd853285c3 0x1dcc3a0828b0ef6 0xa2e37c80b10b6a 0x8b2299c5370c45) (w 0x12cc0d285359736 0x14dc0ef851d0a66 0x122a299c0250392 0x2cda2bfc3b30b6e))) (q (q (w 0x16162c488270fea 0x14942a689070b99 0x193c5c082dd0a0a 0xc7c18d88df0b7e) (w 0x1dd42c2877d094e 0x2e6c2d185b50da2 0x12c439580250392 0xd4a2a6c77b0ef2)) (q (w 0x8c454e8623096a 0x942a681a51736 0x1dcc37c828b0a66 0x67a145c0b10e82) (w 0x9ec4d8419f838a 0x15363ee87408a67 0x1dc334428b8516 0x17de5b8872a8b0b))))) (q (q (q (q (w 0x922fec1450265 0x129c28441c98392 0x1be4120857e8c43 0x1514170457f8a86) (w 0x18d650782e18df2 0x276a377cb170e55 0x87c09f81410046 0x1d4c3778237010a)) (q (w 0x73c17c86d10eea 0x16d431a82e10e56 0x8de3b9857f0ef6 0x16fc29288e30c49) (w 0xf7417c89cb0b9a 0x122c246831b089e 0x1dd43a9877d1762 0xb863bc872b0da2))) (q (q (w 0xc7c170892712e9 0x1dec2e985450766 0xa2c11b87730afe 0x1be211bc7410162) (w 0x1d0411b828b8fba 0x259a170c94b046f 0x21410d457f88ce 0x223c4658a628c6b)) (q (w 0x1272377c96908f2 0x132c2504709911e 0x118424e44cb893e 0x132c1e08a63111e) (w 0x1ff61e0888e8997 0x154a42cc2410df1 0x1dfc2a2877910ee 0x8dc23282e10516)))) (q (q (q (w 0xa4243ac7410162 0x251c2d4429182a6 0x15143bc887789ce 0x1d0443a88590efe) (w 0x2166058823705c2 0x16544a0853b0391 0xc7405488b50b9a 0x174c3a0872b0a86)) (q (w 0xb84058885908ca 0x14344d041c9846e 0x2a445a85cd0b2a 0x1cac18e84650ba6) (w 0xb8405888590e82 0x2c5c3bd40a9846e 0x1cac0e486f90152 0x1ab4367872a8153))) (q (q (w 0x93433484cb029a 0x1d543bb88590152 0xb842e982370e82 0x1ae42bb86bc8153) (w 0x72611f87c28163 0x247211bc61304e9 0x79c4ec427580e6 0x132e48d82aa85c3)) (q (w 0x143633080df11f2 0x23f2309cacd05e1 0x61458e47c38812 0x1cc424823110b3) (w 0x207c48e806f1736 0x102445848499162 0x143628688490e9e 0x22940ed88050b55)))))) (q (q (q (q (q (w 0xac41784849845a 0x21265cd81171092 0x212443ac84f008d 0x34521484982ba) (w 0x2b340c18011000e 0x2126204884890f3 0x4d2489c1db1271 0x3fc4a5c2f3040e)) (q (w 0x244c43a495d827e 0x21260ae8849156a 0x244c023807312b9 0x3dc0ae8849143a) (w 0x143415c82c301f2 0x57408b894a9093 0xae4424866f10f2 0x3dc07c850d0586))) (q (q (w 0x143648a82aa81ef 0x239c118484981be 0x17742f6810c90eb 0x17b656682ee8bbb) (w 0xbca4aec0ff11b9 0x116c31249658412 0x1edc46386ba92cf 0x5144dfc7c30e9e)) (q (w 0x45c42440f781ee 0x252c58149c58e2a 0xbc413b80f90586 0x244c42786fa9297) (w 0x45c4a546fb9606 0x213e0ae80f7138a 0x1e3c3a188c70d5d 0x1abc463878e9297)))) (q (q (q (w 0x213c0a2894a93b3 0xca41ff40f781ee 0x8c4023484f864a 0x8d40378185042a) (w 0x58c055823693e7 0x283e2938a90846f 0x281c0234a43877e 0x1232526c1db1493)) (q (w 0x8fc10d4a91923e 0x8fe0ed80471172 0x1aa45cc249063d 0x81c02b80eb0686) (w 0x45c17882f3026a 0x3dc16682d501f2 0x17d418a4057828a 0x3e616380f680d7))) (q (q (w 0x23e4103c8c70d45 0x17d61a68864862b 0xc5602b80ff0629 0xc5407f88f90e45) (w 0x21964f982ae862b 0x177254bca3d008d 0x2b6a550c07b0102 0x98c4994adb83d2)) (q (w 0x15c178820715e3 0x101c1fe4057862a 0x21243914b278696 0x3dc163831500ae) (w 0x19944bf870c80af 0xc560ae80f7828a 0x2041d5840310a9 0x122c24481030202))))) (q (q (q (q (w 0x1d14593813d0282 0x1a9c22c873d0d96 0x1c3407b80df0ea2 0x1c5202bc0f900ae) (w 0x15c07bc66b12fe 0x4040a289d88203 0x15e07c80570e86 0x3e617880c91175)) (q (w 0x37c351891f0b71 0x240439141018282 0x19da080c0850202 0x16e63e084890812) (w 0x212635d8a9b0fc1 0x11643db8a990fc1 0x51c2dcc5b91092 0x1222424c2d302a2))) (q (q (w 0xfd41d249d98812 0x2cae24681411533 0x212402b4b2d80ea 0xafc02b815101ee) (w 0x724023405780ae 0x138627c84e08393 0x23fa27cc43705e1 0x71c5788661047e)) (q (w 0x57418a812505e6 0x57616a82cd00ae 0x2bc4103c2070e19 0x8fc4998722847f) (w 0x13e4131815d028a 0x207c244415d80ae 0x98c02b844f1266 0x57602b84f902ba)))) (q (q (q (w 0x244c0e4423f858e 0x71c13b8677156a 0xbcc0a2844f13b2 0x8fc1618057024a) (w 0x27643a7412582ba 0x8fc02b844f024a 0x15c27c823f137e 0x23c433541259092)) (q (w 0x4944e2894a82bb 0x19ac16186fa8393 0x9dc4a58743028a 0x15c27c81250392) (w 0x54415f80f680af 0x1a1a02bc12500ae 0x94c11740f78816 0x281a0e4c1db024b))) (q (q (w 0xc56023823f9612 0x267c27cc9330d05 0x244e0688a068df7 0x252e12b81990461) (w 0x26fe0c1800d15ed 0x19da4e2c6530c49 0xae443c4af780e6 0x21043cd48798586)) (q (w 0x172c21b82f29083 0x8243224b378412 0xd34539464582fa 0x24043624b45831a) (w 0x1b9637282ee8d8b 0x281a5a3c79b0c61 0x19d25aac7151652 0x24043904b5b80ee))))))) (q (q (q (q (q (q (w 0x16ac439848896bb 0xeac229896690e7 0x11a4b3c48d0912 0x26744724b678fba) (w 0x18c28989ba933b 0x144e4ae896480c7 0x2caa4ddc3770a3d 0x2e360428b718766)) (q (w 0xe925cbc40910e5 0x11644724b99810a 0x2e9e2e182f2973b 0x3ac5d4c9bf05dd) (w 0x115c22986249757 0x2ebe082813e975b 0x2ece3518bb1810a 0x25644b384030c49))) (q (q (w 0x2cac08183af0756 0x1cbc39386c70de2 0x198a081c047010a 0x12ec2d346f19162) (w 0x2ebc3534967897e 0xbbc56189be9657 0x2b0c32280ea9587 0xcb426d4ac39026)) (q (w 0x7841794bb58666 0x2d660898b58976f 0x27a5dcc0670265 0x24743304bbb8752) (w 0x2d765ae84091162 0x2c2a5dec95b1695 0x2ee2585c0070022 0x11fc4874bbf924e)))) (q (q (q (w 0x2f0640f88fc88ff 0x177a5e1c7d30aad 0x50a46fc9db11be 0x7144924bc581fe) (w 0x174c1a949258ba6 0x27c64f88a1a86a7 0x17325e3c27f05e1 0x2fc3f94bc988e2)) (q (w 0x15ba5e5c56d0ade 0x20a2b7c56d0c9a 0x28e25e6c18d039e 0x27443a04a398ba6) (w 0x112a5e7cb670e1a 0xf2442a4bd1878e 0xdbc1d7818f10ab 0x252453983f906e2))) (q (q (w 0xd342048b1b1332 0x2f4e21a85cc831f 0x2f3a5eacb710e81 0x1f0c3a14bcf858e) (w 0x2d9c5e7874f0e82 0x2f5e10289be979f 0x1c7c3d38bcd0f59 0x2e3403c4bcd8e6e)) (q (w 0x63453f4b8d808e 0x1e1c5a2877297b3 0x2f6e3c487150f16 0x1cd438e8b0f0f49) (w 0xab406f802497bb 0x63c03c4bdf831a 0x1b0c3878721010a 0x1e20c7cbdf0e2e))))) (q (q (q (q (w 0x1ccc38d8aef01be 0x63e5e68bdd031e 0x1cb2561cac31435 0x1c543c58787161e) (w 0xb3c1648ac3031e 0x63e0238bcf05a6 0x2b0e5a284e70efd 0x1ec45a2c5771115)) (q (w 0x13425e6c7af0f4a 0x2f34253818d1586 0x2f3c023818f05a6 0x1c845a2872289a3) (w 0x2f3c169818f09a2 0x230c204877889a3 0x63c26887a90f56 0x1df20c7cbcf05a6))) (q (q (w 0x63415684d181be 0x11c0c7871f0f4e 0x1e20c7c04717b6 0x203a561c71d1202) (w 0x2143ef86fd08e2 0x51c19182cf046a 0x40c03c480f8592 0x61427e41038d4a)) (q (w 0x40c16982cf13de 0x63c25a85d3101e 0x40e0238bcf1586 0x2144078baf0d45) (w 0x2f3c56181030e16 0x24042494103808e 0x11a407c71d0927 0x247a249c1030926)))) (q (q (q (w 0xac1d283a912a6 0x138c51083530692 0x86c10f8235030a 0x124c38581cf010a) (w 0x11c5e785d3101e 0xae081818f096a 0xbc44f886450ffd 0x2f3c04282d30b86)) (q (w 0x2f5a081c02b008e 0xb2401b88810986 0x124e2e98323059e 0x51c2494645979e) (w 0x19a45bf87808927 0x1914407c15100ae 0x40c5e784930ba6 0xae0c784b50056))) (q (q (w 0x1c7c02389010ef9 0xae0238b550056 0x40e0428b5d00f1 0x63e399888b0e71) (w 0x174c27e80070355 0x17342e189648357 0xecc042848b089e 0x170e59b85c88927)) (q (w 0x16d402384931041 0xc8a249cbcf171a 0x40c023464582a2 0x2f2c26380ea923f) (w 0x2f3a3f4cacb0fd2 0xb243f4495385a6 0x247c167832304b6 0x124c4a9802b179e)))))) (q (q (q (q (q (w 0x54408080788057 0x11c5e7802b028e 0x3ac57c402b8926 0x1fa649986108203) (w 0x1b94167839104c6 0xe465e7802b0592 0xe441028085174d 0xac0238bcf0646)) (q (w 0xe440a3880e8723 0x2f3c2e984930056 0xe4650688848057 0xac38a891d0ee5) (w 0x2f3a015c047010a 0x2f3a015c02b057e 0xecc50944938c8a 0x1abc4c9866a8c8b))) (q (q (w 0x51c08186e58e5a 0xb4c02384930646 0x250c03c4103979e 0x6ac291861906da) (w 0x26fc0038011001a 0x2b2c5818aa9098a 0x11a03cc5d304b6 0x28341d141ab8c8a)) (q (w 0x85c1b680850356 0xb4c164807904be 0x40c5e782cf008e 0x184203cc02b0ba6) (w 0x2084581808506e6 0x1952081c2c909fe 0x2c0c30881031092 0x1de2081c2c90ffe)))) (q (q (q (w 0x15c3bf8773121a 0x1c0c28f83230a4a 0x10dc22089a9042e 0x40c37081e31102) (w 0xac2e982d30592 0xae03c8bcf008e 0xaa02bcb7d0cd1 0x1962015cbcf059e)) (q (w 0xaa03cc663020a 0x2662015cbcf057e 0x40e3b98787141a 0x6ae197837702e1) (w 0x1dcc3c38a0d1299 0x164451843738cd6 0xadc55a443782fa 0x124e191825b04ba))) (q (q (w 0x50443980d10d35 0x120c108802b010a 0x120c108802b150e 0x21f42e146458582) (w 0x4fa2e1c6110efe 0x191404285c30bee 0xadc16082bd150e 0x170e24182110056)) (q (w 0x26bc34d89130efd 0x120c108802b150e 0x52c4c8464588e2 0x13cc0af89f68cab) (w 0x203e1218557043a 0x170e2e182c10c89 0xecc246840b0e81 0x120c108802b0d0e))))) (q (q (q (q (w 0x2b345d445c38b86 0x19bc58546459026 0x1c0c10489ac8cdf 0x19fc32a86569093) (w 0x184432a8668923f 0x244c34e494d9162 0xed4489891e92a7 0xac15b894d091a)) (q (w 0x2a1a48fc4830422 0x2d943c0494d8906 0x19ea4d6c48912cb 0xac4a984591226) (w 0x1aea4f8c4830422 0x27c424449f788b2 0xac4a6891f135a 0xaf416084830422))) (q (q (w 0x1a742058780923f 0x26b64fb87b6929b 0x195a4f8c0d11401 0x27de09f88bd00e6) (w 0x1e02509cb410cd1 0x102c34a495392a6 0x2b0e121821c9553 0x2d1a080c1010c61)) (q (w 0x244c34346319186 0x84401585c3123e 0x170c48f87410906 0x247e01688a48b87) (w 0x29c417889810d01 0x14aa340c11708e2 0x249c223452b8906 0xadc0758afa9303)))) (q (q (q (w 0x2bee15b8afa95f3 0x3e2585c2830f7e 0x136425840f98506 0x136645282c11582) (w 0x3e658585d501f2 0x2ad2452ca010cd1 0x19d2318c6ed0c62 0x230c3be4b37876a)) (q (w 0x2c422c8aa696ab 0x12244d685ab0b5a 0xef420986248163 0x29443e74b5d8772) (w 0x2a1a5b2c6770fa2 0x23f407684830582 0x60c0038ace96ff 0x1a845184acf801a))) (q (q (w 0x14ec1f280608d43 0xf962e585cd0b3a 0x145429982bd137d 0x1f6c40985470f7e) (w 0x14ce2fb8a128a2b 0x203a29dcbc30aa9 0x90c50240238046 0xefc12185568f7f)) (q (w 0x149c2a9480f89ce 0x2e9e2bb8950971b 0x87408581090045 0x90c1df8141027e) (w 0x195432b880f00e6 0xb0415e869b0cfe 0xafc3448685056e 0x19ea011cb7f054a)))))))) (q (q (q (q (q (q (q (w 0x2dfc34280231762 0xb0434d4023857e 0x239232ac2bf16fe 0x15dc5c5480f935a) (w 0x168c24180f90d32 0xc5c2e180230caa 0x3e615f8b7f0d3a 0x273232ac1c109b9)) (q (w 0xefc5b24ba988b2 0x26725d8c48d16cb 0x286a4cec7db0412 0xaf433f899d0a26) (w 0x3e415b82bf0582 0x1dea011c02316fe 0x102c39540f99512 0x102c35645138d0a))) (q (q (w 0x1fbc31d499d8cf6 0x8443dd4a898c32 0x2ca62408b2896ff 0x2122381c5410e05) (w 0x11cc2e548498a82 0x255e19f895688e7 0x275a1b2c35f06c9 0x5840fd49d782c2)) (q (w 0x2dde0a28b7683f7 0x62a450c1631141 0x150c56d418b8902 0x11ce2c7847295b7) (w 0x26624abc36712ad 0x13140754bc3876a 0x211e423851d05de 0xf541f1834110b5)))) (q (q (q (w 0x8244df43d5945a 0x216e108854687c7 0x1e225e5c5270f11 0x1f142ab43918722) (w 0x2bf43c4892f141a 0x2bf633582110f72 0xafc5e7c9130d1d 0x2f6e01187730046)) (q (w 0x41434787f90d5d 0x267c34e4bdd81a2 0x2946528857700e6 0x2f7e32c89f10cf5) (w 0x149c4e681230b81 0x19cc4f886968247 0x2f84091895297c3 0x48e52889f717be))) (q (q (w 0x24bc33889f10d29 0x48e0918a510f9e 0x48c33a89f10d31 0x48c5aa87808247) (w 0x1a6c4f8877e8247 0x48e09189538cee 0x41413182f714e9 0x27dc2b181c701fe)) (q (w 0x90c0a083f30436 0x1a7432b857700e6 0x27c6207867b0d32 0x3341dd89c51425) (w 0x1cc12188a501de 0x1ab43348415083a 0x1a3436887750ea6 0x3364a9812313e2))))) (q (q (q (q (w 0x2f6c0a7815702aa 0x414459872c81df 0x48e357813d01fe 0x48c039814b0cd5) (w 0x1dcc34780d10282 0x107615f802301de 0x50403988b30cc5 0x22944598b06914b)) (q (w 0x2f7c4fb80ff020a 0x10740a7815702aa 0x103c34e48a581de 0x175458584d8938b) (w 0x1cc0a080c90a66 0x53c07788a50cd2 0x1872077c41d02ae 0x107650d82f30412))) (q (q (w 0x4145838a010cc5 0x136629989f717be 0x3bc15f868102b5 0x1a060a88bce8a67) (w 0x14ce01187730a66 0x22960a08bdd027d 0x229403986810cd5 0xc5c3b985330e5a)) (q (w 0x2a142ce45338046 0xadc23288b510d6 0x14ce299815701de 0x1a063c4892f0f0d) (w 0x28cc2ba82bf1715 0x48a4f8c78d0fb6 0x5440a5868f01a2 0x1cb445280730cd6)))) (q (q (q (w 0x3bc299831713e2 0x1a3a039c0230ee6 0x27c63b98123933e 0x5443358a0d1269) (w 0x1a04042834d13e2 0x8c3b9807309fe 0x1a061048abe80e7 0x1f6c178805f03e2)) (q (w 0x17e10884d90506 0x17c497851509b1 0x1cc0a7815702aa 0x3bc10885330baa) (w 0x24bc03b810280bf 0x34446c40738cd6 0x40e2278a8c81df 0x15b202fc2c100bd))) (q (q (w 0x251421844d98662 0x296c46145338942 0x1caa4a2c4fb126b 0x225c30849f194ea) (w 0x201633f8805156a 0x2a9a4fbca791511 0x1272519c5ad1186 0x14ea09bc475026e)) (q (w 0x1a2433e84758752 0x103c20283010942 0x230c4a2840114ea 0x8c5e7877294b7) (w 0xbcc08b80cc950b 0xc8c15e825f040a 0x1842066c05f0422 0x96c318867f081e)))))) (q (q (q (q (q (w 0x18c615e8323056e 0x33602f80cd0926 0x127c3eac7d51341 0x33615f80cc9513) (w 0x128420a830108e9 0x1a3436887530e56 0x25144618a5b0802 0x1a7452888968603)) (q (w 0xc8c11a83010f02 0x17c0668a8512a6 0x124c02f86310603 0x152180c05f0602) (w 0xfac19186310416 0x119c24e88ad0862 0x22a406888d90d72 0x1a643be87b30e6e))) (q (q (w 0x17c01183010f16 0x234c2504055819a 0x15615f8054819b 0x152105c2b71009) (w 0xf8c2f640558582 0x204c50d8ae50a6e 0x13cc27381a08603 0x2e2c2d687890af6)) (q (w 0x2c0c54381f707da 0x1b543c1878b0e5a 0x21ac2e541a18f1a 0x8d40d08465093a) (w 0xc041528023057e 0x17c15b82bd0646 0x2bea02ac2c100aa 0x68614187db040a)))) (q (q (q (w 0x2c0c12d80730721 0x1812039c2350f1e 0x141c5a6837d0656 0x149c0e788851662) (w 0x24bc3c98af88603 0x13c42c083010c7a 0x16ac25d84f309ce 0x19fc37e840f0b5a)) (q (w 0xa943768ab50c22 0xe4615f82b700aa 0x13cc27883bb1011 0x16b444285830b02) (w 0x29d43318735112e 0x1cec39787270d8e 0xfae39586850e72 0x139c27885810601))) (q (q (w 0x16ac4b38aa709e6 0xea444243018b5a 0x100420784a10d3a 0x227459843018602) (w 0xc043db87a90a4e 0x1fba180c1cf0432 0x1ebc34b87a5081e 0x2e343bd43018602)) (q (w 0xc043c0877f0ef2 0x1fac25c8a4a8603 0x10562938b310fda 0x132420a80770cf1) (w 0x73c10c815f0fbe 0x189a03bc7df15ee 0x13c40b7853b0776 0x16b42c1858109e6))))) (q (q (q (q (w 0x1a5c3ca840f112e 0x1dec33986df0ec6 0xc0403b87af0f62 0x14ea03bc3eb054a) (w 0x1d7c33886db076e 0x16ac27385830b02 0x2b1434a43018b5a 0xc0455343eb8cae)) (q (w 0x2b143bc43018b5a 0xfac180840f0cd2 0x10561db89988603 0x10c633b87a915ee) (w 0x1dc49783010efe 0x15641c881f704b6 0xafc0d08073046a 0xaf402f8323056e))) (q (q (w 0x1d4a039c02300aa 0x1f142d64077909e 0x103c2d641a1937a 0x1dec20786968603) (w 0xc8c10286448723 0x2bf223ac2b70fb6 0x124e3968b0304b6 0x1cac39c88970d09)) (q (w 0x11d419186a10aea 0x1cc15f8055057a 0x444fb447580be 0x14ee3088007001a) (w 0x2c5c3d783910b55 0x15d411a82bf08ea 0x1cc02f83230d42 0x10c444b83ea88eb)))) (q (q (q (w 0xfac5d0877e87d7 0x84412f83350aea 0x119424f425f846a 0x22d4263858f152a) (w 0x124c12f825b0306 0xadc0118323057e 0x24bc2ea851500be 0x844039805508ea)) (q (w 0x119440b4055857a 0x6642a1882480bf 0x666140816a80e7 0x2c212dca871761) (w 0xafc543825b0296 0x1e3c461878a8163 0x2c615f8a870162 0x45c0b9808902b5))) (q (q (w 0x2bd456482f30236 0x52c5b2425b83b6 0x1e34244848d135a 0x2c615f8a870162) (w 0x69412fc54509f9 0xaf425a80b107d7 0x211a058c055008e 0x1cb2218c54303d2)) (q (w 0x285223ac72b0812 0xcde2a181e9066e 0x1540238a3f0161 0x124e1cf85068163) (w 0x14562d68a33155d 0x163e3bc840f0d29 0x103c34c85770d39 0x163c27385a91572))))))) (q (q (q (q (q (q (w 0x2c40aa85ed8a2a 0x76c0378ac88c0b 0x344190820b0282 0x11c302877f0d36) (w 0x2c40aa82bd00aa 0x18c64e287808c0b 0x1a6c39c80ef0d75 0x18142f686978efe)) (q (w 0x2c60588155029e 0x11a2f6ca3f008d 0x2c449784b507d6 0x23da058c2bd00aa) (w 0x1a6446c84a707ea 0x19ea302c40f0cf6 0x1c9e20786571326 0x29d420783050cf5))) (q (q (w 0x1ab4182872a8f2b 0x954105472b8f2a 0xadc565420b84a2 0x1e56128825507d6) (w 0x11a3f6c5430a39 0x82c023480580aa 0x2c419182bf00aa 0x11c31f8ac08163)) (q (w 0x22c433b420b8baa 0x52c35a48098f1a 0x2a9c24689090fa2 0x2a1c2d684e70342) (w 0x26b40a58676908f 0x211c3c684891162 0x40c4414847950e 0x18c4200872b12aa)))) (q (q (q (w 0x40e3f784e70722 0x1ccc34a80ef0d69 0x40c34b46318ef2 0xafc423814f0c62) (w 0x1541058047147e 0x242435640b18162 0x82e378872c8207 0x1e0202bc0570d59)) (q (w 0x2c2378c78f0812 0x2c602a80471526 0x2d0c29d81f702dd 0x1b6c3af87930912) (w 0x6842c184f309e2 0xaf45c585ad0fde 0x14ee5438967056e 0x14ec395c8fd0f19))) (q (q (w 0x1fbc3d5453b950e 0x14ee543853b0f6e 0x211e18b88b70645 0xe4425083a912a9) (w 0x211c27387ef0802 0xc8a423c055008e 0x2a9c180484f956e 0x213c42387810d3a)) (q (w 0x2c402a8047147e 0x1e54191453b8a76 0x1e5415f853a8f2b 0x15602a80470162) (w 0x16a2058c4670939 0x1e3c2bb853b8f8a 0x139c53f47958f1a 0x213e02989d6908f))))) (q (q (q (q (w 0x8ba435c0750cf1 0x90c50c489783be 0x1cec5d786bc913b 0x22d615e86449153) (w 0x186431d890d0dad 0x22dc004825a916f 0xf9212dc05b15ea 0xf8c564825b08ca)) (q (w 0x286c322841d0a4a 0xc8415b82bf057a 0x96e40280551026 0xfb4218825500e5) (w 0xc8c15b8ae480e7 0x2014259807304b6 0x76c45a407380aa 0xa0c3ed84b11362))) (q (q (w 0x1544028073147e 0x96e253880680e7 0x2c0a1f2ca690459 0x10763088ab50812) (w 0x10c634b87ef0c61 0x6843f788b10ce1 0x19160a58809150e 0x235a403ca870862)) (q (w 0x1814404c6690bee 0x18c421889f10722 0x201c0a781570d2e 0x2c321c8c073057e) (w 0xadc15e8ab50fde 0x1541c883ed150e 0xeec2ab4605857e 0x175c26986d313e6)))) (q (q (q (w 0x7403883f501ae 0x5540a784308777 0x4fa218c60500e6 0x195c082813d0776) (w 0x1a4433e86890cf6 0x10142c7840f09ce 0xadc30843bb881a 0x17dc09f806f1086)) (q (w 0x10c44f886970776 0x18140a7815502ae 0x1541c883ed0a86 0x248a02ac80500e6) (w 0x18c43e7834d0aea 0x12c432283918d2e 0x19ac03a88a48777 0xeec0a8820b11fa))) (q (q (w 0x1fbc3bc420b862e 0x1ce2105c20b0efe 0xafc54343bb88ea 0xe44404420b8416) (w 0x55c0aa814f0962 0x201402a8a3f0416 0x1c9c34b439180e6 0x55c1c8880913e2)) (q (w 0x28fc105814f02aa 0x156402807300aa 0x1fbc20782bf0cfd 0xaf43088ab5161a) (w 0x201402a82b71032 0x1ce03a867680ab 0x2012105c8d90d69 0x26fa02ac0551526)))))) (q (q (q (q (q (w 0x21c5b1439183b6 0x10c60b4853e87db 0x6be07181af0b3d 0x14fe15a80bf126d) (w 0x163e47e84090151 0x106e343841b11f9 0xb0c17981e10c25 0x1d1c0d786cd0236)) (q (w 0x6be5b380550836 0xbcc178828102d1 0x163a2cfc0130837 0x6be0d785f780aa) (w 0x17da302c1451771 0x7ac47546138dfe 0x184c0d746458a86 0x6bc08d85f6835f))) (q (q (w 0x10243aa841a835f 0x167c30c45f78fde 0x6bc02a858f0bee 0x7a414082f68b3f) (w 0x1fbc20488008503 0x167c0d781190c32 0x111a0d7c0550b1e 0x1f74383458f88e2)) (q (w 0x1bfc0d780550e9e 0x167c3b6841a8b3f 0x250c054459f835e 0x2394227844906da) (w 0x6bc2cf87a900aa 0x17de23886ba8b3f 0xfb2309c2851065 0x46c2cf43ed8a86)))) (q (q (q (w 0x1ce436786ba8c33 0x45402a874f0d13 0x4562cf81af0c32 0x6bc08a81190c75) (w 0x44434446198b3e 0x1d3c08a863b0c32 0x4562cf8055035e 0x6be0b181650ac9)) (q (w 0xbdc291832f02d5 0x106a140c28103d2 0x116435342f78dfe 0x2ec05e441b8ea2) (w 0xf2e1e58854817b 0x8c411981bf0721 0x2c08d893e8b3f 0x18ee0c2805c8c33))) (q (q (w 0x1a261a0838f1341 0x1861a083d100c1 0x10c60b681730861 0x220a34bc24d12bd) (w 0x2dec3304707861e 0x1dec38387808e4f 0x225403048058d5a 0xcc400989e080c3)) (q (w 0x240c42f48078666 0x20ce03a86589013 0x1a4e38c80cf0d25 0x21b2421c0cf11e1) (w 0x16944aa485584c6 0x220e1d9893d114e 0x15b2452c3c30941 0x11a26bc5b309ae))))) (q (q (q (q (w 0xb3c56548b58a86 0x22de0a382c91032 0x22921e1c3c31231 0x212c34748a582ae) (w 0x2cca481c71511d7 0x204c23e490d8296 0x19c40c6866088fb 0x1d24431870c9233)) (q (w 0x76c0754923810a 0xb84315493d84fe 0xbcc49e82f08c57 0x24ee0d3893a927b) (w 0x44c0878169130d 0x1382087c93b0c56 0xdaa089c545033a 0x2f2c3c7436b8a8a))) (q (q (w 0x18ae5bf863489c3 0x285249fc1e702d1 0x139c3934945846a 0x18d612086348e4f) (w 0xc7a4a9ca931491 0x27fc3304945928a 0x26b61cc862292bf 0x11a4d8c02d15c1)) (q (w 0x8bc023459f8b3e 0x136619984d8937b 0x21ea4e2c34d07fd 0xbc0d849f1823a) (w 0xb4416589fa93ef 0x292e16588809467 0x1842528c17d1101 0x1d420a4a5b83b6)))) (q (q (q (w 0xb2c409839094d3 0x18921c8c2d11496 0x1552209c4130832 0xe1e1dc848b070e) (w 0x292e3da830f0d71 0x4d253ac24d0ce9 0x32c2f2420f841e 0x2d2c02885e494ff)) (q (w 0x39a542c48b0746 0xc6a073c0030016 0x2a565a58a8d92b6 0x4f255ac2c5168d) (w 0x28e06580f10146 0x2ade16782c9168d 0x1a409780fb013d 0x4be15c8b4681f7))) (q (q (w 0x128a55cc1cf05d5 0x256a562c15311a6 0x2b2618f831b036a 0x174c29b8bd3042d) (w 0x3de07b874295c3 0x2d5a57bc0870391 0x1d422fdc5fb0562 0x6942714af98aee)) (q (w 0x170e2e1874295f7 0x174c03780850b3d 0x2bf608288f88b3f 0x2ac2585c21d008d) (w 0x26fa558c00d000e 0x220258bc2d5059a 0x7f41744b4d9482 0x11944a042038406))))))))) (q (q (q (q (q (q (q (q (w 0x11c0e880829283 0x17b2041c545030a 0x53424e41d1810a 0x9b41574b5588f6) (w 0x24c65da893096c7 0x5600780130029 0x1d0c39686cf0d5d 0x2e2e0ef89be96cb)) (q (w 0x13f41a981bd09b9 0x77c0924b8d8ba6 0x174c5598230824b 0x1f263e488bc9743) (w 0x14225d8c1571321 0x19ea5dac16102ca 0xd240c348c99192 0x20045ac8b4e9773))) (q (q (w 0x2b1409488509797 0xb404c4ac580d2 0xafc0124bcf81fa 0x1ec2e24bdb8152) (w 0x2f6e08b8bda97bb 0x1e025efc0ff1421 0x271c07e4be18b9a 0x1436064850c938f)) (q (w 0x298c251812b013d 0x143407e80c7037e 0x1d540a280250e26 0xa2a095c0430eee) (w 0x125446980fb04ae 0xb3c3a0812b091e 0x3ee0a287770eaa 0x1a45bb848f0bf9)))) (q (q (q (w 0x4ae3aa877711a6 0xf404cca110131 0x1a409580ff16b2 0x940a2849511a6) (w 0x4ae3bb875516ee 0x128c53180c7138d 0xf43bb8755028a 0x49c2488bce891f)) (q (w 0x2d6401e848f0252 0x1d545bb814501fe 0xa7c5eb41278eee 0x27c17982f1025a) (w 0x19c56286108253 0x226c24880450252 0x1ddc3aa8b77028a 0x128c0638a628253))) (q (q (w 0x4ac09381290262 0x1d543bb8025028a 0x234c03480988253 0x3ec07f8127092a) (w 0x1d545bb81290086 0x26601281450eee 0x3f207dc1170049 0xa2a093c06f1252)) (q (w 0x1d043aa8171010e 0x10c09380c3059e 0x2241454127828a 0x49e1678741024e) (w 0x4a6167831f0e81 0x1a4212854f0efd 0x2643b987770eaa 0x49c20082cf0e82))))) (q (q (q (q (w 0x27c1c981328257 0x5143bb87550256 0x27e09380fb0086 0x27e04f82350251) (w 0x2741d489070261 0x2643b98145037e 0x3ee04f80fb0086 0x5c41a3835f0071)) (q (w 0x6ec04b806500d2 0x10c0a280f5037e 0x1ddc3aa80c3018e 0x272034c0fb013e) (w 0x51404f8069037e 0x214401240438086 0x1ddc178893d051a 0x2f6c00280250086))) (q (q (w 0xbcc5e58a5a80d3 0x10c5ed806905c2 0x2edc4004069804a 0x94033812d0186) (w 0x2f2a04bc14517b6 0x1844062812d00ca 0x94021814517b6 0x281c37c4065812e)) (q (w 0x1a603480c9012f 0x5140628bbf0c21 0x4c448580fc813b 0x19401e8069013a) (w 0x2645ed80430ee6 0x188c3c04043828a 0x2852032c5250a4e 0x1412034c1db04a2)))) (q (q (q (w 0x129413f82ef038e 0x265c257877b00ca 0x71c4d54065804a 0x149c18e82350a0a) (w 0x1e042c48a308133 0x233c4278504813b 0x149c04c8309061a 0x129404e80470366)) (q (w 0x11c5b6836b0ef6 0x5dc16d87750fba 0x26616880250e82 0x2d7c50c8bb10cd1) (w 0x854156409d910a 0xb4c3468b090fe2 0x27e37c8713013a 0xbcc16980ff1071))) (q (q (w 0x27c3c085890fea 0x26430880250ef6 0x16c401b409f80ca 0x27c2578541035a) (w 0x27e37c854d0132 0x188c3bd8a190f01 0x94c10686691052 0x2bd40ed8987046a)) (q (w 0x184404f8545127a 0x1ddc3aa80650132 0x29b43084065804a 0x274599832304ba) (w 0x286433481570ef6 0xc7c3a08b490ee6 0x151408740998ef6 0x231c02386690d5a)))))) (q (q (q (q (q (w 0x1d543a08241049a 0x23c204ec235004a 0x55c334809f9612 0x8d404e832302aa) (w 0x2a1a063c0250132 0x22c402386ad16f2 0x3d63b9824316fa 0x5440a58a870205)) (q (w 0x27419180f50cd2 0x31c3b9823500ca 0x2663c080250132 0x2e8403787ff1711) (w 0x1a421b8611033a 0x1ddc3aa85451526 0x90c3ec409d804a 0x2145c481510cd2))) (q (q (w 0x26404e86f9004a 0x1be407f8a12813b 0x2f5c4c8881905e6 0x1a840df82a30c22) (w 0x943bb809d0646 0x24ec334409d8132 0xc7c08c824d1002 0x6745c6856705e2)) (q (w 0x18442a28a9303ce 0x8d40ed84371462 0x15143aa831f128a 0x943a087dd008e) (w 0x266032809d0132 0x28e459089250c21 0x1204015409d895e 0x98c436868d018f)))) (q (q (q (w 0x27604e84af1306 0x9fc178843f0ae5 0x12bc497809d01eb 0x9404c80650e26) (w 0x28e4106833680cb 0x67432a89aa813b 0x7a4414809d0c22 0x24bc2a080f500ca)) (q (w 0x1960128099095e 0x26611789f70459 0xf0a07dcb5d0915 0xa4440580fd8852) (w 0x43e0a889908207 0x82450d41279042 0x139c3df4129969a 0x49c3bf86690257))) (q (q (w 0x1de411f85b505a6 0xa2c3a086f900ca 0x2c2404b412d804a 0xb240948820812f) (w 0x16d4096809705a6 0x25e012828b0e82 0xc8c33481511611 0x86411a8243055a)) (q (w 0x2e0a094c6f90e26 0x1614561412d8592 0x19a2099c1510cd2 0xc8c4c882351626) (w 0x2d32099c6f90266 0x1c4c099877900ca 0x4a2099c12d004a 0x15a094c133038e))))) (q (q (q (q (w 0xc8c5c2815502a2 0x1de40328b4d17ae 0xb241678129031a 0x1e0437c87770e26) (w 0x1be411f8025012e 0x178202bc6f90a9a 0xaa41568295014e 0xc7c12582450636)) (q (w 0x1ac14a82a8812f 0xc6c18f81ff0496 0xb6c3688775023e 0x2f7409f41298b6a) (w 0xbc407f87530da2 0x177c15482ad04c6 0xc7c0ff83070496 0x1ab436887750636))) (q (q (w 0x9438987410252 0xab40218b088253 0x231c12686ad0cd2 0x1d040948781063e) (w 0x2de458441298e26 0xe544618be08267 0x100421588d30efe 0x1ddc3aa849d093e)) (q (w 0xb4c3bf421982aa 0xb4c30e428b939a 0xd7e0aa881914aa 0xa2c22784810431) (w 0x15643bd835f0f02 0xa2e0a88b328433 0x1f021afcb7d0cd2 0x1ffa1b5c3bf0b6e)))) (q (q (q (w 0xd7c3c082ef03b6 0x4cc3568b090432 0x9415482ad04c6 0x4ce09480570e26) (w 0x214a1c9c91b055d 0xe56191881914aa 0x76c17782630551 0x1e041ca815b1042)) (q (w 0x47c2418b7d011e 0x54458482ac82b7 0x4a402b87131666 0xb4446d877e877f) (w 0xf0c45d893c8787 0x1ab45bc868d1612 0x1c4c1df866902b6 0x1df403287790eee))) (q (q (w 0x4a4099802500ae 0x2c241c9813c82b7 0x4a40ad877302aa 0x2f5a0adc0250e26) (w 0xc8c17781bf15ba 0x194258815b16d6 0x15c3bb81330efa 0x25ca099c129004a)) (q (w 0x56e12c8669131e 0x1d542a181e9142a 0x4a401280570266 0x150c0ad822c8253) (w 0x614012805703d2 0x4b458441338252 0x15c17781db027a 0x25ac115415b804a))))))) (q (q (q (q (q (q (w 0x56c17680bb04fe 0x9402b87770eaa 0x2f7c07f8129030a 0xe540a88b9e82b7) (w 0x1ab410c835f0f02 0x4f4584813f16f2 0x9402b815b0efa 0x2e42099c0ff0266)) (q (w 0xbc41318713025a 0x15c09982f303b6 0x1204148412d804a 0x11644024133889e) (w 0x26220adc6ad0f02 0x9402b888103b6 0x5f42cb8a308433 0x86627f821906bf))) (q (q (w 0x15b416a84391279 0x1944ba85890962 0x13fc02b87770432 0xee42454065804a) (w 0x179c3138bad0433 0x104420b830702de 0x153c18d824b048a 0x1b443ba877f063e)) (q (w 0xe4e09687410ea6 0x123207dc0fb0911 0x2eb41cac3bd0832 0x91418385e701f6) (w 0x1a3418f831b0496 0x1b443ba839300ca 0x19609687410ea6 0x91403582951721)))) (q (q (q (w 0x10c18f831b0496 0x1b443ba80650d5a 0x1d0401282db0e26 0xdaa032c5b5025a) (w 0x194334806b849a 0x2a52032c12d0e82 0x2b2412580fb072a 0x19a4021868d063e)) (q (w 0x1943c0815b1486 0x4a43a986d10eea 0x19627f812d0e82 0x4f4055804b0219) (w 0x17bc58481410556 0xc6c463830902de 0xb6c38986d10eea 0x1d04122824b004a))) (q (q (w 0x1d5409940fb825a 0x1d0402188050eee 0x3ec18f4043825a 0x13fc09687410086) (w 0x10e3c080650ee6 0x10c334824d1431 0x10e09687410f02 0x3ee09687cb0e81)) (q (w 0x1d54081c4810205 0x132c425410d8eee 0x1a3401287131612 0x10c07d8669021a) (w 0x14d2021c0650ee6 0x1dec0c2854303d2 0x4a409687410086 0x28ca012c02500ae))))) (q (q (q (q (w 0x1242ee404383b6 0x172c21c85708093 0x194a02bc59105e2 0x19609f814101b6) (w 0x3ee17884390ae5 0x53c33089930d45 0x23dc3a4410d82ae 0x100c20386248253)) (q (w 0x1c843f7871a825b 0xec41d686248267 0xc8c0df8bd682b7 0x7fc14c885686d7) (w 0x28c07881b70032 0x28e0a080f3063e 0xe4e2a28031105d 0x12c051c0a30635))) (q (q (w 0x8cc0438260872b 0x247438f43ad80ba 0xbae13682ea8763 0xc9c19585030ec5) (w 0xffc1ec83ce8773 0xbe40b743bd87fa 0xb9c17c85de877f 0x228415581390b8a)) (q (w 0x4643748a2c8787 0x39420f448f8016 0x12462a18a56883f 0x195a24ac83f0f0d) (w 0x29ec1fd44a38816 0x179409644cb8912 0x25a40a687088a1b 0x11dc48745359136)))) (q (q (q (w 0x15361d98a0c88ef 0x1d022c2c7dd0e8d 0x11c3ee86871226 0x16c62fd82c70582) (w 0x16de50380d10ee5 0x14122f0c1e90fd9 0x10cc2b645ef894e 0xb0415f852a8bf7)) (q (w 0x6860d0878c8a57 0x2e84037899f0ee5 0xafc34781a1034a 0xb04295817f02fa) (w 0xaf415b8b028343 0x107447e42bf8342 0xadc15f81a1057a 0x16dc02341a18582))) (q (q (w 0x8c0d0802b0d1e 0x2e52011c1a1008e 0xedc1d241a1965e 0xaf603a8660856f) (w 0xafe0dd8851137d 0x28da295c36d119d 0x151451080030062 0x10c11745b7834a)) (q (w 0xbe017891e8087 0x5a40b68331117d 0x1d244fc874c8bfb 0x16545b446558e96) (w 0x4840244669867a 0x23c404980a501ba 0x2a22024c8d700ea 0xf8a090c49d07d2)))))) (q (q (q (q (q (w 0x10a424c43e3898a 0x16242b643e986d2 0x1a862a08a268853 0x19a2374c5451275) (w 0xe643444669868a 0x27604e85e08733 0xa0204ac8130129 0x60c55842818a86)) (q (w 0xf2e19483ca8307 0x1a260f48543045d 0x145237cc4811281 0xb2400345158b46) (w 0x26b42e54709859e 0x1c4e2c484f7068e 0x8da3bcc0df1389 0xc1c3dfc04b003e))) (q (q (w 0x247447c8b1d1266 0x8d45c347c18636 0xc0e181852c8fb3 0x152011c02300a9) (w 0x11a011c0230902 0x1560378085112e 0x2eaa296c0750cdd 0xb0401148019026)) (q (w 0xb062728a048047 0x135a402c20d157d 0x2b9c11744d78b16 0x1c54436868e8b17) (w 0x20fe0a388189073 0x8ca427c1df0131 0x7762e9886103ba 0x214e002800b0115)))) (q (q (q (w 0x215e0bf836b05e5 0xfb229dc53b0f19 0x174c52f486184a6 0x3fc4b9489784ae) (w 0x1a94187873a91b7 0xf8c29148319062 0x98c40d451b8a36 0x156425284b30aca)) (q (w 0x242e06f871a8a47 0x2a605480230049 0x6b62c6892b0359 0x16361bf832708dd) (w 0xd34485490f8742 0xeb2489c3fb07f2 0xebc5a543ad83d6 0x2d2a48fc489091a))) (q (q (w 0x8a4179492586b6 0x22401e84f49253 0x2d54456888c807b 0x71c470488d88f6) (w 0x24ee042899891c3 0x18a63a486290e9d 0xc724b5c31f0e99 0x1aac40540498092)) (q (w 0xc8a4c3c47b0d66 0x2144de4805900a 0x19824c4c5d300de 0x263e09e80df11ae) (w 0x26ba4c9c19d1719 0x167c0a049ab881e 0x12042ca89408b3f 0x16564d485cb08ee))))) (q (q (q (q (w 0x19244d4847706b9 0xce42e6820905de 0x5f42e585950b3a 0xd7612085548673) (w 0x1f6a19cc4650671 0x1d3a19cc3390d02 0x1d3c17e80230636 0x11de35d87390046)) (q (w 0x1c842aac8f90151 0x1aec39c810508ee 0x12342038bac88ef 0x9fc1b545958916) (w 0x218a2cec2f105e6 0x2c8a03ec1cd00fa 0xe1428140d981b2 0x2d440d41cd86fa))) (q (q (w 0x129c399437d850a 0x294c38e43858e6a 0x1a0642186748c93 0x9447c881f0919) (w 0x1c8440f87ce9087 0x9442187d111f2 0x210e47c87148fa3 0x1fcc17980ff0fa2)) (q (w 0x14042fa47d1804a 0xe9e1a683a710c6 0x762280c5411445 0xae450e41d98c12) (w 0x1fce4ac812c8c13 0x1c324a0c0fd1129 0x26b648e89599166 0xd864c28361068d)))) (q (q (q (w 0x26163d5830f0d69 0x11a4dec0051451 0x93402449c58112 0x271e02882368093) (w 0x27de01881a716a5 0x268a4dec0e51379 0x1aea243c4870a92 0x187c15545499186)) (q (w 0x8c14a86a310be 0x256c0ff86a70bce 0x270c2548951110a 0x18b42d4888b09e6) (w 0x2d2c5a186d30c82 0x15242048417090a 0x1a7c358845108aa 0x1abc35d85770d52))) (q (q (w 0x1f4c14a88708c3f 0x15dc2d4888b09e6 0x268c29786270a62 0x1aa434f86b109f6) (w 0x105c297c577114e 0x187c35786bb0822 0x18b424385a68c5b 0x1aec2bb86af0c3e)) (q (w 0x187e27885a8890f 0x177c2fc888b0951 0xa5434f86b1134a 0x14bc1ec85630abe) (w 0x13ec4d185310c3e 0x1aec2bb88a70a92 0xc742de8696852b 0x55432c86a7049a)))))))) (q (q (q (q (q (q (q (w 0x121c240893502a6 0x1ab214ac6bb052a 0xa5433d88c3081e 0x1f5c4f642958d76) (w 0x12aa243c1cf0fbe 0x5bc2fc82e510c6 0x121c11c823d0bbe 0x1e1a172c1cf1662)) (q (w 0x151457d44879552 0x8945dc83a48953 0x221c259422580de 0x150c3448ab30b16) (w 0x2bb434744fb83d2 0x1fdc39c452f8e2a 0x14c4e085f28a63 0x12ac282850302c2))) (q (q (w 0x183430785f90c0e 0x6e425d84e7049e 0x149c442895503fe 0x15265ad821a849f) (w 0x223409b8067151d 0x120424f896914c6 0xea4507413788f6 0x1e6c37784790cea)) (q (w 0x29d43a644798ed2 0x7922c5c14f029a 0x2b9c19b45bd81a2 0x1a6219bc1e90a86) (w 0x1c7c0aa85f39412 0x1b0422645f98046 0x1a640678a008c0f 0x17e43c586070056)))) (q (q (q (w 0x2ec011871f0e0a 0x1a6205fc675017e 0x1c7c42b8ab710da 0x2fc13e82630046) (w 0x264455b40bf8176 0x281c382427d82a2 0x8c38f8699019e 0xa3205fc0bf04fa)) (q (w 0xbc401180bf053a 0x2d0413e8674817f 0x3fc05f427d8e0a 0x1fc438f40bf84fa) (w 0x223a13ec6990046 0x9f22fcc49d1182 0x2fe3828085017e 0xf741bf83590da5))) (q (q (w 0x23f41f088e51732 0x4fc4ed80850766 0x1b8c042814101b6 0x8c38f87990ece) (w 0x2fe38280bf0e6e 0xa4424e8a830fa9 0x1da40aa8481093e 0x23841d1427d8f36)) (q (w 0x203412187ad0a92 0x19d45ad8ad1113a 0x234c07e87b50942 0x9f4231889508ca) (w 0x1e6c3b481550902 0x1c7c05f878b0be6 0x2b6205fc7050046 0x245c1f0427d88e2))))) (q (q (q (q (w 0x1f743824549889e 0x28fc05fc0bf0e9a 0x1ae035878a8be7 0xa6400c82df046d) (w 0x3c407982ab0096 0x37c3b383b111f2 0x173200cc40f0e3e 0x33c5d140f180c6)) (q (w 0x2de05b870081e7 0x1d9c0a087bf0279 0x75c0538538846f 0x29e17482e70406) (w 0x1aa0ebc1e911a9 0x162c09b406b8902 0x2942101c7690f36 0x187214cc1db0672))) (q (q (w 0xec651882a3156a 0x25c06782370555 0xc1c14c83b10e3e 0x1a6435c883705fa) (w 0x93433a81030406 0x1b8c24085f3063e 0x2fc3b4879b0f32 0x29045158b46812f)) (q (w 0x4b2101c5d3017e 0x35c1fa89b51366 0xecc47e88e5027a 0x1df43cc87670dc6) (w 0x4ba11bc4810f16 0x134438f812f8586 0x11c43fb87b48533 0x31442881310e6e)))) (q (q (q (w 0x6ec43a430781fe 0x1d3414c8307168e 0x174c05f8145156e 0x167a14cc675046e) (w 0x214438f82bf01be 0x3fc3cd812f0406 0x8dc3be81050e6e 0x1df2097c2990d72)) (q (w 0x12043c58b37165a 0x25aa047c12f011e 0x1d400d412f85a6 0x1ecc18f84f3115e) (w 0xd6c31285eb025e 0x1e643b383870aae 0xf7411a80ed017e 0x12043c5848b091a))) (q (q (w 0xecc3c5401b811e 0xff200dc01b0902 0x23e2468141073a 0x1e2c3be8a8b01a2) (w 0x6e00d86990902 0x4e447e83b31531 0x12043c582370efa 0xe7c2558508825f)) (q (w 0x190c31983bd069a 0x2043d681c7107a 0x4bc0a080551312 0x1df408487670dc6) (w 0x174c00d8a170e6e 0x4be11b8769017e 0x1cdc3f3806b0f69 0x94c3a682f30cea)))))) (q (q (q (q (q (w 0x4bc11a8251040a 0x2fc11b80ff0036 0x1ae14e881a8037 0x8aa097c01b0be5) (w 0x29fc2094203838e 0x1df44b08942846f 0x17542a287a70622 0x113c2468401017e)) (q (w 0x1df214cc01b0916 0xa6424687b30812 0xb4c545877c8533 0x2d2c546874d0906) (w 0x1d9c245848d06b6 0x1ed444289550372 0x1b8c3cc87ad0532 0xd244ff824e860f))) (q (q (w 0x16942a284db12a2 0x2a3418387b3155e 0x13941ad81b91696 0xa643da8955110a) (w 0x1d9c37184b50f5a 0x123405f82110f32 0x93e00d85f30916 0x83a14cc01b0ba9)) (q (w 0x2a4c05f420f87de 0xecc12743078036 0x202c44d8a4a849f 0x93c3c587690f36) (w 0x221404a87b48623 0x1eb43b482350ca2 0x1a0434c40958752 0x1e2c1d8c15502ae)))) (q (q (q (w 0x25604a8323049e 0x6c24e83110635 0xc463a6824f0f16 0x93455787fd0ce9) (w 0x1da43cd888512aa 0xea4183824f0f16 0x1d343d68311077b 0x2abc2d64311812a)) (q (w 0x93c3c584210f66 0x19d21f7c401060e 0x108653184138f96 0x1ed4405849d07de) (w 0x6c3b4879b0622 0x2543a6824f0f16 0x1da43cd84208623 0x1d34541824f0f16))) (q (q (w 0x246c39b4095812a 0x33c4258b1f0556 0x5340a986b90d32 0xc4404a824f0f16) (w 0x1e6c44a8498812b 0x93c3c5801b0ed2 0x2b442cd4311812a 0x1ae4383874d1666)) (q (w 0x202c24b889b0f6a 0x2fc3b4879b089e 0xc443d6824f0f16 0xfbc1d8849e87df) (w 0x6c127878b012a 0x212c1ca81408763 0x19d40a98699019e 0xec43a6831f049a))))) (q (q (q (q (w 0xc4420083ef093e 0x6c3cc87670dc6 0x25604a824f0f16 0x11e43be80190f65) (w 0x1ed446386b9029a 0x3f434c831b012e 0xa94127878b0036 0x6620980950f5a)) (q (w 0x100407ec8a50d01 0x93c3c5801b0fde 0x1d3404a83070f4e 0x55406641538032) (w 0x33407e8698819b 0x25419d80190e9a 0x1da400d824f0f16 0x54c3d940fd8f36))) (q (q (w 0x643a680cd0d32 0x93c3c580950676 0x663cd87690036 0xcec00c888f01f9) (w 0x1da4127878b012a 0x255c55740198f36 0x1ed400c83a912aa 0x6604a87ad060e)) (q (w 0x6419e833b0df1 0x4bc127878b012a 0x223c3f787b28033 0x93c3c587690f36) (w 0x25620083070f4e 0x6438f802312d5 0x1d3404b831a819b 0x1c7c011824f0f16)))) (q (q (q (w 0x162c35c40978032 0x93c3c5831f118e 0x6438f80230e9a 0x1e2c24f80970f6a) (w 0x25207ec01b049e 0x93c3c580fd08c6 0x1f9c19b873681fb 0x19d41de824d0f5a)) (q (w 0x1e2c05f80950782 0x1d3418384b3049e 0x1ed400c871f0046 0x1ae204ac0fd012e) (w 0x1284227814d0e0e 0x93c3c5801b0932 0x19d404a80970f6a 0x8c3a680cd049a))) (q (q (w 0x150c3d680190e3e 0x1c1a07ec0bf0532 0x13a435c862508ba 0x298c4aa83d71196) (w 0x1eb454680fd0752 0x93412585430cea 0x1ed404a80cd0532 0x1c7c011874d012e)) (q (w 0x1e2c18387a70032 0x1da405f801b049e 0x1b8c3b387990f36 0xdb44bc86648033) (w 0x6fc566821704a6 0x8b4323806f0e8e 0x8c0f481a50a8a 0x89200dc1e905de))))))) (q (q (q (q (q (w 0x239c417409589ca 0x1d0a04bc81b0192 0x1134227848113b2 0x2bcc28c874f0896) (w 0x1d040ef85451442 0x1b3405a80b9034a 0x8c40d809703d6 0x2bcc180874e812f)) (q (w 0x138c343874109ca 0x39451b8501030e 0x25c0018035005a 0x15140d280231036) (w 0x13942d6402d8036 0x24dc3668035030e 0xd6011801b034a 0x6fc118806f133d))) (q (q (w 0x694011827905b2 0x25e076802d0a8a 0x25c49b80e70069 0x8c3a0801b034a) (w 0x155a01ac5a301da 0x199411a83b7012a 0x28dc116809584a6 0xb1450e809783be)) (q (w 0x15140d2800b04f2 0xd43a7801b005a 0xaec14740b58046 0xb401a874f016a) (w 0x25a01ac0230036 0xb141478a1d0016 0xd4207874f0576 0x1d040168545034a)))) (q (q (q (w 0x20ba005c0230036 0x9e45eb8a1d012a 0x1bcc0df802d0e8e 0x5f41d640358046) (w 0x6fc01a828f02d6 0xb42a281a50e7e 0x6c0058687137a 0x2e2a00dc0230de6)) (q (w 0x6c116829d0586 0x6943a3800b0d0e 0x8c379802d0a8a 0x29740e28a9e8017) (w 0x15140d28023045a 0x287410688288037 0x9ec00d81c117ae 0x8c3a386a1095e))) (q (q (w 0x1bcc005802d034a 0x694510400b8046 0x8c379801b8a8a 0x2c25a85450062) (w 0x13f2016c0230de6 0xb41188bd70576 0x15140d28747033e 0x8c379800b096a)) (q (w 0x5cc0718890805b 0x6a018c02303e6 0xb400584b50726 0xff200dc0230de6) (w 0x17243a8402d954a 0x129454e856716e6 0xcc52e802f1036 0x8b402e81c70d9a))))) (w 0x1d2c3798545034a 0xbe011801b0016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1058472918306521134),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(12,1982578),(13,1089998115698114606),(17,1581239),(18,1491030),(21,123160269013145),(22,69822218379263477591760918),(23,69822218383789620898299950),(24,5030616996283765087465256223064198),(27,71939646596776408078729384),(30,435807790716356108556700885127),(31,62870636635062723996123271),(33,616566079062971042491446714510),(35,1425454),(36,26297088352943291505066001),(42,1071985915743019023),(43,1139544308938350770),(44,111611974123661),(46,1071953480082833547),(47,16980418785),(48,601709589665870998995495092418),(49,15906463915),(50,15089733920108671377422),(52,8781523983528879317165),(53,1040432131384664214),(57,136349106503695),(59,548886),(60,837755302261776400),(62,463903200903553035),(65,1076487315742613515),(71,53332220239894),(76,71939572589096243238879400),(78,8670987650767372279981),(79,12215058449),(81,247614606660370547220483850250),(83,148380725587260924684424890804550265552902),(84,1523798),(88,1013431976445870237),(91,581890458266250536892253683846),(94,133605830647955),(96,63475173277808086433841299),(99,14966702233),(108,391845606865551379),(116,12215058583),(117,1026919683100868776),(119,47832715468825),(120,139102986526891),(121,33539064520729),(122,1094498969231777973),(123,8265006119719191371840),(124,1053965468308422745),(125,1094498969097560242),(128,76171477247701880575164530),(129,9335079445720152088721),(131,8966189605742276034694),(134,8301904127963743871030),(135,106114483167377),(137,1121523314097250473),(138,9150621010532305518689),(142,107214867234971),(144,74055635702472137372303520),(145,1008889885857865742),(146,8781708621217057087630),(147,869297542688546940),(148,8486367031561879601216),(149,66527366078481),(150,123314123386405015691821122),(153,1117019163639611446),(155,626468390451578589096757665937),(173,1837523629186359362),(174,123154966773782),(179,873790146729820294),(180,873792345753075846),(181,873796743799586950),(182,124804368777350),(183,14905419600110310195234),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,71939498793112199188775054),(195,1089998668676251814),(197,9335079445720152146073),(199,1117019163908276282),(201,10846928735012546469894),(202,10847144907794660253702),(203,10847144912192706764806),(204,7158178974346951868550),(208,616562149832799962598647005329),(213,1058457524204880006),(214,1121529913650462901),(215,7718191139),(216,1035927981128999046),(222,1071984816164249742),(228,8781492448434943303822),(230,58830449418317),(232,15772401679),(234,10994520702001000833034),(235,1103511113872875695),(236,14905446625006609326090),(238,70730388533078430749868174),(242,56630755123222),(247,837765199746654346),(248,1053937981860438154),(250,1053944579064422538),(253,247606446115881703097323814922),(257,792729752825872427),(259,864791194483269686),(261,1035913683047768086),(263,74055451198996002899206298),(265,2434136767347830231678982132613144),(267,1071985917487882413),(268,6510313549),(283,16617317561419301641822431885672923142),(285,563013182521401386),(287,12215058479),(291,71939757254709658328088714),(301,544998784011919447),(303,9150625516330419552422),(313,11289668611578937106450),(314,47832447180817),(318,1139532765072941213),(320,581900129672843494267743715462),(323,134156727574675),(324,837769598330101906),(325,106114617385105),(326,1089971177462849682),(328,68917073752787108832157841),(330,1116978477884399644),(331,112434676557185976996888658),(336,123709823795354),(347,4697759758),(350,100065222246415),(351,8412557565311350792346),(352,15636758545),(368,102816082534539),(370,170160127129874602330914981552477884923922),(373,517946396431958042),(379,7158178974346683564166),(385,563013732276854829),(394,12215238808),(410,139104597401773),(411,1135036313881764015),(412,1139534413333717165),(424,15436677319),(425,1040455773703159951),(426,123157516845110),(430,59378997141551),(431,139104932937909),(432,73450914551760238665105602),(433,1071983720075436198),(434,497712046973484638866670493838),(437,1026926829993549984),(441,126458870759520),(444,128656552321162),(446,8966158051953823932563),(450,8634112156672665083962),(451,6510190640),(454,122059885224090),(456,76473745659151227903459503),(459,435806883542358030672054009992),(460,133056813580493),(461,3691102215),(467,3948067150367910387726),(476,15704358979),(477,1117015865373171770),(479,1000285777286429109445917474850),(481,136123914217843328727649065152279419633670),(485,2332724718724998253256490438705158),(486,1522263958689046546),(487,1522279351851835410),(490,8929278096044354322570),(496,6510166030),(497,130304208887976),(498,71939720181063231424790694),(499,56630687907854),(500,8597196170325365694617),(501,9150625516330956480680),(502,1058442681200550027),(504,1121530462131069129),(522,56630687440910),(525,9298023790046486437952),(526,9150593965844059193433),(527,824242854582894678),(529,819738702783143991),(530,9187505488733100589209),(532,1139547611231699154),(534,562985691509047338),(535,999910178286215256),(536,76171108344353298612043910),(539,139104530284725),(557,15089828501748160110606),(565,1026942224498704541),(567,262473514573404318147650568258),(569,139104530211029),(570,1008908579233275962),(571,136351925371000),(574,1139532215182966941),(575,139101979648157),(579,8486511163792654278743),(583,128657760149651),(584,1058470170803527855),(585,486447588393173007),(586,8634112177563386011744),(589,9335169523761758757043),(593,5608458770086332391440),(596,1040455772025577647),(597,194621209362531),(598,194621209395299),(600,15705358563),(601,16242229475),(602,16242262243),(613,8191047976401876213782),(617,66527366266918),(619,75264598429080764441837767),(620,16376553667),(624,1135035763991093344),(631,544992186337779753),(634,53199119357155448965939336),(636,819738700904022040),(637,623992812678263218750029684878),(640,1094503917571063974),(645,14563418204),(646,16617317561422626556905373725637033990),(647,9335174031210683621558),(649,837753100084912186),(650,1135040162440355928),(653,8781708649256550039720),(657,8375646064413279936594),(661,111608819703906),(662,810742502202146831),(663,8264961083723387428902),(664,1116994970558857281),(665,74961702850853658038632600),(666,616563056637872153013479776401),(669,1117019166458413152),(670,130307833036972),(671,8929174493463661822102),(676,999883786181910542),(678,15033565265),(679,66526963761217),(681,66527702081584),(682,12482699290),(695,9003105606937009897652),(702,139104932823221),(703,1013431975908974737),(706,15369502767),(707,13724936103172250435636),(710,262473514905463728072156577862),(711,1139532765609566362),(714,123314123386403915710349341),(716,136902151159834),(718,8966144546653305307290),(720,1135043461982617780),(728,1121518915312607371),(731,8523413677836462317741),(732,9298275991628773335127),(734,56630755123225),(735,15089887047994768236578),(737,8265145753304180457519),(738,14351864157160289263626),(747,14351864145614343323654),(748,2535548808413768866215935795871778),(749,14499438098204019736582),(750,163425615864559321056148537350),(751,14315123789751604543522),(752,1062978719843836079),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(758,15772401710),(759,517973337956999210),(760,14499591230488700059682),(762,463924643527843887),(763,1139547059998621724),(764,5050884559977448767558421291729041),(765,1099011914909606109),(766,73449143448125039587704966),(768,1121529913046376658),(770,8117346601489736605841),(772,7084373977605552152640),(773,3350827),(776,98967590600790),(777,133605830877331),(778,3350835),(779,128656887865482),(780,1089993169171865739),(781,123708011577489),(784,517972787932512298),(785,139104933011692),(786,15052993570294320398402),(787,14942313105852063088706),(788,9150620994032718315568),(789,105562780327978),(792,1035930179346825318),(794,4362461226),(795,307039356319737415769300418588),(797,1071953480082612263),(798,1053941280395296874),(799,16040878255),(802,129207784300683),(803,1058448728514674830),(804,8634112154473641828406),(806,950361788171845811),(809,15089733908563463725062),(810,73148646198845036336513074),(814,68726658236513),(815,139104530170037),(819,74962366992199753001402566),(820,139104932765890),(823,810742502202146832),(831,810742502202212376),(841,125906296438807),(843,7248289809),(848,1094503917638443174),(863,111607343226967),(866,6715272444251168497711),(868,837749804301860922),(870,864771402066083904),(871,4362559517),(873,14315123807345938333762),(875,1008886590141939808),(878,2454431560583041301546289728946210),(880,129205167038618),(882,1008908581582536800),(884,1040428282691068039),(886,1135006073687965820),(887,616563056637872149712663191697),(888,1135030259722166361),(891,6980116528),(893,819738700904022030),(894,837768498281513018),(895,102816082509963),(896,1058448728716075162),(897,1094503917571096746),(899,563008783467946013),(900,1026926829456531591),(905,626472924476840515309997293762),(915,6715263427703984365622),(917,136354475212888),(956,56630687973431),(970,9298276032316072419424),(988,1008901983707070513),(989,105564794388529),(990,6510166086),(992,34457595889759070368227357),(993,8120967255),(994,1117019166458323040),(995,9150621011629736509529),(996,102816283287577),(997,532497),(998,1094503917638443206),(999,66528238952536),(1000,5030607101830246859565237563162740),(1004,1071952929722081295),(1005,133603213631658),(1006,532527),(1008,66526963753040),(1009,1117015865373098042),(1010,8965991420966902775942),(1011,68723839295536),(1012,810742502201417778),(1013,563016481123033141),(1014,1062978719843737770),(1015,8121016408),(1016,3691192334),(1017,2028481147634597968372238003585034),(1018,139104596893867),(1019,8389140539),(1020,725165861937872960),(1021,995401079087431744),(1023,1139516821147582617),(1024,1139513522142937256),(1025,2176963522319282823190),(1026,1139534413736288416),(1027,133603750527158),(1028,67103500249627421611810866),(1031,1135043456009175137),(1032,8781690611216795689130),(1033,2072805),(1034,14899970243),(1035,16980418780),(1036,106114617548960),(1037,1040432131183337622),(1038,1139536064882999490),(1039,1117015865104736310),(1040,869297543963680892),(1041,16309330098),(1042,8781708627814328426662),(1043,1139547611231699122),(1045,1139547611231748312),(1046,1044962120432017583),(1047,1040432130981970062),(1048,1135009371148263485),(1049,85771570872335),(1050,8486340029205837258813),(1052,1008906382290452530),(1053,130857387450534),(1054,15089733922307694616582),(1055,869290946961055897),(1056,15369650290),(1057,1008906378532282394),(1058,1035930179346415643),(1059,544998784011919398),(1060,1094503917571096749),(1062,136351657074840),(1063,589330491578065396123341004968),(1064,12550840474),(1065,9866182799),(1066,12012937241),(1068,11207893047),(1069,131407344877615),(1070,481917598876090382),(1071,563016481592983602),(1072,1058442131310518411),(1073,463901001343385614),(1074,8780897904556331155471),(1075,8264979077780931534899),(1076,16980344949),(1077,138548129792015),(1078,3691397145),(1079,139102986346675),(1081,139096341880920),(1083,139103321399399),(1084,8412557571358731739286),(1085,14899765402),(1086,16442663000),(1087,8412728714191080497306),(1088,1089973926376145066),(1089,563016481056235612),(1090,68726658039856),(1091,133603213615274),(1092,7084252354570109820987),(1093,8121122919),(1095,9187505493132019597506),(1097,7084387452663326171179),(1098,1026944424931295426),(1099,1004398935513636999),(1100,8634112159971199967296),(1103,163425616307353245215308726278),(1104,2028404386284037923462673126735878),(1105,9298280542513307254996),(1106,8302034751047320739985),(1108,1135009371148746766),(1109,1094477526070542490),(1110,1013431976714641568),(1112,6510280721),(1113,133603213631642),(1114,16040943662),(1115,1022423230030520473),(1116,4362412049),(1117,1269782),(1118,5838684185),(1119,1094498968359362743),(1121,68727597850712),(1122,1099011915513651410),(1123,8389140509),(1124,702645110592208913),(1125,1013431976446304413),(1126,34760565358550211042435099),(1127,68726658187338),(1128,138555110088899),(1129,8412728726838417309849),(1131,213009),(1132,3959660566),(1133,129205167054875),(1134,385050),(1135,2028404388097574195309809747845126),(1137,59380540907593),(1138,794716),(1139,1171478),(1140,7248609377),(1141,1008889885857603610),(1142,8120967241),(1143,1139547611231781084),(1144,180241),(1145,134698295418968),(1146,48384350666807),(1147,66527366496326),(1148,5838921754),(1149,10402586679),(1150,794712),(1151,819754099772031030),(1152,5838921775),(1153,1008906382290452506),(1154,8191345224424454766619),(1155,14831853648),(1156,68725987016733),(1157,1035927976699158551),(1158,106114617417873),(1159,32040223987483365243158598),(1160,56630755123255),(1161,1035927975759634514),(1162,12550619187),(1164,8486322008206566809616),(1166,5838921742),(1167,15053106169082507100226),(1168,56630755123282),(1169,8486367065094702358570),(1170,1010196854862999930253693624386),(1171,1810529),(1172,1076463127024058511),(1173,1121529913046130869),(1174,14026637416),(1175,15772475614),(1176,1071984270166999240),(1177,5838921778),(1179,8929061901822569136274),(1180,12550750365),(1181,56630687957039),(1182,8966144543353965183130),(1183,7158178969948368552070),(1184,68917073752787658587971729),(1185,56631359103050),(1186,8781523980229539086401),(1187,16980385909),(1188,63227757641747),(1189,8781474434036165386382),(1190,1134990677303369817),(1191,1121529911972421813),(1193,15503966230),(1194,68726658236496),(1196,8965982413765969707062),(1197,123617277192009961460531234),(1198,1269807),(1199,100065222377526),(1201,68725986951245),(1202,1134992874514653270),(1203,8121000024),(1204,1013431975707648145),(1206,990879889488969755),(1207,12507189738243388162054),(1208,284758249370278387237243076642),(1209,129205167055002),(1210,139104933011676),(1211,1777761),(1213,66526292623385),(1214,8389140533),(1215,5838921745),(1216,122059884806241),(1217,9298276039463032750258),(1218,9298194926832661831741),(1219,1139534415615557660),(1220,122607359049743),(1221,1745010705),(1222,116004383023126),(1223,100065222516762),(1224,106114483224721),(1225,9150625516333640835241),(1226,133603213394067),(1227,1121529913046163637),(1228,56630687957006),(1229,123709823844512),(1230,702645111263797276),(1232,1089993170380030154),(1233,563016481593196636),(1235,623996742166823858302160109778),(1236,139103993299117),(1237,1139531660124676121),(1238,73449327933570825383837710),(1239,139102985855064),(1240,8781474434036232544391),(1241,6241755206),(1242,123615616849935886723506194),(1243,12470512452569527910470),(1244,12550750355),(1245,1071986469458231435),(1246,8929061901823173140615),(1247,1026919682631098536),(1250,79724190687278),(1251,282272998751415932072799461382),(1252,20605488368702659740253697723727413314),(1253,58830449516621),(1254,563016481593188444),(1255,15089733908562725429254),(1256,11677655095),(1257,1058466872805515403),(1258,12550815901),(1259,247605539200129040543652315146),(1260,66526963794007),(1262,119305401213043),(1263,1103514961828012178),(1264,8966135548799832473746),(1265,68723839295505),(1266,6567734513308464062525),(1267,71938244391981243870298246),(1268,71939609680754869359984774),(1269,138554371711148),(1271,63225878470694),(1272,122058878435484),(1273,130845172359183),(1274,8486511180284925698087),(1275,9150657044280012824711),(1277,71939498793112749145948328),(1278,139104597303507),(1281,71938244446040934288015515),(1282,6979715089),(1283,385046),(1285,463901001410535438),(1288,1171482),(1290,8781523980229606236330),(1291,8781523980229606236333),(1292,68726657777681),(1293,1139547061408858292),(1294,864790096045736000),(1295,824256600088977543),(1296,1071983720075149446),(1298,126456722677824),(1301,130853629149353),(1302,1053964372689502346),(1303,9335151482422194176171),(1304,139104597393580),(1305,75264413948116581597175980),(1306,130307833036971),(1309,1139539913509036205),(1310,102816082665626),(1311,15772401839),(1314,9003105614084372316335),(1315,126456052375686),(1316,1425430),(1318,102815948431382),(1319,1089973926375932050),(1320,1089973926376087722),(1322,139100771754159),(1324,1071985916481233065),(1328,6494042137350181625991),(1329,8412728724089973784721),(1330,66528238903383),(1331,1067475718978773158),(1332,6912925713),(1333,1071985366658310313),(1335,486447590205251631),(1336,999920077649698973),(1337,517972787932479526),(1339,9150404799260976144438),(1340,74959009283906837427200087),(1342,1117015863091470423),(1344,134704335896755),(1346,170157800778008366903696169689291595825158),(1347,136354475475033),(1350,15089999657227778326562),(1352,819734303528910902),(1353,15503966383),(1355,102815948292142),(1357,702640713217220636),(1360,19949415999091713996111887),(1361,1135033558256771143),(1363,1135043460975263849),(1365,14462490573459618586630),(1366,105562780606528),(1372,481917599077490714),(1373,15503990959),(1374,123709823729818),(1376,9298276039463032807607),(1379,1135043461781430389),(1381,124806650757288),(1382,8412557571359201657000),(1383,1026919682631073959),(1385,1116992773347287094),(1386,1058452577610760367),(1387,123615100178949695544115210),(1388,999920077112828061),(1389,8670811983992216232071),(1391,9335169528711037665452),(1392,1139539913307725997),(1393,1058470170803429546),(1394,9335169527061232910513),(1396,122059884806219),(1397,56631426211878),(1399,63225878470678),(1400,12013199415),(1402,102816082665619),(1403,8781492448434943303819),(1404,9298023770806375309376),(1406,47832715681821),(1407,10200997911),(1408,8633913996085943459883),(1409,1008905284121591904),(1410,589330187723269991831885373575),(1411,102264782405655),(1412,12215058455),(1413,95660733153294),(1414,1035926881885814886),(1415,517970585956311087),(1416,3948067134974747607087),(1418,130305751867434),(1419,1121521663084945561),(1420,4966629423),(1421,56630687907887),(1422,5838921766),(1423,32439284244505),(1424,1139544311555645621),(1426,2029367053930761338907),(1427,53332153016342),(1428,122601989398551),(1429,864776894657552398),(1431,16711983320),(1433,106114617442449),(1434,123708011569297),(1436,1099011913835569335),(1437,1117027412326547608),(1438,12215058458),(1439,8744797145060078903469),(1442,68727597850727),(1444,68726658179120),(1445,123315045737123898500644930),(1446,133053457809578),(1447,102816485163155),(1448,10847144907794660253719),(1449,74962182506741865060286606),(1450,9335065933273478963345),(1451,102816284008587),(1456,139102986281131),(1457,517946396431925270),(1458,1008911882130784352),(1459,1425473),(1463,15772426415),(1464,6510272526),(1465,68726658187306),(1466,564568668182813981154997411985),(1467,68917073752772812697968785),(1469,6979854353),(1471,105562780344367),(1472,112434676557185976996626482),(1478,9150625516333640835238),(1479,20771215915288153484462606280588328994),(1481,8412728714191080497179),(1483,139096341880919),(1484,5369282607),(1485,1450049),(1486,8389402653),(1488,68916999835184433292689550),(1490,35738087776278),(1491,563016481593188412),(1492,4612231017211399774237),(1494,123314123386407213708361757),(1495,3959660558),(1497,819740898048262191),(1498,7181254691),(1501,6493974569610130817105),(1502,20771215915288153484462613428554760226),(1504,1117015865104801846),(1505,463924093771718670),(1506,10402054158),(1507,133603213615258),(1508,16980476061),(1510,9298276034515498328170),(1512,120959836307539),(1513,139104060432587),(1514,105559626350606),(1515,1026919682966642856),(1516,4243233079294842822703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575812 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xada019c2c10cc9 0x25641680358692 0x199437982350066 0xbe429802f0046) (w 0x199413081c10129 0xbc118882f040a 0x8c3798545034a 0x8c0df8608805f)) (q (w 0xbc03a86648067 0xb42d6402f8046 0x1a1c3a78741081e 0x206c06480330576) (w 0x94c12b8a1d04f6 0xbc00d80230de6 0xc442882d8805b 0x2dcc3a840338046))) (q (q (w 0xcc15d83e30c46 0x2c1be81c70e96 0x2884252881b01c6 0x17400d86cd050a) (w 0x15140d2873f045a 0x1bcc017802d0dd2 0x103c43e40338046 0xb14535874f1672)) (q (w 0x38c3a086870066 0x1b34142881b0172 0xbc016805d0dd2 0x6942a2800b0036) (w 0x41a005c0230de6 0xdb4466401b8a82 0x163c23883c70892 0xbe2808018805b)))) (q (q (q (w 0xb92019c1cf0bb1 0xcc136826504d6 0x9b448282ea812b 0x2d656f8a30812f) (w 0x1bc0118b091789 0x1c8443e8a308173 0x204c519886d14ee 0x8c012826309f2)) (q (w 0x1a456a80b905e2 0xbb402b88008173 0x15e40982bf0376 0x285402b80b90461) (w 0x262c33040b980d2 0x2c2427c808910da 0x3fc02d82630fca 0x94114892905de))) (q (q (w 0x14f419d835080b7 0x3ec0b885cd0072 0x2c8440082ed017a 0x2fe37d8024817b) (w 0x2fc066c9330579 0xd441b28023004a 0xbc413187e50072 0x208401180e9017a)) (q (w 0x20040e181bb0b6a 0x16c11581e71642 0x16d441088010376 0x151431f8b2115aa) (w 0x10e4214405b8046 0x15a42e540bd92ea 0x15d43e840bf8872 0x55409380bf0ada))))) (q (q (q (q (w 0xbcc17780bd109a 0x18fc02d81db15ea 0xc8c2da80230a8a 0x1a441080b880b7) (w 0x4ea02dc5b500b6 0x34c02b823100de 0x942da88210d16 0x3fc011805b0e22)) (q (w 0x28ac44380ea80af 0x215417840bd85de 0x208434580bd00ae 0x8c38888130b6a) (w 0x23ec49e405780b6 0x2f6011871102ee 0x151426c88f30ec1 0x2f4410805714f2))) (q (q (w 0x3c00984290eda 0x16c19980090662 0x204c2da8023004a 0x221c2c88a2e801f) (w 0x3c12a82511002 0xccc1978490801f 0x2d340f480b48027 0x15e00780230722)) (q (w 0x3c02b81db14a1 0x8c18a400f8046 0x286c1698057801e 0x8c528817d0412) (w 0x1fd42c4884c80b7 0x8c59e40bd8046 0x16c05e82f301fe 0x3940aa880481cb)))) (q (q (q (w 0x299447c872081cb 0x3fc2e485751086 0xc8c2ce82d3041a 0x39402d8813004a) (w 0x299442140e78046 0x3ee01180e5004a 0x98c53289330e29 0x9407d80ff05e2)) (q (w 0x210a07dc02301ca 0x113c17980ff13b2 0x3ec2ba85cb0fea 0x3ee01180e5004a) (w 0x3ec39082750ced 0x8c023802505a6 0x39e0738151001e 0x11a4389850b0b65))) (q (q (w 0x12c426c844f1026 0x2fc2148589066a 0x5dc0be82d712ea 0x39c05e82ef05e6) (w 0x3fc421802300b6 0x39407380bd05e6 0x16e011802500b6 0x2f63c3854d1275)) (q (w 0x15a05fc9f50a5d 0x2c6202bc05b0ffe 0xa8202dc325064e 0x15cc00c40e588ca) (w 0x1204232881481cf 0x186030801881f7 0xf1c252855d01cd 0x86c121891881fb)))))) (q (q (q (q (q (w 0xdc42844107843e 0x260c00c412783a6 0x1d445d3874a825f 0x35c4e7813e8277) (w 0x4f41d5812d01ba 0x1cf4365848b0912 0x20432941538e8a 0x12241d5812d135a)) (q (w 0x3fc08287250916 0x1d1439e86cb02a6 0x194c5938bac82a7 0x26da0aac0810272) (w 0x2c319812d144a 0x23e406b870d0bca 0x1ec0408155027a 0x1d1439e86cb010a))) (q (q (w 0x67e22b84530e82 0x247407f89590e49 0x15640cf813f175e 0x1d0435381530e82) (w 0x2b3a0a9c4810e86 0x67e5d0881905a2 0x1bc0c288030285 0x174c0e3822f045a)) (q (w 0x95c12981828287 0x21c02341c18ba6 0x7162e98810810f 0x1f220f9c4a9008d) (w 0x2312104c0190506 0x6b210fc9a70b26 0x9ec00c41ad895e 0x93e13f8018844b)))) (q (q (q (w 0x62130c5910031 0x15c400c42658ada 0x9e6257801884eb 0x12d213dc7e50031) (w 0x15ac00c427f8ab2 0xa362ac828c851f 0x6214cc5890031 0xf4c00c42bf87a2)) (q (w 0xb5e2b480188583 0x62141c2830031 0x15642594285850a 0xb962ac88a285b3) (w 0x62180c8bf0031 0x11cc00c430791de 0xc563e680188623 0x6219ac5591341))) (q (q (w 0x156449b433b8cce 0xd464cb8018867b 0x293a1b2c9950031 0xa1c00c437d8ab2) (w 0xe464138018850f 0x621c9ca450031 0x156456343959582 0xec63ed8018875b)) (q (w 0x2b921dec8d10031 0x253c00c43c18ab2 0xf4e4f0801887a3 0x621ebc9750031) (w 0x143c00c43ef9256 0x104e3818018881f 0x62210c56f0031 0x10dc00c444b9092))))) (q (q (q (q (w 0x114e2ac8514886f 0x6222ec8c50031 0x15641cc44698c26 0x11ce2ac853e8733) (w 0x6223cc5590c31 0x201c00c4497927a 0x61e2ac8186895f 0xf52259c8ab0031)) (q (w 0x15645a643d58ab2 0x13462ac8880896b 0x62214c4290031 0x15644ef44d99056) (w 0x3d607a801889d3 0x6227cc6a10031 0x17ec00c44fd9166 0x142e2ac86548a03))) (q (q (w 0x482287c5fd0031 0x208c00c41218ab2 0x135e26b80188a2b 0x6228cc55914a1) (w 0x197c00c452f8c02 0x14fe5e380188a73 0x622b3c8870031 0x15644de436186c2)) (q (w 0x6e00d80188ad3 0x6205ac5590169 0x54c00c40b98172 0x87e10f801882a7) (w 0x2c2a00cc1ad0031 0x250414841ad8f76 0x15663e28b7a8523 0x15ae1b2893f05e5)))) (q (q (q (w 0x1c322b6c54516a5 0x23f4396456f97b2 0x1d242b7874a8ae3 0x15ce1368ab88adf) (w 0xcd22c4c6cf0d45 0xd061a0837508da 0x1a0a2c5c5250d2d 0x17344d5839911a6)) (q (w 0x9438887190e42 0x25dc38a84650902 0x164e2158b088b23 0x17341cc88d31611) (w 0x120423287110e32 0xf2a2cdc9770e2a 0x136c1fd81870106 0x1c6c1a4834f0696))) (q (q (w 0x9fc0f285af07fa 0xe641a085c70e3a 0x166c2c8888f06f6 0x25dc38a848108ca) (w 0x1c4438c86c30e2e 0xa82041c0250802 0x118c1fd83c71176 0x100438c8711111e)) (q (w 0x242438a4341804a 0x1a8c20083410697 0xd2a1a7c0830e46 0x164c39186a30802) (w 0x1c821a5c083069e 0x20c391834b1186 0x23c433040838802 0x2c2424085350697))))))) (q (q (q (q (q (q (w 0x277439084270856 0xd3e04187110e32 0x26ba1a0cb090681 0xd04390847b0802) (w 0xd06041834f0e46 0x1c8c1a081490315 0x20c3888719069e 0x62e13182748107)) (q (w 0x9921a0c2790a01 0x5345ba4265878e 0x4cc1b08060869f 0x298c04187110e32) (w 0x2ddc569896906ce 0x12041a7814d0dde 0x127a030c7190e22 0x534240806108ce))) (q (q (w 0xd9e3fb872280c3 0x524584437b8e16 0x119c33088f1093a 0xe6604180610902) (w 0x136e233836d1579 0x1c4438c8b9311ad 0x27a280c0610cc2 0x18433085010292)) (q (w 0x27e233899a80c3 0x1742280c0ff17a1 0x76c04c4535930e 0x164618d87248133) (w 0xaa61558b510551 0x1d222c9c4f709b1 0x6b415b84cd030e 0x1bcc5bf855709ca)))) (q (q (q (w 0x62a0c3c665076e 0xa444af418b8aea 0x11ba0d6c7190e22 0x100c203848b1366) (w 0x943878717091a 0x6b2237c4ff0766 0x2c2423787150902 0xe740538550835b)) (q (w 0xc145d788dd00f6 0x1c5403086a3020a 0x1c3c361872311fa 0x11941f440a78e16) (w 0x103c19d83550902 0x2c2427f8719014e 0xc5427283f501ba 0xd24012834d0e36))) (q (q (w 0x6f40c140a7835a 0xa7c059828c835b 0x24c2059c2f10262 0x9fa0dec33f0986) (w 0x8c4116835303be 0xa7e0d289fb0ba6 0x2a182c4c10379 0x128c33543158b86)) (q (w 0x174c182829e8677 0x7a413f8352853f 0x8b62e9822d0462 0x3de19d87cb01ed) (w 0xc1641888890ea1 0xbfc17e85350f45 0xc6c26284c7067e 0x6040bd8a1d0e62))))) (q (q (q (q (w 0xde456c433b82fe 0x1acc2f082e108ce 0xc6c120830f008e 0x12042628343063e) (w 0xcec02f86ed143a 0x5fc0bd81810982 0x12042338a7080bf 0x1c6457885148483)) (q (w 0x13042a0803685c3 0x210219dc4c302f6 0xcfe0c085150c9a 0x205a1a1c4090a9d) (w 0xd4e02f8785124e 0xd4c37687f71439 0x6040bd817f0e62 0x92c546892486f3))) (q (q (w 0x2d2447e88e50cba 0x28743ad86d9096e 0x1e140bf818102f6 0x1e5c1a986ed00be) (w 0x5ec26284c10bc2 0x17e1bc817f0302 0x17e02f8585008d 0x17a1a9c8f70f3d)) (q (w 0x1fa438c437985a6 0x17c4ea82630046 0x1acc0c0817f02f6 0x204c37688e508b2) (w 0xfa60c0817f02f6 0x1fac2788303171d 0x12dc3cf83ad1106 0x2d240dc875b0db2)))) (q (q (q (w 0xfa419f873111d2 0x1bb4293805f0046 0x6040bf817b1026 0xde43498aee8607) (w 0xcfc39887190606 0xc0e02f802307d2 0x13721bcc977165d 0x27bc3c981850a82)) (q (w 0xde43cf83ad1116 0x1cc419f83030f2e 0x1c6426184c107d2 0xc0e409805f0046) (w 0x14841b68b1b0eed 0x218c0e384c50982 0x5ec042833b161a 0x1c64023818102fe))) (q (q (w 0x1dda19dc05f0046 0x11c0428719074e 0xcec3cb805f0046 0x90c30d866e8677) (w 0x2140c2821d046a 0x1e14023818102fe 0xcfe0bd805f0606 0x128420088f50eed)) (q (w 0xadc1d4866f02ae 0xcfc26f83491732 0xcec3c980370ba6 0x21438c84c30982) (w 0x11c0c0817f02f6 0x17c01183030f0a 0xade0ab852c806f 0xdc26085450379)))))) (q (q (q (q (q (w 0x128420088f4806f 0x1c6420a866f02ae 0x2c344cc83a9069a 0x6040bf8611006e) (w 0x8c181878502f6 0x12043c241bd80be 0x8c170433b8606 0x6040bf861100be)) (q (w 0x60415b42e182f6 0x1e1402f817f02f6 0xade19d81bd0606 0x6040bd817f0a59) (w 0xd4a0dec33b037a 0xffc200855d0342 0x6f406f88f51266 0xd3419d82b705c2))) (q (q (w 0x1e143088037161a 0x17c01187190606 0x5ec0bf83450eba 0x119c40a40378302) (w 0x3ec081405f823a 0x534058411d806e 0x5ee240857e8163 0x1eda0bfc7dd0e49)) (q (w 0x1f843a741818de2 0x20c439241a18e86 0x21bc14441bd860a 0x16b42bb8180856f) (w 0xdc1a342e18b52 0xc1601b881c8607 0x4219dc037111d 0xdc0064011806e)))) (q (q (q (w 0x1e01b8006801b 0x109219fc03708d5 0xdc0754345806e 0xd1e01b8a6281d7) (w 0x2b321a9c03713f5 0xdc4df4379806e 0x40601b8100874f 0x22521d6c037092d)) (q (w 0xdc58b43e9806e 0x60e01b8182881f 0xdaa20ac0371465 0xdc081436b806e) (w 0x109601b8bd68207 0x2b3a021c0370085 0xdc43f446b806e 0x48601b812088df))) (q (q (w 0x21e224bc0370e11 0xdc37744a3806e 0xd8601b8360896f 0x13ea09bc037026d) (w 0xdc2fc44c1806e 0xa4601b82908987 0x67a0e0c0370381 0xdc10f419f806e)) (q (w 0xd3e01b834e843f 0x221201bc0370359 0x6b611a82590a9a 0xb44262c8191605) (w 0x295443344c78596 0x13360118715086e 0x230c445825f0f8d 0x8ca12fc27f0aee))))) (q (q (q (q (w 0x15b43c344dd91ce 0x1e3411a82210aa6 0x71c28284a50646 0x138412f839309ba) (w 0xab40c284cd0f1e 0xa7434780cf1072 0x1c543ac82c90546 0x131c3c680230f12)) (q (w 0x6fc1914221898a 0x2d405c42218442 0x240a05cc4150ffe 0x5c24b8839138e) (w 0x28540e3893f0a0e 0x15d42c18577050e 0x2e43c784e11116 0x1d5c3ac84150f1a))) (q (q (w 0x8c3c382db0f12 0x26205cc2210642 0x8c19080b902ee 0x24342a640998442) (w 0xc4c0ff86af110a 0x180c154826702de 0x1d5c36a837f0c4e 0x1c5426482110f06)) (q (w 0x71c25a40b98046 0xf7427980b90a0e 0x2e9c46185a906b6 0x2e601185771346) (w 0x10c347806f0fe1 0x1c5405c878d05a6 0x1e3c04c87890046 0x674581404389c2)))) (q (q (q (w 0x3fc037853f0462 0x1a401288f9123a 0x1c5404c87590086 0x1e3c3c481ad0046) (w 0x52c0ae400f801e 0x37c09e81050d5e 0x1cb40118715004a 0x3e110800f0087)) (q (w 0x28b41e389150ac9 0x10c2e986ff092a 0xf3c00785450442 0x20407f80010c5e) (w 0x4f41ec80ad00f6 0xd340f283ff0282 0x15143c3802501be 0x1b540118715001e))) (q (q (w 0x25bc1e7400f8eae 0x7941ff83d9015a 0x4f40258081069a 0x37c03b40438282) (w 0xb7c49940998ea6 0x1bd2056c31b117a 0xc943de405b80b6 0x2a4c02d40b9864e)) (q (w 0xc9447b41ad8902 0x14941dc42218656 0x233c3b78465060e 0x1dac3b1832b064e) (w 0x28fc0d6875f0442 0x1d5a02dc05b0902 0x16e02d80b98172 0x16c194832b0ac9)))))))) (q (q (q (q (q (q (q (w 0xc7c3ec814080b7 0x2e60d680b88443 0x61415a80c900ed 0x1d7c02d826309aa) (w 0x1c3c19583250172 0x4640b3405b8132 0x68c32280130502 0x1e3c02b874280ef)) (q (w 0x2e616381228133 0x48e15d82c5074d 0x54a0d6c54113d1 0xda12fc1bd0636) (w 0x8c410284f90032 0x2b5a01bc5d30466 0x1422102c05b0196 0x1a133c4ff1132))) (q (q (w 0x94c5304281858a 0x12440d382d8850f 0x150c009864713ce 0xa76437828c834f) (w 0x2962151c177109d 0x174c41242a98ba6 0x1e3c4f1872c8627 0x169a190c7430cd6)) (q (w 0xc8e27684cf06b2 0x1172140c2bb0501 0x1ef210fc21f04c2 0x85c1b6831f144a) (w 0x85e2e982a3046a 0x1c343a480df0085 0x13d2192c05b0d96 0x21140d881450052)))) (q (q (q (w 0x19c451e81c103ba 0x10c478806f01fe 0x9406f8141027a 0x5dc16684830056) (w 0x2bac36d402980b6 0x25120d8c15f02ca 0x174c1bd832783b6 0x940d880290e22)) (q (w 0x85c19284830056 0xa601284830056 0xa41eb84330851 0x120c01582170962) (w 0x10c16a8b0c8053 0x16c0d882cd01be 0xc9616a88fe842f 0xa41668025042e))) (q (q (w 0x85e24086e48053 0x23f4204807316e1 0x20ca194c2170152 0xaf2195c86b08b2) (w 0x4145d788f9058e 0xdee54d83b50cc6 0x4fc08587f30919 0x115435886a50d3e)) (q (w 0x122c19588a908b2 0xca410b80a906f6 0x17a401d432980b6 0x24c04885db036e) (w 0xe24052810b01ba 0x18dc03a88d711e2 0x1ac4352869f0cb2 0x122c19485b501da))))) (q (q (q (q (w 0x85c2468403080e 0x143201dc05b0152 0x35c03d865b0cda 0x23645d788d701ba) (w 0x116a048c05b020a 0x198c363812d00ea 0x115c02d80910e5e 0x2a4246848b0076)) (q (w 0xee10b83b3042e 0x1d44788baf160d 0x24601d80a91192 0x195c33180ef0cb1) (w 0x246054803b0122 0x8d40e38989175d 0xbf4082831d05d2 0x3b648580248127))) (q (q (w 0xbcc0e4894b074d 0x174c0378085008e 0x85e46d88f8836f 0x1232148c4810521) (w 0x122a18ec3fd073a 0x6541d5834d1366 0x178c2f28603025a 0x5040858081063a)) (q (w 0x65602d8a07027a 0x2079c0f30635 0x16c2f1400180b6 0xcae02d85e48653) (w 0x18da1bdc05b1391 0x16c369438980b6 0xee602d86248727 0x176a1ecc05b0bad)))) (q (q (q (w 0x16c4da443380b6 0x117602d897088af 0x227a262c05b1079 0x16c36e44c780b6) (w 0x135602d8652899b 0x171226ec05b1695 0x16c45044df80b6 0x13c602d8bac89db)) (q (w 0x116a279c05b0bb9 0x16c550445b80b6 0x13e602d8a8489eb 0x1921e1c05b0785) (w 0x16c051406580b6 0x84e02d82128147 0x56a096c05b0259 0x16c3e0415b80b6))) (q (q (w 0x143602d891e89f7 0x237a28ac05b0b29 0x16c04a452180b6 0x14b602d8bbc812b) (w 0x12211bc05b046d 0x16c0aa404980b6 0xce02d803282ab 0x11a021c05b0085)) (q (w 0x62c155405b8ad6 0xb6c054418b8b56 0x153e2408b548a6b 0xc522aec4811159) (w 0x150c09243158046 0x436011810c824b 0xf92151c5430545 0x15144fb456b960a)))))) (q (q (q (q (q (w 0x1c8c4f186608aff 0x1cd22c1c70d0e16 0x16163d8874b0fee 0x26cc20384030711) (w 0x23f22cac48b091a 0x9141e1459b929a 0xb4c5d287508b3b 0x1e0439180df0e76)) (q (w 0x167c4a6831c8b3f 0x1c8c06f878f0282 0x166a18ec4810f02 0xbca2cfc78f0056) (w 0x1bc43581c9081e 0x174c09e814101fe 0x167c2cd878101be 0x120418e878f0e46))) (q (q (w 0xc74163859a863b 0x23f218ec4810f1e 0x12043c7831d0302 0x7f60fe84c6863b) (w 0x115c2cdc9b30259 0xaac2ad83fa8b3f 0x19922adc0d30b56 0x19e22d2c74914d2)) (q (w 0x252427a45a78fee 0x15d413245af869a 0x1d2a132c7cf1242 0x2b2c28d45c39126) (w 0x171e25781688b8b 0xabc2e4c0df0151 0x138c0c286c904da 0x5b42a28169065a)))) (q (q (q (w 0x138c0d681f489c7 0x5a4196816d054a 0x7d42a08246835b 0x5b40d687110952) (w 0x6b60b4832f065a 0x12a40fa844b03dd 0xcb40b681ad0b8e 0x8c20b4c169065e)) (q (w 0x6b60118259148e 0x17e240805f10f5 0x7be40a847113e1 0x122a0f5c1eb1375) (w 0x7d61d583a306fe 0x91e1368865063d 0x4ba14ac2950d79 0x1092097c16d02d6))) (q (q (w 0x5ae1188233037e 0x4ba0dfc22b008d 0x23e43bd417582ea 0x24ca115c0230e3a) (w 0x1c7439a823384da 0x12321bfc77b0046 0x137409683fd06ae 0xb4c3d743a388aa)) (q (w 0x1224212c77b0812 0x1adc0a380b28897 0x3fc225844f08b2 0xdfc02b87b10456) (w 0x20fc31e40b38046 0x4c40628a49059e 0x8c38e877b01be 0x113c22c86b7028e))))) (q (q (q (q (w 0x1c743bd80df1176 0x274438e40c58046 0x18f21bfc77b0046 0x51c1bf8819059e) (w 0x3143d880b30a72 0x41411540b3889e 0x15c39a80b30d6e 0x109424480c50f62)) (q (w 0x2cc24180f88167 0x31604084c48167 0x23f207cc0690829 0x8453940b38166) (w 0x1442844021803e 0x2e943964147809e 0x1a3a115c7430e2a 0x122c347437f8766))) (q (q (w 0x262220ac37f089e 0x7d42e68235146a 0x19ec1c4847f070e 0xfd422b43878d22) (w 0x55409e442581ae 0xe1c278842508b6 0xdfc20a848b1352 0x101c201867d0d22)) (q (w 0x556346868f129a 0x11c03781bb02d5 0x6ee2e98a070282 0x55433f82c51612) (w 0x1a3c4a68a870b2e 0xdfe49385ca82ab 0x556347894d02aa 0x1a1a1c3c5b10331)))) (q (q (q (w 0x1a0a20ac0230fee 0x1a3a211c4150846 0x76c023444b91ca 0x1094526893888ab) (w 0x116426e84850cf6 0xaec162867f0896 0x108c289867d0d22 0x2a1c346840702aa)) (q (w 0x6ec33f445b8d1e 0x3fc0238a3d10a2 0x1a0c58488f9140e 0x1a3c211851308b6) (w 0x552211c1550d1a 0xee220ac685082a 0x20426284dd0432 0x1054584813d0282))) (q (q (w 0x100c33e86910d0a 0x554346868f080e 0x45c463899c8433 0x8c343828305e2) (w 0x86421181550d1e 0xf4421f8850882b 0x45c1d68a4887a3 0x267422c844a88b7)) (q (w 0x86420a8b0908b6 0x6ec34781550846 0x86420a8b0907a2 0x920aac423150e) (w 0x285c02342198576 0x1734292820d06ba 0x25341d9848b089e 0x8c3a087550ba6))))))) (q (q (q (q (q (q (w 0x2a416282190c22 0x2a1c0aa840b004a 0x46408d817286bb 0x13e21c3c38705e2) (w 0x281c04288dd0196 0x121449c81db008e 0xe1c00b88e512ca 0xb14308835d0b6a)) (q (w 0x1d5436887750432 0x102c20c80250152 0x262200bc155150e 0x11c458181c116c2) (w 0xc72065c06f0576 0x11c0ae80cb0fee 0x24c0a08a070d5e 0x8c3a18a870e5a))) (q (q (w 0x32e3b9815501a2 0x50407b80ff036d 0x5540688023027a 0x2a1c3b980cb0576) (w 0x2bbc39640f7802e 0x2c0a0dbc77301a6 0x3fc51e81c190a2 0x6dc50388eb008e)) (q (w 0x55407b871501a6 0x6ea069c0170ee6 0x1dcc069817901a2 0xc12069c155002e) (w 0x3de1eb84d909ee 0x67a065c0170195 0x2b43a182cb0296 0x1d402386af0cd6)))) (q (q (q (w 0x504503810500de 0x1cb43b980d111d6 0xaec0dd80ca815b 0x34454380ad0e2a) (w 0x2b600b877302aa 0x4f450380ff152d 0x1dcc0aa80d11606 0x34c05683d1002e)) (q (w 0x2b41e881bb150e 0x34c0aa8a8701a2 0x5e24080170ee6 0x17d4157826301f9) (w 0x21cc3c040ad831a 0x32e3bf87731186 0x1b52069c08f0f19 0x230c051831d10e6))) (q (q (w 0xc5451240fd92ce 0xff4069804b01fa 0x8c06888bd0282 0x1c52065c0170196) (w 0x2c24069855b011e 0x32e00b80cb004a 0x1caa069c0430f51 0x9e45c640fd802e)) (q (w 0x45c4f2831a82ab 0x21cc18e89090d5a 0x32c0548283002e 0x5e607e80230e82) (w 0x12242d585bb0635 0x6ee2de8748833f 0x5c0cf88730639 0x67c18a81ba833f))))) (q (q (q (q (w 0x8c00b80fd02f2 0x7fc040852081fb 0xc6c0a0813d0372 0x1aba0bcc5ad063e) (w 0x5e4396419f88e2 0x32c00b80d10412 0x1e343b987830daa 0x3f601180fd0e86)) (q (w 0x23a0bcc98d0315 0x62e5848025002e 0x5e43c641b981fa 0x5c58481b90e2a) (w 0x120407e80250196 0x3f600b88fc8197 0x32c24081b98d1e 0x6ee4f98b1c8197))) (q (q (w 0x7fe32b8a690d29 0x3f624080fd0ee5 0x1b543c180a30e85 0x4f40a0804b011e) (w 0x120400b80fd01a2 0x3f615f852e8147 0x8260f2808f0f0d 0x86611081850559)) (q (w 0x3e20c5c0230315 0x11c0db815d04b2 0x62c50387150eb2 0x8c58480cb0ba6) (w 0x62c05140f98146 0x49400c846a82bb 0x19ac0078113006e 0xd240378075008e)))) (q (q (q (w 0x1c5447a8141140e 0x94065801702ba 0x3e405180231612 0x9400b82088033) (w 0x28c00c80231612 0x2cc3c440178902 0x8c12882a28033 0x5e00b81b8806f)) (q (w 0x1ec09f805107cd 0x26cc1d789210796 0x794244848d01ba 0x120400b40a3869a) (w 0x2ce2e98220802f 0x1d040d28b9b0459 0x2ca065c0250152 0x148c1f540f9834a))) (q (q (w 0x3e406483f30586 0x44e00b802b062a 0x6742358b4f02cd 0x1bfc13f856d0afe) (w 0x91c1dd8217147a 0x174c204876d0e9e 0x3fc48e806f01be 0x32c089881f11f2)) (q (w 0xc7a092c0170056 0x24742e987430376 0x44c40f812502bb 0x44e00b802b0196) (w 0xb0c0358b9b053d 0xac18a80f90192 0x37c1aa40f9802e 0x1c52092c0f9011e)))))) (q (q (q (q (q (w 0x496092815d82ba 0xac065811301f2 0x2b8402a40cb802e 0x5c2e982cd0306) (w 0xb340c1411380de 0x50403780170ba6 0x59c5cd805482cf 0x5c16a81410ba6)) (q (w 0x13141d1831c80ab 0x1c9447280810226 0xb5402a86cb0e8a 0x940a0813d002e) (w 0x1a8c227860480ab 0x1c2c15e809311ca 0x4f407f8141002e 0x60c0ee8185163a))) (q (q (w 0x1bc00b85d3059a 0x5c16a80250282 0x2bbc392405580aa 0x60a02ac0550e1a) (w 0x154089c851147a 0x4f40a080ff00de 0x15600b82d50ba6 0x1b0c1d9859f11c9)) (q (w 0xfd406f80d70e2e 0x70202ac02500aa 0x3fc335872d0392 0x23e4478806f048e) (w 0x1d0c38a80df123a 0x9401585d300aa 0x5c06582d501f2 0x32e2e9811280ab)))) (q (q (q (w 0x15407c81250049 0x4f428083fa80ab 0x2a420f84a281f3 0xb0c37e4113802e) (w 0x44c0124125802e 0x26c404586468227 0x4940f480770946 0x191400b85d30572)) (q (w 0x1c2c4bf8662824b 0x1244220897282cf 0x49416c81670307 0x49616c86450226) (w 0xac092809d0fc5 0x2662092c2d9002e 0x14d43f087a900e6 0xdcc02a854d024a))) (q (q (w 0x1b1c051412580aa 0x1ccc39c84750e5e 0x62e06f8b6282cf 0x2da0dbc1670151) (w 0x1dc251844115b6 0x5c009809d0922 0x6dc39640778c8a 0xb6400b802b00ee)) (q (w 0xac0c1816680ef 0x1dc01282d9002e 0x1c5205bc055024a 0x9405b872d042e) (w 0x15400b802b00ee 0x26cc22e4077824a 0x2de47283b3069a 0x6c447e84090f52))))) (q (q (q (q (w 0x299c0ef87ec824b 0x134c16181850022 0x1e1c36b82b9069a 0x13fc2b481250f1a) (w 0x5c01582d90c8a 0x44092815c8023 0x15403b82db0a6a 0x25fc338401189fe)) (q (w 0xaf45e140778e36 0x19b40ca41678cc2 0x37c0c588f10312 0x4240d8807702ce) (w 0x91c48e4183931e 0x174c3a4871b1216 0x62e16380168313 0xecc20184070b19))) (q (q (w 0x15c44a1834d11ca 0x2da0cac7330e5e 0x15405481890362 0x62c05484ff032a) (w 0x1c520cac0550022 0x62c0ca872d0466 0x3aa0cac0110152 0x10d42be87010552)) (q (w 0x27424883370882 0x5c0158011032a 0x5a008c05505b2 0x3741ec41958586) (w 0x940c48732836f 0x2ca412381408313 0x3fc03780ca8373 0x28a065c13d0282)))) (q (q (q (w 0x37c38b80df0d86 0x32415980b28377 0x5c08984a316ae 0x1d543a083270152) (w 0xf2a059c5d30152 0xd3404083ff1366 0x1024373879d11ca 0x50409e804b080e)) (q (w 0x5c16387a88097 0x10942cd88e48227 0x1e741d983f50383 0x12e204804b0dce) (w 0x5c2048113058e 0xac05988fd00aa 0xb1c3c640b3802e 0x1e1c3b9801704b6))) (q (q (w 0x4402a80b30f12 0x44e0dd82088167 0x133c1ec84bb0725 0xdc44cc84a70102) (w 0xecc05b89b31292 0x6c4472834d1286 0x100c0eec4070377 0x1540c48113042f)) (q (w 0x1cb20c4c0b3004a 0x6243a187150372 0x32a0c4c0b30ba6 0x3b43d480cb85aa) (w 0x100c20381bb002e 0x62400b802b0812 0x23f402a80b3004a 0x5c06f80ca81db))))))))) (q (q (q (q (q (q (q (q (w 0xac12d878d0197 0x1e240c48025002e 0x1c5402a87870022 0x122008c0b301da) (w 0xd40c34049876e 0x8740c2831f0cca 0x4201ac04716fe 0x207c1aa40118902)) (q (w 0xee145803a80ab 0x2882059c011002e 0xb3c076c00708d6 0x174c164883f116e) (w 0x28440d34187802e 0x26e407f84410236 0x61c05981e905e6 0x76c25a41898022))) (q (q (w 0x5a0d3c0110046 0x3b20dcc0110592 0xb444c940ed8ba6 0x2cc0d381b901da) (w 0x624008827f030e 0x60a063c017018e 0x2c0c1a986fd04b2 0x2cc164883f059e)) (q (w 0x4401180250ba6 0x2ce00b802b018e 0x69c47f80cb0839 0x6e4011802511fa) (w 0xac16c8337001e 0x31c0598057002e 0x4400b82cf0022 0xae400b40118902)))) (q (q (q (w 0x31e59f85cc8167 0x10da0c1c4090fdd 0x4429c82610682 0x69e2e982188313) (w 0x11fc23e83450b25 0x6e6008801707ae 0x1d0c10cc7f70f1d 0x1a416983bc843b)) (q (w 0x15c00880170ba6 0x104c2bf816880d3 0x87c322843d0582 0x5c015801104f2) (w 0xc4142881a82d3 0x1740e286e902e6 0x20ec1f58acb04a6 0xc600885d3034a))) (q (q (w 0x11da02ecacb01d9 0x2a400881530686 0xf5c2368344838b 0x97c008801701ee) (w 0x5c0e282c7095e 0x6c1f2421f8022 0x5dc0ce8257112e 0x5c01580110ba6)) (q (w 0x4404981528037 0x24e10f86af0e5a 0x2a420a9c4710a71 0x10240474177903e) (w 0x37c48e8073043f 0xf920bbc0a902ee 0x16145a4823510b2 0xc7400b802b0ba6))))) (q (q (q (q (w 0x5a40c480a900aa 0x5c16680b302fa 0x1c5406f822a82d3 0x5a605480b302d2) (w 0x110421a820f0b41 0x16dc2108a3b0a3a 0x174c13c851b03be 0x17400b802b0022)) (q (w 0xac23880c682fb 0x278c33b40c7802e 0x31c18e87e10e72 0xac18a80310a9a) (w 0x5f402e80a9002e 0x1520c4c09302d2 0x8bc03780a9123a 0x11c42e683e3041a))) (q (q (w 0x83e00b802b0ba6 0x88639080731239 0x682115c3430a61 0x83c18e822b0766) (w 0x5a402e80a90312 0x6dc2ef41898126 0x92447881270212 0xc743f3897d11ae)) (q (w 0x16dc063866b094a 0x2a400b802b0062 0x1d0c3c4805d03ee 0x5f439687830daa) (w 0x5740c4809302d2 0x69a018c0a90312 0x31e00b802b01be 0x160c063897f0cc9)))) (q (q (q (w 0x62c25781b90152 0x5a402e80930022 0x1fdc38540c78062 0x1145dd41278e1a) (w 0x514227833f0916 0x1144b688f8808b 0x5140338253024e 0x5c01580a9018e)) (q (w 0x62c25781b9063a 0x5a402e80930022 0x87439640458062 0x62c25781b9008a) (w 0x440b4805d0062 0x440aa40318126 0x11600b802b033a 0x2a40ca817702b9))) (q (q (w 0xc416a80310036 0x27f413a401b802e 0xc6008822504c2 0x3ac2e2843d01cd) (w 0x17600885d31596 0x77c29b8bd30a3d 0xac2e9803100ba 0x23c433b4031802e)) (q (w 0x19a049c7e100cf 0xc2033c0f90812 0xc6a018c0170586 0xc412f40c7837a) (w 0x1cc1d240eb8022 0x24c24687e107ea 0x2a4190854d0127 0x44406040f98062)))))) (q (q (q (q (q (w 0x4bc160828501c6 0x1741298861007a 0x3ac07c81450166 0xc41de80170056) (w 0xc600b82c30022 0x4d2053c0df014d 0x11040d580590186 0x4400b80a700ce)) (q (w 0x16604880310152 0x10f41e985110b99 0x29c02c8067000a 0x26a402e80310152) (w 0x4404884710a72 0x19ac05388f080b3 0xc4054801100b2 0xac57082a280b3))) (q (q (w 0x2bf438a4067802e 0x2a40e2872d0d5e 0x1740a980918062 0x6c01880670022) (w 0x444061813080cf 0x5c40488471028a 0x19c12b889707da 0x12bc00b802b00b2)) (q (w 0x34a02cc0110062 0x44033c21f0dce 0x2a400880a70152 0x1312048c0310036) (w 0xab431982e90322 0x8d420283cf0286 0xc640bc83ff04d6 0xbfc053834d0556)))) (q (q (q (w 0x1cb43c3878d0e2a 0xc7404887430daa 0xac008803100b2 0xc600d80a9002e) (w 0xa400b40598316 0x16400d80310053 0x29c02140318022 0x16401886d50f0e)) (q (w 0xc600d80a90022 0x6c05487c30f51 0x1fdc367859480b3 0x10243ce874f0766) (w 0x164054834d0776 0x18ec269405991fa 0x514129803d02e6 0xae458185590cd6))) (q (q (w 0x1b3c1a686af0586 0x1d6439687870f1a 0xac2e980590e86 0x12c423480a9002e) (w 0xc6008801b0062 0xc4054805902b9 0xa201ec18b0063 0xc400d803d0022)) (q (w 0x1c5459480428053 0xf401486d50f0e 0x6e00d80a90022 0x143c180843f0965) (w 0x13f2014c01102da 0x2d5c50f80290232 0x5c01580110506 0x10240d3874e8053))))) (q (q (q (q (w 0x5c015808f103e 0xc600d8029004a 0x9401880df00a9 0x3b2018c01b0052) (w 0x9e4022809d01ea 0xf600b802b0022 0xa4012803102b9 0x32c01540318036)) (q (w 0x1160148025002e 0xc400d80290696 0x280c13d82f080b3 0x2bdc0e482530112) (w 0xac00885d303b6 0xb341924089802e 0x1c44044c089002e 0x6c02c80450052))) (q (q (w 0x109409640598062 0xed40fa848d0123 0x1b0c38b8661057a 0x37c388808901be) (w 0x6c014802500b2 0x11438a40598062 0x6c014803100b2 0xbcc21f82748037)) (q (w 0x7a4008824f03ae 0xaa014c0170056 0xc600d80170076 0x6c00b828b0055) (w 0xc402b85b9008b 0x9400b802b030e 0xea02cc01b0046 0x61c02c800f007a)))) (q (q (q (w 0xb4c00d80170056 0x244201dc01b002e 0xb3c58688ff083a 0x5c01582c9107e) (w 0x6c011803b004a 0x6c00b82d30062 0xa3c4f589d28063 0x1c04045864503d6)) (q (w 0x9541898a030336 0xa40f4805d0982 0x15c01d80110ba6 0x5c015801b00d2) (w 0x402014c031008a 0xa425880f5059e 0x1a401d8011077a 0xc402b80170056))) (q (q (w 0x4c01440118036 0xa601880170056 0x3c065816700ed 0xc402280110052) (w 0x9400b802b0076 0x46240801b0046 0x5e256832b0c85 0x5aa00dc9670f39)) (q (w 0x32403781a500d6 0x28fa014c13d027e 0x230c39d402b8022 0xbec1df40318e72) (w 0xee194831b1172 0x237402385450051 0xf6008892e8053 0x11ec2578347093d))))))) (q (q (q (q (q (q (w 0x258a022c0110622 0xac02340598756 0x1a600885d480bb 0x20426280590259) (w 0x1ae0a0808f027a 0x92c03d80810785 0x22618f8141048a 0x22e25d84bd11d1)) (q (w 0x27647e84090151 0x23b41dc84110a19 0x180c0cb40b380b2 0x58c21686ea8183) (w 0x445498b668187 0x38e0088a928197 0x7bc1de40eb808e 0x68405440ed8022))) (q (q (w 0x3d606587430766 0x3160a080c50279 0x31406d80d50655 0xca40da80c081f3) (w 0x42406e885d0436 0x2a40148a070216 0x1d2c00581cf010a 0x132406586cb0e4a)) (q (w 0x172a014c2a5007a 0x30600884650242 0x2a2080c2bd175d 0x1c34392826d1266) (w 0x1992090c0cb0052 0x2c7c46b8687023a 0x5340224127820a 0x1d448e80a8808b)))) (q (q (q (w 0x49c35380450cca 0x1552022c70d0e4a 0x49e39286a7020a 0x190c55e84ab0a55) (w 0x4be09e80c501fe 0x1d4409384670b92 0x1d2c3868121008a 0x132406586cb0e4a)) (q (w 0xa601480f5007a 0x3fc08285f70891 0xb435740458022 0x3d600880ff020a) (w 0x1ea437380b70151 0xdea090c4ff0f1a 0x2a2098c411082e 0x4c44724125824a))) (q (q (w 0x4c604583b311fa 0x49601484ff0249 0xdb41ff813907cd 0x11c42c78449078e) (w 0xd3407f81050d5e 0x56c2a841358022 0x15e42e785bf0a4a 0xc7c23885750af6)) (q (w 0x1e0c36a8b650a76 0x494090878709ce 0x12c05441218052 0xa404e87a90e56) (w 0x142411a82028097 0xe741cf80470aae 0x4fc0c2806f0fba 0x3d447b88470f8a))))) (q (q (q (q (w 0x1e24396878d0f0e 0xa4090804b092a 0x2765a287328097 0x1eda07ac7390e76) (w 0x1fdc27f87ab0262 0x1e54025802901ea 0x2ca07ac04b0052 0x73424540b38c2a)) (q (w 0xc342968411099a 0xc6c27780310b52 0x158405780b304e6 0x15dc2af897d0646) (w 0x1cd439d8733070a 0xc639786c70e72 0x2be3db8aa705c1 0x2ba059c8e309b9))) (q (q (w 0x12c01480310fee 0x864396403181ea 0x2cea018c04b0062 0x153c0a685cb0aba) (w 0x19dc35d810308f6 0x1ce43b687cb0d9e 0x7402683288097 0xb7409e813f0a12)) (q (w 0x193c5c0827105be 0xbe417d85e702de 0xc402587b6815f 0x19e4200834e8097) (w 0x48657f8aee81eb 0x392092c1030cb1 0x251c0c74143878e 0x17b20a2c0290062)))) (q (q (q (w 0x4920a9c0110fba 0x24b20aac6ab0f96 0x934092415d8a4a 0x52406041258d56) (w 0x133c0138aaa8183 0x92c42384a70be2 0x1a7c35884e70fba 0x4da0b1c8350d6e)) (q (w 0x4de3b08671029a 0x15d424c815d0ba1 0x139c3f7888b0802 0x58c23d87cb026e) (w 0xbec17c82fd0242 0x552090c011063e 0xc6c17e81210182 0x12c018814502a6))) (q (q (w 0x1f2c07a40c18052 0x443b881bd08a6 0xa402580310636 0x14a42a840318182) (w 0x2dbc023404b839a 0x14c43fb809c8183 0x1732018c0310052 0x1d0a04ec7510ff6)) (q (w 0xa43a4874f0262 0x289207ac03109fe 0x8c2090c0310052 0x1bc10a80470a86) (w 0x4c60c28235027e 0x414353817b1559 0xea409084d30262 0x139c39285530aa2)))))) (q (q (q (q (q (w 0x3d401487490e9e 0x120c04e41218062 0xc407a81210a4a 0x41401686a6813b) (w 0xb6008872501fe 0x27444c8a250251 0x27601480310e9e 0x170422782df1011)) (q (w 0x4407f85771346 0x15dc445874881eb 0xa4018874f013a 0xd1c2ae85328063) (w 0x4423d8103029a 0x120c1dd87ee813b 0x21dc39641218e72 0x1ce439d87330242))) (q (q (w 0x37c02141218052 0x27453486768263 0xafc05486bf0f1a 0x1edc02286bb0b1e) (w 0x41407f887b0f52 0x163c35740458022 0x67a09bc01101ca 0xf7c2d5414588ca)) (q (w 0xf1c1fc83570712 0x6c2278383088e 0x2a420487e113b2 0x3fc0908045020a) (w 0x6e00880290062 0x40c0928a050cb1 0x1abc422867b09ce 0x4d43c34125820a)))) (q (q (q (w 0x2740a481fe826b 0xa4092813508de 0x2a44bd82bf10f6 0x41409b83c70062) (w 0x11400d801101fe 0x6e01480310242 0x1eac24181810fdd 0xf9c09c8042813b)) (q (w 0x11241b680a9024b 0x1af404e878f08ce 0x11400d87ab0dd6 0xc40148121020a) (w 0x167200dc01101fe 0x11618f807b0496 0x1e1c34a81030ce1 0xee038803a813b))) (q (q (w 0x250a038c8dd00b9 0x1e34395812d06de 0x1a6c03d811d0656 0x1b9c3d487af00e6) (w 0xdbc1dc40738f3a 0xd1c1d086730cda 0x103420284990752 0xcac1a689210802)) (q (w 0x6c446b807b013a 0x155a081c011027e 0x17fc0c9815b0496 0xcac21984d3080a) (w 0x1b5403d834d04ca 0x1e0c04287870f8a 0xfcc1324121854a 0x7446b8103013a))))) (q (q (q (q (w 0x12c406b80d1027e 0x2e5c090831108ca 0x7403884b100e6 0x2a406b80d1027e) (w 0x1e3a039c13d01da 0x3440c1869d0522 0x4fc3d5886b0152 0x3b403987b7027a)) (q (w 0x1ce00d80310052 0x1c8204ec5c90e15 0x47433040ed8b92 0x1b0c0c1803b0e2a) (w 0x23e448580d70e2e 0x27407680a91612 0x1cc09e813f003a 0x1c8a01dc01b0052))) (q (q (w 0x1cc09e803b0b92 0x231c279401b8036 0x10c02880a501ba 0x6c054803b824a) (w 0xa439986c70062 0x16042df815a80e7 0x139c2d4855312aa 0x1cc03887350a4e)) (q (w 0x1b1c397801b12fa 0x1c601487330e72 0x1ce25f84bd0b81 0x1c206ec467025d) (w 0x13d200dc01b0fee 0x1c615581410156 0x1d243a781830151 0x1a9a055c0290036)))) (q (q (q (w 0x3fc082812509b6 0xa4433240ed8d96 0x34434380ed11ae 0x1b2c39f80a90086) (w 0x2ac3a187490e4a 0x6e01480310036 0xa631c81f508bd 0xe6a018c24b063d)) (q (w 0x77405440ab8102 0x40e4bb80f681db 0xd8c18182bf09ad 0x3dc21881a9005e) (w 0x146c1ba837706c2 0x9e4162846907de 0xa641bf402f8a82 0x4863fb87aa823b))) (q (q (w 0x3b2051c12d0145 0xecc245848d07ba 0xb1c24340ed8e66 0x14542ca412591fa) (w 0x4be1a683b30116 0xbfc02c80730145 0x20403d832b025e 0x4be1a6894916e2)) (q (w 0x3b405481b1024a 0x4b2076c0cb0036 0x4964d980d708ae 0xd3402181c111f9) (w 0x6c439787330766 0xd340928042826b 0x22c22783d70242 0x4d41d988fd11ca)))))))) (q (q (q (q (q (q (w 0x3b406580a90362 0x13ac05740ed8036 0x1e2424a831b099e 0xd342d185b50056) (w 0x1e1c3c187dd008e 0x32c05482190daa 0x486076872d0036 0x38c02380850171)) (q (w 0xb1c34740b98152 0x1e1c054804301a2 0x3b436a81210172 0x1c409e40b98036) (w 0xf2c1d5851480e3 0xffc03d85af0656 0x23e405584071292 0x44c1a680df123a))) (q (q (w 0x1cbc36387330e16 0x84c10280c48157 0xa61ee802881c7 0x4ba076c8690ac1) (w 0x2ac119871b0d86 0x2ae05c80cb0152 0x59436f8b730dd5 0x16404840cb82c2)) (q (w 0x1c8c1aa83b300d6 0x1ae38b870b0d86 0x1b1c39d8b9d00e1 0x11c42c4409181be) (w 0x12bc081806a8227 0x58406141038152 0x204048808b008a 0x100407b80df0282)))) (q (q (q (w 0x2a408180df011e 0x6c05580b9095e 0xe4416082b6808b 0xd9c38581130852) (w 0x10c05384b10e16 0x20638d86c30152 0x24605480df12a5 0xfa2061c01112a5)) (q (w 0x11ba07bc49d114a 0x55c07b4103829e 0x240405440f78022 0x48655d8113808e) (w 0x49638580611765 0x8c55d80470242 0x2a448081248243 0x2460088090825f))) (q (q (w 0x40635180f70201 0x11a09bcb33008d 0x26cc1dc414f801e 0x100c20383f5084a) (w 0x1c5c054848b091a 0x48438a83b30d86 0x24606180910046 0x3dc261842707d1)) (q (w 0x2dcc39140c38022 0x486324871d1602 0x6343c880330f55 0x9b42b98b2502be) (w 0x1a8a019c1cf0242 0x17bc5d785251792 0x73c011871b010a 0x239404280288243))))) (q (q (q (q (w 0x57c4fa80f911fa 0x15cc59281050216 0x16d40e7812104da 0x8c04880190066) (w 0xce03580a88053 0xa22035c0230e2a 0x48621483910582 0x10dc0a9c1830e42)) (q (w 0x2a438d871500d6 0x12c402380290046 0x2543d540298122 0x1cc3d0406b8f22) (w 0x8e415782df09da 0x1ac588818d047a 0x37c00c810b0196 0x11c48e807f11f2))) (q (q (w 0x2f2458a844880d7 0x13b2039c01108e2 0x634157823d0472 0x1cc35a86b11622) (w 0x3fc085807f00d6 0x37c47c891d11b2 0x2a400c81cf0052 0x3a014c091008e)) (q (w 0xce01180290066 0x158c1c8881f1161 0xb8c2ba8a810cc2 0x1cc2e5890d078e) (w 0x41435184710b1e 0x1ae008802301fe 0xcac227812d0911 0x14941c0804d0b9a)))) (q (q (q (w 0x161a026c5ef0c42 0xf241fb829b11ee 0x1fe17385650ac2 0x177c275804b0145) (w 0xcac325807f04d2 0x1340e981cb07b2 0x4fc00e85b501ae 0x1c6c32480a9027a)) (q (w 0x8c36187170122 0x10dc0a980a88097 0x12c4019806b0096 0x1c6c014800f0032) (w 0x1ea2019c0230122 0x149c07a804b85a6 0x13604887ab0d2a 0x15942b083db0799))) (q (q (w 0x18cc02684a700d7 0x37c06d80cf098a 0x2bbc065826d0212 0x2440258694809b) (w 0x37c06580428097 0x87c265840b0096 0x6402680a901be 0x3fc0198029001e)) (q (w 0x12e01985550022 0x158c1c8883f1099 0xe3c2ba8a810a7a 0xb8c1e384490b96) (w 0x1cc2c784711792 0x2442588023108a 0x2602026c01101fe 0x9b42538565078e)))))) (q (q (q (q (q (w 0x1cc34f407f8022 0x4c4054407382c2 0x3fc082807300fe 0x18bc035404d809a) (w 0x129c0b081d30002 0x35447c826d05d6 0x1552000c13d01b6 0x64019804b009a)) (q (w 0x3e0158029001e 0x44a00bc165002d 0x15244724029801e 0x4402380ff010a) (w 0x3c38a804711ba 0x13c2007c0230052 0x239427983a506b2 0x1cb439783b30ae2))) (q (q (w 0x35406d832b0272 0x1cd41c281470e16 0x9bc0fe40298d8e 0xdb42b285090a06) (w 0x113c2238449078e 0xe14396870b11ca 0x1cd401181410042 0x44048800f0e66)) (q (w 0x1cd41c281470052 0x84400780910046 0x4d4054402181fe 0x3c048872d0042) (w 0x3c011870b0aaa 0x3c011809c8043 0x11c0c682ad0053 0x8c38587330042)))) (q (q (q (w 0x762007c00f0122 0x282c02781f90652 0x35406d813910c6 0x1441f0402191ba) (w 0x502015c07b027e 0x44007802903a2 0x860108046801f 0xb3c01b82c90df9)) (q (w 0x8c3858aff0122 0x1ccc36384ff0042 0x86011870b0122 0x23c40238b350cc5) (w 0x860078021140e 0x172404183990201 0x84007802300be 0x8405380a88043))) (q (q (w 0x281c06040218046 0x10c0544029801e 0x8601080288067 0x15aa014c0ff0205) (w 0x9640d680379032 0x504331806f02ae 0x24438585c911e2 0x10e00780230042)) (q (w 0x1842e480290279 0xca014c023001e 0x2364577820b0d3e 0xa402180910b92) (w 0x6b408680368067 0x2ebc03782bd04b2 0x10c01480330d46 0x3c01180210122))))) (q (q (q (q (w 0x3c09281130067 0xce01980470046 0x50403a8b3500f1 0xcc2a3800f027a) (w 0x8601480910042 0x3dc06184010265 0x1a8c0868baf057a 0xa401085c90e16)) (q (w 0x860488023001e 0xa609e88f100f1 0x41435584670889 0x44197833101fe) (w 0x1c4439485550067 0x3e011800f0042 0x23941a6808b121d 0x8620384030766))) (q (q (w 0x5c07080ad07fd 0xd342fa807d01b2 0x142200bc4ff031a 0x442b283c715d2) (w 0x10e00884a0806f 0x1122025c0110931 0x44226404d8022 0x1ae0088442809f)) (q (w 0xe32039c0111029 0x4446540758022 0x1ee0088a2c80f3 0x10ba03ec0110229) (w 0x442c7407f8022 0x22e00884788107 0xf52048c01115b1 0x44247409d8022)))) (q (q (w 0x29e00884b68147 0x25a056c0110669 0x4405840978022 0x46008827c8163) (w 0x11a060cae3008d 0x68c02340c383d2 0x35610881f08197 0x11a06bc1e7008d)) (w 0x84404640d98452 0x36e1138046811b 0x70c223008d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4243233078742134218778),(3,98967590600839),(5,127005874454574),(6,98967590600843),(7,1581242),(8,139101778436253),(9,129205704024239),(10,107212048482320),(11,71028598223926864126599215),(12,128657894416490),(13,16644571322),(16,477438191860392023),(17,1581239),(18,1491030),(20,102265051545622),(21,794635),(22,626455695180450689506892840987),(23,9187537021626402398322),(24,532521),(25,123708144836635),(26,864786795631370254),(27,5682115147490138669098),(29,309519468007625213746029543451),(30,1925351),(31,62870636635062723996123271),(33,123709555343520),(34,8523404673935943147585),(35,1425454),(36,391848905601728529),(37,123709823844560),(38,14765605018),(39,14094516378),(42,136354475720758),(43,16980123835),(44,8389402701),(45,7158178958401013170222),(46,1925166),(47,15101092026),(48,123707273224246),(49,15906463915),(50,1842002486446235662),(51,9150620951152905871382),(52,238),(53,14765670602),(56,261239017239183382),(57,1802435),(58,14094540954),(59,1035927979517853783),(60,123709555384477),(61,128656954572938),(62,1117019163707097185),(63,111061009965144),(64,75264118611054166419185718),(65,139102315061402),(67,79724190720046),(68,3689641581156973690902),(69,111063224901747),(70,78624343506991),(71,53332220239894),(72,120959836577949),(73,1116971878935355472),(74,37782879916581337575055394),(75,8117089873214856159274),(76,1008909129190473792),(78,1053926984999059571),(79,123709554950301),(81,15705006227),(83,9187491965286881665169),(84,1523798),(85,8265006138412633956417),(86,120960507789427),(87,168799994745464305431037877496514831777826),(88,123709554925713),(89,123315045773155994524459101),(90,1139547060871463027),(91,4243228575145057247266),(92,1008911882131005505),(94,8486511159394205098031),(95,69521499588924900933034031),(96,1058470170803388462),(97,129205167022126),(98,224854087581718),(99,1135012671697158209),(101,100616522227758),(102,819734302857510927),(105,74961886858875548511518742),(106,1053936882281431087),(107,102815813951534),(108,131403116306478),(109,131403116503086),(110,4563930911777099657341656533057558),(112,131403519189038),(113,556721892731053439651338771980002691137546),(114,139103322128538),(115,124258908258418),(116,12215058583),(117,1892398),(118,1139531659722113074),(119,47832715468825),(120,139102986526891),(121,35738087776281),(124,1842004686878818314),(125,16980385987),(126,136904366006386),(131,8486322008206566834190),(135,106114483167377),(142,139104931954785),(144,76473745587089785239273586),(145,136901479989419),(147,864793393506025527),(148,8486367031561879601216),(149,66527366078481),(150,15052993577442018517068),(151,123707541864495),(152,513466988207988770),(155,106113610686510),(157,76170960576705790703304764),(161,139103321669715),(162,139103052759068),(163,58830448975883),(167,1053965471059804206),(186,76171477094560799264915570),(191,105565598990383),(192,1135043460572610649),(204,7158178974346951868550),(215,7718191139),(216,15435751459),(221,69517477842902224514744392),(223,792727004046802990),(234,10994520702001000833034),(242,56630755123222),(249,1040455772025577518),(253,247606446115881703097323814922),(259,864791194483269686),(260,1035951065503817750),(267,8486020244494900469847),(268,1135030257842659387),(271,66526963752982),(272,1116992772810670167),(281,63227757551671),(283,2028481147634191950828891317288966),(285,563013182521401386),(287,12215058479),(288,123709152518301),(301,544998784011919447),(307,69520318695538267999698986),(317,7158178972145177116786),(320,136901479989383),(321,102816619585650),(323,6457139642003507781767),(326,819754100241612915),(328,123708078497937),(330,1135043456009134108),(331,112434676557185976996888658),(332,139104933027954),(334,9335043393282626437235),(336,123709823795354),(351,14295916658),(352,14161174642),(363,134704335839346),(364,15436898419),(370,9298280537014675341427),(379,7158178974346683564166),(384,1017928977057505394),(387,1139547610761887858),(411,1135036313881764015),(412,1139534413333717165),(413,1121520016837673154),(414,6863013045421294633075),(419,1013426478418247825),(424,1121520564580032626),(426,123157516845110),(431,139104932937909),(434,102814673166450),(437,106114953076896),(444,842273747646120104),(446,842273196212371571),(450,8634112156672665083962),(458,9298276030114566692978),(459,435806883542358030672054009992),(467,98967590625448),(470,842269348861263986),(472,102816619511922),(476,1837523629186318408),(480,9335169522659562496115),(491,139104932823154),(500,123709890822338),(504,1121530462131069129),(519,136900741783705),(525,9298023790046486437952),(530,15089837520495373991959),(532,1139547610090717298),(554,102815948431406),(564,124257096065138),(567,1013416579524960410),(569,7785363769252576936051),(585,486447588393173007),(586,8634112177563386011744),(587,106114416058503),(589,9335169523761758757043),(597,194621209362531),(600,15705358563),(611,17531121683048928624328710),(616,842273197957398643),(618,1841990941238583302),(622,15053106169082507141192),(623,1751930493898776586),(624,1135035763991093344),(628,1103481976277581939),(632,15052993577442286829597),(634,2139975450332613459983),(637,4206249497711379669021),(638,102816619380850),(645,70730646814484620961644594),(647,56524034345510701504708722),(652,842273197487636595),(662,2535548817784198423395765091368994),(671,102816485163122),(678,15033565265),(691,102816485294194),(695,579425458704555252495883436079),(697,4243233054552609906714),(708,819740898450956342),(709,15905333265),(712,105565599006778),(716,136902151159834),(722,1035933477075869760),(723,1134986275297124368),(727,284757342085487236225473667087),(737,8633941019883402027051),(759,517973337956999210),(773,3350827),(779,128656887865482),(784,517972787932512298),(788,9150620994032718315568),(789,105562780327978),(792,1035930179346825318),(794,4362461226),(799,16040878255),(814,68726658236513),(820,139104932765890),(866,6715272444251168497711),(871,4362559517),(875,1008886590141939808),(880,129205167038618),(891,6980116528),(895,102816082509963),(896,1058448728716075162),(899,563008783467946013),(915,6715263427703984365622),(956,56630687973431),(988,1008901983707070513),(997,532497),(1006,532527),(1019,8389140539),(1020,725165861937872960),(1031,1135043456009175137),(1059,544998784011919398),(1064,12550840474),(1069,131407344877615),(1071,563016481592983602),(1073,463901001343385614),(1090,68726658039856),(1100,8634112159971199967296),(1114,16040943662),(1118,5838684185),(1127,68726658187338),(1131,213009),(1134,385050),(1137,59380540907593),(1138,794716),(1142,8120967241),(1147,66527366496326),(1148,5838921754),(1149,10402586679),(1150,794712),(1152,5838921775),(1155,14831853648),(1157,1035927976699158551),(1161,1035927975759634514),(1166,5838921742),(1168,56630755123282),(1169,8486367065094702358570),(1180,12550750365),(1183,7158178969948368552070),(1194,68726658236496),(1197,123617277192009961460531234),(1198,1269807),(1213,66526292623385),(1218,9298194926832661831741),(1223,100065222516762),(1224,106114483224721),(1233,563016481593196636),(1244,12550750355),(1250,79724190687278),(1253,58830449516621),(1254,563016481593188444),(1258,12550815901),(1259,247605539200129040543652315146),(1283,385046),(1288,1171482),(1292,68726657777681),(1295,824256600088977543),(1298,126456722677824),(1304,139104597393580),(1332,6912925713),(1335,486447590205251631),(1337,517972787932479526),(1342,1117015863091470423),(1347,136354475475033),(1361,1135033558256771143),(1374,123709823729818),(1404,9298023770806375309376),(1407,10200997911),(1411,102264782405655),(1412,12215058455),(1415,517970585956311087),(1416,3948067134974747607087),(1422,5838921766),(1429,864776894657552398),(1451,102816284008587),(1464,6510272526),(1485,1450049),(1486,8389402653),(1491,563016481593188412),(1492,4612231017211399774237),(1498,7181254691),(1504,1117015865104801846),(1510,9298276034515498328170),(1514,105559626350606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575812 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11a07ac63f008d 0x287c02340f78dfe 0x40e17b80468203 0x11a084c3ad008d) (w 0x2d5c023410b8e02 0x44e19b8046821b 0x11a009c013008d 0xa1c0234115927e)) (q (w 0xd61088034808f 0x6a092c2110f71 0x2c3c3a44133801e 0x158209ac00f0e4a) (w 0x4d209cc4bf0972 0x5c3a441358fba 0x943ee800f0e4a 0x5e02e82a5026a))) (q (q (w 0x23e41ff80ff0285 0x4d6399834d01be 0x1cb20a1c00f02fd 0x54e00787250156) (w 0x920aac14d014d 0x37c012415b91f2 0x1eaa0aeca07054a 0x1a720b0c1b10262)) (q (w 0xf400b40f381e6 0x3e601580f8802f 0x1d2c44c802d0001 0x600b800f0e92) (w 0x1b3c0a2849501d9 0x9b400780010156 0x2392000c01702a6 0x1d2c29380f90166)))) (q (q (q (w 0x1b2c3a487430ea2 0x37c36a80888167 0x9b409c800f0156 0x4e400080b3004a) (w 0xa94007815304da 0x4d40124001802e 0x7ea000c001054a 0x14c2c880898612)) (q (w 0x439d823b119e 0xe1439a87250062 0x5c007872f0e66 0x14e3fb80f28003) (w 0x415282330049 0x29ba059c1430003 0x22642b78b110a96 0x1f7415287490e96))) (q (q (w 0x3c00b80010166 0x15d404b400181d6 0x1d4435384710b96 0x2540e78573020a) (w 0x1c9436587450e96 0x1f7400b8001001e 0xd7c09040018002 0x2560008017054a)) (q (w 0x4cc04a80eb0961 0x4c40124095802e 0x436382a50e66 0x23e40288088812f) (w 0x12ac01288cf0a0a 0xa9429380970992 0x418d895b0c86 0xc4363872f0e6a))))) (q (q (q (q (w 0x1cec0078725002e 0x3c39287dd012a 0x226007804480a3 0x25e000811d0265) (w 0x3c04b87dd0e85 0xd6c1dc4097812a 0x197402c80f908a2 0x1b2c02888fd11ca)) (q (w 0x1d0c3a8874b0e8a 0x1660078017012e 0x415281610049 0x16402887f7012e) (w 0x14410c80590112 0x49a02cc059012e 0x1fe404f4089801e 0x4cc241842b0112))) (q (q (w 0x5342d2409780b2 0x4f407f846f004a 0x164152808915fe 0x2ce04b800f0e7e) (w 0x1440448aff01b9 0x43a8874b0d96 0x25c007801700b2 0x604a80b30992)) (q (w 0x5e2158149013d 0x1b3c00b87f70d79 0x4cc000805900a2 0x404a8053012a) (w 0x142a000c15d00a2 0x170a00bc74f15f2 0x2ac38a4051801e 0x14e000800f0e1a)))) (q (q (q (w 0x1c5400d80450101 0x116000800f0e1a 0x1660428b710151 0x2e402e800f0e86) (w 0x226029800f0103 0x3c04480810089 0x8dc16386868103 0xb409e813f003a)) (q (w 0x3c00d87450d96 0x6ec07184dc803b 0x743a8852711c6 0x122c4e583dd0056) (w 0x2c3a48899091a 0xecc3a587450d96 0x164007801b0b46 0x54c029800f0e86))) (q (q (w 0x3c02980b90102 0x2a421280c48017 0x122c4aa835b09ba 0x1d14365872511fa) (w 0x1d443a183b30e96 0x11400780810172 0x2e43a1811d0016 0x2c022800f0036)) (q (w 0x761b680ac8017 0x1c3438580610b11 0x1ada016c001001e 0x100405840458d9e) (w 0x34407781e50d4e 0x1cfc2d282910d0e 0x31a029c00f0e4a 0xf1c08f805981ca)))))) (q (q (q (q (q (w 0x5041ff80ff0b5e 0x198c1488b07027a 0x1b1c3948049069a 0x1a2a030c0a9001e) (w 0x29c2158033117a 0x162019c14d0162 0xcf423982b50176 0x1fdc0574059801e)) (q (w 0x133c25d84eb0636 0x11425381b1069a 0x11602e85a30066 0x11cc08880830b4d) (w 0x19cc5398185067a 0xb92040c34d14d2 0xf1c07f807901ca 0x7941ff813d0802))) (q (q (w 0x139400580810192 0x29a433984a7099e 0x3240144079869a 0x29cc0c2807900b2) (w 0x1141a68a690ce6 0x174054805300c2 0xa60058133005a 0x2a401982910c61)) (q (w 0x19c2016c7330ec2 0xa43a4802d0f96 0xa6099800b001e 0xf5a019c2911611) (w 0x3c0aa80c708ca 0x2c054805300be 0x1b1c0248662808b 0x1fdc1eb86788093)))) (q (q (q (w 0x1194063405994d2 0x114024805908ce 0x2a4005800f00a6 0x19c2022c0290266) (w 0xb423283070b16 0x1ccc3a487f70f56 0xa4022800f0036 0x4bc005401b8016)) (q (w 0x1c940428b2a8053 0x14c054402d801e 0x1f74005800f0e92 0x116075801b8036) (w 0xbc02840298052 0xb40aa862b006a 0xa400d800b010a 0x1f740228133001e))) (q (q (w 0x1f740f9400b808a 0xccc19687110e7e 0x4007801b0016 0xa72005c2db0003) (w 0x26e400082f30876 0x115405a400f8002 0x13a4518401b8002 0x6c28c82ef1372)) (q (w 0x19427840298002 0x23b4016c8e5073e 0x226413386a70252 0x1c3436587450e86) (w 0x18c24d402f8e9e 0x444ea84710106 0xa2022c001022e 0x182c0ea402980ba))))) (q (q (q (q (w 0x18a42a884f10402 0xac47684e711ca 0x1d241d9802f0d4e 0x2c3a787450e86) (w 0x113c1b68090805f 0x1eac29389a30a0e 0x98c01b84a70f52 0x126000811713aa)) (q (w 0x1463d4823b0f6d 0x12f439186eb0059 0x17bc11d850911ee 0x1eaa016c8ed094e) (w 0x1660168053973a 0x53c024829500a2 0xda024c1c70032 0x129c4238071054e))) (q (q (w 0x17e00587230f56 0x1d243c880310a59 0x17c11d89cd174e 0x1ec1e381af11da) (w 0x14402c8295022e 0x17ba02fc001179a 0x17c030c78709c2 0x71c06b8049179a)) (q (w 0x24e400040498002 0x2940a384c680bf 0x6fc037813f0282 0x614013823503f2) (w 0x139c42388f70dee 0x164029800b094e 0x53c02f8295101e 0x17401480490032)))) (q (q (q (w 0x14e18d813a804f 0xb4018802b13ad 0xc2c18789850f1e 0xa4c14a802f0272) (w 0xbbc268811704c6 0x2f34024805305e6 0xa52016c0010016 0x1e343db8117173a)) (q (w 0x4024802d05e6 0x9e02e8029004e 0xa611d8b9d0d69 0x4f414b84df0c95) (w 0x13403580ff078e 0x113c1ee850906da 0x23f4472802b094e 0xae39186eb0f56))) (q (q (w 0xbcc00040298052 0x135400f8b1c805b 0x23e448e808f025a 0x1e4435a890b0a52) (w 0x18842838bb50e36 0x129c3d5401f804a 0xc60308788805f 0x2024c2770001)) (q (w 0x7b4000404d83c6 0x166061800080a7 0x2030c27b0001 0x46400040638236) (w 0x1ae08b800080cb 0x2038c2ed0001 0xbd4000407985de 0x20e17880008103))))))) (q (q (q (q (q (q (w 0x2044c2830001 0x35c000408f88aa 0x25e0f08000812b 0x204fc3010001) (w 0xd4400040a58dc2 0x2a607b8000814f 0x2055c3650001 0x214400040ad86fa)) (q (w 0x2c61bc8000815f 0x13d2059c3b10001 0xe5400040b58016 0x2ee08180008173) (w 0x2045c08b0001 0x24400040c38212 0x31626880008123 0x2063c10b0001))) (q (q (w 0x28c00040d789fa 0x37608680008147 0x2071c00b09f5 0xce400040e58a1e) (w 0x3be29f800081db 0x2079c5670001 0x15c00040f78226 0x4e009800080af)) (q (w 0x207cc1150001 0x904000405b80b6 0x4160cc80008207 0x204cc0990001) (w 0x2c01d40018022 0x1e9405b877a8017 0x4602e87890dbe 0x6000847101e1)))) (q (q (q (w 0x2394227801d003d 0x43348011038e 0xf1c03d4001804e 0x37c1a680ff07fe) (w 0x1c543c3802511f2 0x604a805d0002 0x23941b6844f0121 0xa401585270a0e)) (q (w 0x17400880010062 0x60e380270b46 0x4f447e82171215 0x4601680ff004a) (w 0x3fc008815b0e29 0x2e7435b4011805a 0x4008401d8f62 0x1abc07180248003))) (q (q (w 0x39a008c7150e86 0x7e07c80610582 0x15406f80670021 0x11402b8011804a) (w 0x57c06940278002 0xa606f8b1d043e 0x1b543c7800b11f1 0x53c005c7870e86)) (q (w 0x9c01280550052 0x28c2013c05d0002 0xb441d340298532 0x12c404780a70057) (w 0x8601087a48063 0x2a8c01085270925 0x3fc03d83c707fe 0x37c47c891d0412))))) (q (q (q (q (w 0x2394203852c8043 0x1c5c39183550636 0x86010870d0d86 0xc4010800b0e29) (w 0x6cc04a8025038e 0x23c01480a7074e 0x402e80270962 0xf5c21c802c8017)) (q (w 0x12c402b80110852 0x2c02f800100ba 0x15447d802c8003 0x81c3914011804a) (w 0x3fc035859911f2 0x40088025005a 0x25404e40018016 0x142005c07d000a))) (q (q (w 0x23f400e81811752 0x6c005806b052a 0x2a1c246400b838e 0x224008c3b30202) (w 0x1dca005c07d0016 0x6e3c4878704b6 0xf1c3b9897b0d1d 0x11a404f80e50202)) (q (w 0x2c3c6801b0112 0x254000805d0962 0x761e081be8017 0x7411a831f002d) (w 0x3fc00bca11037e 0x1e41318049005a 0x76011807d0196 0x6e00e801b0f19)))) (q (q (q (w 0x29f2008c01100f9 0x1b5c3b989210202 0x3741e380110f0e 0x6c0448469013e) (w 0x17400084b10016 0x4604781228017 0x1e400dc0010016 0xc7c2e6841a803b)) (q (w 0x6fc2278235041a 0x11c2a68a110916 0x3fc03181050196 0x6c02f8023005a) (w 0x2c162801d0162 0x32c023401d8002 0x1b5c33582810043 0x37407f806511ae))) (q (q (w 0x8433540278102 0x3fc03188d7020a 0x7401380b1005a 0x4005801b058a) (w 0x1c6c11d87228003 0x11940788abc8017 0xdc42f802e8037 0x2f34028808304c6)) (q (w 0x16403d83c70036 0x4054802d038e 0x118415f82a0803b 0x7e04a801e8043) (w 0x12a013c01d00b5 0x1c32014cabd0c2e 0x50448e890b0e4e 0xe41a483fe805f)))))) (q (q (q (q (q (w 0xb3c0748b090386 0x3340174031804a 0xbe0128221004a 0x10401783470135) (w 0x119c23183e900da 0x8448984010052 0xc03d83c7004a 0x30c04182630062)) (q (w 0x1a406c80e101b6 0x1ec1e38001011e 0x7402e80270006 0xa34041401d805a) (w 0x2e005871c8043 0x4f2013c157026d 0x3fc017c98f0066 0xbc0124031804a))) (q (q (w 0x4018801c805f 0x23c165802a803b 0x2019c02d003a 0xcc017c0ff005e) (w 0x30400780f68067 0x1da007c059018e 0x119400580250ef2 0xf1c21582910052)) (q (w 0xb40e380a900f6 0xde00082d9001e 0xe620089130049 0xd3405a87070f49) (w 0xffc0508a251546 0x4f40a08025013a 0xcc0d7803715fe 0x71c232800b089e)))) (q (q (q (w 0xf1c01c8029005a 0xb6400780a900f6 0x3e0178001003a 0x3741e282d707e1) (w 0xa8455e80290716 0x16a014c069116a 0x16cc16b807b0006 0xa41f4808306d2)) (q (w 0x3d407e88b5068e 0x1b401f400380d2 0x25400f80e1074e 0x7e01680f5011e) (w 0x7c04389c500c1 0x23c207401f8106 0x118c00f8159005a 0xc025804308ce))) (q (q (w 0x1a407a80a70066 0xe000801d001e 0xcec03a83c70071 0xc4000801d0006) (w 0x6c00040038002 0x6e05d8002801f 0x6c002809d0171 0x12c40018095001e)) (q (w 0xa007c02d00ba 0x3e007802d0022 0x32c09e80c90569 0x1c407f806501f2) (w 0x1e4008c003001e 0x8c06580168037 0x1bc5cd81be802f 0x18c082401d827e))))) (q (q (q (q (w 0x12400880ff002e 0x17400d8263001e 0x4400180b30006 0x1d4450c8664802f) (w 0x6fc00e82350e96 0x18c08280471422 0x4402e80ff0046 0x2c407682b1001e)) (q (w 0xc0008017058a 0x41a000c0eb0036 0x52c1b54003810a 0xe5a007c1c70006) (w 0x2fa008c1570386 0x440128a8700fe 0x84002800f011a 0xe9c001825d059e))) (q (q (w 0x4029804d0a2e 0x1a442d8069038e 0x13401540038002 0x22c04e40038006) (w 0x149c283836d0146 0x21443187a50f56 0x71c02b80030016 0x248a001c0c50002)) (q (w 0x71c00180010c6a 0x1f743864003805a 0xe0578002800b 0xc07f88dd0001) (w 0x2e50380008007 0x2b2001c03d0005 0xc09f80ff0146 0x2001c001010a)))) (q (q (q (w 0x2f543a1400f8fba 0xc3ee8023010a 0xa4434340118002 0x1d040a0803501a2) (w 0x21400180110046 0xe00087dd0002 0x46000885b00d1 0x5e04c81251109)) (q (w 0xc09f80ff01ad 0x2a00dc001010a 0x3c343870d019e 0x8c11f400b8036) (w 0x1a005c00b0002 0x25c016400781e6 0x764808000801f 0x6c0008005004a))) (q (q (w 0x2a00dc057000b 0x3200fc00505a6 0x36001806301de 0x340ba80d5000d) (w 0xc00082cf1322 0x1e005800502a2 0x18c00782cf0019 0x2c002800302ea)) (q (w 0x6c00f8006801b 0x5a003c03d0146 0x6400083170126 0x1401180250a9a) (w 0x1e01e8007003e 0x12001c0030155 0x32007c00b092e 0xe052800f0006)))))))) (q (q (q (w 0x36002810f0015 0x4006800f0d89 0x1940028023004a 0x6c00f800300c6) (w 0x2f02001c0070022 0x9405e801f003a 0x1401180010006 0x4ac38d4003800e)) (q (w 0xb4c00086610e42 0x8c00580030522 0xf438e4007800a 0x1c8c00382431432) (w 0xa4402b80010cc2 0x14001800b0046 0x40128085123a 0x24000c0050046))) (q (q (w 0x1619880008007 0x13a003c32f0001 0x26003800512ba 0x43ac890700e5) (w 0x2e00087590766 0x1c1c00a80270e7d 0x1aac3b8844f11ae 0x40c07d807301fe)) (q (w 0x40098765009e 0x2c00380050006 0x12 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h94 h95 h107 h109 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575812 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1089 18),Z2223,Z3501⟩,⟨(R u39 (R u15 Z318 15) 39),Z1273,(R u127 (R u109 Z2411 109) 127),Z3922⟩,⟨(R u15 Z619 15),Z1507,Z2719,Z4028⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),Z2977,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z101 1),Z1158,Z2261,Z3637⟩,⟨Z406,(R u82 Z1323 82),(R Z2486 u128 128),Z3943⟩,⟨Z679,(R u92 Z1649 92),(R Z2751 u125 125),Z4048⟩,⟨Z953,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3017,Z4151⟩⟩,⟨⟨Z177,(R u56 Z1191 56),(R u109 Z2317 109),Z3773⟩,⟨Z455,(R u92 Z1427 92),(R u98 (R u82 Z2577 82) 98),Z3982⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1739 98),(R u127 Z2843 127),(R Z4068 u107 107)⟩,⟨(R u82 Z1009 82),Z2052,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1234 u120 120),(R u109 Z2356 109),Z3901⟩,⟨Z532,Z1455,(R Z2645 u123 123),Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4092⟩,⟨Z1057,(R u98 Z2145 98),Z3324,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1109 82),Z2229,Z3524⟩,⟨Z332,Z1282,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3926⟩,⟨(R u15 Z630 15),Z1513,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4033⟩,⟨Z926,(R u34 Z1923 34),Z2992,Z4136⟩⟩,⟨⟨(R u65 Z117 65),Z1171,Z2267,Z3665⟩,⟨(R u1 Z421 1),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2511,Z3947⟩,⟨Z706,(R u34 (R u1 Z1668 1) 34),(R u56 Z2756 56),Z4052⟩,⟨Z963,Z2011,(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),Z4156⟩⟩,⟨⟨(R u1 Z199 1),Z1199,(R (R u109 Z2326 109) u125 125),Z3823⟩,⟨Z512,(R u92 Z1432 92),Z2594,Z3986⟩,⟨Z816,Z1746,(R u56 Z2871 56),Z4073⟩,⟨Z1025,Z2067,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1025⟩⟩,⟨⟨Z288,Z1242,(R u109 Z2361 109),(R Z3907 u107 107)⟩,⟨(R (R Z561 u79 79) u107 107),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u56 Z2653 56),Z4014⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2948,Z4098⟩,⟨Z1064,(R u98 Z2157 98),Z3352,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,Z2235,Z3559⟩,⟨(R (R Z375 u16 16) u136 136),Z1287,Z2463,Z3932⟩,⟨(R u109 Z651 109),Z1519,Z2732,Z4037⟩,⟨Z937,(R u98 Z1938 98),Z2998,Z4141⟩⟩,⟨⟨(R u65 Z127 65),(R Z1180 u95 95),(R Z2273 u107 107),Z3704⟩,⟨(R u65 Z437 65),(R u92 Z1369 92),Z2537,Z3953⟩,⟨(R Z720 u94 94),(R u98 (R u65 Z1694 65) 98),(R u56 Z2768 56),Z4058⟩,⟨Z967,(R u56 (R u39 Z2017 39) 56),(R u92 Z3112 92),Z4161⟩⟩,⟨⟨(R u1 Z212 1),Z1210,Z2341,Z3854⟩,⟨(R u15 Z519 15),(R u92 Z1438 92),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3995 u107 107)⟩,⟨Z820,(R (R Z1793 u103 103) u107 107),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4078⟩,⟨Z1039,(R u109 Z2096 109),(R (R Z3229 u94 94) u128 128),Z1039⟩⟩,⟨⟨(R u15 Z302 15),Z1254,(R u109 Z2365 109),Z3912⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u56 Z2664 56),Z4018⟩,⟨(R u82 Z901 82),(R u39 Z1868 39),(R (R Z2961 u123 123) u125 125),Z4102⟩,⟨Z1072,Z2172,Z3488,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2241,Z3613⟩,⟨Z401,(R u18 Z1305 18),(R Z2482 u128 128),Z3937⟩,⟨(R u109 Z663 109),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2745,Z4043⟩,⟨Z948,(R u98 Z1948 98),Z3010,Z4147⟩⟩,⟨⟨Z139,(R u56 Z1186 56),(R u109 Z2309 109),Z3749⟩,⟨(R u65 Z447 65),(R u92 Z1423 92),(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R u15 Z735 15),(R u98 Z1732 98),Z2789,Z4063⟩,⟨(R u18 Z983 18),(R u56 Z2025 56),Z3195,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1216,Z2345,Z3896⟩,⟨Z528,(R u92 Z1446 92),Z2633,Z4002⟩,⟨(R Z824 u79 79),(R u34 Z1801 34),Z2912,Z4086⟩,⟨Z1048,(R u34 Z2119 34),Z3318,Z1048⟩⟩,⟨⟨(R u15 Z314 15),Z1264,Z2370,Z3917⟩,⟨(R u92 Z603 92),Z1501,Z2682,(R Z4023 u107 107)⟩,⟨(R u82 Z907 82),(R Z1901 u103 103),Z2968,(R Z4118 u107 107)⟩,⟨(R u18 Z1077 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3495,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1094 18),Z2224,Z3505⟩,⟨(R u39 Z319 39),Z1274,Z2435,Z3923⟩,⟨(R u15 Z620 15),Z1509,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4029⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z2978,Z4133⟩⟩,⟨⟨(R u1 Z102 1),Z1159,Z2262,Z3639⟩,⟨(R u1 Z411 1),(R u92 (R u82 Z1329 82) 92),(R Z2487 u128 128),Z3944⟩,⟨Z681,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2752 u125 125),Z4049⟩,⟨Z960,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3071,Z4152⟩⟩,⟨⟨Z184,(R u56 Z1192 56),(R (R u109 Z2323 109) u125 125),Z3774⟩,⟨Z486,(R u92 Z1428 92),(R u98 (R u82 Z2583 82) 98),Z3983⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1740 98),(R u127 Z2847 127),Z4070⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2055,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u109 Z2357 109),Z3902⟩,⟨Z541,Z1464,(R Z2646 u123 123),Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4093⟩,⟨Z1058,(R u98 Z2148 98),Z3325,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1114 82),Z2230,Z3525⟩,⟨(R (R Z348 u79 79) u103 103),Z1283,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3927⟩,⟨(R u15 Z632 15),Z1514,Z2727,Z4034⟩,⟨Z934,(R u98 Z1932 98),Z2994,Z4138⟩⟩,⟨⟨(R u65 Z118 65),(R Z1176 u95 95),Z2268,Z3670⟩,⟨(R u1 Z423 1),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2512,Z3948⟩,⟨Z715,(R u34 (R u1 Z1669 1) 34),(R u56 Z2757 56),(R Z4054 u107 107)⟩,⟨Z964,(R u39 Z2013 39),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),Z4157⟩⟩,⟨⟨(R u1 Z205 1),(R u56 Z1200 56),(R (R u109 Z2327 109) u125 125),Z3842⟩,⟨(R u15 Z513 15),(R u92 Z1433 92),Z2598,Z3987⟩,⟨Z817,(R u39 Z1751 39),(R u56 Z2872 56),Z4074⟩,⟨Z1032,Z2080,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1032⟩⟩,⟨⟨(R Z296 u66 66),Z1247,(R u109 Z2362 109),Z3909⟩,⟨(R (R Z563 u79 79) u107 107),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u56 Z2654 56),Z4015⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z2958,Z4099⟩,⟨Z1065,(R u98 Z2158 98),Z3359,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1130,Z2236,Z3560⟩,⟨(R (R Z377 u16 16) u136 136),Z1288,Z2465,Z3933⟩,⟨Z652,Z1520,Z2736,(R Z4039 u107 107)⟩,⟨Z938,(R u98 Z1942 98),Z3001,Z4142⟩⟩,⟨⟨(R u65 Z128 65),(R Z1181 u95 95),(R u109 Z2303 109),Z3706⟩,⟨(R u65 Z440 65),Z1381,Z2538,Z3954⟩,⟨(R Z721 u94 94),(R u98 (R u65 Z1695 65) 98),Z2778,Z4059⟩,⟨Z970,(R u56 (R u39 Z2019 39) 56),(R (R Z3118 u123 123) u128 128),Z4165⟩⟩,⟨⟨(R u1 Z213 1),Z1211,Z2342,Z3866⟩,⟨Z522,(R u92 Z1439 92),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3996 u107 107)⟩,⟨Z821,(R (R Z1794 u103 103) u107 107),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),(R Z4081 u107 107)⟩,⟨Z1043,(R u109 Z2109 109),(R u127 Z3260 127),Z1043⟩⟩,⟨⟨(R u15 Z308 15),Z1256,Z2367,Z3913⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u56 Z2665 56),Z4019⟩,⟨(R u82 Z902 82),(R Z1877 u45 45),(R (R Z2964 u123 123) u125 125),(R Z4115 u107 107)⟩,⟨Z1074,Z2174,Z3489,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2242,Z3632⟩,⟨Z402,(R u18 Z1306 18),Z2483,Z3938⟩,⟨(R u109 Z664 109),(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),(R Z2747 u125 125),Z4044⟩,⟨Z949,(R u98 Z1950 98),Z3012,Z4148⟩⟩,⟨⟨(R Z165 u2 2),Z1187,(R u109 Z2311 109),Z3756⟩,⟨(R u65 Z449 65),(R u92 Z1424 92),(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 Z1735 98),Z2799,Z4064⟩,⟨(R u92 (R u82 Z998 82) 92),(R u56 Z2027 56),Z3196,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z231 65),Z1222,Z2348,Z3898⟩,⟨(R u15 Z529 15),Z1447,(R Z2641 u123 123),Z4005⟩,⟨(R Z825 u79 79),(R u34 Z1813 34),Z2922,Z4088⟩,⟨Z1051,(R u34 Z2125 34),Z3319,Z1051⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1265,Z2371,Z3918⟩,⟨Z606,Z1502,(R Z2696 u120 120),Z4025⟩,⟨(R u82 Z909 82),Z1905,Z2969,(R Z4119 u107 107)⟩,⟨(R u18 Z1081 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3496,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1103 82),Z2226,Z3506⟩,⟨(R u39 (R u15 Z320 15) 39),Z1277,Z2446,Z3924⟩,⟨(R u15 Z621 15),Z1510,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4031⟩,⟨Z917,(R u34 Z1917 34),Z2990,Z4134⟩⟩,⟨⟨(R u1 Z103 1),Z1161,Z2265,Z3641⟩,⟨(R u1 Z417 1),Z1341,Z2488,Z3945⟩,⟨Z701,(R u34 (R u1 Z1663 1) 34),Z2753,Z4050⟩,⟨Z961,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3085,Z4153⟩⟩,⟨⟨Z185,(R u56 Z1197 56),(R u109 Z2324 109),Z3799⟩,⟨Z497,(R u92 Z1429 92),(R u98 (R u82 Z2586 82) 98),Z3984⟩,⟨Z814,(R u98 Z1742 98),(R u127 Z2850 127),Z4071⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2060 u103 103) u120 120),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z275,Z1236,(R u109 Z2358 109),Z3903⟩,⟨Z546,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2647,Z4012⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4094⟩,⟨Z1059,(R u98 Z2151 98),Z3327,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1115 82),Z2231,Z3545⟩,⟨(R (R Z352 u79 79) u103 103),Z1285,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z3929 u107 107)⟩,⟨(R Z643 u45 45),Z1515,Z2729,Z4035⟩,⟨Z935,(R u98 Z1936 98),Z2995,Z4139⟩⟩,⟨⟨(R u65 Z125 65),(R Z1177 u95 95),Z2269,Z3697⟩,⟨(R u1 Z424 1),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2513,(R Z3950 u107 107)⟩,⟨(R Z718 u94 94),(R u98 (R u65 Z1689 65) 98),Z2762,Z4056⟩,⟨Z965,(R u56 (R u39 Z2014 39) 56),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),Z4159⟩⟩,⟨⟨(R u1 Z207 1),(R u56 Z1202 56),(R (R u109 Z2328 109) u125 125),Z3848⟩,⟨(R u15 Z517 15),(R u92 Z1436 92),Z2604,Z3988⟩,⟨Z818,(R u39 Z1763 39),(R u56 Z2875 56),Z4076⟩,⟨Z1037,(R Z2086 u45 45),(R (R (R Z3227 u94 94) u125 125) u128 128),Z1037⟩⟩,⟨⟨(R Z298 u66 66),Z1248,(R u109 Z2363 109),Z3910⟩,⟨Z565,Z1490,Z2655,Z4016⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R (R Z2959 u123 123) u125 125),Z4100⟩,⟨Z1069,(R u98 Z2160 98),Z3445,Z1069⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1135,Z2239,Z3561⟩,⟨(R (R Z378 u16 16) u136 136),(R u18 Z1293 18),Z2466,Z3934⟩,⟨(R u109 Z653 109),Z1525,Z2739,Z4041⟩,⟨Z940,(R u98 Z1943 98),Z3003,Z4143⟩⟩,⟨⟨(R u65 Z129 65),Z1182,(R u109 Z2304 109),Z3726⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),Z2539,Z3955⟩,⟨(R Z722 u94 94),(R u34 (R Z1729 u2 2) 34),Z2787,Z4060⟩,⟨(R u18 Z971 18),(R u39 Z2020 39),Z3177,Z4166⟩⟩,⟨⟨(R u65 Z225 65),Z1213,Z2343,Z3868⟩,⟨(R u15 Z524 15),(R u92 Z1440 92),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3999⟩,⟨Z822,Z1799,(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),(R Z4082 u107 107)⟩,⟨Z1044,(R Z2114 u107 107),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1044⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1260,Z2368,Z3915⟩,⟨(R u92 Z594 92),(R (R Z1498 u94 94) u125 125),Z2671,Z4020⟩,⟨(R u82 Z903 82),(R u109 Z1886 109),Z2965,(R Z4116 u107 107)⟩,⟨Z1075,Z2179,Z3491,Z1075⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2243,Z3633⟩,⟨Z404,(R u92 (R u82 Z1316 82) 92),(R Z2484 u128 128),Z3939⟩,⟨(R Z665 u79 79),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R Z2748 u125 125),Z4045⟩,⟨Z950,(R u39 Z1965 39),Z3015,Z4149⟩⟩,⟨⟨Z172,(R u56 Z1189 56),(R u109 Z2313 109),Z3765⟩,⟨(R u65 Z450 65),(R u92 Z1425 92),(R u34 (R u18 Z2560 18) 34),Z3960⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1736 98),(R Z2802 u120 120),Z4065⟩,⟨(R u82 Z1000 82),(R u56 Z2028 56),Z3197,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1225,Z2349,Z3899⟩,⟨(R u15 Z530 15),Z1452,(R Z2642 u123 123),Z4006⟩,⟨(R Z827 u79 79),(R u34 Z1814 34),Z2932,Z4090⟩,⟨Z1052,(R u34 Z2128 34),Z3321,Z1052⟩⟩,⟨⟨(R u39 Z316 39),Z1267,Z2374,Z3920⟩,⟨Z613,Z1503,(R Z2699 u120 120),Z4026⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),Z2971,(R Z4121 u107 107)⟩,⟨(R u18 Z1083 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3498,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1108 82),Z2228,Z3517⟩,⟨Z329,Z1280,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3925⟩,⟨Z626,Z1512,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4032⟩,⟨Z922,(R u34 Z1922 34),Z2991,Z4135⟩⟩,⟨⟨(R u1 Z104 1),Z1168,Z2266,Z3661⟩,⟨(R u1 Z420 1),Z1355,Z2499,Z3946⟩,⟨Z704,(R u34 (R u1 Z1666 1) 34),(R u56 Z2755 56),Z4051⟩,⟨Z962,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4155⟩⟩,⟨⟨Z194,(R u56 Z1198 56),(R (R u109 Z2325 109) u125 125),Z3813⟩,⟨Z498,(R u92 Z1430 92),(R u98 (R u82 Z2587 82) 98),Z3985⟩,⟨Z815,(R u98 (R Z1745 u66 66) 98),(R (R Z2855 u103 103) u120 120),Z4072⟩,⟨Z1023,Z2064,(R (R Z3224 u125 125) u128 128),Z1023⟩⟩,⟨⟨Z287,Z1239,(R u109 Z2359 109),Z3905⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u56 Z2652 56),Z4013⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),Z2947,Z4097⟩,⟨Z1063,(R u98 Z2154 98),Z3328,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1121 82),Z2233,Z3547⟩,⟨Z353,Z1286,Z2462,Z3931⟩,⟨Z650,Z1516,Z2730,Z4036⟩,⟨Z936,(R u98 Z1937 98),Z2997,Z4140⟩⟩,⟨⟨(R u65 Z126 65),(R Z1179 u95 95),(R Z2271 u107 107),Z3703⟩,⟨(R u1 Z426 1),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2525,Z3952⟩,⟨Z719,(R u98 (R u65 Z1692 65) 98),(R u56 Z2767 56),Z4057⟩,⟨Z966,(R u39 Z2016 39),Z3111,Z4160⟩⟩,⟨⟨(R u1 Z211 1),Z1203,Z2329,Z3849⟩,⟨(R u15 Z518 15),(R u92 Z1437 92),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3992⟩,⟨Z819,(R u39 Z1764 39),(R u56 Z2878 56),Z4077⟩,⟨Z1038,(R Z2089 u45 45),(R (R Z3228 u94 94) u125 125),Z1038⟩⟩,⟨⟨Z300,Z1251,(R u109 Z2364 109),Z3911⟩,⟨Z574,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2656,Z4017⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1855 39),(R (R Z2960 u123 123) u125 125),Z4101⟩,⟨Z1070,(R u98 Z2163 98),Z3447,Z1070⟩⟩⟩,⟨⟨⟨Z88,Z1141,Z2240,Z3602⟩,⟨Z400,(R u18 Z1297 18),Z2474,Z3935⟩,⟨(R u109 Z654 109),Z1606,Z2742,Z4042⟩,⟨Z941,(R u98 Z1944 98),Z3004,Z4144⟩⟩,⟨⟨(R u65 Z130 65),Z1184,(R u109 Z2306 109),Z3745⟩,⟨(R u65 Z446 65),(R u92 Z1421 92),Z2541,Z3956⟩,⟨(R Z723 u94 94),(R u98 Z1731 98),Z2788,Z4062⟩,⟨(R u18 Z982 18),(R u56 (R u39 Z2021 39) 56),Z3194,Z4167⟩⟩,⟨⟨(R u65 Z226 65),Z1214,Z2344,Z3895⟩,⟨(R u15 Z525 15),(R u92 Z1444 92),Z2623,Z4000⟩,⟨Z823,(R u34 Z1800 34),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4085⟩,⟨Z1046,Z2117,Z3317,Z1046⟩⟩,⟨⟨(R u39 Z310 39),Z1262,Z2369,Z3916⟩,⟨(R u92 Z597 92),(R (R Z1499 u95 95) u125 125),Z2681,Z4021⟩,⟨(R u82 Z906 82),(R u109 Z1898 109),Z2966,(R Z4117 u107 107)⟩,⟨Z1076,Z2185,Z3493,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2247,Z3635⟩,⟨Z405,(R u82 Z1322 82),(R Z2485 u128 128),Z3941⟩,⟨Z671,(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),(R Z2750 u125 125),Z4047⟩,⟨Z952,(R u39 Z1971 39),Z3016,Z4150⟩⟩,⟨⟨Z173,Z1190,(R u109 Z2315 109),Z3769⟩,⟨(R u65 Z452 65),(R u92 Z1426 92),(R u34 (R u18 Z2561 18) 34),Z3981⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1737 98),(R Z2805 u120 120),Z4066⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u56 Z2031 56),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1231 u120 120),(R Z2354 u45 45),Z3900⟩,⟨(R u15 Z531 15),Z1453,(R Z2644 u123 123),Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4091⟩,⟨Z1053,(R u34 Z2134 34),Z3323,Z1053⟩⟩,⟨⟨(R u15 Z317 15),Z1268,Z2375,Z3921⟩,⟨Z618,Z1504,Z2700,Z4027⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),Z2972,(R Z4122 u107 107)⟩,⟨(R u18 Z1087 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3500,(R u18 Z1087 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
