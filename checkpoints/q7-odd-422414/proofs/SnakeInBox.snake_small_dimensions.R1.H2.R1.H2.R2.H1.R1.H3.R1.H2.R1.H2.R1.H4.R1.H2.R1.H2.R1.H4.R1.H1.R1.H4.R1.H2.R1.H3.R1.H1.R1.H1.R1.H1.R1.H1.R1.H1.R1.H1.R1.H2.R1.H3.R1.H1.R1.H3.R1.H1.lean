import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12483674170) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 8855446076609772716176) (lf 66528306077753)) (node (node (lf 5301723147) (lf 16108003440) (lf 5301723147) (lf 5301723147)) (lf 101717107957911) (lf 1117012018828214424) (lf 3162407)) (node (lf 100615582834823) (lf 12617973920) (lf 958565) (lf 3539297)) (node (lf 2214830097) (lf 6241787981) (lf 110016382146554406048989228) (lf 126453501706256))) (node (node (node (lf 79187223900077411688054791) (lf 12214640694) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 132503030849681) (lf 7852433491) (lf 68727329366109)) (node (node (lf 82209907429036952849072140) (lf 133057014022256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416639157) (lf 8389369933) (lf 3391803)) (node (lf 7969822190145161576584) (lf 1630279) (lf 135805190037671) (lf 3285391)) (node (lf 123705863905425) (lf 44535523139599) (lf 132506990739632) (lf 126454038577176))) (node (node (node (lf 109961364447366) (lf 136351925076026) (lf 109961364447366) (lf 109961364447366)) (lf 102816619585683) (lf 5973368903) (lf 8657969249)) (node (lf 10134659219) (lf 1414163272303001642) (lf 53332287299617) (lf 3162443)) (node (lf 85772310036618) (lf 5973286983) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 15302295714) (lf 53331750412365) (lf 135805995344051) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 12148170901) (lf 5973286937) (lf 3244303)) (node (lf 117108525703317) (lf 68723570860077) (lf 1013431976714698912) (lf 3473751)) (node (lf 6936696433977169445004) (lf 5302231115) (lf 1630361895557480490) (lf 3473791)) (node (lf 3825606697) (lf 101553901350691461298487368) (lf 112434676557187076642734132) (lf 15033720928)))) (node (node (node (node (lf 1204363) (lf 1425509) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 7718215763) (lf 13872528070710125068344)) (node (node (lf 113809185431691) (lf 16644874360) (lf 113809185431691) (lf 113809185431691)) (lf 1107986675685277862) (lf 5570650139) (lf 3309867)) (node (lf 100065692762246) (lf 581699) (lf 2007269) (lf 3359079)) (node (lf 6509830161) (lf 7315496973) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 131953610063926) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 7852433429) (lf 14020102025498824900700)) (node (node (lf 114910844559497) (lf 16241361010) (lf 114910844559497) (lf 114910844559497)) (lf 16711622839) (lf 68725987057741) (lf 3326269)) (node (lf 1946378251) (lf 6912860231) (lf 1108013067185963174) (lf 3457393)) (node (lf 1335331) (lf 1504246261309063182) (lf 64329148555347) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 1876035) (lf 1812062219) (lf 1812062219)) (lf 6863008549520194945170) (lf 188022394601542) (lf 3227907)) (node (lf 10403111059) (lf 103916399648939) (lf 12987084341976047943712) (lf 3408207)) (node (lf 1286173) (lf 7047159881) (lf 136905372803273) (lf 3506553)) (node (lf 10846928731713944436742) (lf 62127843434569) (lf 1108019665060905138) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 15369764960) (lf 24740957921293) (lf 24740957921293)) (lf 16443187381) (lf 66526963769417) (lf 3490077)) (node (lf 1677910035) (lf 11658617006051033448476) (lf 63229100089443) (lf 3391835)) (node (lf 8117414157133615890572) (lf 5302214667) (lf 129207851638955) (lf 3309953)) (node (lf 10994520700901422022666) (lf 114912858316945) (lf 136905641074869) (lf 15436374118)))) (node (node (node (node (lf 1105927) (lf 16107552880) (lf 1105927) (lf 1105927)) (lf 96768768688294) (lf 7718199315) (lf 136905641238713)) (node (node (lf 113811198697611) (lf 131956831289446) (lf 113811198697611) (lf 113811198697611)) (lf 1515577) (lf 190221015138330) (lf 3309875)) (node (lf 84628054144109948558278664) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3211625)) (node (lf 53328528744465) (lf 15906480331) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 113262180548666) (lf 13355901063) (lf 13355901063)) (lf 92484965266054652776169490) (lf 14295916693) (lf 3129472)) (node (lf 1204243) (lf 136901614280857) (lf 123709890863261) (lf 3195205)) (node (lf 3959644179) (lf 98531217785703672605851654) (lf 1908841) (lf 3391859)) (node (lf 811043) (lf 114912858300559) (lf 1666395641519816754) (lf 11678220316))) (node (node (node (lf 5033385995) (lf 16643981379) (lf 5033385995) (lf 5033385995)) (lf 3825639475) (lf 1777753) (lf 3350935)) (node (lf 14161240211) (lf 846779546229620890) (lf 123710025179345) (lf 3539279)) (node (lf 85835946946058649289785356) (lf 14564335817) (lf 1925227) (lf 3391869)) (node (lf 127005338427527) (lf 62127843434513) (lf 2007157) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 133055940280416) (lf 86321394720907) (lf 86321394720907)) (lf 1499191) (lf 136904298930389) (lf 3440927)) (node (lf 3691192343) (lf 12685058205) (lf 133606435250403) (lf 3539291)) (node (lf 1812127759) (lf 129206509478091) (lf 129207784521898) (lf 10939924496)) (node (lf 129204361715851) (lf 123709085573265) (lf 16712130791) (lf 16107462768)))) (node (node (node (node (lf 4764852231) (lf 102266795671606) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 16242073746) (lf 1121531563521802424)) (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (lf 66524279136281) (lf 8389402717) (lf 3506487)) (node (lf 101715631349897) (lf 1745101) (lf 135805324288199) (lf 3441003)) (node (lf 10805813393) (lf 15906611405) (lf 132507057856689) (lf 113259898847256))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 133602945179827) (lf 16443482325) (lf 8658067569)) (node (lf 5570224147) (lf 33539064487979) (lf 1843297) (lf 3342661)) (node (lf 483355) (lf 113263121064070) (lf 66527500755017) (lf 3539315)) (node (lf 1859747) (lf 999913480378728590) (lf 134706483716307) (lf 113260167282716))) (node (node (node (lf 10403045515) (lf 15369617486) (lf 10403045515) (lf 10403045515)) (lf 7852204085) (lf 6510288969) (lf 3547567)) (node (lf 15944596496403) (lf 102816283967642) (lf 123709890896033) (lf 3293521)) (node (lf 121506840682651) (lf 14564270217) (lf 58830516477995) (lf 3359103)) (node (lf 3288670247) (lf 62128917192777) (lf 68727597867093) (lf 1335363))) (node (node (node (lf 43431850270731) (lf 15436914790) (lf 43431850270731) (lf 43431850270731)) (lf 1396146674501828630) (lf 123709622395033) (lf 3178789)) (node (lf 188423) (lf 12685025441) (lf 1876069) (lf 3440993)) (node (lf 157232310435854) (lf 128656552321162) (lf 68726792478797) (lf 113259361976336)) (node (lf 1053937981793255562) (lf 132506252353737) (lf 16577781943) (lf 16644333688))))) (node (node (node (node (node (lf 1138823) (lf 1425475) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 1728595) (lf 66528305946681)) (node (node (lf 5301723143) (lf 16241279077) (lf 5301723143) (lf 5301723143)) (lf 100617327796375) (lf 6241804363) (lf 3260711)) (node (lf 83573018345606) (lf 12617908384) (lf 1876195) (lf 3162467)) (node (lf 6509830173) (lf 7315529805) (lf 132507057873101) (lf 128652524994576))) (node (node (node (lf 9597689991) (lf 15369420854) (lf 9597689991) (lf 9597689991)) (lf 16174686353) (lf 6241853525) (lf 68727329366077)) (node (node (lf 82209907429036952849072136) (lf 136355548954736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101717107974297) (lf 6241755165) (lf 3440955)) (node (lf 7969822190145161560200) (lf 5302198343) (lf 127008828350631) (lf 3375473)) (node (lf 15100813465) (lf 44535523106831) (lf 132506990543024) (lf 128653061865496))) (node (node (node (lf 1138699) (lf 12483264570) (lf 1138699) (lf 1138699)) (lf 133603213631667) (lf 5973368855) (lf 14167680481138641338464)) (node (lf 10403094675) (lf 1414163272303001626) (lf 12987084341976316444752) (lf 3342667)) (node (lf 102265051635858) (lf 7047028807) (lf 136905372803303) (lf 3408249)) (node (lf 1368103) (lf 62127843434573) (lf 133605898215603) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 8120901657) (lf 3457297)) (node (lf 117110136316053) (lf 68723570860061) (lf 1013431976446263456) (lf 3490135)) (node (lf 8117288054694580748428) (lf 58829174317131) (lf 130307900334283) (lf 3506559)) (node (lf 7046897705) (lf 101553310987325458780586000) (lf 136905641320661) (lf 1876003)))) (node (node (node (node (lf 1335435) (lf 1876142) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 942163) (lf 13872528070709319761976)) (node (node (lf 96216999387271) (lf 1015909) (lf 96216999387271) (lf 96216999387271)) (lf 1107986675685277846) (lf 190221686292554) (lf 3326251)) (node (lf 1253401) (lf 614467) (lf 1892455) (lf 3424615)) (node (lf 18143888220177) (lf 100344827939109294114947084) (lf 62129722695761) (lf 9664692240))) (node (node (node (lf 11208351879) (lf 133053121708086) (lf 11208351879) (lf 11208351879)) (lf 63225878470707) (lf 14564368595) (lf 14020102025498824900668)) (node (node (lf 6493974569610265067656) (lf 16644014200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 136901614297241) (lf 68725987057693) (lf 3350935)) (node (lf 3959660571) (lf 5302181895) (lf 1044962122311188646) (lf 3482023)) (node (lf 319523) (lf 1504246261309030414) (lf 64329148424243) (lf 10201563160))) (node (node (node (lf 2885804043) (lf 15435874371) (lf 2885804043) (lf 2885804043)) (lf 8929043885775664726162) (lf 188022394601494) (lf 3260675)) (node (lf 12013723795) (lf 103916399648923) (lf 123710025212121) (lf 3440975)) (node (lf 33537319477275) (lf 14027399367) (lf 1080992019110461640) (lf 3187075)) (node (lf 10847144904496058220550) (lf 44535523123217) (lf 9076897096180008894642) (lf 10469998620))) (node (node (node (lf 42333143965709) (lf 126458870415456) (lf 42333143965709) (lf 42333143965709)) (lf 12685058197) (lf 53332287234073) (lf 3522845)) (node (lf 1677910023) (lf 12685107381) (lf 106993846205060452603936802) (lf 3440987)) (node (lf 2214813719) (lf 58829174300683) (lf 129758144512202) (lf 83572547584016)) (node (lf 10994736873683535806474) (lf 123709085573321) (lf 1103514964915290292) (lf 15704342563)))) (node (node (node (node (lf 2617319431) (lf 16241770610) (lf 2617319431) (lf 2617319431)) (lf 96768768688270) (lf 133604958691475) (lf 136904835801273)) (node (node (lf 113811198697607) (lf 133056342933606) (lf 113811198697607) (lf 113811198697607)) (lf 66524279136309) (lf 1810525) (lf 3359031)) (node (lf 84628054252200188107210772) (lf 1679561) (lf 1612345848116068390) (lf 3309929)) (node (lf 88521223381137) (lf 14832771277) (lf 13577380161132188794928) (lf 11678187544))) (node (node (node (lf 13356032135) (lf 123157785346106) (lf 13356032135) (lf 13356032135)) (lf 92487031319405306755432466) (lf 14832836821) (lf 2023647)) (node (lf 1543675923) (lf 16711622809) (lf 121510263619740) (lf 3227973)) (node (lf 221203) (lf 127007486189767) (lf 66528037642343) (lf 3424627)) (node (lf 1368227) (lf 113813078204559) (lf 1666395641519685682) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 1015875) (lf 5033517067) (lf 5033517067)) (lf 4094074931) (lf 6510288981) (lf 3449251)) (node (lf 14161436819) (lf 103366643826858) (lf 123710025179297) (lf 3178833)) (node (lf 85837127537679366701088780) (lf 15638077641) (lf 59930565173323) (lf 3416479)) (node (lf 819750800901554310) (lf 62128917192781) (lf 68727597867123) (lf 12215148598))) (node (node (node (lf 112159850864778) (lf 136354475212896) (lf 112159850864778) (lf 112159850864778)) (lf 31339772796951) (lf 123709622493337) (lf 3473695)) (node (lf 3691175955) (lf 103916332548252) (lf 1053968771944571042) (lf 3318163)) (node (lf 1288047087359016974) (lf 129206375243915) (lf 1941613) (lf 11678122000)) (node (lf 129205167022219) (lf 132505178595473) (lf 16712130743) (lf 16241279011)))) (node (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (lf 62125695672337) (lf 1744981) (lf 1121531562716496056)) (node (node (lf 44532435656719) (lf 133056611369066) (lf 44532435656719) (lf 44532435656719)) (lf 66524279119897) (lf 6510321693) (lf 3522871)) (node (lf 6789122479188201341064) (lf 1876173) (lf 135805324288167) (lf 3457387)) (node (lf 123705863938193) (lf 15906480269) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 128655343566906) (lf 84122371432583) (lf 84122371432583)) (lf 102816485367955) (lf 14832803989) (lf 8658067553)) (node (lf 3422773267) (lf 33539064487963) (lf 53332555800657) (lf 3162439)) (node (lf 3959644179) (lf 126457260597382) (lf 66527500754985) (lf 3309941)) (node (lf 10773348927599370633250) (lf 999913480378695822) (lf 134706483716275) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 7852236853) (lf 8120967257) (lf 3383707)) (node (lf 46731190542357) (lf 1548349) (lf 123709622460577) (lf 3359063)) (node (lf 103914386186381) (lf 15638012041) (lf 1630362445917470794) (lf 3383707)) (node (lf 3825541159) (lf 53331750363153) (lf 68727597867061) (lf 13825064995))) (node (node (node (lf 1140973575) (lf 15704342629) (lf 1140973575) (lf 1140973575)) (lf 1396146674501730326) (lf 136904298930329) (lf 3195173)) (node (lf 450583) (lf 12416589985) (lf 827491) (lf 3473761)) (node (lf 157231907782670) (lf 1679437) (lf 68726792478765) (lf 123154966773776)) (node (lf 1053944578863022218) (lf 123709085524113) (lf 1117028513516142774) (lf 1015843))))) (node (node (node (node (node (lf 1204359) (lf 13825851470) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 696403) (lf 13872528070710125199448)) (node (node (lf 9961593089371192508422) (lf 16242221170) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 135801968320663) (lf 6241804315) (lf 3309863)) (node (lf 100065759912082) (lf 12349472928) (lf 1908965) (lf 3309923)) (node (lf 2214797329) (lf 5436448781) (lf 130307833233612) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 1466419) (lf 7852466261) (lf 68727329235005)) (node (node (lf 79724190736521) (lf 16107143280) (lf 79724190736521) (lf 79724190736521)) (lf 136901614297269) (lf 8389369885) (lf 3506491)) (node (lf 1269787) (lf 56630151028807) (lf 135805189808295) (lf 3408241)) (node (lf 15100813457) (lf 43435743043599) (lf 132506722107568) (lf 131951596797976))) (node (node (node (lf 1006739467) (lf 13825065027) (lf 1006739467) (lf 1006739467)) (lf 133602945163411) (lf 5973270551) (lf 3162371)) (node (lf 12013707411) (lf 1414163272302936090) (lf 12987084341976316444704) (lf 3490125)) (node (lf 102265051635850) (lf 5973352521) (lf 132506789404873) (lf 3424633)) (node (lf 56628540153895) (lf 44535523155985) (lf 1108019665061036242) (lf 131951865233436))) (node (node (node (lf 7453250302387237781643) (lf 13825441870) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685090997) (lf 66526963769429) (lf 3424537)) (node (lf 954862087519248530) (lf 68723570810909) (lf 1013430876934635680) (lf 3539287)) (node (lf 8117414157133615939732) (lf 7181279307) (lf 130307900334251) (lf 3539327)) (node (lf 1400875) (lf 123709085573325) (lf 136905641320629) (lf 1335397)))) (node (node (node (node (lf 1335443) (lf 15436464230) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 679955) (lf 136905775456473)) (node (node (lf 113809185431687) (lf 1876092) (lf 113809185431687) (lf 113809185431687)) (lf 1107986675685179542) (lf 190221686292506) (lf 3162419)) (node (lf 48930482233367) (lf 680003) (lf 56631493189671) (lf 3457383)) (node (lf 53328528777241) (lf 14027432139) (lf 62129722499121) (lf 85772107743256))) (node (node (node (lf 13355835527) (lf 136351656640566) (lf 13355835527) (lf 13355835527)) (lf 63225610002451) (lf 14832804051) (lf 14020102025498824769596)) (node (lf 7674566190327676371080) (lf 12416622745) (lf 68725718556701) (lf 3547567)) (node (lf 237595) (lf 56630151012359) (lf 1108013067185733798) (lf 3506545)) (node (lf 352291) (lf 1504245711217672206) (lf 63228563054643) (lf 10469269532))) (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 8929061900174174208146) (lf 188022394503190) (lf 3293443)) (node (lf 14161207443) (lf 103916399583387) (lf 123710025212113) (lf 3457359)) (node (lf 51129505521691) (lf 14564270279) (lf 1117020816129425608) (lf 3219847)) (node (lf 100617059360903) (lf 62128917192783) (lf 1099011914909499570) (lf 1425443))) (node (node (node (lf 9887652997286160605194) (lf 128657893703776) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 16443220149) (lf 66526963769369) (lf 3359007)) (node (lf 3691192343) (lf 12685107357) (lf 106994141352965631956762658) (lf 3473755)) (node (lf 2214813711) (lf 7181262859) (lf 129758144512170) (lf 85771570872336)) (node (lf 102816082649227) (lf 132505178595529) (lf 1117027413064843444) (lf 15704809578)))) (node (node (node (node (lf 1543626759) (lf 16644423800) (lf 1543626759) (lf 1543626759)) (lf 96768768655502) (lf 16242082003) (lf 1121531563521933528)) (node (node (lf 783705509597364358) (lf 136354877866086) (lf 783705509597364358) (lf 783705509597364358)) (lf 31339772715033) (lf 6510321749) (lf 3408183)) (node (lf 84628054252200188107210760) (lf 1745097) (lf 1612345298024710182) (lf 3359083)) (node (lf 10805813401) (lf 15906513101) (lf 13577380161131920359472) (lf 100065759117336))) (node (node (node (lf 13745036271623) (lf 12483076154) (lf 13745036271623) (lf 13745036271623)) (lf 102816619602099) (lf 16443449557) (lf 2015454)) (node (lf 1812127763) (lf 1116994424628740248) (lf 15101321423) (lf 3260741)) (node (lf 3959644171) (lf 113812943986823) (lf 62129454243913) (lf 3473779)) (node (lf 1400995) (lf 999913480378728646) (lf 1666395090623021106) (lf 102265050841116))) (node (node (node (lf 10403029131) (lf 123159127523406) (lf 10403029131) (lf 10403029131)) (lf 7852171315) (lf 8120901717) (lf 3482023)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 123710025113761) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 14027399305) (lf 59930565173291) (lf 3441021)) (node (lf 1035923583015338118) (lf 53331750395921) (lf 66528306159669) (lf 12482723875))) (node (node (node (lf 112160656171146) (lf 15033401440) (lf 112160656171146) (lf 112160656171146)) (lf 30239992635415) (lf 136903762026649) (lf 3490079)) (node (lf 188435) (lf 12685090993) (lf 1089997568963535010) (lf 3375457)) (node (lf 157232310468630) (lf 129206509461643) (lf 68727060930667) (lf 100065222246416)) (node (lf 837765199679471754) (lf 132506252353741) (lf 16577880295) (lf 16241680498)))) (node (node (node (node (lf 4764917767) (lf 113261912113206) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 44531361882121) (lf 136355146301546) (lf 44531361882121) (lf 44531361882121)) (lf 11511025036863824265240) (lf 8389369941) (lf 3211577)) (node (lf 7969822190145161576596) (lf 1876181) (lf 128108608413863) (lf 3539307)) (node (lf 15100813469) (lf 1695823) (lf 132506789224625) (lf 10201374744))) (node (node (node (lf 83572548509830) (lf 131953878499386) (lf 83572548509830) (lf 83572548509830)) (lf 133603213615283) (lf 16443416725) (lf 8658034801)) (node (lf 5570256915) (lf 33539064422427) (lf 53332555800609) (lf 3293511)) (node (lf 102814874558611) (lf 1646665) (lf 66528037642313) (lf 3342709)) (node (lf 1482915) (lf 999912930287337614) (lf 134706483585203) (lf 10469810204))) (node (node (node (lf 13624270987) (lf 128656685744206) (lf 13624270987) (lf 13624270987)) (lf 12416622771) (lf 6510288921) (lf 3424519)) (node (lf 86321931657363) (lf 68723570860085) (lf 1013431976714764496) (lf 3408215)) (node (lf 121508719763613) (lf 8560262142083443769480) (lf 1630362445917470762) (lf 3408255)) (node (lf 2751782921) (lf 62127843385361) (lf 112434528969722038816768052) (lf 13825761358))) (node (node (node (lf 43431850270727) (lf 15705350250) (lf 43431850270727) (lf 43431850270727)) (lf 1396146124410372118) (lf 136903761928345) (lf 3309861)) (node (lf 3691175943) (lf 103366442483872) (lf 860261) (lf 3490145)) (node (lf 1318945) (lf 5436448843) (lf 68727060930637) (lf 9664503824)) (node (lf 8633913991695749628042) (lf 132506252353681) (lf 2039929) (lf 1335420))))) (node (node (node (node (node (lf 1335431) (lf 15033811040) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 7718215763) (lf 13872528070710125199416)) (node (node (lf 96216999387275) (lf 16643981413) (lf 96216999387275) (lf 96216999387275)) (lf 828762948696850582) (lf 6241738779) (lf 3162411)) (node (lf 100065759912070) (lf 103366442483872) (lf 1941733) (lf 3342691)) (node (lf 6509830169) (lf 7315628109) (lf 131957302001868) (lf 133050571571216))) (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 32439284441139) (lf 7852499029) (lf 68726792364093)) (node (node (lf 88520417992841) (lf 136355683172466) (lf 88520417992841) (lf 88520417992841)) (lf 12416639129) (lf 68725987057749) (lf 3522875)) (node (lf 1946378259) (lf 6912811079) (lf 1108013067185963206) (lf 3441009)) (node (lf 1008894837687255184) (lf 1504246261309063238) (lf 1990771) (lf 133051108442136))) (node (node (node (lf 2885787659) (lf 15033172035) (lf 2885787659) (lf 2885787659)) (lf 133603213598867) (lf 5570617367) (lf 3187075)) (node (lf 14161191059) (lf 1414162721943142426) (lf 12987084341976316379168) (lf 3359055)) (node (lf 102264984453258) (lf 7047094345) (lf 136904835915977) (lf 3449251)) (node (lf 56628540137479) (lf 53331750412361) (lf 1108019665061036210) (lf 133051376877596))) (node (node (node (lf 15944059559947) (lf 15033213024) (lf 15944059559947) (lf 15944059559947)) (lf 12416622741) (lf 53332287332377) (lf 3391773)) (node (lf 1237015) (lf 68723570745373) (lf 1859683) (lf 3359067)) (node (lf 8117414155484147122316) (lf 7181295691) (lf 130307900137643) (lf 3277185)) (node (lf 58827831861259) (lf 132505178595533) (lf 134706483601589) (lf 15435874339)))) (node (node (node (node (lf 89070240874630) (lf 15704899690) (lf 89070240874630) (lf 89070240874630)) (lf 96218744414351) (lf 7718199315) (lf 136905641238745)) (node (node (lf 113811198713999) (lf 128658296356966) (lf 113811198713999) (lf 113811198713999)) (lf 1107986125593821334) (lf 190221686226970) (lf 3277107)) (node (lf 48932092911641) (lf 811075) (lf 1612345848116297798) (lf 3506535)) (node (lf 53328528777233) (lf 14832738507) (lf 13577380161132188991568) (lf 10200834072))) (node (node (node (lf 11208417415) (lf 12214829110) (lf 11208417415) (lf 11208417415)) (lf 63225878437907) (lf 16443416787) (lf 14020102025498287898684)) (node (lf 7674638247921714299016) (lf 16711622837) (lf 123709890928797) (lf 3178821)) (node (lf 3959660571) (lf 6912794631) (lf 1108012517094375590) (lf 3359091)) (node (lf 417827) (lf 114912858300615) (lf 1666395641519816786) (lf 10940022812))) (node (node (node (lf 2885902347) (lf 16241279043) (lf 2885902347) (lf 2885902347)) (lf 1482805) (lf 188021991850006) (lf 3326211)) (node (lf 12013756563) (lf 102816351084699) (lf 123710025212065) (lf 3490127)) (node (lf 33537050976269) (lf 15638012103) (lf 1117024664621449416) (lf 3375485)) (node (lf 127005875364007) (lf 53331750412305) (lf 1108019114164240562) (lf 1425571))) (node (node (node (lf 9887797121270329483274) (lf 131956428636256) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 9002857885867424759956) (lf 66526426767385) (lf 3408159)) (node (lf 204823) (lf 103916399665309) (lf 106994141370980030466244642) (lf 3490139)) (node (lf 2214780943) (lf 99740291179273090748661770) (lf 129758144315562) (lf 9663963152)) (node (lf 129205167055019) (lf 132506252353743) (lf 16712130803) (lf 16107044899)))) (node (node (node (node (lf 2617368583) (lf 1425532) (lf 2617368583) (lf 2617368583)) (lf 96218677297294) (lf 14228807826) (lf 1121531563521933496)) (node (node (lf 927820697673220230) (lf 15436054630) (lf 927820697673220230) (lf 927820697673220230)) (lf 66524279136297) (lf 6510321741) (lf 3424567)) (node (lf 119307817394327) (lf 1876169) (lf 128108608643239) (lf 3391851)) (node (lf 123705863938201) (lf 14027432077) (lf 132507057856721) (lf 102264782405656))) (node (node (node (lf 22541666230281) (lf 15369453626) (lf 22541666230281) (lf 22541666230281)) (lf 100617462112403) (lf 14564368533) (lf 8658067577)) (node (lf 3422740499) (lf 1531963) (lf 15034212558) (lf 3293509)) (node (lf 221195) (lf 127007486173319) (lf 62129454243881) (lf 3506547)) (node (lf 1466531) (lf 936862535504150670) (lf 135806129692899) (lf 10469531676))) (node (node (node (lf 13624254603) (lf 13825253454) (lf 13624254603) (lf 13624254603)) (lf 4094107701) (lf 5973385241) (lf 3514795)) (node (lf 1220629) (lf 103366643761306) (lf 123709890961569) (lf 3244369)) (node (lf 85837127663781805736280076) (lf 15638143177) (lf 59930564976683) (lf 3506557)) (node (lf 1035927981061849222) (lf 62127843418129) (lf 68727329415253) (lf 12483584058))) (node (node (node (lf 1171471) (lf 15435874405) (lf 1171471) (lf 1171471)) (lf 1396146674501828646) (lf 136904298930377) (lf 3522847)) (node (lf 3691175943) (lf 12685090977) (lf 1089999767986790562) (lf 3408225)) (node (lf 157232310468622) (lf 113263389532298) (lf 62129722712141) (lf 102264245534736)) (node (lf 1053944579064422562) (lf 123709085556881) (lf 16577880247) (lf 16643981347)))) (node (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 16174686383) (lf 6241820755) (lf 70926889361469)) (node (node (lf 82208726765350394861289480) (lf 15704490090) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11511308765289750364200) (lf 6241820701) (lf 3359035)) (node (lf 7969822186296669536392) (lf 125358554317000) (lf 135805190037703) (lf 3309933)) (node (lf 10805780625) (lf 44535523139655) (lf 132506990739664) (lf 15369175064))) (node (node (node (lf 109960827576454) (lf 133053390143546) (lf 109960827576454) (lf 109960827576454)) (lf 133602810945683) (lf 9003002018649834406036) (lf 8658034785)) (node (lf 5570453523) (lf 32439015923739) (lf 53332555735073) (lf 3342663)) (node (lf 102814874558603) (lf 5436416071) (lf 66528037642281) (lf 3252619)) (node (lf 1876149) (lf 1712209) (lf 135805995344083) (lf 15369207836))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 12685058227) (lf 8120901705) (lf 3244301)) (node (lf 117110136283283) (lf 33539064438813) (lf 1013431976714764448) (lf 3424599)) (node (lf 121508719730837) (lf 1663051) (lf 1630362445917274154) (lf 3441023)) (node (lf 7046766631) (lf 62128917192721) (lf 112434676543674628493180980) (lf 15033172003))) (node (node (node (lf 5301739535) (lf 16107044965) (lf 5301739535) (lf 5301739535)) (lf 101717107957927) (lf 1008925627771322520) (lf 3326245)) (node (lf 100615582834835) (lf 12617973936) (lf 893029) (lf 3514795)) (node (lf 2214830105) (lf 6241755211) (lf 68727060930605) (lf 15369109520)) (node (lf 4094009387) (lf 8855378520966094717072) (lf 66528306077785) (lf 12215238710))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1442456c3cd074d 0xc7a457c1ab0362 0xd2c1dc48b186a2 0x1d6c38448b3877a) (w 0x22de3ad866c916b 0x22e6435853310e5 0xb5245dc13902e9 0x1d1c3a248bd824a)) (q (w 0x1c9e3a38726917f 0x4e441948c18e8a 0x231627885269187 0x1be2463c5331019) (w 0x232e3a288c98e8e 0x14cc30248cd8992 0x234609c8838919f 0x18c245bc8b70de9))) (q (q (w 0x1d02469c65b0eb2 0x1d6c3ac48d58eb6 0x18c446cc6f511af 0x1d0246ec4c911b7) (w 0x14cc467850f116a 0x1a7e3ad869e916b 0x237e44883df0f01 0x6ec35b86f30cf9)) (q (w 0x195438648e18622 0x1d02472c51511c7 0x239e31888d791ae 0x1d0430348e9919e) (w 0x1a4e46a869291d7 0x1d64476c75b0e45 0x19da477c6310b2a 0x7bc10b48f18cb2)))) (q (q (q (w 0x23d6121828a91e7 0x23de08081cd0519 0x1d9247cc7630c61 0x19dc47dc6310cb2) (w 0x23fe07d88ba91fb 0xa2a480c3210775 0x4e40bb490381ce 0x6dc123800e920b)) (q (w 0x1a363a5868c920f 0x18aa484c2690bd9 0xb7631b85db05ba 0x1c262c788ed0e11) (w 0x14cc30588c10b21 0x22f2485c6370aea 0x3b40bc48bd85b6 0x974124490d830e))) (q (q (w 0x24462a185a0921f 0x14a2489c73f0d65 0xbb44214915839e 0x246615681c0922f) (w 0x246e3a887530ded 0x1d3a48ec3ef09c5 0x1bfc37e465b8cb6 0x248639586cc923f)) (q (w 0x248e31883ab0ec2 0x2224159847b0c39 0x138a492c5050a12 0x1bfc367492787f2) (w 0x194e32986969253 0x131a336c65b0cd9 0x4fc0074697916e 0x1d6c373492b827a))))) (q (q (q (q (w 0x1a92496c6f50dcf 0x1d4c350492f8cae 0x1bba498c66f0d43 0x1b9c3a7492f925e) (w 0x24d63fe800e9267 0x3a3f0c7e1001d 0xbcc18047d78fae 0x24e63af8630926f)) (q (w 0x50a47dc8fb0d35 0xc7a0a1c1450012 0x195c34c414587ca 0x24f633a827b1277) (w 0x19c449fc7470dbd 0x1b6a4a1c44d1283 0x251e3a089458eb6 0x9f24a4c6530ce1))) (q (q (w 0x24ee11586751276 0xa3a3e9c7d3001d 0x116c416494b839e 0x251437a494d903e) (w 0x25463a98750929f 0x70232bc6570ce9 0x5ca3fec88d0ffa 0x1abc18849539286)) (q (w 0x6ec328867e92ab 0x19fe2fb86348ca3 0x14244abc5e50381 0x171a4acc1b30c32) (w 0x2576281895b8a12 0xb544afc05f05a5 0x201c0f687e092c3 0x25960f7856e92c7)))) (q (q (q (w 0x1a524b3c21f05fd 0x9f416189698d42 0x25b6278856c92d7 0x1b1a4b7c4b50c69) (w 0x1d4c37449718eb6 0x22924bac6dd12e7 0x19ca4bbc817043e 0x25ee1d589799242)) (q (w 0x25f631d863710e5 0x25fe31e864110e5 0x7024c0c8e30dc1 0x1e924c1c61904da) (w 0xa224c2c7ab0c72 0x260c4c3c1b3036e 0x17f423d85f3124a 0x249615381a30602))) (q (q (w 0x9ac21d815f01c9 0x20144bd817882bf 0xed41c7831e9313 0x97c144498b89c2) (w 0x263e4a18178931b 0x57a4c5c3e51315 0x26340e040c18182 0x14b20afc987039e)) (q (w 0x14cc2894987839e 0x1f763ee800e931b 0x3924c8c4e910d9 0x4b43dd40e584c2) (w 0x140c28485c49327 0x265e0f68212932b 0x15320eac1b303a9 0x26662d185a106a6)))))) (q (q (q (q (q (w 0x266e41c812b0f81 0x5e23b1c6ff0ec5 0x18fc451499d91fa 0xb4a4cfc97f10de) (w 0x185a4d0c2eb046a 0xa2a4d1c5050a12 0x16924d2c0ff0482 0x1ca24d3c35106ae)) (q (w 0x15bc27b46558caa 0x116c40a49a980c2 0x1eec25288749357 0x141c1ca8586935b) (w 0xc5418c8400935f 0x1cce3a387329363 0xe341bc46a38d46 0x1c524d9c3bb077a))) (q (q (w 0x1d6c397471591da 0x1c5638a855c91db 0xbca32dc65b0e5d 0x141c2c2472f84ca) (w 0x97413282d4936b 0x26e64a88742936f 0x19e44ddc74b0c89 0x1cc24dec1bb0002)) (q (w 0xd6401f47318ea6 0x191c3228000937f 0x191e1a5833a8c8b 0xeea392c9510e49) (w 0x174c2d949c18062 0xb044b4827c9387 0x1a4c30549698456 0x191c1dc469384f6)))) (q (q (q (w 0x7ec10b4647877a 0x6cc0da8216938b 0x1a9a4e2c9c5138f 0x174c31646598cb2) (w 0x2726273856a8d4f 0x272e0dc850309e9 0x20ca4e6c4ab0c51 0x273e112822b05b2)) (q (w 0x274602f80610ae1 0x274e02d805d0ae1 0x84a4eac8cb0c15 0xf7c2ca49d783de) (w 0x17c42f784f493b3 0x17dc2fc84f493b7 0x2776395871a89eb 0x277e10b802f03ad))) (q (q (w 0x1c5a4f0c22b0585 0x15cc2cf47178ea6 0x1b063a586c093c7 0x13724f2c5d310c9) (w 0x14c430549e787de 0x27ae10c859293d3 0x164a4f6c5750c5d 0x1d1c38549ef8aea)) (q (w 0x27ce219831e93e3 0x235630488d50d8d 0xc7a4fac54d0b3d 0xd3418f49f788ee) (w 0x186c13485ea93f3 0x118c30449fb8c2a 0x27fe2a5861493fb 0x157a500c1f1042d))))) (q (q (q (q (w 0xfac0a24a0393ba 0x28161f783b4828b 0x3a503c1d5051d 0x86418247918f22) (w 0xc1413283029413 0x44dd86ae9417 0x97c18049bb8622 0x12ca506c90f0492)) (q (w 0xfe418f4a0f85da 0x185428489fa9423 0x138c1c984de9427 0xc4c18c8481142b) (w 0x286612182d8942f 0x286e270835109bd 0xce2279c50309e5 0xf7c2644a1d869a))) (q (q (w 0x288633f87fe943f 0x1bfc3964a2381e2 0x90c2fb828e944b 0x28a621c85c4944f) (w 0x5d4515c8b70989 0x28be0778174945b 0x272a518c2430b9d 0x8dc1454a338a46)) (q (w 0x28de3a9866e946b 0x28e631888d70c11 0x236c2624a3b8ba6 0x28fe4b9875c947b) (w 0x1264520c6310916 0xda44dd4a438c76 0x24c41624a4586c2 0x29260958a2f148f)))) (q (q (q (w 0x252613c894902f1 0x156a2c2c3990b09 0x12d45024a4b8aea 0x29362a185a4940b) (w 0x293e226894f0991 0x1ba2528c1950601 0x123c45d8a37946e 0xe842474a538272)) (q (w 0x1d4c33b86e902f6 0x29563b2875d0d5a 0xf8c18889130dad 0x103420289ba9227) (w 0x143c29b81c894af 0x1d843184a598a2a 0x1c3452ec72b14b7 0x1bcc3428a590e1b))) (q (q (w 0xca407c80010c9a 0x295c22780f506d2 0x143c1d580170a6a 0x1b7c38586cd0a2a) (w 0x1d7c3b087470e56 0x29661b083690652 0xc7a52fc5f10c2d 0x27da530c47908e6)) (q (w 0xfd450849f788e2 0xd9c096848e9423 0x29962c2859e94c7 0x1c6e38d872b0dd9) (w 0x299e131826d05a5 0x5d245bc8b70991 0x23343054a698256 0x250a466c53308da))))))) (q (q (q (q (q (q (w 0x29ae51780ef08ba 0x29b63b581810f19 0x1312537c499091d 0x1b0a496c48d125a) (w 0x41b7864f0d56 0x29ce51286fc94e3 0x163a53ac2430b8d 0x17b253bc53507b2)) (q (w 0x98c0e9827f0c36 0x105c29485c50b9e 0xce450e8315069e 0x70250ec4f10c66) (w 0x8e40e04a798bce 0xc7c53c85c714f7 0x98c2f64a7d8c66 0x105c53fc5c50b9e))) (q (q (w 0x74c53e83150a8e 0x202c3e785270a5e 0xdcc50e84f10c66 0x202c3e7857106ea) (w 0x9221b9c00909e2 0x17142e781f30bce 0x18cc3e784f106e6 0x8942e443738012)) (q (w 0xc1411185868bcf 0x23ee47d8278943b 0x68408e80e30381 0x297436640e388e6) (w 0x179a540c3ad14fb 0x1a6430482790ba2 0x1b8c3ad86ff0e82 0xca4231844d0db6)))) (q (q (q (w 0xdcc406863301da 0x179e3ff87930532 0x5d2541c0e10f61 0x24640714a8591fa) (w 0x38e40587cf007e 0x202c3e789190241 0x2a2603f899c950f 0x2a1c0be81a10ee6)) (q (w 0x42407d847301c6 0x179c3ff8009096e 0x9740e040e3900a 0x2a1e31985e78c32) (w 0x14c430b829104f1 0x1bfc34c870f0a1e 0x1ffc319844d0dc6 0x3c43c94a8b844a))) (q (q (w 0x11441948a8b08ea 0x17142e484e7150e 0x18cc40587cf0bc6 0x205a545c80d0ffe) (w 0x23242624a8d8c6e 0x2a3407148c98dbe 0xdcc4028a8b102a 0xefc03b83b681c7)) (q (w 0x12d44038a4f131e 0x1c044788a2e9517 0xefc3d884c9025a 0x22403283b700e2) (w 0x19625a8807030e 0x1314547c499102d 0x61c549c8db1523 0x114423a8a958f26))))) (q (q (q (q (w 0x1f3c2f185c9150e 0x12d440386331016 0xfcc4668810952f 0x61c04483b7077e) (w 0x2432466c4b5100e 0x295c03b844b1282 0x3ec1df83d5076e 0xcbc466877311ba)) (q (w 0xa640c38a8b064e 0x10c40487cd1006 0x233607d84b5100e 0x1bf42998a250b1d) (w 0xefc1f984c91022 0x201c4068089076e 0x25040bc4a25896a 0x295c03b8a998896))) (q (q (w 0x2a6e1df83d5076e 0xcbc512877311ba 0x1f344018a8b064e 0x203402185731012) (w 0x2a7607d84b5100e 0x3841db80a90235 0x1ec40448919060a 0x5f40c481830ee6)) (q (w 0x26ac4668793153a 0x202c3e78a97102a 0x2a625a8807101a 0x2a4466c63b102d) (w 0x12d419d8109100e 0xdcc3ff800901c6 0x1e4c0c388dc8153 0x1724543845108ea)))) (q (q (q (w 0x18cc40587cf0bc6 0xdce45b817481c7 0x6243b983f3135d 0x250e4a18174916f) (w 0x123a54bc4b9096d 0x29141d38a9d8702 0x117c2068a9f94ae 0x5ec226844f0106)) (q (w 0x2a8e0f98a189543 0x2a962788a790b89 0x2a9e319880b0f9e 0x2a6a554c3c70991) (w 0x1dcc54dc327065e 0x1940c38a6b06e6 0x114423a879301de 0x17142e48565150e))) (q (q (w 0x1f3c3e688030bc6 0x10c319880b1012 0x19625a8807101a 0xc4437a83db0991) (w 0x28f43ac84970eb6 0x193c35586b90c62 0x200c07c80f50002 0xdca1edc8090f9a)) (q (w 0x1dcc1ed8a8b1536 0x20243e68803144a 0x201c40680430ae6 0x28721edc139096a) (w 0x6243c98773054e 0xf6c512c17d030e 0x4e403288151356 0xc6440584b5100e)))))) (q (q (q (q (q (w 0x19655188010836 0x172454389f7096d 0xc6440587cf0bc6 0x2a9c19d80650c66) (w 0x14e42874a8b8152 0x1bcc38284ef148a 0x124c51e4a9b8c9a 0x145429d81c89557)) (q (w 0x1c1434284ef0a1e 0x3d4000864d0de6 0x19dc385817501f2 0x1d943af86ad0e8e) (w 0x1f3440186310272 0x10c2a885a71012 0x205440283291002 0x1c14277850e8a77))) (q (q (w 0x454d83ac955b 0xca407c80f502de 0x1c2c3668aa11537 0x1cac33b86e90dbe) (w 0x1d8435687530e8e 0x4e43b2875d0ebe 0x2a2c40a853b0c62 0x200403288050652)) (q (w 0x20243e688031546 0x10c20d85510b4e 0x2a9c406833b04e2 0x3bc1b940658152) (w 0x11d43c981870a77 0x178c2e48a8708a2 0x494319880b0f9e 0x90c1ed88009517)))) (q (q (q (w 0x126431485d10b92 0x1bf437f88170eae 0x18cc20d85730992 0x22dc1df84b5100e) (w 0xefc54588151356 0x16425a83b7100e 0x1e4c0c38a6a87b7 0x2a1c4fb8475100e)) (q (w 0x202c3e785e30b92 0xca409286330632 0x172245bcaa7101a 0x29ae319824314f2) (w 0x72432686f30d09 0x1454287800103be 0x22ec38580f901ea 0x1bfc3af86750e8e))) (q (q (w 0x29ac40088f90c62 0x202c3e787cd1006 0x15c427382710086 0x2034402832900be) (w 0xff43b94a8b954e 0x2044228807f09ca 0x2a6c299844d02f6 0x1b8c3a3870b0a1e)) (q (w 0x1bfc3af86750d9e 0x50c47c8631095e 0x5f454b880714d6 0xca445b88151516) (w 0x15c427383db100a 0xcec032812500be 0x20243e787cd1006 0x106c2a885a71016))))) (q (q (q (q (w 0x2a4553880d0086 0x19646688068087 0x178c2e48a8713ee 0x10c054ca8d102a) (w 0x18cc18c880b0f9e 0xf6e3ae86308087 0x18ac45bc7510ea6 0x2a2e0c3879294d7)) (q (w 0x129416d81670f61 0x1d3c54dc6290c56 0x2a3431887590eb6 0x10f421c8815102e) (w 0x158c2e285d10bc6 0x15cc021805700c2 0x1dc4ce40438c66 0x38c1df83b700af))) (q (q (w 0xc644fb8807030e 0x2a1c23a879301e2 0x202c31985e30b92 0x1d8c37140e38f9e) (w 0x2a8622687638c62 0x38c4028aa38652 0x114423a879301e2 0x13c4543880d0676)) (q (w 0x202c2f185c50b92 0xb62071c7cf0c66 0x18cc48385cf0aca 0x2abe47e88ba954f) (w 0x1e4c3b989191439 0x2abc0be81870312 0x1f3c25a880701f6 0x117c54f4a1d9016)))) (q (q (q (w 0x113422780810106 0x1ba436f86cd02f6 0x1d4c3a3872b0cee 0x1d743af87610d5a) (w 0x18c407d81390eca 0x200450e88050652 0x20243e68803154e 0x3c058841b0632)) (q (w 0x2a7e40688150f9e 0x60c3a986f70989 0x24ac31487b10ea2 0x201c40089ab0932) (w 0x15cc3e784b5143a 0x2a9e2558a3c9257 0x117c31484a114ad 0x113c3a780810106))) (q (q (w 0x1b8c3ad817b089a 0x18c437f87590cea 0x201419480fb11f2 0x17242e888171256) (w 0x203454f8125019e 0x15cc40487cd1006 0x10c00786330632 0x38e07188150f9e)) (q (w 0x15c4495c90703e9 0x2a254fc6330b9e 0x18cc18c880b0f9e 0xa440ea82888153) (w 0x1d443a987430c12 0x26ac31984990c52 0x1b8c2264743902a 0x23e43c986ff08c6)))))))) (q (q (q (q (q (q (q (w 0x91406a80e701fe 0x281a558c7cf001e 0x20141948ab10192 0x205c3a18807096a) (w 0x17442f1843d102a 0x38c3ff82450b92 0x2a7c278880d0152 0x10c00786330ae6)) (q (w 0x24cc53740e38f9e 0x201c24c81390c52 0x20545468377096a 0x173c48388010bc6) (w 0x158c2e285d1102e 0x38c2b9835f0c66 0x2002021c0430632 0x2a5440340e3955e))) (q (q (w 0x2a1c22889f708ea 0x202c3e785e30b92 0x4723a1c6330632 0x22dc3144a8781ce) (w 0x2a7e24c8a3c952b 0xc644058a251525 0x2a4e1768a50944b 0x60c3c987b11232)) (q (w 0x20045478a3d030e 0x26ac51287ff143a 0x202c3e784b5100e 0x1d4c3ae4a1d8632) (w 0x1ae418847518ea2 0x289607d8aa08d73 0x2ac640587cf14f1 0x1f3c5588a7b0b91)))) (q (q (q (w 0x12bc03a4ab39016 0x68401d80ad09ca 0xefc03b807f0ee6 0x1e4c52283a7075a) (w 0x114422f8463081a 0x1b3c371844d089e 0x1ffc07d88f90dfe 0xca454b88071566)) (q (w 0x1d0c40a8a1d100a 0xc6440487cd1006 0x4400186330836 0x2a94054880d0086) (w 0x10e40587cf0c66 0x14cc054c70d0a1d 0x18d2386c811015b 0x243c30c47438086))) (q (q (w 0x1c26384850e943b 0x10c54bc5ef0c69 0x130c48d8628954b 0x2ace2e888170932) (w 0x24aa55ac1891479 0x17062e0857100b6 0x62402c82d901c5 0x130a071c773012a)) (q (w 0x1bec0bd844b090a 0x1ca439586730dc2 0xfcc40885330b1e 0x20342b980fb01c6) (w 0x17342b283bf00ee 0x1d0c2fb87ff0b82 0x15cc3e789ab1566 0xcec1da83bf077a))))) (q (q (q (q (w 0x38e55288150086 0x1ca22e0c3190b0d 0x24ae2c7872994ba 0x201c50288110a66) (w 0xefc552881501c6 0x10c2b9833b076a 0x11c42f340e3901a 0xf343844a5d900e)) (q (w 0x1bfc37147098a66 0x2ade041817a9567 0x1d443174ab981f2 0x7cc48347518c62) (w 0x2af651287fe9577 0xca44d586350bee 0x2b060d084e2957f 0x124c2528a83087d))) (q (q (w 0x2b0e1948a249507 0x38c40283291579 0x2b163a185f7101a 0x1dcc03f80fb1311) (w 0x13740be81a1077e 0x161a563c80509be 0x2b2e18c8ac99016 0xb1c566c6590ec9)) (q (w 0x10345224acf8c62 0x5ec1d3844f0106 0x1bfc33a86cf0dc6 0x4b431888f914aa) (w 0x20243e6880301f6 0x246418246758652 0x12bc33a87b08d9f 0x1e4c33acac70926)))) (q (q (q (w 0x2b14228845f08c6 0x201c3a185f70ffe 0xca45528815157e 0x10c20d80e3100a) (w 0x1f3c0e040e3901a 0x29ba52ac80b1233 0x1d743a986e90272 0x2a9648388010c62)) (q (w 0xdd455fcac31009 0xd7c4068aa5158b 0xc12552c5f70ffe 0x8641488773033e) (w 0x163c2c8860b07be 0x1732568c7230e82 0x201c2b18ab1154a 0x2a960718743102e))) (q (q (w 0x23ea34dc6ad0d35 0x1ec2569c0f10532 0x124c257862f05c6 0x1e4c2398ad5887e) (w 0x241c062880115a6 0x1d6c3a78ac5001e 0x1ffc3e786310eb2 0x173411285ef102a)) (q (w 0x2a9440b880d0bee 0x158c3a18ab10ae6 0x4b43d84aa581c6 0x2b1c24984af091e) (w 0x2002562c8050652 0x3c48380c515aa 0x1d3c3748ac506ea 0x1d643ae875b0ea6)))))) (q (q (q (q (q (w 0x2b161af87cf0c62 0x205a56ac25f0381 0x118c4038793158a 0x173455284511356) (w 0x203402185731562 0x17dc3ff80e30ac6 0x38e3a185ef102a 0x201c552cac70f25)) (q (w 0x2b1622889ab08c6 0x2b1e1dc802d0769 0xefc46dc8db0985 0xb8c1614ad7958e) (w 0x163c53984c295b3 0x203456b8abe95b7 0x205c24c85f70ffe 0x38c3a185ef1356))) (q (q (w 0xc1256bc8070086 0x8f40e04add8522 0xc0256fc80b0f9e 0x243c12f8a3d02fa) (w 0x17345478adf0492 0x201c4d58ad70ac6 0x17bc2fb80050f9e 0x243e3a180e31562)) (q (w 0x201456383bf1255 0x204455e85330652 0x20542fb880d0ae6 0x1d0c02180e30bde) (w 0x2b5e1f78ac6957b 0x1ffc4068abd157e 0x1d0c02180e30bee 0x68c1804abd921e)))) (q (q (q (w 0x20141948674957f 0x117c3c98acb15ae 0x106c55e845108c6 0x20542fb87ff101a) (w 0x1d0c02180e30bde 0x68c2714675921e 0x1ffc569879308e6 0x8942f788150bee)) (q (w 0x173418c8ac907de 0x243c33a856306ee 0x1d0c55880030632 0x18ba021c04301c6) (w 0x38e37e86ff0eae 0x158e22884631549 0x10e02185f50e85 0x27fc32089f7100d))) (q (q (w 0x297233ac80b1022 0x178c2e488170c76 0x10c54688150bde 0xcea021c80b0f9e) (w 0x2a523a1c3b5158e 0x18e42e2890f8ba2 0x152c30b4a5d902e 0x3ec47d82911016)) (q (w 0x2b4c5688792954b 0x2a9440a89ab0a66 0x204431887590eb6 0x29742dd880d0ffe) (w 0x205c24c88110c72 0x15cc3e78a7b044a 0x202c021831f0b06 0x297448785c894bb))))) (q (q (q (q (w 0x204431c85730932 0x10c18f88170b06 0x2aec0fa490f9016 0xbc0ea4a5d80b6) (w 0x113a53dc2890516 0x1b7c3148175090a 0x1d1c0be874f0cee 0x1d7c272875b0d5a)) (q (w 0x18c422887590eca 0x2b3a552c0fb144a 0x1ffc12188010272 0x15c42e881e5154a) (w 0x2a8255dc2250b8a 0x114423d879301de 0x2b2e40589ff157b 0x16ec56580ad1029))) (q (q (w 0x204431c8abb09ce 0x242453d40ad901a 0x174455287ff12ae 0x201419480ad0b92) (w 0x243c4038635096a 0xe641c885730f9e 0x205c4088639072a 0x10c18f8583101a)) (q (w 0xf3456d40ad9016 0x243e31c84991356 0x201c55dc5631449 0x20142998329121e) (w 0x17bc3ff8743102a 0x203405686330bee 0xe541cc83910ae6 0x205c2c188110c72)))) (q (q (q (w 0x10e4058043063e 0x17142e782630381 0x1f3c02184f10bea 0x5943d840439016) (w 0x5f416d81250296 0x2a44317848d015b 0x1d1c37a874f0dd6 0x112436d86df0eb6)) (q (w 0x5d2487c8050652 0xe5426e4a9181f6 0x1d2c3574acb8732 0x176427783110e06) (w 0x163c467850f0792 0x1bfc39187410e1e 0x112436d86e30eb6 0x1ec2357c3290a66))) (q (q (w 0x1b8e0be818302c6 0x11444d585d113fd 0x1b8c3a78a3d0c52 0x31c31887590eb6) (w 0x202c20b849901a2 0x204432080430ae6 0x205c1cd83990632 0x14cc28746e39592)) (q (w 0x171c40a84e715a3 0x11242e8845113fe 0x1d3c36f870b1536 0x1d643af875b0e8e) (w 0x34406980c70c62 0xe641cd8417102e 0x100c2b9880b0632 0x201419488110086))))))) (q (q (q (q (q (q (w 0x18d43718807096a 0x1c9c2c746e3901a 0x1abc22483c30dbe 0x2b22357c5330652) (w 0x18e440b46e38dc6 0x1b8e40886e30e4f 0x2b5e30c82af0381 0xc7c217842b0f9e)) (q (w 0x10c40586e30b06 0x1e4c11186ce95c3 0x5f40c481870ee6 0x112a367c80b0f9e) (w 0x1b3c51e4ae3927e 0x12645708ae59356 0x2a2570c6e3102e 0x179c29885c709ce))) (q (q (w 0x1d8c2244ae78c2a 0xeb40b8849095d3 0x113c07c80f5148a 0x1cac37486df0d9a) (w 0x1d7c3b087530e8e 0x117c3188aeb8eba 0xca4573881515d2 0x2b8440384b5100a)) (q (w 0x20243e787cd1006 0x10ac20d86350806 0x1b8c2c1831f085e 0x2b8640680431016) (w 0x2b845468ad71029 0x160c18f842b085e 0x10c40587cf0dc6 0x2b5e066828a8dc7)))) (q (q (q (w 0xce2570c1f50ae1 0xc42573c3770006 0x202c4ab46b38d66 0x170420b49578f9e) (w 0x13c44ab85c701a6 0x2ba640580430dc6 0xce2576c0fb04f1 0x149c577c5290066)) (q (w 0x14ba579c53115e3 0x153c2934af5866e 0x171c2e88a9a95ef 0x34406980c7102e) (w 0xc7c20b83990736 0x13c402185731016 0x4e4162439b8dc6 0x1d3c2e0839a9537))) (q (q (w 0x26ac22486db0eb6 0x2bdc19080430806 0x202c37184f115d2 0x170613682d48737) (w 0x18d425a854f15e1 0x202c37184f115d2 0x18521cdc39b100e 0xddc5704ae98a86)) (q (w 0xce40e9852e95c3 0x8e411e8ae10006 0x2b92570c4f10382 0x18d425a88070932) (w 0x10bc2e38ae915c2 0x160c40b831f0856 0x10c40587cf0736 0x18521cdc6e309e2))))) (q (q (q (q (w 0x150c4fb831f085e 0x18ec40888070b06 0x2a3440a88170c72 0x10c40586e30736) (w 0xca456286ae8737 0xe543a18817100a 0x1f3440183910732 0x20342b985511012)) (q (w 0x1abe4088815151a 0xa64371c1a30f25 0x118c3714ac58ffe 0x169c3578ac88dc7) (w 0x17d402186330806 0xe6c2f785f70ffe 0xefc1af87428d5f 0x1bd437584c30916))) (q (q (w 0x1b6c36f875b0e8e 0x2b8607d844a9593 0x12643ff86331592 0x15cc4d58499121e) (w 0x243e40a8a8d101a 0x279c40283291575 0x10ac216890f100e 0x160c40b831f0862)) (q (w 0x1ffc40a8a8d0d5e 0x17d42fb85ef101a 0x10c201839b0c66 0xaac14640439016) (w 0xacc4c18a508737 0x61c0c187930f62 0x1bd426184c708a2 0x126431887590eb6)))) (q (q (q (w 0x1d0a218c80b0f9e 0x1abe18f814506e2 0x193429a86f31559 0x103400a800114ae) (w 0xeac224844d06d2 0x1c3c36386db115a 0x1bf437a86ff0eb6 0x14d61e683290986)) (q (w 0x1dca487c54b0c35 0x8e42e449838336 0x17443144aad8bca 0x143c228858b13fe) (w 0x1d643ad874f144a 0x18c43af87470e16 0x4dc52b844a9577 0x1dc0bc817b0982))) (q (q (w 0x2aec190832f076e 0x1ab43a386770dbe 0x1d943af83bf07b2 0x200c07d86310862) (w 0x204440588090f9a 0x11fa260c499101a 0x17444ff86170556 0x2b26298858b0c52)) (q (w 0x39c07f8a8b02f1 0x2240078245051e 0x70c1db8077011a 0x2b2428785110642) (w 0x1dcc3a786770e16 0xf7c3ad86ad0e8e 0x1d643b2875f077e 0x20443e786310862)))))) (q (q (q (q (q (w 0x13043ff8499101a 0x202c18f837b100e 0x12d41b8856b09ce 0x2044393880b063e) (w 0x139c28740898086 0xd7c522856b0692 0x9161d583a70106 0x143c249858b1549)) (q (w 0x1bcc38284ef1576 0xefc1e483110d6e 0x113c2068405048a 0x174436f870b0d9a) (w 0x1d844ff87470e56 0x289431884510ebe 0x916194855101f6 0x130622680ef0f25))) (q (q (w 0x123a33bc45108f6 0xd7c4008a8b8272 0xe9a552c56b1462 0x139c287858b14b2) (w 0x1f344018629154a 0x1d3c3ff83291012 0x1d4c37487590eb6 0x1d7c3a3870b0eba)) (q (w 0x2a963b0872b0d9a 0xefc1e8898309c9 0xd7c4e48a589307 0x12943d88983074e) (w 0x27fc2e88aa50926 0x1cac36f86cd0cee 0x18c43af87610e8e 0x201419484b7048a)))) (q (q (q (w 0x20243e688030112 0x202c18f837b0b4e 0x203402188110e4e 0x253c26140898c6a) (w 0x22440b4245889a 0x272635b83108113 0x19f428786f3064a 0x7842e281bb09ce)) (q (w 0x16542e885d90bb6 0x1c3c39688cf0c16 0x15fc37e86ff0e92 0x14cc31e8adb0986) (w 0x235c305472d879a 0x235e14c87498c62 0x29662e884e70b89 0x1d0438588cf0a1e))) (q (q (w 0x1d643af875b0e8e 0x1812552c5330c7a 0x29742e448cb9196 0x233c1db85d1011a) (w 0xc843b9874107d2 0x1d6455281890eb6 0x18f43e78631147a 0x1264396880506e2)) (q (w 0x200c3e6880906f6 0x1cb440283710ade 0x20243e688030932 0x205c40a837b101a) (w 0x18c2046c8111356 0x2a21f4c63d154a 0x1adc379870509de 0xfa422f84550622))))) (q (q (q (q (w 0x201c25a88050652 0x20243e68803011a 0x18f41bd85510b4e 0x203440888150a66) (w 0x202c18f80890c6a 0x77c2a040898086 0x27d2046c50f0a2a 0x114450e41df87ea)) (q (w 0x8f411f8a3d07d3 0x1b3c2f28aad0b92 0x205c24c863b0382 0x1ade3e7880b0112) (w 0x201a47ac2ab11e9 0x134c18046b78d6e 0x172430c825f143b 0x1adc0e085e5055e))) (q (q (w 0x1ade31a880b0f9e 0x6c20684051489 0x14541d384490a72 0x1c3c36386db0a1e) (w 0x1bf437a86ff0eb6 0xca431f84c3048a 0x139c4d58245951e 0x2844402856b100e)) (q (w 0x27d41df83e7071a 0x1f3440186b7102a 0xc7c40680431012 0x5da044c0891016) (w 0x1ade366872b0ce6 0x1dca363c07f0756 0x1bba36dc1890446 0x2b3431846ef8dfe)))) (q (q (q (w 0x11440c38a3c8dfb 0x11d43c9880b13fe 0x12642f1880b13fe 0x8f411f83e894bb) (w 0x1b6c0e08a3d155a 0x1f3c21883bf0b46 0x297424c85c91016 0xfa604485e30086)) (q (w 0x201429883290151 0x201c4fb84b50c2a 0x139c18c880b07d2 0x18d404485e30b8a) (w 0x179a054c817101a 0x1f3c31d880713ee 0x178c2e483191016 0x2a604480a9102e))) (q (q (w 0x20321f4c8e91021 0xfa440644318e1a 0x279c2f3c6e307d3 0x1c362be8ada8dc7) (w 0x290c537813714ad 0xefc1e9874306be 0x1d4c37a86e90986 0xcbc3ac875d0eb6)) (q (w 0x20442188631064e 0x203440487cd1006 0xfbc4fa4a5d8932 0x15ac0318376954b) (w 0x2b43164abb8ada 0x1bac3aa84c514de 0xb0a056c4990df2 0x2b4440846fd8dfa))))))))) (q (q (q (q (q (q (q (q (w 0xf343864ac9901a 0x22d2386c5330e5a 0xca438687090c42 0x1b3403f83aa8e13) (w 0xff439583bf0ee6 0x18c4218876113ea 0x1b3640a8a8d1016 0x200c4088709102d)) (q (w 0x139c54688090f9a 0x912384c80d0b8a 0x91640487cd1006 0x1ffa386c80b1331) (w 0x704527823901f6 0x27d41df870d0db6 0x1b3440389ab0e12 0x202c3e788050652))) (q (q (w 0x172440a8a8d101a 0xc02366c5c509ce 0x1d04305829115aa 0x2a7c3ac817d0eb6) (w 0x205c40587cf0c62 0x2a3440688110a66 0x1c3624c8ab48e13 0x27d41f98773102e)) (q (w 0x12d440389ab0e12 0x18d440585c90d9a 0x10c0548815151a 0x1b3619484308153) (w 0x2a2396c07f1245 0x2662044c0891562 0x131a054c80b0db6 0x126436dc63111b2)))) (q (q (q (w 0x22d616d82fe8ec3 0x2aec46cc4e70861 0x203440283290632 0x22402185ef102a) (w 0x2014194872c949f 0x27d41fe83bf0ee6 0x17bc406880b149e 0x2396c0430112)) (q (w 0x1bcc247864d026e 0x15ac3828a8306be 0x13bc20681c70f26 0x144c228846309ce) (w 0x200c5128431089e 0x14cc2a888090f9a 0x1ba407d880d1022 0x1c2c36f875d0ea6))) (q (q (w 0x293e318875f0e8e 0x65c0b183f100e5 0x1d0c0f984af01c2 0xd7c40087b10ade) (w 0x122c0928139025a 0x11043c98a83091a 0x38618c845108c6 0x138c10c83bf0b29)) (q (w 0xa445628473060a 0x38446b860b0f26 0x1c8c3a086e9149e 0x1d643ae875b0ea6) (w 0x204429987ff0c62 0x28fc24640e1901a 0x10cc27147598c62 0x1d76319875b89c2))))) (q (q (q (q (w 0x17dc31985a701c1 0x20543968043102e 0x1cb455280890bde 0x2242f780431016) (w 0x916273824481c3 0x1cb64028abb079a 0x28fe2738a5d102d 0x1cb431987090b9a)) (q (w 0x38440389ab1022 0x2242f788150632 0x2aea384c043101a 0xb52396c805048a) (w 0x1c343b94a4f85da 0x26ac1df872d07e6 0x205418c80e1100e 0x2242f789f5101a))) (q (q (w 0x205c384880b0086 0xe3c46c856a81c3 0x203440283290ac6 0x1c36561880c8e13) (w 0x1cb640287ff0e12 0x1abc3968a1113e9 0x20542fb86330086 0x38418f80890bde)) (q (w 0x28fc2b5472d9016 0x2a3c29a880506e2 0x154440487cd1006 0x14d6406881106f6) (w 0xe3440282450ad5 0x14d44fa83bf07ce 0xc7c39688071356 0x10c2d3880b01c2)))) (q (q (q (w 0x17bc40a8633101a 0xca41d340e18112 0x1b2c3718805048b 0x2b1430387450e8e) (w 0x10e426e84df077e 0x204429985d1086a 0x1c244744535901a 0x204429a831f0d5e)) (q (w 0x1ffc319880d1016 0x17442f788150bee 0x3842db856b06be 0xe9a29ac0890086) (w 0xca4562856311aa 0x10d421c880509be 0x27d41df8a1107de 0x18cc406880b0a6a))) (q (q (w 0x17bc40a85f70ffe 0x16dc2b5835f0ba2 0x14d6044804301c2 0x205a371c3291159) (w 0xc7c21e8439015a 0x1b2c371880506e2 0x202c46787450e8e 0xc7a056c35f0ba2)) (q (w 0x20444fa838d14f2 0x14d440389ab015a 0x1f3c07085b70ad6 0x205440680431016) (w 0x205454680890bde 0x279a044c0890bde 0x202c0e040ad896a 0x13c42e785c504c6)))))) (q (q (q (q (q (w 0x2263e780890bea 0x167a070c5f50c69 0x6943b9443d8a86 0x19bc0bb807f0a6b) (w 0x4b424686e90ea6 0x5da2dbc17d0f62 0xbc14446e380fe 0x1fc3b946e98516)) (q (w 0xefc1fe83ab0e13 0x1d1615486188e5b 0x10c2e1896f1575 0xd2428747cf8112) (w 0x1d1c36f870b0892 0xca43188aeb0ebe 0x139c31a84b5100a 0x106c21787cf0b8e))) (q (q (w 0x20243e68803063e 0x203404484031016 0x31606280e48dbf 0x932072c1b909e5) (w 0x6cc0e9424d836e 0x13ce28485ea83a7 0x92a27bc1b909ed 0x6d40fa424b836e)) (q (w 0x7de0da81f683eb 0x7e20fdc1b503f5 0x6cc0eb41f9836a 0x9260db824883af) (w 0x17b22f5c5091211 0x6d40fe45ed8a12 0x1c2e282854a83fb 0x161a2a7c5050a9d)))) (q (q (q (w 0x14142a645878a0e 0x1d7e2fc89868a9b 0x13d23e7c1b913b5 0x17dc51844f58372) (w 0x23562f88ae8915b 0x233a0f5c1ad03d5 0x14042ef48cf8c7a 0xdbe185836e8bbf)) (q (w 0x17822a0c4fd0a81 0x14042ee45e18a02 0x8ce0d782328bbb 0x722118c1af0461) (w 0x13fc2c041c98356 0x7a60d681e88b03 0xcc20e5c1ab0395 0x6c427643318612))) (q (q (w 0x13ae0d884ea89db 0x2562277c1b109dd 0x271c4ef48d98bde 0x25660db8a0c9213) (w 0x57a4c3c641143d 0x6d40e0415f85ea 0x276e1858a70938f 0x29124d4c1b91351)) (q (w 0xc3452b49df8616 0x262e189898a93cf 0x2326c64d0001 0x1924000464f8c9e) (w 0x632580008c93 0x6ea010c65d0041 0x19ec0dd464b8cf2 0x6ee33e81ba8cbb))))) (q (q (q (q (w 0xc4233cc6b10621 0x1b141c543118d6a 0x18c63b286308717 0x190a33dc7670c85) (w 0x1d4c33346438ed2 0x19963a386648ccf 0x198a010c7470041 0x1bfc33446638e56)) (q (w 0xe2e37f838a8cd3 0x1c0a335c6ad0cd5 0x1d2c35d467d8e96 0x1a063a586808d5b) (w 0x1972343c74b0d0d 0x1d3433c465d8e9a 0x192639f86488cf3 0x1a0a358c73f0d65))) (q (q (w 0x1c8400046838e42 0xc4639083108003 0x1b62359c6f30d79 0x1bcc32646b58de6) (w 0x1aee37989c88c9b 0x1aa2345c6ab0d15 0x1aac32746a98d56 0x6ce0d9800e8c9f)) (q (w 0x3a0dec1bd001d 0x6a400741b98372 0x6d60da800e8353 0x3a0dbc1b7001d) (w 0x1f9400746ab8fb2 0x1b163f4800e8d7b 0x3a36cc7f5001d 0x1ebc00746f38fe2)))) (q (q (q (w 0x1c0e3fc800e8dff 0x3a390c7ed001d 0x1c0e0400f8ee2 0x2e00581c0800f) (w 0x13b2006c00d0381 0xc3c27541c1861e 0x13b618784ee89d7 0x13aa0e0c4fb0381)) (q (w 0x13ec27644eb89f6 0x13be28184f689db 0x26a20afc5f902bd 0x5fc52444f780be) (w 0x1cfe31d8a9e8e57 0x1d823a3c31b1315 0x2604287474b8c76 0xca427380f1089e))) (q (q (w 0x201455d87930ffe 0x2b429882b30552 0x205440886150c32 0x100c36f86370c72) (w 0x205c406842b085a 0x10c044831f085e 0x18842c746df9016 0x179c4b986550916)) (q (w 0x204429983db14b6 0xefc31b835f015a 0x137c40a856b1576 0x18cc2f785bf09ba) (w 0x10b421588170dbe 0x100c021880b063e 0x2b2236fc80d0112 0x14c430a881503be))))))) (q (q (q (q (q (q (w 0x27c4224850f08a2 0x171c2738939127e 0x1b7c20180431016 0x1aea0efc80d0112) (w 0x11243a6c45f08aa 0x1d8619083b48ea7 0x124422781710759 0x296c4b9893f1242)) (q (w 0xd7c3b2c3db1272 0x10c0ef85b90ad6 0xc6420b80d30806 0x201419480890dbe) (w 0x77e4068635096a 0x139c2e385e50019 0x113c37088e30a1e 0x75414787ff01f6))) (q (q (w 0xfd44fa859f0a62 0xca40ef87271022 0x201400280cd01a6 0x202c31a84b5082e) (w 0x203404484030086 0x1c320efc6df0632 0x18dc1c783290ac6 0x20542b58817100a)) (q (w 0x17bc2df87ff0d5e 0xc640ef86330bee 0x10c405880d0dbe 0x158e07081df8112) (w 0x74c14586110bd5 0x34c19c85c70a5e 0xc6420b8005019a 0x158c25a8af106ee)))) (q (q (q (w 0x25b42fa856b00c6 0x10c04481df09e2 0x9161b3824483bf 0x158e2c78575102d) (w 0x1b7e0ef880f0a66 0x2012386c9730d91 0xefc1f78767848a 0x1dc615487fe8ed3)) (q (w 0x179a3d7c12f15b1 0x137c52d89210ed2 0x137440b8637101a 0x2c00381b68bcf) (w 0x1f9609c8a2e8fb3 0x1fa60be81970f26 0x1ec236fc6df1021 0x124c258848d025e))) (q (q (w 0xefc1f287668fdb 0x1fc64b983da8ecf 0x25223fac3671481 0x34c2e347f980fe) (w 0xd14470496d882e 0x262e1fa83e89303 0x281a4d4c05f03f1 0xb624e4c005019a)) (q (w 0x7e600480d103f2 0x22f631688bd0919 0x234c1ed874f12e6 0x1ca63948592940f) (w 0x28ba15ec2bd0abd 0x1e4c0968a63146e 0x287e51b8176941b 0x112a348c64d0d21))))) (q (q (q (q (w 0x2042518c609128e 0x1b7a51fc3f50e4e 0x77c40783bf0ed2 0x1d7236fc5ef102a) (w 0x24843c986df0346 0x234c52d8ad30e46 0x10b421c85cd044a 0x17dc3ff880d01ca)) (q (w 0x202c18f85ef102a 0x179a3aec1df0c6a 0x77c40785d1086a 0x179e31a85ef102a) (w 0x1e4c520c22515a5 0x137421584730b9a 0x1c8c49085e70dbe 0x3943ae88d314b6))) (q (q (w 0x20542fb87ff101a 0x18d4405831f0bde 0x17bc40a8a8d03be 0x1244f345e78c6a) (w 0x122c0e383c90dbf 0x144c2c783ad091e 0x27c439189210dde 0x24e44698a5b11f2)) (q (w 0x15d429983670652 0x1d0c40b8811100a 0xe641c7839313ea 0x1f34404880b0926) (w 0x20542fb87ff101a 0x18d42f3837b0bde 0x2a423aec1df101e 0x29263d88a45825a)))) (q (q (q (w 0x13740be8481032e 0x23c4490876709c2 0x20343ae863114b6 0xc642f785f70ffe) (w 0x77c40786350bce 0x1d7654688148bcf 0x179e2f386350bde 0x173a3b3c42d1451)) (q (w 0x1392514c5c7085e 0x10d41df807f0a6a 0x24842e28245075a 0x1d9c3b28a5b0806) (w 0x1ec252bc32906ce 0x201424984b114c6 0xe6c3c94a5d896a 0x39c07781c3102a))) (q (q (w 0x113428986050ffe 0x279c1a28347144a 0xeb42e880810106 0x238c55985c5048a) (w 0x23e420187411242 0xdec3b288d314b6 0x20244058a57063e 0xd9c31980e50f9a)) (q (w 0x203425a88050652 0xe6e0ef880f0bce 0x1dc252bc5e30eb9 0x1b2c49f844f01f6) (w 0x1b2e52b86190e5a 0x1ffc3b980fb0ff1 0x5f414882a9034a 0x19d430c86cb09ca)))))) (q (q (q (q (q (w 0x100c2158a8d102a 0x28a41128a570b8a 0x394405831f0ece 0x12d440283290c66) (w 0xe6c0ef85e7101a 0xeb411187088ceb 0x204449085a30d97 0xe6452e87270dda)) (q (w 0xca40ef880f06ce 0x20342f384b5100a 0x1cb61cd8675147e 0xc6440585fd14fd) (w 0x1fe635b83ac8ee3 0x1dcc3d8807f025a 0x295e0be81a5033a 0x1b842d289210d95))) (q (q (w 0x295c27286770c1e 0x205440b86391022 0x18cc07285c50ee2 0xca40ef880f06ce) (w 0x20342f384b5100a 0x1cb41cd8675147e 0x113c4ba84908737 0x1ffc40080fb0272)) (q (w 0x105c06989c903f2 0x19d418c839b0806 0x12d440283670652 0x203c40685e70c66) (w 0x1bbc53141f983be 0x1741bc439b91f2 0x7e22f3c3bb076a 0x4ec0f4467581c2)))) (q (q (q (w 0x1b2e4da859e8277 0x204452589dd14b5 0x4ec322472d901e 0xe1c35d89550d12) (w 0x12c19583230402 0x156c2b0848b0922 0x277437783a9074e 0x202452d88f91242)) (q (w 0x4ee1b387cd1006 0x5e407c80f50c9d 0x18bc499848e8ee3 0x272617184a5025e) (w 0x139c1d3832115ed 0x202c47c872d1252 0x29c62f188d494af 0xcac53cc3231375))) (q (q (w 0x28bc336862e9507 0x1e4c17184a5025e 0x5f40ce81a30f62 0x298c38d8a4a953f) (w 0x12bc3b387b109ce 0x24aa38dc3670926 0x295c2f186150a62 0x203c40885750bea)) (q (w 0x6842528a0c94af 0x13943b987b102fa 0x295c1df83d11306 0x7e42fa88110e36) (w 0x20141b3880b063e 0x77c4078675096a 0x12bc1cd87b08e37 0x1c241d44a0d8926))))) (q (q (q (q (w 0x298a384c3bf07fa 0x6743d84a57894a 0x24a438484e514ae 0x28341ed88f912e6) (w 0xd9c405831f0e36 0x203c33a84b5100a 0x123a38dc81703be 0x4e416188170c4e)) (q (w 0x1ffc2ad82431002 0x2b4c35089730e2e 0x2054273822507b6 0x10d42e285c90f26) (w 0x1c6c215847313ee 0x19d425a880506ce 0x77c407880b063e 0x1ec238dc1f90bea))) (q (q (w 0x1fc452e4a0d9306 0xe6e252839a94bb 0x163c531c4e715e5 0x25c438b87231496) (w 0x13924b8c5750d92 0x1fc3b983f70336 0x1ec44c189710752 0x7e42fa8a5d0736)) (q (w 0x12d440283670e36 0x25c60ef880f0cea 0x203a552c0cd082d 0x3bc5444a5d94ba) (w 0x1e4c55ac7731563 0x1ec4561c1970336 0x2974272817d0736 0x20144b8881107ea)))) (q (q (q (w 0x203c38d8675096a 0x66c270497183be 0x2b1625883f714bb 0x254418082db0c5d) (w 0x3c447d83db0522 0x2b2611282430ffe 0x1d92392c7250c55 0x29fc57b84030642)) (q (w 0x17d4405872d09ce 0x1cb2566c80f06ce 0x2b563098af109ce 0x5ec33b83a30b25) (w 0x234c32b8ab30e46 0x11ec3c980ef11f2 0x86417688010272 0x17d456a83050602))) (q (q (w 0xe6c3d8836709a6 0x2b3440788110aea 0x1c6c18c84b5100a 0x19d44b881df03f2) (w 0xc0415689188747 0x100c2e446779016 0xb0c2488225159b 0xbc440085ed0272)) (q (w 0x25cc33b82db05da 0x2b5624083db0d42 0x1fc38e88f102f1 0x1dcc077855b030a) (w 0x88c3c9857309ce 0x293423d859f15e2 0x134c2fa8ad50a86 0x20141cd87b106ce)))))))) (q (q (q (q (q (q (w 0xfd418c8971096a 0x7e41d186750e36 0x14b21d1c1df101e 0xc8c4f3471b8386) (w 0x112c22680830102 0x1adc1d4497182f2 0x2b5614c8a388d6f 0x1ade03f83d10d6d)) (q (w 0x28ba56cc07702ed 0x1e4c3d88adb825a 0x2b960be81a3033a 0x1d421d1c3a3102d) (w 0x2ba640788110aea 0x263a575c54314c9 0x118c5714af381de 0x1c5c2ad4ae38ce2))) (q (q (w 0x22d614888b495f3 0x28ba394c5750e51 0x11c45384afb91fa 0x18e431b8811102a) (w 0xe8c405831f102e 0x2bac40a4a7183f2 0x1c9c40b88110c6e 0x28fc0fc81df1016)) (q (w 0xe8a575c3a314e2 0x1c9c1d14a8d951a 0x3bc0c2897095fb 0x1394228847b0f26) (w 0x24fc1118ae50ee6 0x156c38e871911e2 0x167c578857309ce 0x2bf44088543149a)))) (q (q (q (w 0x20141b38a8d102a 0x1f344048675096a 0x7e42fa81df101e 0xe8c5388a3f06f6) (w 0xb6c18141df95d6 0x277a33ac2190747 0x1046246848f0822 0x102c3b4870d0915)) (q (w 0x203c1f7880506ce 0x1c6645b862c8e1b 0x123238ec5730c51 0x25d422547699266) (w 0x102c23180ef091a 0x124c096875892e3 0xc7c257840b0f62 0x25d60ef88131016))) (q (q (w 0x15d451fcabb101d 0x2aea546c4e70ae6 0x18a42738aeb8ae6 0x1b9c399874f0b5e) (w 0x28c257ec48d0dd6 0xa441804a3181e2 0xd9c57c86c895ff 0x203c2748575048a)) (q (w 0x18d2364c8051576 0xabc48c4af98be2 0x28dc24649199016 0x1e4c0968a2f1603) (w 0x18b2581c17d0346 0x1da6171812f0ed2 0x122c2d785530c51 0x16ac2464b0592a2))))) (q (q (q (q (w 0x16ca583c62d0f5e 0x281c3988b09844a 0x4e44008a0787b6 0x102c31a84b515fa) (w 0x2c2e0ef88130ba6 0x272c586c5871575 0x1c141908752961f 0x16bc27384eb15ee)) (q (w 0xf6c47c87311566 0x137c25a8b0f0a16 0x129425087b1033a 0x202c40b85d31616) (w 0x20544ba88031012 0x77c409840b0aa2 0x2c2e20587588ea7 0x1122587c57313d5))) (q (q (w 0x3e41d289df08be 0x195c542817701ea 0x25cc24888f91566 0x25040b94b1187b6) (w 0x1ec40968b1082e7 0x15cc2b54b13833a 0x2c5e57b880c962b 0x4ec3b284e90642)) (q (w 0xefc402840b06ce 0x106c26f84e5096a 0x204c4ba880b063e 0x1d4c0ef84ef101e) (w 0x20142058b128ea7 0x1d4c0be8635096a 0xc7c20d87cd1012 0x77c40988151016)))) (q (q (q (w 0x2b940778ae28ea7 0x2b8e0d187930816 0x204a589c0f10895 0x137c58cc1df15c6) (w 0x20544ba87530c66 0x2c6e01581b28ea7 0x112a481c2251205 0x3bc47c8b1d9566)) (q (w 0x1e4c590c451163f 0xc7c20584731647 0x1d4c0ef88131016 0x28c614c8a308ea7) (w 0x277a592c0ef0895 0x154c51f4b278646 0x16bc384857309ce 0x1d3c39889290c56))) (q (q (w 0x201446983db11f2 0x17442d74a3f8ba6 0x28fc40b4b2989ce 0x1394056840b05b6) (w 0x28fe0ef881312ea 0x118c07781851531 0x1e4c51f86769657 0x2b4402807f1656)) (q (w 0x13941fe87730816 0x1d4c0ef881312ea 0x1cc42d74753902a 0x16bc5318604947f) (w 0x204c2058b2094c7 0x1d4c239879303be 0x18d23a9c80b063e 0x1aec38f4b218bf2)))))) (q (q (q (q (q (w 0x5e2596c2050b02 0x27743704b2f80fe 0xca427484490ab6 0x1d4a370c40b06ce) (w 0x254a3a9c8151632 0x24024a9c32900fe 0x1e4a480c44d00ee 0xca458b4b19963e)) (q (w 0x1b8a58bc80b0642 0x1fc5954b1f91fa 0x24a43844b2b8f26 0x2c843ff470991f2) (w 0x2cc62e983e915aa 0x1b8a599c185145d 0x6743b987b10256 0x1da259ac17d034a))) (q (q (w 0x139c58b4769894a 0x15fc2be88e0962f 0xc1410c8594966f 0x1d0430582910c02) (w 0x2ce63a086050e46 0x186259dc2db0601 0x2cf62d785d11232 0x2aec49c84e70e66)) (q (w 0x16741824b3f935e 0x2cfc48c8b418c36 0x248e1948922967f 0x102c25a8b3f09c9) (w 0x137c31981df1026 0xc7c3a9847112ea 0x15d42c74b3f9016 0x149c29885629687)))) (q (q (q (w 0x1c8c4088321101a 0x234c384876509d2 0x203c27783670276 0xefc402840b167e) (w 0x137c2728633096a 0x25d420d81df1026 0x202c18f875308e2 0x18c44788ae48277)) (q (w 0x1ec42528b028ac7 0x3bc4ce4709833a 0x4ee2b1813a8ea7 0x158e32786bf0661) (w 0x1afe252812f160d 0x1d3c31682db0ced 0x25c424687930dce 0x1ec440b812d0ba6))) (q (q (w 0x102c09d84930962 0x12324bac1df1026 0x205a583c12d094a 0x2c5c1d54b3f8ba6) (w 0x23e439989290b5e 0x1dcc03f8b3f1272 0x13941df83f707ea 0x201409d840b12ea)) (q (w 0x25d60ef8813102a 0x66c0cb8b2b0ee5 0x1ec425285b6962f 0x25cc24f848c8b6f) (w 0x1ec409683db1622 0x1f34404840b162e 0x77c4098815100a 0x285224fc97502fa))))) (q (q (q (q (w 0x4ec40a863315c6 0x127e24f81df1026 0x25d6092822505a9 0xbb4588c2a714a1) (w 0x2cfe298859e9657 0x2d1637588bf0c0a 0x298a5a3c4cb0c69 0x1ccc228898b0816)) (q (w 0x204c09d8939117e 0x2d1c2e984e103be 0x298a4c5c1df1026 0xfa449c8733117e) (w 0x14c44738604968f 0x2d262e985830b3e 0x22fc1948a631019 0xd9c49c87650e66))) (q (q (w 0x102c5a38b49101e 0x201409d898b09a2 0x77c40985d308a2 0x9cc2d9498b902a) (w 0x1ffc49f87330896 0xfa42fc89391476 0x2d142454a638ba6 0x203c249839906ce)) (q (w 0x298c1fa8b4909c2 0x204c2e9813b0816 0x1144319881503be 0x127c40b88051316) (w 0x298e15383009317 0x1124245839f0985 0x23e449f8973123e 0x26ea5a2c93907b6)))) (q (q (q (w 0xf3446d4b478106 0x2d362058b449697 0x122a5a7c4030915 0x2d4e2b58b5186be) (w 0x2d5604484f10806 0x181a5abc1390921 0x2d6629f859503c2 0x16c4303853309d5)) (q (w 0x2d640dd825304ae 0x15fc2be86bb0e0a 0x11a423286290c5a 0x1ccc45f89510caa) (w 0x24e41ed8a5b1696 0x18a25adc3cd0ba6 0x174c5ad8b5d8aea 0x2d6e1ed89510932))) (q (q (w 0x205a5afc40b0b5d 0x200c3e6881516b6 0x8142c04b5b9012 0x278a102c6290c5a) (w 0x174c30286290a62 0x254449c88bf102e 0x247c26183bf07b6 0x204440a89ab11f2)) (w 0x58196b6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(16,127242025229758921382625287),(33,1094505017351143598),(43,78623671582742),(50,15033811073),(68,1094503916161794222),(70,7302553858654636807934968194465862),(84,74962293209726504410030113),(86,1085491220020134095),(96,121508719681685),(98,116560246309013),(112,16309346526),(113,13023977845517972111420),(114,15705358563),(157,1013422079767593088),(161,12483526811),(162,1026944424327389391),(175,8523422686684984516783),(185,1544752266119135246),(212,80273610948643),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,14905419600110310195234),(222,99515601338502),(224,194621209362531),(228,1324087979945549830),(229,1324114368224616454),(233,100067236438150),(234,126455515504774),(235,126456052375686),(239,133605763907758),(244,1342104577746755594),(245,1342130966025822218),(250,102266259726474),(251,128655344124075),(252,1094501168389357742),(253,128655344099466),(254,1053944579064422538),(258,7708216908426472954105779570049100),(280,11289668611578937106450),(281,11289920815357093109778),(290,1504261106326700111),(292,837769598330101906),(293,1089971177462849682),(294,1089973376486105234),(350,109411771653769707727052827),(366,14020088512500382261301),(392,14794739153262386675778),(408,12027736546106405347334),(439,12175328513094859710474),(441,38689205292379183065022486),(453,129661279064764051601571852),(461,576529478961455133),(465,11812470845),(493,3408000),(500,72544035462848368903880792),(520,57491443542417847695524429080333336582),(536,72544035462848368903733318),(542,1121528814205984976),(591,74961702823830960762896512),(608,1540326740273594438),(629,194620672491619),(630,194621209395299),(631,16242262243),(633,134706416484532),(634,135804988711095),(635,8929287106547042967691),(666,123706736386064),(669,38689205292379183065022489),(672,13282196226605859799080),(678,136355080093896),(679,136355549880520),(689,2068998919981883390543564107759622),(704,74959820859568640488079439),(706,130307833233629),(707,16108069068),(731,68008497545425852304080975),(736,1103484725191131290),(750,13724918087124272185396),(751,13724936101522781667380),(752,13724936103172250435636),(755,8634076139976448901318),(757,136355885252793),(758,136355885252788),(792,3539072),(801,14905550244087023403104),(802,14351864145614343323654),(803,8486502186836680622214),(804,14647012050793696149510),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3481969),(811,3514655),(812,3547451),(813,3121523),(814,14499591230488700059682),(817,3481873),(818,3449113),(819,3416349),(820,3514653),(821,3547421),(822,3121439),(826,10737918001),(827,103365771264153),(828,14499591248083033849922),(829,14757976291497346990176),(830,3187043),(831,16309272759),(832,3186983),(833,3285287),(835,3186987),(837,3350827),(838,3186995),(840,11326598117525976858630),(841,316949223900419807795522879510),(843,10589007612394074669088),(845,3547447),(847,3383611),(848,3416379),(849,3039547),(851,114852675792889122835365948),(852,3350845),(853,80273610948675),(854,3187015),(855,581901340111485299967867347144),(856,14647165200672710262850),(857,3318087),(858,3318097),(859,4169319985712998858769),(860,15052993570294320398402),(861,14942313105852063088706),(862,80273610948709),(863,7708172398800220013494624909221917),(864,3187019),(866,1035908187906162790),(867,2951834874649145196561),(868,39216810210318401350585090537258016848),(869,1085496168627699916),(870,594280738511653838059719114831),(871,132502828884001),(876,1089951383434608754),(877,576514084792041504),(879,247613095872062435605732253702),(880,4243237584543737905231),(881,1288072926284955665),(883,3383643),(884,1107986675685277831),(887,3514715),(889,1080944184179867760),(894,576493741612089370),(895,702641815480746012),(897,1116972981198831736),(900,1013405584475529298),(901,131957033582792),(902,596757829397976929464746827868),(906,1661887643309064234),(907,3416427),(908,576529479565541436),(909,1108013067185733671),(910,14020592919508079771740),(912,1053922586415644778),(914,13614273655877214765116),(915,11677999217),(916,4722929494952654798896),(917,270248416054059033),(918,72544183036800958848581706),(919,103916332589212),(920,3416435),(921,3449203),(927,68725987016736),(929,8486502187386772472008),(930,1121531563521802423),(931,68010268662568552333099168),(932,576527279736946744),(933,68725986951200),(934,14942407690241203339330),(936,576529479028670524),(937,70370891866126),(940,70374918864922),(941,1013431976244936864),(942,16644423809),(943,1044962120432017583),(944,999913480378728519),(945,2809984),(946,576505837582368838),(947,1108019114164330709),(948,4722929496600244346909),(952,123623216890462264228954122),(968,684627416971264024),(983,1414199006430904349),(999,136905775415523),(1001,819735405792378934),(1003,837749804301860922),(1004,125356406628498),(1006,927821796849270862),(1008,1008886590141939808),(1010,157234122457113),(1012,10552551015746339315771),(1014,104580385426906822178652219),(1016,2842752),(1018,576519582350196815),(1020,2914918868503589240846),(1022,1474684),(1110,1094498968359362743),(1111,196819561537571),(1112,1026940026280878284),(1113,999912930287362190),(1114,11811659833),(1115,3121280),(1116,9150621011627119288416),(1117,157234122457110),(1118,7708172360418669928653819766079570),(1119,3449209),(1120,3088753),(1121,123157785346075),(1122,9076892588182737838278),(1123,1035923579927928937),(1124,12655042948649544515616),(1125,13023977843319485825112),(1126,11677999201),(1127,13872496542763753201752),(1128,126456320278555),(1129,3383424),(1130,1121530463808970968),(1131,4722911475605067718681),(1132,1121529912375050407),(1133,576514084792107088),(1134,576514084523606048),(1135,8855473062466563088465),(1136,2028448957264014187371642338213922),(1137,3481959),(1138,1914086473058533414),(1139,3088512),(1140,4722911482203815600216),(1141,15200693644017212915768),(1142,3383667),(1143,576522881690370096),(1144,3547423),(1145,1058448728514674830),(1146,75264709163572457295257750),(1147,9076626847213594812551),(1148,3506304),(1149,576491542320398358),(1150,2351232),(1151,157234122645536),(1152,103371348868282049330593807),(1153,1107986675684237335),(1154,157234122457102),(1155,1094477525801844870),(1156,8486322025257252348046),(1157,309521583996834513706558095408),(1158,1288082823433101326),(1159,616568497357498785247711002808),(1160,1121528814205984944),(1161,2028478670243140771177216585777168),(1162,9076843046387410460847),(1163,103914385932346),(1164,16711622830),(1165,3121505),(1166,8892344075504450134176),(1167,3514721),(1168,3481935),(1169,576517382521610254),(1170,136904298651801),(1171,8892344075504450085024),(1172,3514703),(1173,576522881959002192),(1174,38689205310397982976507930),(1175,2842939),(1176,2580767),(1177,3121499),(1178,80273610948732),(1179,837770697841574044),(1180,3440768),(1181,10588949044705714552854),(1182,1292563883072208918),(1183,3449175),(1184,2810143),(1185,396355252263272470),(1186,3383639),(1187,3088727),(1188,2066283061724913516558),(1189,9076838516396282732694),(1190,1117015865104736310),(1191,2892119),(1192,3416445),(1193,31133086837835638623092753),(1194,14315123807345938333762),(1195,136905641320622),(1196,837769598262837394),(1197,1108019114365698226),(1198,135256239546546),(1199,846779546229497995),(1200,103366643826827),(1201,8264983612170240573536),(1202,1062978718233223343),(1203,132503769120943),(1204,34758831188952051322503190),(1205,18136064257745605194104854),(1206,9076897096180008911059),(1207,16510623951),(1208,544998783004655641),(1209,3416411),(1210,103366642786331),(1211,11879284848),(1212,2744607),(1213,1292577078822617102),(1214,136354475286653),(1215,136354475286641),(1216,16617155289764583561958767352223170594),(1217,557139516568277080806150250575),(1218,131951596937240),(1219,12987016787981636993041),(1220,62266099537417508665606158),(1221,74961702778791664209363072),(1222,13208413754460270542886),(1223,396355252263239694),(1224,8634085096041432768608),(1225,123155772080155),(1226,135256239546578),(1227,842269899086741643),(1228,9150670557827942875312),(1229,1035930179346415643),(1230,70370891841550),(1231,136355549806721),(1232,102816619602090),(1233,136905708314808),(1234,9076640358562769608851),(1235,132505715417264),(1236,128654538793115),(1237,136351119581273),(1238,123155772080221),(1239,16108069073),(1240,1080987070167130256),(1241,8634076139426088599690),(1242,15906717900),(1243,102816753819802),(1244,3121529),(1245,2028448957264014187361744988487686),(1246,2028404384168011861222355525255174),(1247,119306676412550),(1248,8191291231259122057351),(1249,13651153631026661179442),(1250,8633913992245169733770),(1251,15302295723),(1252,4722929492201660964893),(1253,16242229475),(1254,114852675792886373586575389),(1255,67706118485021866007650355),(1256,129207784136843),(1257,129207784038539),(1258,13023977843318680387640),(1259,1058448728581857422),(1260,111225898279992692725645329),(1261,262466865186225991416331452422),(1262,3481963),(1263,247613398214211335395356065798),(1264,11585073225236054728730),(1266,927808051544481870),(1267,30226207992195121533763590),(1268,13873000952519625211960),(1269,13577600845760602931280),(1270,114852675792884724251983932),(1271,111225898334040836727767088),(1272,3449191),(1273,1026942225639637192),(1274,74962293209726508034818248),(1275,1121521666642092236),(1276,1026940026280837319),(1277,75264709159093599699927252),(1278,13872528070710124806169),(1279,616568497505117774933978185928),(1280,1058442130840731787),(1281,1914089222441615402),(1282,1085491219147604166),(1283,56522004996480516376723538),(1284,12349341745),(1285,12148146336),(1286,557139516568277056614746939420),(1287,995412079573180603),(1288,1085492869623087313),(1289,9187586567272167833812),(1290,1013431976446238880),(1291,9150598492535645274264),(1292,1094477526070542490),(1293,1013431976714641568),(1294,1013432526269022392),(1295,190767415115790),(1296,133605562368054),(1297,1094496766918860823),(1298,70374650331191),(1299,1094477526070509718),(1300,1108019114164265138),(1301,10589007612394074734624),(1302,38689205310397979621015574),(1303,157232310468633),(1304,38690090862199912092065817),(1305,133056142303399),(1306,9076626847213997441171),(1307,2842911),(1308,576527280542253112),(1309,4722929499351238246456),(1310,576514084792107040),(1311,1878064824006230098),(1312,806214710164119577),(1313,68725986967626),(1314,157233854021661),(1315,1292566082363932698),(1316,1288125161409011744),(1317,13356005721448725102666),(1318,1121528813870252208),(1319,102816283861146),(1320,103366442328217),(1321,414371851607998486),(1322,1474734),(1323,1558314197728223261),(1324,1108019113089736803),(1325,3473536),(1326,8302034753246813462673),(1327,1121530463204991160),(1328,1026944424662892697),(1329,103366375243929),(1330,8892384613399460028624),(1331,134702725243050),(1332,1288061931168702486),(1333,576529479565672508),(1334,702645114417455128),(1335,1558314197057093658),(1336,1094498418201002158),(1337,3023201),(1338,9076897096180008706231),(1339,111225898279994892151955529),(1340,16617053865335653569010875946061873158),(1341,9076834013346746745006),(1342,2744448),(1343,74962477708691342876115154),(1344,576504187979350030),(1345,2028448958170856148560897942634506),(1346,70370891874326),(1347,7969822190145161560087),(1348,576504185160384529),(1349,190221686227003),(1350,62267206765430538217824355),(1351,11677737053),(1352,157233854021658),(1353,102816686514329),(1354,576529479565672540),(1355,16712098014),(1356,396361849333006350),(1357,172627352576042),(1358,1558290006459105306),(1359,68008497545410459141505083),(1360,70374650331158),(1361,576517383058481174),(1362,14228807831),(1363,4722929486155286315037),(1364,106390194929467784688115744),(1365,995365892903338016),(1366,9187586567820446982325),(1367,70372703862806),(1368,576504185160409105),(1369,3514711),(1370,6420115526371311353881),(1371,1288072925882269703),(1372,157235464585223),(1373,1062978719843991756),(1374,9187491977932204671046),(1375,123707676098713),(1376,8302034751047790174353),(1377,68008497545426402261196832),(1378,1013431975707648145),(1379,999913480378728583),(1380,40379093625797830742676425441077329945),(1381,1067476821644869837),(1382,1108019665060642899),(1383,576493191252230170),(1384,13208413754460270772294),(1385,576527276448301081),(1386,4722911482202137485337),(1387,9076748444953826705555),(1388,157239759601690),(1389,157232310493209),(1390,11812470841),(1391,133603213598894),(1392,188022394601527),(1393,1013405584475496563),(1394,157245263691937),(1395,927853687049093319),(1396,72544183036800958848532540),(1397,1058470171072102509),(1398,170428060852274),(1399,74357498236005668038967495),(1400,9076843046387410649288),(1401,396355252263264270),(1402,9076838540037728813191),(1403,614092617278932528298211213510),(1404,16711999710),(1405,70370891874329),(1406,39050251057678482277527985034189488154),(1407,12617777209),(1408,157786093273114),(1409,8301818548021321416733),(1410,69293514628535288417087121077136228434),(1411,190223900885021),(1412,1666430276203339858),(1413,70376462450714),(1414,1080993118353473740),(1415,13577871088677286715472),(1416,103366375219353),(1417,1540279456575709209),(1418,129207784521837),(1419,68008497545426401791459407),(1420,783709906636832850),(1421,91819019985034),(1422,235851150409750),(1423,576504185160417297),(1424,15503966391),(1425,977376786852610130),(1426,188022394601497),(1427,247613398214211334845600251910),(1428,1666466567536140370),(1429,102816619405465),(1430,2271899778577775247328590166507581),(1431,1288072926284922897),(1432,4868328002846839693325115857764377),(1433,157231907807249),(1434,10552551015746338676795),(1435,20771479616325677961960456857401491490),(1436,1020110954126849412237810663504),(1437,12349341757),(1438,916150893780223371541318746194),(1439,132506990542953),(1440,75264709154581202704203936),(1441,111225898334040836727963728),(1442,4722803382616941281359),(1443,16617053865335653605904364093481017354),(1444,4888642609170223062460908050473048),(1445,4722875442960026763343),(1446,4722884450159281504335),(1447,190229672329290),(1448,190229135458386),(1449,12766209877726852776018),(1450,856727958136946414662913998940),(1451,190221015138363),(1452,931042135440921994812029796393),(1454,114852675792886373922201692),(1455,203417436708962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16024f1c26305a9 0xc4c55d4581951e 0x168c1a985a096b7 0x13c45ad8b5496c3) (w 0x2d6e11185a496ab 0x2d8e2fa84f114fd 0x191424780490759 0x113428a801b13be)) (q (w 0x1aec4aa870509da 0x24a448f84c30782 0x23e449f89f112e6 0x1014206893907b6) (w 0x20345b2c329168a 0xc5419e8b6316cf 0x202440585510086 0x160440987cd1006))) (q (q (w 0x2da64d58b450806 0xcac22680150759 0xf1c1e089e716d7 0x123c2af84c3009e) (w 0x25cc38b8929123e 0x24e41ed88f9127e 0x15cc5b4880f06ce 0x26ac5a287cd1012)) (q (w 0x2d94278880c96d3 0x224189833d1576 0x1f3440188090aa2 0x2d142018813073a) (w 0x158419481c096cb 0x1240278b6d875a 0x25543828b6b0c8a 0x130c1e383c10d76)))) (q (q (q (w 0x1c5c494891f091e 0xf6c47c893f12e6 0x2d9440783671272 0x2d14206840516d2) (w 0x16043e688031012 0x13c42b545819356 0x182c12c85de96cb 0x2a3c2c045df8c0a)) (q (w 0xe041bf83a68b03 0x13400a864e96d3 0x23125b7c3ab074e 0x2dc62fa80430a8a) (w 0x29525b9c1990605 0x80c3154b7585e2 0x17e41454b778b26 0x16cc11282730ffe))) (q (q (w 0x13aa139c29101ce 0xbc40054b798e0a 0x2df6111830496f7 0x9cc2254b7f8332) (w 0x18b448d84c484e7 0x2d8c18a80889237 0x1c7c1024b819016 0x174c5ae42058d76)) (q (w 0x10c18985868e3f 0xd3c2944b5d96ca 0x17ac53d4b838a5e 0x2cfc2874b858c66) (w 0x2e1e04089ba967f 0x13c45b2838f1575 0x2e2e12f824a9713 0x5d25c6c2d905ae))))) (q (q (q (q (w 0x89413c4b8f8d2e 0x2e4e09f82d69723 0x11445a44b9583e6 0x20541ce83f5093e) (w 0x2d262c088070276 0x2c625cbca1109c1 0x113a58cc45108f2 0x8bc4ef832901f2)) (q (w 0x16bc2d9849109d6 0xf6c49f873312e6 0x127435d87051272 0xcf409c8afd0942) (w 0x200c404898b0626 0x2c5c2a8839d0f9a 0x205c2e987690f62 0x20542c088070816))) (q (q (w 0x123415d862c845f 0x1ccc4b989510b66 0x204a57ec93907b6 0xd9c5ab422f845e) (w 0x203c1ed89730816 0x1b2a117c813045e 0x2e6626e8b5786ae 0x20024f5c9eb0605)) (q (w 0x2cd4403422f845e 0x2cd45cb4b9b8b02 0xc542c088071016 0x1b36366880c973b) (w 0xd5c2cf8573153d 0x202c5088b9709ba 0x138a54fc1df062a 0x2314201834d162e)))) (q (q (q (w 0x20542fa8b810a8a 0x77c18a880b1422 0x11345118792973f 0x1fa4271845108f2) (w 0x18c449c88f1127e 0x12cc5cf880d0652 0xc4c4008817153e 0x77c18a880b1422)) (q (w 0x288e1178581100e 0x74c2e382690515 0xcc06680d3001a 0x15145c188c5082e) (w 0xc5440584f11702 0x114423c84c0953f 0x201c59a84e48983 0x2ae44f34b358b02))) (q (q (w 0x123c246836106d2 0x25cc2608b350926 0x24e41ed88f1127e 0x2a7c40683290c62) (w 0x202451186330272 0x284419e88010f9a 0x8bc0ef83151016 0x138a511c581100e)) (q (w 0x2e7425987e916ae 0x202c50883131002 0x201c11781df062a 0x288c31888f10b02) (w 0x2ae62018a7e8fd3 0x151409c80e50922 0x25cc3f486330d96 0x288c407836707b6)))))) (q (q (q (q (q (w 0xc4c400880b1422 0x201c11781df062a 0xd7c5a747e98b02 0x2c32511cb5d1702) (w 0xe7451186cd09ce 0x8bc0ef8313102a 0xf6c4b98581100e 0xaf42474b358fd2)) (q (w 0x203c57483670aea 0x25cc4008817166a 0x1fa440883db0e2e 0xddc0048416857b) (w 0x13b43668b5d1702 0x169c40a839d0aa2 0x1c143f483150626 0x200c404849d0d76))) (q (q (w 0xcf440b82bd0942 0x1604403822f03be 0x2ae62738ab8966b 0x4e41b38a4b0922) (w 0x286c3198b35101e 0x1c5c5cd82bd0926 0x18c41ed88f112e6 0x77c18a87e91022)) (q (w 0x201c4058801045e 0x204a117c8170b02 0x68c24042bd9692 0xc644058b9709ba) (w 0x1fd23f4c13b07ea 0x1fa42498b358816 0x160440382bd101e 0x2b8c5cb42bd9026)))) (q (q (q (w 0x201c18a88151016 0x124c50347e98b02 0x174c20587e91693 0x8bc15e88151026) (w 0x3bc59742bd902e 0x262c269849e8fd3 0x205458b85b6893f 0x16de2058581100e)) (q (w 0x139258bc0f913bd 0xfe458c85b71692 0x174c15e840b093e 0x205c40a839d1026) (w 0xaf62c08807045e 0x2c6619480f11541 0x29925a4c3290891 0x2032532c80b06ae))) (q (q (w 0x11e45cf87931632 0x2e5c27184b308a2 0xfe418a83131016 0xaf433f87ff03be) (w 0x20325a7c581100e 0x167c0788b711546 0x11e41a683570f26 0x2d5e0ef83f908a2)) (q (w 0x1e4c03f80f11339 0x12cc0cd81970ee6 0x2d3c0be8b5709ba 0xc54189867f0ffe) (w 0x201c15e81df07f2 0xc4c5cc4b4f8b02 0x160440381df07f2 0x2ac6558879296af))))) (q (q (q (q (w 0x2994271817d1585 0xc4c5a78b570966 0xaf40ef83f9062a 0x1722532c581100e) (w 0x1ffc2018243170a 0x2b0e3198a250892 0x113c2458133162d 0x1c742cf4b4f891a)) (q (w 0x139c28785310bfe 0x11545a7840314fe 0x2b9427284931586 0x27c44b989510982) (w 0x24e41ed88f1127e 0x202c40683290c62 0x205c40a87cd1012 0xfe419e8315045e))) (q (q (w 0x299431982bd03be 0x1b2a38ec581100e 0x18cc38e8545153e 0x77c18983f914ca) (w 0xaf62c08807057a 0x201c1ce85b71315 0x16de40988170b02 0x16044038ae31029)) (q (w 0xfa41398a3a8e3b 0x24e4399893f08a2 0x124c45e42738ba6 0x16cc112871d1436) (w 0x160440385b70816 0x25cc49c8733045e 0x204c2e983db12a2 0x2ad22dbc815102e)))) (q (q (q (w 0x201c23c8793034a 0x2ac238ec17d0b02 0x13741fd87730346 0x77c50d817d0e3a) (w 0x1c762c088070b6e 0xb4c4c5c9a905a9 0x2ba42ba82db1592 0x27aa4d4c811101e)) (q (w 0x203c574857505b6 0x27ae52d86551022 0x2034532c5f51189 0x1e4c29989a9153f) (w 0x11e41a683570c16 0x24e445f881108a2 0x2d5446349a983be 0xefc4d789eb0b2a))) (q (q (w 0x86414889a909c6 0xe7417683030602 0x25cc1178817102a 0x204452d865507b6) (w 0x1c742598493057a 0x16dc0ef8313062a 0x12cc0ce8581100e 0x77c18a83130e3a)) (q (w 0x16de2c088070b6e 0xd9c3fa8ab91495 0x281a38ec3db0e2e 0x2032463c5d30816) (w 0xd2c4d785270d92 0x139c27283bf06a6 0x174c20585af04e6 0x24e43998811102e))))))) (q (q (q (q (q (q (w 0x277c52542738626 0x1014206880f09ce 0x203422588c50a4e 0x1e4c194832b01de) (w 0x11e41a683570982 0xcf43e6880908a2 0xca454f880e8983 0x1fc1d483ab06ce)) (q (w 0xfec1a9834b0ee6 0x130427286c9877e 0x205c40a82731026 0xf6c38b8939127e) (w 0xaf440888f91252 0x16dc1ce849f0c66 0x1642139c581100e 0x1b3429984e715d6))) (q (q (w 0x1c744078a23101a 0x231c18188130432 0x202c1398493141e 0x25cc1178817102a) (w 0x204452d865507b6 0xc541898633057a 0x160440385b7093e 0x18c44788ae5073a)) (q (w 0x48a117c581100e 0x30618081210182 0xf0c139c57d0b1d 0xc4c2a286ca857b) (w 0x17dc1218288893f 0x160636481de8983 0x20322dbc9790751 0xacc5be46c995f2)))) (q (q (q (w 0x63c0c687730f26 0xaa417f46cd82fa 0x149c01981d28e3b 0x97412648c58a52) (w 0x18624d4c28f051a 0x15aa4f5c29108a2 0xd345784a078b06 0x11d418f4a238a4e)) (q (w 0x2dd4528447588fa 0xacc1824ab18566 0x2ae60408b46956b 0x17c446a843913f5) (w 0xe4c4584ac38a86 0x15244fd43938866 0x160c2cf48b1862a 0x2b8e2a389fa9593))) (q (q (w 0x1a12575c2b30c35 0x92a0e4c1c90c9a 0x2d1e16982d7019e 0x14d2571c5f115c5) (w 0x1a1c0f4453587a2 0x1ccc2d74b578c96 0x4cc4ef4b719272 0x1bbc5a7848d0656)) (q (w 0x202447c8a431566 0x114c22c840b0f9a 0x204c40b8499169a 0xa9430c4b4d900e) (w 0xbbc11a82d4969f 0x2e6613684f2970b 0x2d4c2498ae509c9 0x272c47c86570dde))))) (q (q (q (q (w 0x160c1fa89fb0a86 0x202c458813b0632 0x204c205822f169a 0xc5418c813a9737) (w 0x113c05b8b6e973b 0x1c1438386bb0646 0x9d41b481c896df 0xe9c05b81d90036)) (q (w 0x13ac194844f0a26 0x18842d785b316de 0x1ec44c185950b1e 0x2024249849d094a) (w 0xaf420587cd1006 0x163c29a84e4816f 0x1c8c2b98399072a 0x139c59e41c991a6))) (q (q (w 0x102c245835f0ad6 0x1bbc571813b0392 0x24e44f88733016e 0x1c8c47c89291566) (w 0x202c4fd853111a6 0x205c5cd8811173a 0x204c2a88b4d045e 0x175c1e489de8393)) (q (w 0x6c58a86290b1e 0xca42278513016a 0xd7c0e4880d1396 0x1ccc05b848d0916) (w 0x24a455986ef13e2 0x23e449c87230e9e 0x27ec408853111a6 0x1f34404880b1736)))) (q (q (q (w 0x2d345ce822f0aa2 0x6e409840b102e 0x23e455980fb089d 0x17cc40687ff0652) (w 0x204c205801b0be2 0x139c55d401b845e 0x203c59a8812816f 0x6c40388170932)) (q (w 0x124c2528a0c8393 0x1fd42d4862883b3 0x1c8c3a7858f03b2 0xd9c40988d30e5a) (w 0x203c40885750392 0x27ec29885430036 0x2e74117880b0be2 0x2cfa0ecc8170392))) (q (q (w 0x28442ad85730652 0xf6c39689f10e2e 0x76440684e91272 0xd9c409880b102e) (w 0x7245ce801b101e 0x7262058b488037 0x2b220ecc8f91566 0x11ec59142759422)) (q (w 0x6c1178b4d0816 0x1bdc261401b9026 0x16a62788a228a6b 0x1cb62f785e5169d) (w 0xb524c1c0ed02e9 0xf0436f49fb8486 0x2dac53783ad078e 0x1bbc19483670986)))))) (q (q (q (q (q (w 0x203c37a89291566 0x22446988f9101a 0x1f3440483570a86 0x2d2c408801b045e) (w 0x201c24c8b450806 0xcf45b346df88a2 0x20242a880890b52 0x169c1ce87cd1006)) (q (w 0x100c117801b0bde 0x16a62288807168a 0x13c024870516d9 0xf1c1e089e70d76) (w 0x1c5c2618b6b14de 0x1bd44948ab30dde 0xd9c46988f907b6 0x101436f85a9101e))) (q (q (w 0x200c4048499168a 0x201c00d85a70f9a 0xf345a145a988a2 0x179411e85c88dbf) (w 0x16a62d48816941b 0x163c407857316a9 0x1c8c37783cd0dbe 0x150c46988f91022)) (q (w 0x6c117839d0a62 0xc1a36fc8070932 0x1654263821902fa 0x2d4a564c2db079a) (w 0x2b8e04484030b72 0x2c5600d8957045d 0x116422983610d75 0x1c1420184490916)))) (q (q (q (w 0x169c2a884ed0b8a 0x5c4dd4b2389ce 0x10341e383c10092 0x91453783ad080a) (w 0x24a424c83670fea 0x2cd619488f90dde 0x2042571c54915c5 0x18b42b98ae31592)) (q (w 0x2c8c2e886110c52 0x143c2898b35101e 0x2acc37789f10652 0x203437a87230e9e) (w 0x1b7c46988f91272 0x1f3440188090a62 0x1264117801b0bde 0x17bc30a46df900e))) (q (q (w 0x2c542d4822f0036 0x2a7a2d4c8170dbe 0x171236fc3210652 0x143c273896d92da) (w 0x2e7449c89f10652 0x77c2a3880d0a62 0x8bc00d85ef0b52 0x18a4546850e953f)) (q (w 0x234c49c874f13e2 0x205c189839d0652 0x77c2a3880d0a62 0x1744117801b0b52) (w 0x5c42464a8d953e 0xda404189e7089e 0x203c36f83a70756 0x1bbc314857d0aea))))) (q (q (q (q (w 0x23e43a789291566 0xcf43e6880911a6 0x2a3430a85d1102e 0x17bc2d481df08ee) (w 0x143a54fc22f0036 0x1b7c5aa880d016e 0x15cc2ba858b101e 0x1d3c37789f10c52)) (q (w 0xe7446988f91272 0x18542e888170626 0x16a40ef8477151a 0x2a7c117801b0bde) (w 0x1b7e4ab8614816f 0x2dc4088a8d8a92 0x6c0ef84770bde 0x160205bc22f0b52))) (q (q (w 0x11dc0ce84e514fa 0x12943d88493045e 0x205c00d85a903be 0xd7c3b0401b816e) (w 0x8be17186be816f 0x112c2c0c16b0919 0xc7a2d4cab30dde 0xd343a146bf8b06)) (q (w 0x16a451e4761876a 0x2a7e20585a991f2 0xdba564c5e90c31 0x113a360c9550d82) (w 0x2b8e1da832102d6 0x1914298832f0a1d 0x16d42e880bb0c2a 0x255458ac4e90b5e)))) (q (q (q (w 0x174415986189647 0x200c4048205166b 0x2c4e22e8b12840b 0x2cf630d82ab1189) (w 0x20442ba8b350c51 0x11743c98b3d0a86 0x2cd640788d30e9e 0x14426383d30d81)) (q (w 0x2b8e1af848d15c6 0x122a59fc0510d81 0x116422986f515c6 0x2a7c469893f12e6) (w 0x2024408893907b6 0x102c00d88051006 0x170613185c095c7 0x152402d8b5b0129))) (q (q (w 0x1d0c2b883b9158e 0x2b1e00d8805012b 0x2952524ca511491 0x15cc2b681f505d6) (w 0xacc52482db0c5e 0x24fc3a78b130f26 0x1bc437586e711e2 0x2b1c1af83750916)) (q (w 0x202c3e7801b100a 0x2b8c20585f30ffe 0x2b1e40b85f10aa2 0x2c4c3c98b750ced) (w 0xd7c24586eb127e 0x202c3e785f1012a 0x1ec40be85f30ffe 0x20145718ac70d9a)))))))) (q (q (q (q (q (q (q (w 0x2562a8840b0036 0x5f42b58b0f0609 0x1e4c263835f0566 0x195422e86f50916) (w 0x296c54f88d312e6 0x1b36205881107b6 0x15cc16d862f102d 0xd7c159856b1492)) (q (w 0x2544589848b0f26 0x1bdc47889450dce 0x62426387010dea 0x17cc3ff880b0f9e) (w 0xefc36683f30ee6 0x1f3c00d8805012a 0x113a04ac40b1016 0x2554322832f01fa))) (q (q (w 0x122c116836506da 0x25cc22c84530b6a 0xf6c54f893f0e66 0x25440784e91272) (w 0x1f3440188090816 0x17cc3ff85f1101a 0x1b365398592812b 0x204c40380950c69)) (q (w 0x112400e8330812b 0x16c1dc47cf8896 0x281e1b88a06958f 0x204a571c0fb02f1) (w 0x201c04a89ab153e 0x2a7e1af83b8812b 0x14c4587c2190b21 0xc02589c61705fe)))) (q (q (q (w 0x1cec2ee4b438552 0xe3c4f945dd8d76 0x2d362e8896c968b 0x10c25a7c5310a59) (w 0x1772218c3e914b2 0xf4c12dc25b084a 0x1712212c62f0c52 0x96c31445dd8bc6)) (q (w 0x3f40e5425b8c5e 0x167a07ec27904ee 0x183c4b642778722 0x255e4ab88d494b3) (w 0x9225aac3911369 0x9b41804b6784be 0xc1a2f5c5ed0bd6 0x2d544fa430785b6))) (q (q (w 0x28643ff4b558e86 0x5e448280fb1002 0x2db612382d896d7 0x1644305821915b9) (w 0x15d446987230e82 0xc1459b8b0e96df 0xcf43058291052e 0x2242ed87230e82)) (q (w 0x100c1f488d3080a 0x5f45b7880f0b52 0x20244088533147a 0x20343ff87cd1006) (w 0x100c2df8b5287d3 0x14d22d4c0890086 0x16a44fa8973077e 0x26ac2fa880b0086))))) (q (q (q (q (w 0xefc5aa40438bde 0x10c46986f50986 0xfa400d88051016 0x17bc4d58815102e) (w 0x48a021c5f70bea 0x1e4c52482f904d6 0x295430582910532 0x167c298835706b6)) (q (w 0x159c5b5453596c2 0x29bc092853500ee 0x1ffc1dd83b506be 0x6c402804307da) (w 0x17d440a881707d2 0x1b9c38088f10bee 0x131437c88bf0dea 0x25431a85ef1356))) (q (q (w 0x3ec2264535900e 0x1bd44a285350642 0x17bc4d587ff098a 0x201c04a86350bee) (w 0x205440b83e90d9e 0x17dc2fa85ef1356 0x14d640380950c6a 0x2a4305859915b9)) (q (w 0x28f4469817d0e82 0xfb429a86cb0a62 0x205c1f480430626 0x17d42fb801b100a) (w 0x17bc40a88071356 0x28f2021c0950c6a 0x2cfc24640959356 0x114c37783d30153)))) (q (q (q (w 0x23e43a58a4308b2 0x200c404840b147a 0x6c4098817100e 0x20021f4c5511022) (w 0x20542e988c715fa 0x2c5440645358816 0xdb459a848d12aa 0x1bbc39889f107a6)) (q (w 0x290c228845908a6 0x23e41ed89390e96 0xfa440784ef147a 0x18cc3e688031012) (w 0x204c40885350816 0xfa64038043102e 0x60c3c98ab10f61 0x201c29a83e9030e))) (q (q (w 0x8c21f4c813102e 0xdf410245358d1e 0x234c3a58a430e9e 0x1164229845d0f26) (w 0x201c2a8873f08a2 0x204c20588170c66 0x8161f485890086 0x16a631985431679)) (q (w 0xd941b68b230919 0x290c377873113e2 0x203447c83db1272 0x114c22e87930b52) (w 0x13bc39f845108b2 0x200c4048205101e 0x205c31988070f9a 0xfa402188130816)))))) (q (q (q (q (q (w 0x8144d5873e840b 0xfa43678817100e 0x1cfc40b4205900e 0x290c201808887d3) (w 0x2d7459e835f0a8e 0x122a2d4c81709e2 0x13b428784410152 0x96c35d858b0e0a)) (q (w 0x25cc4a889f107a6 0x20341ed89390e96 0x114c22e87930b52 0x15441f4845108b2) (w 0x205c31988031012 0x17f440885a70036 0x1d2c3a784248153 0x15d451e845911a6))) (q (q (w 0x20242fe80a9101e 0x20442d388171006 0x2b7c40040a9812a 0x3bc2e888bb0b92) (w 0x11f42b987930c52 0xfb42a486df0b3e 0x254438088f10112 0x23d43c943e98dee)) (q (w 0x3ec07788010ffe 0x24b4225813901ce 0x1bd44a283e90806 0x205c00d8805098a) (w 0x16e4503831e87d3 0x22415986190bc6 0x11743c986df0a92 0x201440583e908a2)))) (q (q (q (w 0x28f440340898036 0x15e40e389e687d3 0x8943ff862904fa 0x17142e788ad0ba2) (w 0x2a1402481391002 0x20242018443133a 0x194c469874f0f9a 0xcbc04644259272)) (q (w 0x1ae42a987130c9e 0xdb4099825b0d76 0x1094245848d06ca 0x27c44ab880d01ca) (w 0x23e449c874f0dde 0x114422c845311a6 0x17f4044880f07d2 0x18cc3e688031012))) (q (q (w 0x2a42c485a7102e 0x2544038043040a 0x1340bd4089900e 0x195c3778137091e) (w 0x111c19788f90c9e 0x2e0421886b9101a 0x2024201840d080a 0x25640a87cd1006)) (q (w 0x1d8c225816b0eb1 0x130c1e983d9012a 0x25640888d30dea 0x61c3c9817d0ced) (w 0x1b3c04a8ae88153 0x2ac44d580a905b6 0x61c0c187930f62 0x201c40b82050112))))) (q (q (q (q (w 0x1cea021c0430c66 0x2a3c40340898d76 0x1d0430240438086 0x2a646584c8812b) (w 0xc7a102c8fd1521 0x29cc2ca425b872a 0x112a1f4c3df130e 0x102c24844258816)) (q (w 0x11f620584488863 0x201402184b51661 0x235c51045538036 0x204c532880d0a66) (w 0x179c5ad88110aa6 0xd5c1a688150f26 0x114409d89f714c2 0x51425a84e3158a))) (q (q (w 0x202c00d8805173a 0x154e021819b102e 0x12022d4c90705a9 0x51425a83bb069a) (w 0x20144058043173a 0xeec1908abd0036 0x10c5ce8145096a 0x16e6405801b100a)) (q (w 0x16fe077840b1531 0x16e433bc0770ea5 0xc844c745b98f26 0x65c2dc46cb81de) (w 0x12d426e84e102fa 0x20140218b9d028a 0x1e4a2dcc80b0036 0xeec03b8a610ea6)))) (q (q (q (w 0x12c409d84e3069a 0x2e740a284b50b72 0x202c00d88050086 0x138c5308793030a) (w 0x20145ce8145096a 0x154c3b9880b0036 0x67402185b90962 0x25cc583413b8086)) (q (w 0xc84205847d0dba 0x138422884b30e8e 0x2e740a284b509c6 0x202c00d88050086) (w 0x154e09d87b1102e 0x10c2dcc40b1605 0x4ec3d88817094a 0x24bc16245538aa6))) (q (q (w 0x1e4c33b83ba8d9f 0x138423c834d02fa 0x51425a84b309ba 0x202c00d8805173a) (w 0x204c0ef83130276 0x2a3200dc0430aa6 0xd342f340438bde 0x1fb417588008277)) (q (w 0x25cc57284e10602 0x72437286dd11e2 0x202c22889f70816 0x150c0fc8813101a) (w 0x205452a89190a92 0x6c31c88110c6e 0x124c2dc87b08393 0x138c26e8553833a))))))) (q (q (q (q (q (q (w 0x150c0fc88130392 0x205431c88110a92 0x203a0e4c01b0c6e 0x11444fb85830dc2) (w 0x205431c88111016 0x12322dcc5730c6e 0x72440246778816 0x204c2dc86c88393)) (q (w 0x18dc40a847703be 0x6742f484b28d93 0x138c26e861d1596 0x167c48c8a550d92) (w 0x204403288050392 0x205c31b88150c72 0x25cc20841c98036 0x1b1c337832d064a))) (q (q (w 0x1ec4252812d0dc6 0x1f34404817d033a 0x124c55d870c865b 0x20344e5832d09be) (w 0xefc40285970a86 0x202c50884710836 0xff43b98637102a 0xfe41fa8a711026)) (q (w 0x18e440880650392 0x186a208c01b102e 0x205423885e99232 0x1872364c01b0c6e) (w 0xcb426f84391232 0x104436485f1101a 0x11c453887731026 0xfd41fe83f90836)))) (q (q (q (w 0x20540e483bf1422 0x205c31c86371022 0x6c03288051016 0xcb607689488393) (w 0xb12208ca1f14ad 0x233400d46c98cb2 0x1b8620587088dbf 0x205423b81df1026)) (q (w 0x1d8237cc01b0c6e 0xe3c384c399087a 0x202c4fb86f909c2 0x20441f78637102a) (w 0x201c0e4801b0c72 0xbec30d46f98dbe 0x138c2a980ac8e1b 0x18e440883ef0df2))) (q (q (w 0x201c00d88170392 0x10c0ef41c98dbe 0x205437c81c91026 0x205c31c86371022) (w 0x10e36f88070036 0x2bca0e4c22b12d5 0xf944fb455380fe 0x3bc19489888dbf)) (q (w 0x2dd418046f9900a 0x288c40646138c26 0x167c13a85b909de 0x18cc58387b10c26) (w 0x202c4fb84d1100a 0x204436e897308e2 0x204c205844b0e4e 0x3bc228847703be))))) (q (q (q (q (w 0x194269847b0f26 0x1d7440b801b0086 0x12d403245b98036 0x196021801b0b72) (w 0x1be22dcc7270035 0x1dcc3c9807f030a 0xefc2ce83fd156a 0x150c406880509ca)) (q (w 0x15240fc88130dc2 0x16e440880650a86 0x6c31d8807096a 0x18cc2f446138086) (w 0x1b7621c8b988bd3 0x2464370c6190602 0x152430981f9099e 0x18ec40385e90a86))) (q (q (w 0x10c319801b102e 0x1d742dc881100ca 0x38c262401b8036 0x185c21a84f28087) (w 0x38e2f9863480cb 0x7e61ef86cd130d 0x16e6255818f1235 0x17a62ed85d9166d)) (q (w 0x1652309c12f0919 0x186a366c6550a62 0x13c457b46f98be6 0x1cee0f682d68e4f) (w 0x15c23a9c1ef05b1 0xb8c317475d89e2 0x14f429f8b368ee7 0x4cc09b864c8f27)))) (q (q (q (w 0x12c4257831e8f63 0xb623f6c4dd0f9b 0x1f4a400c2d704be 0x200e411800d0016) (w 0x201e015820d03a5 0x200a404c49b1259 0x146c1084803800e 0x1712407c635101b)) (q (w 0x85240ac4350856 0x7bc16b48178116 0x232e2788814918f 0x146e28d859d0429) (w 0x105a466c0910779 0x148c10b48f58856 0x246e0eb82169233 0x232a48cc9190ae1))) (q (q (w 0x1344ed48cb8bea 0x255e0198216925f 0x27da4b5c5a71465 0x85213ac47104ea) (w 0x10ac55249898442 0x3942e685fa931f 0x27d611e82d29357 0x15c42b6839106ed)) (q (w 0x22604485de943f 0x13822efc8231005 0xab4180480387e2 0xb52511c2f11443) (w 0xe3c4fc4a49848e 0x27e631983b90776 0x177a538c2f10601 0xd3c3a14a8d85e2)))))) (q (q (q (q (q (w 0x75a547c6330a32 0x22fc46745258a4a 0x2a962c38b649533 0x2ac611e85e50b8d) (w 0x2af616b80cf05a5 0x5da565c2ad0bbd 0xfb41da4add825a 0x2b7e525887487db)) (q (w 0x922572c0cb036d 0x2ba62e785c504c6 0x2e3257ec57b0c55 0x73c1464b0383da) (w 0x6d40d98216961f 0x74e0e9852e962b 0x16ca591c1f50ae1 0x15cc2b74b318456))) (q (q (w 0x2cf64d18888966b 0x1ba59fc7310b65 0x14ba037c6490cbe 0x181a5a9c02b005a) (w 0x22825aac8bf0ba6 0x79459a4b5d87be 0x26e64dc862a966b 0x14a25b0c5c910e1)) (q (w 0x12bc0a24b6b8a86 0x1b541f04b6f89c6 0x269c35f4b758cf2 0x2e061a7833a8d7f) (w 0x9325cdc5750c55 0x1a44de4b9d84be 0x13a42d849bd80ce 0x15b41c88570973f)))) (q (q (q (w 0x2e8e1e885949743 0x25b25d2c1ef0035 0x1ee25d3c5ef102a 0x1f125d4c8310256) (w 0x1f625d5c83d0256 0x171c069861904ba 0x17145d386150a0a 0xf341d44ba78bde)) (q (w 0x2e842c3856c975b 0x20cc4928840975f 0x1a225d8c7971032 0x1e1a0f4c1e90c9a) (w 0x1c36c4bb3843a 0x8425dac8850016 0x6cc0058007036a 0x1f5a5dbc00b000e))) (q (q (w 0x2ee641b800b000e 0x84c10880591635 0x2ee60068bb89637 0x2c6a5ddc1ed0369) (w 0x345db4bbd957a 0x2ef65de82d6976f 0x16842d283951369 0x2f062e98768977f)) (q (w 0x17e42974bc38816 0x2f1e5c18338978b 0x1da25e4c4f10a5d 0x99416947698816) (w 0x2f36190852e9797 0x2f2a5e7c42d082d 0xf7c42f4bcb84ba 0x126c3e54bd1879e))))) (q (q (q (q (w 0x73410b4bd38932 0x2f5e50885a497ab 0x2f66419849b0f69 0x2f6e32887070381) (w 0xea25eec367074d 0xabc0034bdf86ce 0x2f8e24c882e97c3 0x226a4f2c9e510c1)) (q (w 0x174c3c34be58ba6 0xca440e4be78f16 0x2326464842497d3 0xc025f5c4e91049) (w 0xd844f34bed85d6 0x8ec1684bef86d2 0xb46105800d05d6 0xc025f8c1ef143d))) (q (q (w 0x15c25f9c2eb1796 0x17d44d54bf583de 0x2b362e88acc9357 0x2bc25fbc2eb176d) (w 0x2fe628183170a0a 0x2fee18983150965 0x286a4d6cbd31359 0x17d40724bfd97f6)) (q (w 0x2af42e685c903de 0x137a524ca4901a2 0x17325ffc49308a2 0xfec18f4c01979e) (w 0xbc10a43f787ee 0x30165728c038052 0x301e319828d0512 0x185c30c83570a95)))) (q (q (q (w 0x10d418a890e8a97 0x2602487c54b09e6 0x80c0f082570702 0x164431586290b1e) (w 0xf3426349818c72 0x302e29985909813 0x303618a8a11093d 0x303e47c89290751)) (q (w 0x1ccc2da4c1186ce 0x305650884dc9827 0x24aa60bc367091d 0x153a495c6390aea) (w 0xd345324c1986ae 0x1420b4c1b86ae 0x118c5184c1d8672 0x160c2a2831e9463))) (q (q (w 0xfc404783b8983f 0x18fc4554c21896a 0xa224bec97d10ea 0x239452d4c238552) (w 0x118c3cb48e589d2 0x118c3ca4c259082 0xd4c2a74c27905a 0x30ae15486f89853)) (q (w 0x30b622d84630f35 0x30b43d4845d10e5 0xc5418c83fe985f 0x30ce1b3889e9863) (w 0x18aa61ac2630511 0x11743d1465b8cb6 0x1e9c22e8870986f 0x16e02d82109873))))))))) (q (q (q (q (q (q (q (q (w 0xa3414480cb0499 0x30f61aa803e9877 0x249a02dc05b0429 0x1afa61fc31314c2) (w 0x186c5df8617086a 0xc4c1bc88b28d7f 0x310e2f785ce9883 0x2afa4c1c17f1305)) (q (w 0x186c6174c458566 0x11fc30a4c4788a2 0xc5c284831d0a0a 0x1a2e34586c29893) (w 0x1b0e15982ed0601 0x1c22625c1ef14cd 0xf3440e4709968a 0x9401f4c4d9052))) (q (q (w 0x8942e8826e804b 0x554161862d01ae 0xb8c33386a112a2 0x13d628184f481af) (w 0x2b2a2c2c5070b09 0x6545114c4f854e 0x149601985249447 0x2ab2361c1950d85)) (q (w 0x18e44f74aad8be6 0x314600687d893df 0x27b2353c6370d4d 0x17cc3a249ed8c72) (w 0x13de28184f68e8b 0x2b6a458c3171161 0x19046044adb82fe 0x307e2838c1e9813)))) (q (q (q (w 0x29fa3a3c3190e8d 0xc2c3604a7f932a 0x1b0621989f88617 0x152a0f4c1ad03d1) (w 0x18f4474454b9346 0x27e631b8a3a91d3 0x2d2a357c4b50d5d 0x18f45ac4a3b8c82)) (q (w 0x2cde27f8b369697 0x7e2393c5f50e4d 0x13f43c941f98c82 0x16e631d85b88f27) (w 0x2a227fc4ff0bd1 0x18f459c40a98c7e 0x41400281068bd3 0x41e2f78ab0820b))) (q (q (w 0xaf253bc64114ed 0x91c52442bd8c72 0x1d1e25a87469493 0x1b0238fc63d0e3d) (w 0x2458146c18726 0x235e31b88d69563 0x21632486610109 0x171a330c8371771)) (q (w 0x2bba581ca290bda 0x2bbe53285f509e2 0x1476019851d03ad 0x2ce643283cf0f15) (w 0x2d663b683cf0f71 0x2ee62b3806303f5 0x314e108805b03f5 0x2eda62ac2a105fd))))) (q (q (q (q (w 0x27dc3a24c578542 0x30565fd8c1498b3 0x144a62dc3131369 0x70c10a4c5d8652) (w 0x1c1c2764c5f80ee 0x318e1c6837698c3 0xc6c632c5071575 0x2952634c50318cf)) (q (w 0x140ea4c6b8542 0x141c2d041d5849a 0xca444b424d8a0a 0x17dc5ce4c6d90ca) (w 0x14014828d050e 0x31be4e98096973b 0x18d262dcc5b0a99 0x25444f64c7189a6))) (q (q (w 0x73c2a54c738dee 0x18c3234c758be6 0x17cc63a828c98ef 0x17e02f8b1a98f3) (w 0x31ee2948b830a9d 0x31f632e869d0539 0x31fe44b85331155 0x25b22dcc5d30b71)) (q (w 0x9b430b4c818ece 0x1dec1e888549907 0x2c3e2fc8b0e990b 0x229a643c2e30d4d) (w 0x2272644c8930a66 0x2c52645c88f0a66 0x2c56003800b001a 0x1c005800d0d89)))) (q (q (q (w 0x323e43c82a1191b 0x1c005800d0e05 0xa841548c919112 0x2f1e5e3852e9927) (w 0x158264ac3670921 0x7bc5de4c9786ce 0x16de1b385b69933 0x326e1f983ef034d)) (q (w 0xb52057c08f015d 0x262c4d04c9d8192 0x12944b8498b85d6 0x328617d8c56993f) (w 0xc0c169820b1629 0x328c17a8bf69947 0x140c62b4ca19942 0x22142e9888c98af))) (q (q (w 0x174c5da4ca39112 0x2c0068703126a 0x15b2652cca3000e 0x340dc4ca783de) (w 0x32a628180070016 0x32ae2fc81cf18f5 0x6ca656c23518a1 0x32c60058caf801a)) (q (w 0x32ce3c383d110c1 0x32d645285d31141 0x1f222bbc5771375 0x82417f4cb7894a) (w 0x32ee17589a11973 0x20b25abc1ff16ad 0x32fe4158cbd8ba6 0x2af416b80610281)))))) (q (q (q (q (q (w 0x330e63886189983 0x1722662c5330c0d 0x32b41454cc78bee 0x27ba665c02f1993) (w 0xb6c1694ccd94e6 0x33462318424999f 0x334e01580290519 0xd461a983510c35)) (q (w 0x13ca19ac335076d 0xb62279c243046a 0x9041458cd58192 0x336612082d299af) (w 0xa2262dcc5b177d 0x33762fc8cdb839e 0x1a9a66fc46311d1 0x18b2670c637116e))) (q (q (w 0x1d3c566c48d159a 0x338e47c88d30dde 0x30aa672c3ef0b49 0x116c51e406580ca) (w 0x1e4c22f860499cf 0x1a4a674c637166e 0x1a4e14c846301e2 0x16c2675c22b04f1)) (q (w 0x2f2c654465b8cb6 0x297c1578ca899db 0x33be1528ca894bf 0x1e7c005800d0f21) (w 0x1c823c8c79f000e 0x21f4006800b000e 0x241647e890499e3 0x1f72679cca91605)))) (q (q (q (w 0x2164006800b000e 0x8de11b82888fbb 0x19c267ac9670035 0x2eda67bc5b10e66) (w 0x11b451e4cf9849a 0x33ee43887a70c7e 0x2c00680070fc1 0x63c0c6876a99fb)) (q (w 0x59402a8072831b 0x18fc46e405582d2 0xac0fd821282cb 0x4b43da4cff8006) (w 0x340e07787969a03 0x341607d80ef0f29 0x341e4138bdf1039 0x34260c281870ef5))) (q (q (w 0x33f2685c00b001d 0x21e46464cfd90d2 0x2ed60068bb4991b 0x296a686c0fb1031) (w 0x3ec13d4d0f8c72 0x344e09589829a23 0xb04161804f03d5 0x336e3198cda809f)) (q (w 0x2cc268aca37160d 0x141430a4b318816 0xd9c4474d178a12 0x34661d583a90652) (w 0xc0a68dc4b114c1 0x347e0d28d1d843a 0xeaa663c243198d 0x1b3c2474d218652))))) (q (q (q (q (w 0x348e25386ba8d9f 0x1ae2139c3d304e5 0x2aa2692c4a9094e 0x12a46914aa988d2) (w 0x2bd60e88af49a47 0x1942693c23b05a9 0x582694c2970526 0x1dc54f407180e2)) (q (w 0x265e043899682c3 0x131a54fc9dd0ab9 0x2441094d2b8932 0x34be5a98bc69a5b) (w 0x1912698cc9d0515 0x11ec30c4d33826a 0x307e60f85a29a6b 0x343a69bc5670e85))) (q (q (w 0x18c269cc575153e 0xdc42b746c98d92 0xfc42714d3b8b06 0x124c2724d3d896a) (w 0x12bc1fb4d3f88a2 0x29846a0c4e309be 0x28a420b4d43958a 0x70c13e4d458b9e)) (q (w 0x18bc2ab848e9a8f 0x2cd659a862e8aaf 0x2b364a889731599 0xc026a4c26700a9) (w 0x24c40bd4d4b833a 0xabc30c4d4d858a 0xf7c6954d4f8bca 0xfdc2714d2b8c72)))) (q (q (q (w 0x354e07b86449aa3 0x26ea1f2c3e514c1 0x10a40598015068a 0x131c3168385008a) (w 0x5540bb8175098a 0x195c48f874f02ae 0xb0c352869f0cd2 0x18ec171812b0956)) (q (w 0x2ce10e8b72808b 0x55612f825d12cd 0xd561ad83550b49 0x47408d8027137d) (w 0x75a1adc26504d6 0x65c26f43858056 0x19a624d86128853 0x2f5a210c4210bc1))) (q (q (w 0x11c426f45e18a92 0x11cc1fb469f972e 0x2afa4dfc4df09c2 0x18f46624b73855a) (w 0x355e35089e09aab 0x144428a83430a81 0x269c1cc831e8a83 0x4c46994d598b46)) (q (w 0x356e13a861a9a67 0x24726a9c0f31aa5 0xabc180491d896a 0x357e4fb84e29abb) (w 0x358625784b1028a 0x138427184b113ed 0x16c421085b49ac7 0x13ac2ea85b08843))))))) (q (q (q (q (q (q (w 0x9222eac7050376 0x1342484d6581a6 0x29761fe8a5c9acf 0x3562401c1a51005) (w 0x3446004d598866 0xacc69a4c018b9a 0x35ae2788bc69ad3 0x2c3c144805b1809)) (q (w 0x98c4874c05839e 0x16c6034d6d8a96 0x35be27485b4980f 0x15826b8c3570e15) (w 0x35ce27483db0e2e 0x35d612f82650511 0x2ffe6708bff11d1 0x137a0b0c1610abd))) (q (q (w 0x6844df4d7793ee 0x97c1ad8286937f 0x1afe35f85a09af3 0xe24023820700dd) (w 0xb1431780e901d6 0x19644a88a6902ae 0x1c0437b88f10cd6 0x29ea023c12b05c6)) (q (w 0x17cc1548543043e 0x1f1c2e987ca80df 0x3ae348823281d3 0x177a0abc4991155) (w 0x102c2d9420785de 0x19ae0e68c068713 0x23da348c1ed1725 0x6cc14746f78c66)))) (q (q (q (w 0x32b400680070016 0x24c10a48f78c66 0xc24186844e9727 0x70c10a801a9af7) (w 0x3aa6bec21900ee 0x1f0a05dc1af0176 0x7bc3ae40eb89e2 0x16f42e18ba69aff)) (q (w 0x360604982168b7b 0x1e126c1cbf712cd 0x36165e88779079a 0x28b26c3c40b160d) (w 0x116c4514a2d825a 0x362626384c507be 0x11fa6c5c63910dd 0x185c2198d8d86ae))) (q (q (w 0x126438c44338c32 0x1ba631986e88e33 0x28aa6c7c6331a2d 0x1232515ca450936) (w 0x5026c8c6ef0886 0x2d3a6c9c00d0016 0xa8c47b4b4f8642 0x23e46c88a8491ef)) (q (w 0x23dc1454d91947a 0x126c51648f78c66 0x2acc242844a945b 0x365647c8a3d150a) (w 0x2ed24cac9951109 0x271c2b64bb5910a 0x6cc1444d979952 0x366e003800b1b33))))) (q (q (q (q (w 0x5026cec4990f15 0x4b43e24d9f80b2 0x278e17789e29b43 0x364e4e38d9305b1) (w 0x23da6d1c8f115b9 0x4e46c84da5995a 0x369e11286fc9b23 0x13f628084fd0c09)) (q (w 0x2b726d4c1331375 0xe0c5964dab8cae 0x18621c1c6290c5a 0xdf424749e393c6) (w 0x125c1ed86db12e6 0xc0028140965b 0x46c21b80c49b5b 0x31446c940c58242))) (q (q (w 0x1c0068d0a8243 0x364e25587c69a17 0x3126d7c26318a1 0x404374828d004e) (w 0x1cfc41740c58c66 0x36ce09c88189b63 0x366e3198c511b35 0x23da6ccc1b71b31)) (q (w 0x1ba40da48f78486 0x18626dac2d312c2 0x8ac37e44f389e6 0x36e60e18bc69b6f) (w 0x1862697c6331a5d 0xac61588dbb8bca 0x1452521c40b1485 0x8f416a45158652)))) (q (q (q (w 0x21742ba885e9b7b 0x1ee417787dc9b7f 0x370e13686189b83 0x2c003800d0dfd) (w 0x1c00686f29b8b 0x102c2da4dc78016 0x21344704dc98456 0x227a470c7ef10fe)) (q (w 0x35942e34dcb8932 0x185a6e6c6330b8a 0xc4c3934dcf8bca 0x2f360e18bcc8e4f) (w 0x10926e8c4071375 0x12422c0c40b0b02 0x1ed26e9c13706da 0x4ac0bb4dd58306))) (q (q (w 0x368e6d186f09baf 0x37661b3812d0d6d 0x376e628800d1a89 0x37760c181890ed9) (w 0x171a6efcc511a89 0x3786319825f04da 0x378e320863b1149 0x33ce3198c5119e5)) (q (w 0x366a510c2eb1441 0x67c5be4d9b801a 0x379e5d1883c9bcb 0x271a6abcd570cdd) (w 0x319e6548a1f18ce 0x28aa6f4c1810f75 0x3ec5c84a2b8306 0xb544b081409723)))))) (q (q (q (q (q (w 0x11740778d9492c3 0x346548dde9b2b 0x37ae1ef88dc9bbf 0x37b60c381830f19) (w 0x21026e3c8811b8d 0x1dfc6854def8272 0x1e340c8876c9be3 0x11b4455418d831a)) (q (w 0x2ea45174df38f56 0x12ac3e44df58f32 0x229425587c49bef 0x37ee22e87aa9bf3) (w 0x168a6fbcdf71155 0x2b6c3e54dfd9936 0x61c3b54dff8f56 0x36fc4324e018312))) (q (q (w 0x38164fc8bb49c07 0x381e4328dbf0c5d 0x2ed2704cb3d18a1 0x24fc4804e0b85e2) (w 0x3bc480c939133a 0x2a542c586049c1b 0x2402707c939117e 0x222480c8dd077e)) (q (w 0xf3446e4089884e 0x384e09c88429c23 0x38163fe8e051921 0x385643083cf0f0d) (w 0x221c45580450f91 0x11642088510fee 0x385e45289f91141 0x182c07484ab18fd)))) (q (q (q (w 0x386649c88bf1472 0x386e07488cf0f81 0x13146fb8e191c2d 0x38762e9862a9c33) (w 0x228a4c5c2351315 0x2f9c4674e1f9c2e 0x38863c488df0f0a 0x32b465288e910f1)) (q (w 0x388e11a8dc71922 0x1f1c2558c730989 0x32ba639c8a91136 0x1d22657c00b000e) (w 0x38446e34e258a66 0x383c2614e278fba 0x222707c8f9123e 0x23a43a083d307b2))) (q (q (w 0x14cc4698165147a 0x38a65118dc68113 0x342e3bf8a231a15 0x28d2715c1891bba) (w 0x150c6154a3581fe 0x38be136871c9c5b 0x243a718c21905f9 0x30ea487c5f31346)) (q (w 0x302a0eaca7b03aa 0x1e2c3c187850aea 0x226465a8b9e9c67 0x15d45f24b9f9142) (w 0x223c2e98b9a97cb 0x2e6e44888971126 0x2a5271acdf91479 0x1efc6e24e378aea))))) (q (q (q (q (w 0x38841ef8df89c73 0x234c3a08a3d11ba 0x27ba6fcc5fd08b6 0xbac6e248df91be) (w 0x371654987bf0602 0x237459c84ab16b1 0x11743d24b39947a 0x1db41ef87c496b3)) (q (w 0x38f622e87969c77 0x37ae3c58deb1149 0x23a271fc45d0f19 0x17cc6114e418ba6) (w 0x303618b8c0c9847 0x2e72401c4b51005 0x32c64e402b8056 0x9ce31c82728197))) (q (q (w 0x302a4e6c63b1399 0x9344cc4b9d8c7a 0x2d5e0d68b569333 0x1782605c2651af1) (w 0x64c6a145e1862a 0x350e0c08dd8993b 0xfa26bcc19f1b89 0x12d46b043e98c82)) (q (w 0x1c6631d87189ac3 0x1afa6b6c9a31ad9 0x17dc53a46bf849a 0x24562fc891494eb) (w 0x30fa506c5ef1419 0x18fc5544c3f862e 0x30162fc8c049553 0x1ca265dc2a11975)))) (q (q (q (w 0x9346ac47298c72 0x28b60c18a2c9ab3 0x3c38185b91269 0x31422dcc6d90dfe) (w 0x26842b682d30a0e 0x38e42ba89cc926b 0x33c46e387fd194a 0x216c4f288ce939b)) (q (w 0x2e7c4484dc590be 0xf7c7104b9f9146 0x228c65a89fc9bb3 0x4bc4044e218f4a) (w 0x390e2ba886c9013 0x12b430287930c55 0x338414d88bf12a2 0xb8c4fc893907b6))) (q (q (w 0x1cc4582429b8ba6 0x6543dd4b0592e6 0x3916077812b0f36 0x225c3e08c9f0f41) (w 0x118c3d54c9f9336 0x267472281769c8f 0x391647c865702fa 0x1caa724c0ef14d1)) (q (w 0xa845f64e4b85c6 0x138c3ad84809c9b 0x1d6e50b83ff0903 0x118c61287690f19) (w 0x1fc430947698ba6 0x1fc665b88410816 0x329464884631471 0x1fc44554cb78f22)))))))) (q (q (q (q (q (q (q (w 0x27e463f47f18f92 0x2b6c3e34e4f8e92 0x6143b64e518f4e 0x21d44d68ce09ca7) (w 0x2b7272ac87310e2 0xa4465b4e578302 0x396e1788c909cb3 0x1e4272ec17f0f89)) (q (w 0x324272fce0508c6 0xbac5da4e6185d6 0x39961788cfc9cc7 0x138a733c17f14d1) (w 0x397c6484e6994c2 0x394a72fc2910542 0x2e5a729ca6d02fe 0x308a735c4df08e6))) (q (q (w 0x1c005800d0366 0x268c2fe82eb1c12 0x185a736c2a90be6 0x17cc12f826d00de) (w 0x4ec240406f8552 0x15d45ce413b89c6 0x39be1e88d208903 0x2f1a09dca170275)) (q (w 0x1c005800d0366 0x118c3d14e719952 0x2e7446088ce9ce7 0x26e64dc88ce9183) (w 0x33320b9c12d02e5 0x22743c48d8907be 0x333643988ab1146 0x23062ba85d31181)))) (q (q (q (w 0x21c4437886d10d6 0x38343d24d8990ea 0x1d041df8d851bb2 0x30bc6c488d311ba) (w 0x362610e821902fa 0x21b443587230901 0x37e4469887510de 0x8640be8d8914a2)) (q (w 0x362600d82ff043a 0x37dc0fc8195185d 0x22743c48ccd0aea 0x362443988ab1146) (w 0x5f417f8219043a 0x1d046ec41f98036 0x5f446988dd1c2e 0x3862666cc2f0522))) (q (q (w 0x33340cc88d30dea 0xa9c617829102fa 0x21d44fc8870999b 0xa9c6178291199a) (w 0x37dc0cc8dd8999b 0x234c51e88dd0e82 0x30bc66688731146 0x32ac0be81f9054e)) (q (w 0x24d20fcc01b09de 0x12646f5493583de 0x3626617817d147a 0x21c44378e4110d5) (w 0x30bc6c48dd990ea 0x383622d88329bd7 0x21c44198bc30f75 0x29445e1cdf910ea))))) (q (q (q (q (w 0x37da6f5c17d1bd6 0x237436d8c2f14a2 0x21cc451878907be 0xbfc10e89351bd6) (w 0x33346f5c9cb02fa 0x22aa666c01b03f2 0x30bc66688730e7e 0x6c0be8deb054e)) (q (w 0xa1a0fccb2103f2 0x8240f681410192 0x14d2666c2d305aa 0x1c545ce40018002) (w 0x1e9c3d584e90aea 0x1e9229ac4630f42 0x388c666471588c6 0x1ff42408c8c9bd7))) (q (q (w 0x86429a81e51342 0xbec6f58e730e2a 0x322229ac8d30e46 0x1e82644c7491c9e) (w 0x174c7284deb88c6 0x174c3d54dff9bfe 0x14cc30384630f4e 0x385e7108c891bd6)) (q (w 0x1d0429a82ff0522 0x68c00d819d11a6 0x32b4666453583f2 0x14d472f888905fe) (w 0x7e40d1819d0036 0x20e423188c08a6b 0x1e5c421883f107a 0x39243d548c19076)))) (q (q (q (w 0x38665ce8575199b 0x388644b82e31735 0x23a470c8be5113d 0x2f9670d8e21173a) (w 0x37ac5ce85751c8d 0x28ba5f2cbe51ce6 0x2f9470cc7a51756 0x1c8c3a0874f0cae)) (q (w 0x230646088d311f2 0xa4446987411c2d 0x2f96460821905fe 0x3bc70bc12b1509) (w 0x1ea44208e218f92 0x6740be853517ca 0x6a29ac1f90346 0x25142124be5926a))) (q (q (w 0x118c2e988cf0e82 0x20fc41e88391a06 0x251642087971086 0x23a447c86571bfd) (w 0x388c64f88929c47 0x25cc4a8822e993f 0x1f14599866f0d42 0x22943c287a51756)) (q (w 0x1eaa64fcc9f1142 0x118c3c687a7190e 0x16541df84dd0926 0x14cc46987230e9e) (w 0x37ac38a8c8788a2 0xbfa38ac945193e 0x1c5410c8c551cb2 0x388671087a8993f)))))) (q (q (q (q (q (w 0x14d45f28945193e 0x68c0ce817d1396 0x7e659081f9034a 0x1e6c3dd829b1065) (w 0x1f7c43a887110de 0x116c7074535908e 0x32943fe8dc70956 0xbb41758cfd1c72)) (q (w 0x31ce639887097cb 0x174c3d58e491085 0x31ce70d88e918e6 0x30bc6398e3510dd) (w 0x2e6c47c86570e82 0x181a639c8d30e9e 0x15d425688e91302 0x21b445c8ce10ba6))) (q (q (w 0x21d4438886f0f76 0x37e443388470fbe 0x1d3c5cd8c73033e 0x5f446987230e82) (w 0x389c077890098e7 0xbc46178cfd0f22 0x5f45f28c73032a 0x37dc3a8490185b6)) (q (w 0x15d472d88ab10e6 0x240445588a3113a 0x7bc5d7475185b6 0x30bc6c485349203) (w 0x21c414d879a8a6b 0x333455388470fbe 0x23e43a086571c36 0x11c2624be591a6)))) (q (q (q (w 0x22943d287c50956 0x2f9443787ef109a 0x30bc29a8099128a 0x67c5e1404782fa) (w 0x33f2023c17d008e 0x6540cc82f11b12 0x1fc44534047808e 0x24040238e5b0a6b)) (q (w 0x6c59089cb0ea2 0x233c646404783f2 0x118c3158755117e 0x1ff46e387910aea) (w 0xb6c1758cf1194a 0x30942e989b88ea3 0x20fc41e88390aea 0xa723f8c83b1086))) (q (q (w 0x86c32e869d1c92 0x386c0f08be704b2 0x1d0464488e909fa 0x22bc47c865711a6) (w 0x78649c89f10a66 0x29a4274844515a1 0x39cc231878d0f4e 0x195c49c89f103c2)) (q (w 0x39243e2421b91f2 0x195c5cd821b0f4a 0x1fc446988f90e9e 0x86e16d87511182) (w 0x3bc7308e171081 0x86e10d87c90f52 0x966175890114a9 0x225c449829b0f41))))) (q (q (q (q (w 0x386c0f087e71096 0x1eaa0f0c8d30e82 0x78423187a70ed2 0x2eac57d41e1928a) (w 0x388438a81e10f4a 0x272c10d8259128a 0x86e602801a83c3 0x6740d181a503c2)) (q (w 0x7e417b82f9008e 0x33e2023c17d04e2 0x259c0fcc21f0542 0xa6e023801b04b3) (w 0x6c14ec24d17ed 0x1c5614d82f9008e 0x21c23b4cc5b1331 0x2ce43a788751c3a))) (q (q (w 0x37dc02147f191a6 0x18aa021c8731156 0x234c553874f01d2 0x1eec395883281d3) (w 0x84c0f280e90f36 0x3914419484b8ae6 0x5f4425807701d2 0x3bc51640e98ae6)) (q (w 0x3a443a87cb0f56 0x5f44cc85730086 0x30bc00d82f905b6 0x3a6023829b0e2a) (w 0x93407482f1176d 0xa6c00d8b2105f2 0x16e43f040e9808e 0xa1c01580ff0b73)))) (q (q (q (w 0x212e16d821500b6 0x191e10985670c8d 0x3542a683150829 0x15c41d881430b4a) (w 0x2442dc89cb01fe 0x7343f88647041e 0x15cc16d80431096 0x2664179826b0ed2)) (q (w 0x4ac6a640439642 0x39c07f87d70dfe 0xa1c0f280770056 0xb6c108821500b6) (w 0x3fe1aa803e81ab 0x3fc08f82850c69 0x10c22880d5039a 0x654179815504d6))) (q (q (w 0x1c5400d80e9033e 0x5f414d82f705f2 0x2fdc12c4043808e 0x169206ac21f049a) (w 0x25c5028c9b1702 0x85402d85670056 0x269c60a402b8422 0x1694074c54d062a)) (q (w 0x18aa0a1c24d1936 0x23e43a786571bfe 0x31b42a9425991a6 0xa163c587ab10ca) (w 0x1f243d4872b1081 0x1eac231828486ab 0x7941aa8259082b 0x31bc10942598ae6))))))) (q (q (q (q (q (w 0xac0e6814304b2 0x2c844e589990ed2 0x35414d82db05ee 0x68c0d2801b043e) (w 0x5f40238043033a 0xa441508e048057 0x1d4473040438602 0x272c02180479202)) (q (w 0x116c54c4043985e 0x32446528c8d0eaa 0x24046e38cfd139a 0x10c153830105d6) (w 0x33c2021c01b1396 0x1ff449a8dc71216 0x324c10c8c8f185e 0xc0c58882910542))) (q (q (w 0x272c02182ed0602 0x10e00d802b1642 0x35614882a1196d 0x14d46ec818d1bf1) (w 0xc020a1cc2f043a 0x140c654815f0542 0x195c534418d9956 0x37e447c87bb1066)) (q (w 0x37746f4877a84b3 0x39c29a82590537 0xa9c18082f31816 0x50e10e818d0286) (w 0x96650582f30605 0x23a464641438286 0xbc46e38c91194a 0x50c61780d50602)))) (q (q (q (w 0x116c4744355831a 0x33f46488ca5191a 0x6341aa8a231c52 0xa9c72c41438286) (w 0x50c1aaca0b060a 0x10e015801b0086 0x1e446e384631215 0x324c6478cf10ffa)) (q (w 0xc0449a82910542 0x272c00d80470432 0x2e72023cb210056 0x240467885750e4a) (w 0xb6c10c89cb191a 0x329459082eb1b8e 0xbac3fe801b1cc2 0xac02382a70602))) (q (q (w 0x2c844808750808f 0xa9c6358c571922 0x11c5058303060a 0x124c35340478056) (w 0x321c26f88a1114a 0x5fc3e0414388a2 0x7845368e5d1c46 0x3541808271043a)) (q (w 0xac021801b031a 0x22dc0a18c248a6b 0x86402185351bd6 0x63406a830105b6) (w 0x50e01580470036 0x1ea43c4818b03c1 0x10c13881430f92 0x63406a8301043a))))) (q (q (q (q (w 0x337a0a1c02b0036 0x1e446e38c91194a 0xc040a182f1191a 0xac00d818d01aa) (w 0x1d8423c8b4481ab 0xefc6e284e109c6 0x1c8c3a085e91746 0x14cc47488d317ce)) (q (w 0x62e0c08a848287 0x50c3e287851756 0x138c61e81228287 0x1e044cd818a8247) (w 0x48c22881430f82 0x9ac60580e70202 0x87410c82f3037e 0x2ed2080c2a70602))) (q (q (w 0x1ff46468ca517fe 0x10c08082f11c52 0xb6c023801b031a 0xac06a82a70602) (w 0x39c0c08e168203 0x1e241788c0b0f92 0xc040808bb11922 0x87406a810b054e)) (q (w 0x10c25c802b04e2 0x387a021c0470036 0x10c1aa40479912 0x282c67c40438056) (w 0x6c080c21f01ab 0x19fc01580430247 0x10e1ee86ba8057 0x1e920a1c45b10e9)))) (q (q (q (w 0x73c629418b9cba 0x5fc3dd418d831a 0x174c274865a83c3 0x14d61788d4a86ab) (w 0x10a2a9c3df1b39 0x114439404387ae 0x15bc10583b8808b 0x191e59b89808b73)) (q (w 0x196e3d3817f0f8d 0x1f2c4328d430f15 0xa8453846ff913e 0x1c960be8a848e2b) (w 0x1d46648845b19f9 0x33423aac4450a1d 0x3834420417382e6 0x212e10c88ee8fe3))) (w 0x45bca690f81 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(13,174),(16,127242025229758921382625287),(18,109961297395849),(21,136354341511296),(33,122407908650548009959440401),(34,74961665795207331362258976),(35,614091408353108355086780399672),(39,94911671576630870917136428),(42,66498447197151379519078544),(43,78623671582742),(45,96768768655499),(47,792729752087707787),(50,75264709159093596746866868),(55,9187564020133684224177),(56,56825417187140972093513867),(66,193138594659002634868287946758),(68,174245177351909006016041879820547385737248),(70,7302553858654636807934968194465862),(74,15200693644017212915800),(84,36574286156395326617550880),(86,1085491220020134095),(87,62871780364736984255660168),(89,103365838348433),(91,999913480377688135),(93,282270278373146871828672757766),(96,8154433759264942268552),(98,67404403669581404814123143),(101,103366643605651),(106,132502963740832),(107,567622228614437842636289078378078121730074),(112,16309346526),(113,16711925943),(114,15705358563),(116,5030634339232965340201900515393692),(117,8966158076141804273692),(126,93702598165047054264844328),(127,1085464276884332678),(128,16174669984),(130,12215058583),(131,1121529913046163637),(144,125356876398748),(145,1974432),(157,614088989948030818806362538136),(161,123153624801369),(162,1026944424327389391),(170,132503299317935),(171,136347495702621),(175,8523422686684984516783),(176,896335691500381770113010188303),(178,544988887132012576),(185,36574248938610618404093966),(197,1080949682677350433),(198,614090803668842154377304465568),(212,80273610948643),(217,91819019944070),(218,94018043199622),(219,98416089710726),(220,124804368777350),(221,14905419600110310195234),(222,99515601338502),(224,194621209362531),(228,34758831188952051053969430),(229,1324114368224616454),(233,74357461319984127709397126),(234,609139647826833824919875649710),(235,126456052375686),(236,576523981134954575),(239,133605763907758),(240,1008892084880678937),(244,19949416044135956002979846),(245,1342130966025822218),(250,102266259726474),(251,128655344124075),(252,132503567786159),(253,128655344099466),(254,1053944579064422538),(258,70372435427354),(259,851283146125320246),(269,127005942538416),(279,940939013525417482116043071517),(280,11289668611578937106450),(281,11289920815357093109778),(283,9076626847213997572243),(290,1504261106326700111),(292,837769598330101906),(293,1089971177462849682),(294,16175112368),(300,102266393854108),(301,1067478470241165512),(313,13577366650333038387277),(314,75264524660127665212891353),(315,1085495067505434827),(322,69520835371025862400606240),(333,123155772473377),(334,1085471426595913903),(344,9187586567820849619097),(350,13577366650333038239821),(360,68915671597550781978534031),(366,14020088512500382261301),(387,101166882226237),(389,262473514573395310948597170186),(392,14794739153262386675778),(406,2066283061724913541134),(408,12027736546106405347334),(410,7674777890850203615367),(424,1121531561172869304),(426,2596457950851484440261049218203698),(429,57128423450335020332531856),(439,12175328513094859710474),(441,38689205292379183065022486),(449,4237315833064222388369022851401518292576829506),(450,126456052375695),(452,203417436708914),(453,129661279064764051601571852),(457,125359158403281),(461,576529478961455133),(465,11812470845),(493,3408000),(498,8412728726838752960665),(500,34155991763778151360233489),(502,8892330556458291241158),(507,1026944424327389329),(520,37782879821990900248297486),(522,69520835371025862400876576),(528,921139219441970303187357696050),(530,188024206589974),(532,8302034753247350333593),(536,190223229730842),(537,75264709168096400438132888),(542,1121528814205984976),(570,1121521666105114777),(574,188024206590022),(576,111225787635561995961163824),(591,1085496168560591049),(608,1094477526137757862),(629,194620672491619),(630,194621209395299),(631,16242262243),(633,616568496471973982374223863987),(634,16577749175),(635,1090000867430719627),(638,1693423836756484184),(639,2535600817311215543840439949131810),(650,1612345298024783910),(653,74660061741312600339505294),(654,128106460790951),(658,135803042185383),(666,123707407638685),(669,38689205292379183065022489),(672,891425031574052344718489354278),(677,9187586568372216447160),(678,136355080093896),(679,136355549880520),(681,648580475258642513),(683,7708172342585058639872488351555610),(689,2068998919981883390543564107759622),(699,153825742750172195952898288657786420150278),(704,12766687193307663761441),(706,15906717917),(707,16108069068),(724,8965964399367460831366),(731,1292591922296774670),(732,584378731125893080478945517743),(734,136905506840755),(735,517962337806917646),(736,134702725243034),(746,549957784193497929607120731413282958934050),(750,9187586567821520969938),(751,12215287862),(752,9187564041576979701936),(755,8634076139976448901318),(756,124525262923408076350095440),(757,136355885252768),(758,136355885252788),(777,1558296054108479517),(792,3539072),(801,14905550244087023403104),(802,14351864145614343323654),(803,2329668603827925542803029412029136331589442111276283396130),(804,14647012050793696149510),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3481969),(811,3514655),(812,3547451),(813,1089956881932107809),(814,14499591230488700059682),(816,12483723322),(817,3481873),(818,3449113),(819,3416349),(820,1558298802887548957),(821,8228076619823022727303),(822,3121439),(826,10737918001),(827,190223229878298),(828,14499591248083033849922),(829,14757976291497346990176),(830,3187043),(831,16309272759),(832,3186983),(833,3285287),(835,3186987),(837,2711851),(838,3186995),(840,846779546028187787),(841,4722911475602852986905),(843,10589007612394074669088),(845,3547447),(847,75264524628598619127906464),(848,3416379),(849,3039547),(851,14020088512500852293692),(852,3350845),(853,80273610948675),(854,3187015),(855,71032878431577794735104200),(856,14647165200672710262850),(857,3318087),(858,3318097),(859,4169319985712998858769),(860,15052993570294320398402),(861,14942313105852063088706),(862,80273610948709),(863,9187586566722411757744),(864,9113718514638158160014),(865,136901748301977),(866,1035908187906162790),(867,2951834874649145196561),(868,576493741612023834),(869,896264706506039310),(870,15680781871742624333872),(871,3394534208924291514394),(876,1089951383434608754),(877,576514084792041504),(878,134706416558269),(879,9187505493132019638479),(880,75264709159087551580405920),(881,1288072926284955665),(883,3383643),(884,1004403884255756423),(887,3514715),(889,1080944184179867760),(891,8228076619822955438215),(892,1121523865061097655),(894,576493741612089370),(895,8634004053790880137329),(897,1116972981198831736),(900,41377109994087748048263459373846208712),(901,131957033582792),(902,9187586561773535633569),(906,100617461956765),(907,3416427),(908,68727262158908),(909,1108013067185733671),(910,136901815623856),(911,114852565094406983399596124),(912,1053922586415644778),(914,88519276183574),(915,614091710584585833374241366214),(916,563012083009585200),(917,270248416054059033),(918,1121529912375042229),(919,103916332589212),(920,3416435),(921,3449203),(925,846779546028163211),(927,68725987016736),(929,8486502187386772472008),(930,136905573990583),(931,1013423729370775712),(932,576527279736946744),(933,68725986951200),(934,14942407690241203339330),(936,136354475704409),(937,1058448728716075162),(938,13208337187768711716887),(940,70374918864922),(941,5030631860934739883213973156462736),(942,1094503917571096746),(943,1044962120432017583),(944,8486502192334641946826),(945,2809984),(946,576505837582368838),(947,1108019114164330709),(948,1117025214444388528),(952,123623216890462264228954122),(953,114852675792881974466011165),(968,12080840728),(969,2535600816102142132265419658395682),(983,1414199006430904349),(984,1823994135250690054),(998,1026944424931295389),(999,103375185313602399072010312),(1001,819735405792378934),(1003,837749804301860922),(1004,125356406628498),(1006,13825900622),(1008,1008886590141939808),(1010,157234122457113),(1012,1288072926284947473),(1014,68917073752784910748811421),(1016,1117015865373171770),(1018,576519582350196815),(1020,2914918868503589240846),(1022,1474684),(1024,102816485294234),(1025,123709823770769),(1027,100067437764751),(1028,38689205292380284388638749),(1030,9113741038131101425834),(1031,8597223191920176914602),(1034,1108019114164297941),(1035,792729752825897095),(1061,797207510372909136),(1110,1094498968359362743),(1111,196819561537571),(1112,9187586567272771813577),(1113,999912930287362190),(1114,11811659833),(1115,86446682307337513307734038),(1116,9150621011627119288416),(1117,157234122457110),(1118,7708172360418669928653819766079570),(1119,3449209),(1121,123157785346075),(1122,9076843046387410452654),(1123,1058449279075868826),(1124,38689869415704834083127318),(1125,1094503917571219669),(1126,8191286724913870004363),(1127,13872496542763753201752),(1128,126456320278555),(1129,3383424),(1130,1121530463808970968),(1131,4612231011162810408985),(1132,1121529912375050407),(1133,576514084792107088),(1134,576514084523606048),(1135,61149356153906950567452909233089814576),(1136,594245071879327059109264850984),(1137,3481959),(1138,4722884455657577693222),(1139,3088512),(1140,544999334170386520),(1141,15200693644017212915768),(1142,3383667),(1143,576522881690370096),(1144,3547423),(1145,1058448728514674830),(1146,14564352146),(1147,73450656261291867441930390),(1148,3506304),(1149,576491542320398358),(1150,2351232),(1151,157234122645536),(1152,1080993118353318063),(1153,1107986675684237335),(1154,70372703862798),(1155,1094477525801844870),(1156,8486322025257252348046),(1158,1288082823433101326),(1159,75264561576132708304085172),(1160,1121528814205984944),(1161,2028478670243140771177216585777168),(1162,1044962122311065775),(1163,103914385932346),(1164,71032915207958055708082318),(1165,8486322025257252274310),(1166,1085491219751624864),(1167,3514721),(1168,3481935),(1169,576517382521610254),(1170,136904298651801),(1171,8892344075504450085024),(1172,3514703),(1173,563012083009781840),(1174,38689205310397982976507930),(1175,262466865186225991416331493382),(1176,2580767),(1177,3121499),(1179,837770697841574044),(1180,3440768),(1181,10588949044705714552854),(1182,1292563883072208918),(1183,3449175),(1184,2810143),(1185,396355252263272470),(1187,3088727),(1188,2066283061724913516558),(1189,9076838516396282732694),(1190,1117015865104736310),(1191,2892119),(1192,3416445),(1193,31133086837835638623092753),(1194,14315123807345938333762),(1195,896312544523829383),(1196,837769598262837394),(1197,1108019114365698226),(1198,135256239546546),(1199,846779546229497995),(1200,846779546229506194),(1201,8264983612170240573536),(1202,1062978718233223343),(1203,132503769120943),(1204,34758831188952051322503190),(1205,124807925784691),(1206,1108019665061036244),(1207,16510623951),(1208,544998783004655641),(1209,3416411),(1210,103366642786331),(1211,11879284848),(1212,2744607),(1213,1292577078822617102),(1214,16644833409),(1215,136354475286641),(1217,1288059731944095769),(1218,131951596937240),(1219,12987016787981636993041),(1220,1085463728604979342),(1221,1053945129424298158),(1222,13208413754460270542886),(1223,14564352151),(1224,8634085096041432768608),(1225,123155772080155),(1226,135255299866738),(1227,842269899086766219),(1228,1117025214578606256),(1229,1035930179346415643),(1230,70370891841550),(1231,136355549806721),(1232,102816619602090),(1233,136905708314808),(1234,9076640358562769608851),(1235,132505715417264),(1236,74357866968201516813566098),(1237,614092919658015431038170742962),(1238,15033663581),(1239,16108069073),(1240,1080987070167130256),(1241,8634076139426088599690),(1242,15906717900),(1243,102816753819802),(1245,2028448957264014187361744988487686),(1246,16616688715103144019930474951534026758),(1247,8412728729588269785233),(1248,8191291231259122057351),(1249,13651153631026661179442),(1250,8633913992245169733770),(1251,15302295723),(1252,4722929492201660964893),(1253,16242229475),(1255,67706118485021866007650355),(1256,129207784136843),(1257,129207784038539),(1258,13023977843318680387640),(1259,1058448728581857422),(1260,111225898279992692725645329),(1261,262466865186225991416331452422),(1262,3481963),(1263,247613398214211335395356065798),(1264,11585073225236054728730),(1265,616568496471861390734070620314),(1266,1089984367642452046),(1267,30226207992195121533763590),(1268,13873000952519625211960),(1269,1121531563520761913),(1270,14020088508102268911676),(1271,13577366650333239574576),(1272,3449191),(1273,1026942225639637192),(1274,1094478076094881962),(1275,1121521666642092236),(1276,563016481593032760),(1277,1094478076094898330),(1278,13872528070710124806169),(1279,616568497505117774933978185928),(1280,1058442130840731787),(1281,1914089222441615402),(1282,1085491219147604166),(1283,1085496717980852429),(1284,12349341745),(1285,12148146336),(1286,1121529911972421813),(1287,995412079573180603),(1288,1085492869623087313),(1289,9187586567272167833812),(1290,1013431976446238880),(1291,9150598492535645274264),(1292,1094477526070542490),(1293,1013431976714641568),(1294,1013432526269022392),(1295,1058470171071824010),(1296,102816485212313),(1297,12147990681),(1298,70374650331191),(1299,1094477526070509718),(1300,1108019114164265138),(1301,576514084523401245),(1302,576514084523188246),(1303,157232310468633),(1304,4722911482201734832153),(1305,133056142303399),(1306,9076626847213997465747),(1307,2842911),(1308,576527280542253112),(1309,508960090381549647),(1310,576514084792107040),(1311,1878064824006230098),(1312,806214710164119577),(1313,68727195050058),(1314,157233854021661),(1315,1292566082363932698),(1316,9003105586046356021395),(1317,13356005721448725102666),(1318,1121528813870252208),(1319,102816283861146),(1320,103366442328217),(1321,414371851607998486),(1322,1474734),(1323,1558314197728223261),(1324,75264709163597748948902100),(1325,3473536),(1326,8892344075504718160017),(1327,1121530463204991203),(1328,1026944424662892697),(1329,103366375243929),(1330,1094503917638443206),(1331,134702725243050),(1332,1288061931168702486),(1333,576529479565672508),(1335,1558314197057093658),(1336,101167217770653),(1337,3023201),(1338,1099011914909311159),(1339,13577312604388663763017),(1340,16617053865335653569010875946061873158),(1341,9076834013346746745006),(1342,2744448),(1343,9150693079674101858514),(1344,576504187979350030),(1345,2028448958170856148560897942634506),(1346,70370891874326),(1347,7969822190145161560087),(1348,576504185160384529),(1349,190221686227003),(1350,103916063924278),(1351,9113741025488798302407),(1352,157233854021658),(1353,102816686514329),(1354,576529479565672540),(1355,16712098014),(1357,172627352576042),(1358,1558290006459105306),(1359,1914089222441812010),(1360,70374650331158),(1361,576517383058481174),(1362,8966198612941531087050),(1363,4722929486155286315037),(1364,12987052816778052313120),(1365,995365892903338016),(1366,1121529911972389045),(1367,70372703862806),(1368,8929066404873044705419),(1369,3514711),(1370,136901010129049),(1371,1288072925882269703),(1372,2028448958170856153064497570005007),(1373,1062978719843991756),(1374,103366643761299),(1375,123707676098713),(1376,8302034751047790174353),(1377,75264561580636860640370904),(1378,1013431975707648145),(1379,8191291231262544846987),(1380,9187586552977241342133),(1381,101717040635958),(1382,8458373944670886132889695073828890),(1383,576493191252230170),(1384,13208413754460270772294),(1385,576527276448301081),(1386,4722911482202137485337),(1387,9076748444953826705555),(1388,157239759601690),(1389,19193372697),(1390,157232310493198),(1391,109416051325434550532440138),(1392,188022394601527),(1393,157233854021646),(1394,98416425255046),(1395,927853687049093319),(1396,74357904041848494076903570),(1397,1121531562716496025),(1398,170428060852274),(1399,8966176093294126809288),(1400,9076843046387410649288),(1401,396355252263264270),(1402,9076838540037728886919),(1403,614092617278932528298211213510),(1404,16711999710),(1405,70370891874329),(1406,114852675792886373519163437),(1407,12617777209),(1408,157786093273114),(1409,9150693079674101596338),(1410,1032480683002443316612723081298),(1411,190223900885021),(1412,1666430276203339858),(1413,70376462450714),(1414,1080993118353473740),(1415,1040432681274695830),(1416,103366375219353),(1417,7464543302641319599575046349004908),(1418,125356406595726),(1419,247613398214211335395356106770),(1420,4722830402015078047769),(1421,792729753094414482),(1422,235851150409750),(1423,576504185160417297),(1424,15503966391),(1425,8670987639222433071242),(1426,188022394601497),(1427,247613398214211334845600251910),(1428,1666466567536140370),(1429,102816619405465),(1430,576514083785015322),(1431,1288072926284922897),(1432,1666395641519497271),(1433,157231907807249),(1434,940905461701852503643961917483),(1435,2535581007851665260734022372622370),(1437,12349341757),(1438,135255299653752),(1439,1878064824006098994),(1440,75264709154581202704203936),(1441,136901815623840),(1442,1026942225639629000),(1443,8929070911221921120426),(1444,1540287703315791951),(1445,113652604392412726822567977),(1446,1108019114164256885),(1447,1108012513067081799),(1448,190229135458386),(1449,1108012517093924999),(1450,127244165443939071876202552),(1451,30225396254380090508771338),(1452,1080947480969617497),(1453,132506722107537),(1454,8929305058264664907793),(1455,203417436708962),(1456,74357940926329441703837792),(1457,74962366992199753001500882),(1458,1094504467595583690),(1459,851282596369686674),(1460,1504253408134668358),(1461,9187586566722344992934),(1462,1094477525197996179),(1463,564568668182836511250916311197),(1464,576524531696156754),(1465,123707676074137),(1466,2271877492634163252127011237855298),(1467,7708226811946787237148528652976173),(1468,222108463186019),(1469,125357010428043),(1470,132503500488849),(1471,132503500464273),(1472,128108541304966),(1473,1108012517094400166),(1474,842273747780214938),(1475,16617053865335653605904364093481017350),(1476,8966180598543021744334),(1477,1089975025887764626),(1478,8929066404872709161106),(1479,38689205310393581574504470),(1480,170436315250743),(1481,932341891634348167),(1482,1058449279075721355),(1483,72846193360510996046315680),(1484,134706416484541),(1486,13577348635934797389872),(1487,916150591401302634678472015922),(1488,129207784546474),(1489,111225898279992691517685777),(1490,15772115115),(1491,136905574211810),(1492,927843788289327131),(1493,1080966175620202523),(1494,12322934001327489499150),(1495,131957167767722),(1497,1089968428347703312),(1498,16241819762),(1499,125356406603951),(1500,130305752514731),(1501,842269349062525062),(1502,846779546095444138),(1503,132506856521904),(1504,38690238458685343312338973),(1506,1040455772025577638),(1507,9076838540037661704326),(1508,9076892588182670459046),(1509,102816753819818),(1510,1108012517093335079),(1511,14832787602),(1512,1080977166776803345),(1513,10469777501),(1514,824254950485901447),(1515,8892375604000980631728),(1516,1008908581582118970),(1517,282281160255261575416230772770),(1518,1504261104783188038),(1519,1504261104783187982),(1520,136904499994759),(1521,100062068449334),(1523,1089950282781990928),(1524,927841585709244470),(1525,8486321992267675230262),(1526,102816686710944),(1527,30226208005707572233650182),(1528,8670987641421523443850),(1529,102816485294240),(1530,1058470170803527855),(1531,1026924631440097455),(1532,135255434240206),(1533,14832705692),(1534,1013431975439237276),(1536,9003105606939358675099),(1537,96768768532615),(1538,1040432681274704047),(1539,8228076619823022727334),(1540,12987016787981905813536),(1542,1085496168560730313),(1543,576504738070741006),(1544,576519581544865806),(1545,1896078671618916402),(1547,1558304301116940314),(1548,136355549880537),(1549,1094503917571219657),(1550,954879133305340103),(1551,72846451650961772264423600),(1552,1013423729169260689),(1553,136901480038566),(1554,1116994972370542650),(1555,1116992773347287094),(1556,136355549880529),(1557,136904768684215),(1558,123155503849561),(1559,136354475475033),(1560,1080981022584717456),(1561,128651182596171),(1562,9076901567341157327014),(1563,1053925882802741337),(1564,1089994265327452249),(1565,74357866968202067710476454),(1567,8892344075503443116185),(1568,8634076139426289926282),(1569,1121529913046352050),(1570,136904298692761),(1571,9076843042536300937305),(1572,1121531562515234968),(1573,1103511113872875695),(1574,8855364996965891448886),(1575,12416393270),(1576,15302295731),(1577,1053944579198673062),(1578,103366375415984),(1580,9187577552375861838007),(1582,1612345848116142118),(1583,96768767614991),(1584,224308023345251),(1585,114912791191690),(1586,1058471821681737932),(1587,129206442164362),(1588,15772459214),(1589,12416639150),(1590,126457662636103),(1592,135255031488673),(1594,75264635363083714307678375),(1595,69521425914549045226987654),(1596,75264635363083714307678358),(1597,9150693078025170075814),(1598,247605237042488134778759692312),(1599,1117019159747502185),(1600,1108019665061036253),(1601,9187586561771723751605),(1602,8265069165717538734161),(1605,9150639029324163661929),(1606,15436513382),(1608,16644472952),(1610,1558304300445851674),(1611,1630361895557521450),(1612,1058449279075877039),(1613,8892272009660383592600),(1614,8412728729584041926801),(1616,68915671633583978789093551),(1617,136355684065397),(1618,136355683663989),(1619,1062978719843836079),(1620,1859764),(1621,9150666051479267631279),(1622,125356876423347),(1623,15302295719),(1624,125356406530182),(1625,8929151952371149840465),(1626,1090003059340124272),(1628,846777896760860839),(1629,842273747780362407),(1630,9150404784419448447030),(1631,9150675031733708955702),(1632,914334090999971996),(1633,9187586568371209437345),(1634,113643749955257346237980728),(1635,1099011913835569335),(1636,9076825007796826595478),(1637,74357350463871603470295175),(1639,102816283967549),(1640,1540297600731914262),(1641,1107986675684991111),(1642,842270998262898835),(1643,9076640358562769748115),(1644,846779546565165203),(1645,8523400165938068603055),(1646,1040432681274720431),(1648,563016481593065532),(1649,609139948139566103691287560218),(1650,1085495068646301872),(1651,576527279267217440),(1652,511805451490984386646572033744089213370402),(1653,11437499272096421175318),(1654,124807120625834),(1655,136904432885943),(1656,15704948842),(1657,1117026313553305780),(1658,16174776504),(1659,1292596872448065586),(1661,73148276912643758413807648),(1662,15033860192),(1663,8633913992795529732231),(1664,102265050841115),(1665,102264782405655),(1666,12215058455),(1667,100953939941889616323723278),(1668,123154966257689),(1669,86321931616272),(1670,102266795671575),(1671,28455182449),(1672,170428060852262),(1673,1288061932712206361),(1674,157788307865629),(1675,136905708314840),(1676,12323479009999991726094),(1677,8412728729038312677529),(1678,103365838373009),(1679,123707676024977),(1680,1504258905759932430),(1681,122408351372412926619615298),(1682,123315045737123898500644930),(1683,846779546430816403),(1684,123617129618052973334986786),(1685,12987070839973862440977),(1686,932341891634380939),(1687,8523413698178970861711),(1688,74355874724345706706256019),(1689,14351864159359312551942),(1690,9187586568371209437337),(1691,586854611499674797152971325611),(1692,563012083009732650),(1693,1085496716705767594),(1694,1013428677307007121),(1695,1013424276105830489),(1696,68917073752784907527233681),(1697,508965587066789905),(1698,1108019114163978386),(1699,1396207697397170198),(1700,544755279439176704205920641168),(1702,2213875024314650247182),(1703,1121531563454693557),(1704,68917073752784911016919185),(1705,14351864157160289263626),(1706,13872496542763753201720),(1707,10588949045255738941466),(1708,1085489020795486384),(1709,616568497394414793593095725240),(1710,136901815607456),(1711,75264044999740253590356128),(1712,75264044999739703767072925),(1713,75264044999740253589995677),(1714,950361788171845811),(1715,1558290552791883787),(1716,1121531563521876121),(1717,74357904082392436937375878),(1718,75264709159097997880393907),(1719,13651108587333000773682),(1720,131957033582809),(1721,4722884455657577725994),(1722,1107989424464371878),(1723,75264044999740254395662496),(1724,842274295656882204),(1725,22951780374),(1726,3288653839),(1727,8966176092742424682671),(1728,932341341542989959),(1729,8892357567059731021999),(1730,1080977169931051089),(1731,190223901155357),(1733,1080987064529297504),(1734,1049461873043996824),(1735,136904567415000),(1736,576514084791869472),(1737,8928926761944420720733),(1738,70375253999641),(1739,129758144528564),(1740,9076626847211648532614),(1741,1026943322936500404),(1742,79171347521552),(1743,85772310036623),(1744,131951865233435),(1745,190767415140366),(1746,8412719703145078530198),(1747,806214706070511642),(1748,2028448957264014187361745592467462),(1749,235847391879182),(1750,10470252679),(1751,16443539635),(1752,819708464401399840),(1753,102266795638811),(1754,67404551261561588951695506),(1755,4722884429816101527578),(1756,9076838540037661442087),(1757,9187586567820849643701),(1758,1094478076094881946),(1759,8855491110951476633678),(1760,927845439637143580),(1761,9187586552975630729397),(1763,16107602032),(1764,1666395090622832695),(1765,128649974784093),(1766,73753441132048326315131060),(1767,9187586567821923385525),(1768,19109680885889549608608827686720192518),(1769,190222692925451),(1770,837755299107913761),(1771,1288061931168702478),(1773,1108019114298589364),(1774,85771571437601),(1775,135256239538356),(1776,1094498969231794357),(1777,16107184225),(1778,132503500431505),(1779,7464521001582445145525462170468369),(1781,1035911485299933273),(1782,85772108308513),(1783,136351925075995),(1784,12080775184),(1785,1116976278793887833),(1786,86445796998759657125822496),(1789,83571206004825),(1790,72846488427326089379152024),(1792,83572548182049),(1793,1080992567254687822),(1795,940906974040069925068044091452),(1796,1107986675483959416),(1797,133053591822450),(1800,4722875442959758254112),(1801,12483264539),(1802,8929151952371149709393),(1803,576493190044164118),(1804,86447051377356669375610912),(1807,9150675063618673508408),(1810,4722911480553876947000),(1813,84122303995937),(1814,1121528813870317751),(1815,1121531009672061104),(1816,103366442352689),(1817,7464521016090145384820854793568272),(1819,4722929496602325114972),(1820,12080873500),(1821,8855139796093801996316),(1822,837753100084912186),(1823,702645111263797276),(1825,8634085101539662078048),(1829,562982391833141273),(1830,102816619602080),(1833,85772108693537),(1834,9150675054825533341756),(1835,157232109068302),(1840,136352126951544),(1841,133053592068210),(1842,123157987172448),(1843,1288061930967343126),(1844,68917073752780512433537177),(1845,72846193360510996045889689),(1846,136901882765495),(1847,12322934004626023915534),(1848,1108012517228658868),(1849,1053925883809448025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a460c189130d 0x32b4485c2890412 0x251611a87d8926b 0x260629989d91c65) (w 0x260444b88df111d 0x261e0da8bae91bf 0xb5c16a82410369 0x273655788309373)) (q (w 0x276606e81930235 0x29b60f7824105b1 0x59a54cc40b0915 0x6c42da4b3984c2) (w 0x18c5634b9b835e 0x2ec62058d6e958f 0x2b5a39dc73b1371 0xd7c24740d381a6))) (q (q (w 0x2b5e2058d669373 0x2f0e06780d10b9d 0x325a1d8c3b106ed 0x103c6e84be589d2) (w 0x1414283859e881f 0x20c4252877297ff 0x27823b9cdbf0f72 0x333c31546a38d46)) (q (w 0x68c3cf4c0b83ca 0x30f66608570982b 0x261a62bc4630f31 0x15d42af49878372) (w 0x31be0f6891a98b7 0x22924d5c9ab0b91 0x2192639c63d0c6e 0x228a643c89f182e)))) (q (q (q (w 0x217a644c6370c72 0x12323b9c7730c72 0x1fc3c54c8f8272 0x22ec51b8c8e9927) (w 0x3804684879a993f 0x33361788d5c996f 0x1b3a33ac67513d9 0x1b3e1b3812f05c6)) (q (w 0x338a33ac67513dd 0x140c6324ccf9b4e 0x337e2f288d498cb 0x1b8a671ca37182d) (w 0x33f21e7c3cf0d2e 0x4bc6674697999a 0xfec2714cf985c6 0xa5c0e2827a9a13))) (q (q (w 0x27fe68b89fe9a97 0x24ce4f68933182d 0x22aa6b3c19d1ac5 0x390c4374d6f98e6) (w 0x25664ac85c89b13 0x292a6d3ca231951 0xfec5604dc586ce 0x24f649e81749583)) (q (w 0x217a6e8c931058d 0x34226ecc8630c7a 0x347465b4d09834a 0x4e41614de982fa) (w 0x368e6d18b069bef 0x1e626b7cc891add 0x38926fcc7b902fe 0x1e6442d881d0532))))) (q (q (q (q (w 0x4b44c14dff90c6 0x1ea43e4882d1c03 0x383658387b89c0b 0x38341b38b070f85) (w 0x36842084e0f8916 0x18e431444119132 0x104270dcdbf10be 0x8f46284e1d80fe)) (q (w 0x16a634885a89c43 0x205a710ce2105a9 0x338c0bb481783a2 0x215431d886499c7) (w 0x389e09e81b89c47 0x219442e8dbf0ab9 0x4f40da82d29c53 0x6d634885a9120e))) (q (q (w 0x21d22d4c13f1c4d 0x1c0da4e279b12 0x25cc4a888bc836b 0x378c6c58874917b) (w 0x38ce03f87769b17 0x85a4f2c9e510c5 0x90414181b70052 0x2f560148bd49c6b)) (q (w 0x22a26d5cdab11f1 0x87c4094e418c76 0x391644285e11c87 0x2914723ca37091d) (w 0x1f1c48e817d025a 0x221424987cd168a 0x183413b4e4986be 0x2b213bc3ef13ee)))) (q (q (q (w 0x39143a182771c92 0x22142f985f11056 0x391a13bc3ef096a 0x4b43a18adb06be) (w 0x1f1c0d187a71c8b 0xfbc249891d0f9a 0x2b0e4428ac3096a 0x2214561870913ed)) (q (w 0x2bca384c3ef096a 0xed41dc832100ee 0x5f41f784b50722 0x1f1c2528e449587) (w 0x2b0c21e819d1152 0x1384228847b0f4e 0x221405689f7096a 0x22c221ec3ef0e12))) (q (q (w 0x9de13b843d08ee 0x356a21ec0ef1285 0x149c2d284ef05f6 0xc8444985f10a86) (w 0x1fc4428af312a6 0x9dc43081a50f0e 0x1c260d187a701de 0x22a44a9c441160d)) (q (w 0x22c419c852c9587 0x224c0e185f10a86 0x4401a808d0042 0x162452b8bef09da) (w 0x22a43f988830bfa 0x113c4f8886100fe 0x1c4433e893f01de 0xeac1e2867912aa)))))) (q (q (q (q (q (w 0x118422b8ac3075a 0x1fc427888308a2 0x9dc43081a50f0e 0x1c2233ec1a30f4e) (w 0x25cc490867d025a 0x5e433786710ce6 0x1fc0d187a701de 0x9dc43081a50f0e)) (q (w 0x390c6ac467d82fa 0x1e9a384c4e309c2 0x2b0e228847b087a 0x139437082af1769) (w 0x9dc43083291586 0x226a561c7090c66 0xabc671861b04ea 0x2d6c3c38bb500fe))) (q (q (w 0x4b456188930a86 0x22143848633094a 0x19f4454827710c2 0x52423d865a8e13) (w 0x1b84159865a9587 0x2b0c27284e30c66 0x19f60a4867d0e12 0x1f1c0ce8ccd1769)) (q (w 0x84c00d467d8cfa 0xabc564470980ee 0x28442388bb51587 0x2b8a564c67d110a) (w 0x282c5da4b5b82fa 0x23c47218b5b1ab7 0x20ac4498d210da2 0x218456485f30be2)))) (q (q (q (w 0x1fc33e83bf04ee 0x218433e83fd0f0e 0x11ec575427784ee 0x77e10f81de8cfb) (w 0x3942c185a308ee 0x1b4628189f71422 0x25b4368854314bd 0x87c00d46d18bde)) (q (w 0x2842564c24d14bf 0x77c5eb4b5b8a06 0x1b44307850908ee 0x345c50884e483bf) (w 0x152438646d18bde 0x365a386cd170bc2 0x160c2d182fb1b76 0x1b44508870d063e))) (q (q (w 0x376a368c5ef1a2e 0x1c362f7896d0bca 0x1c340728cdf1951 0x77c36885ef1a2e) (w 0x1b465de801a83bf 0x17bc18e8ac31bbd 0x9da0efc1df08e2 0x77c13b4d97952e)) (q (w 0x36ee4a0844e83bf 0x377a6edc329089d 0x17bc6a74e459a2e 0x353c2f78e449a9f) (w 0x132c6cb427784ee 0x84a0efc1df04ee 0x98c0ea4277870a 0xaa4716874514f6))))) (q (q (q (q (w 0x1e64725883083ab 0x1f021c2c8650f72 0x2eda6cbc8390e56 0xe545eb89f71586) (w 0x17c42a189110b4a 0x2f846c14e2d849a 0x38b412681d719fe 0x7ec1578d8297c3)) (q (w 0x2f8402d8211176e 0x165c55d4be1849a 0x365c3d043f587ea 0x360e09c8d4c99ff) (w 0x2914205812d1601 0x124c6c187b51032 0x183468283f509ba 0x5f40f281df0c6a))) (q (q (w 0x18cc269861887eb 0xfbc69b8dfc8c1b 0x9d613a861c9a6f 0x2acc6c1c40b089d) (w 0x8540e185130e1e 0xca429883f500ee 0x33fc69b838504ea 0xbcc136860d1a0a)) (q (w 0xc1416d819d0346 0x272c12685e112ce 0x2f840f781e51c5a 0x2eda13ac1df0b4e) (w 0x9dc1084385855e 0x9341c2827504ef 0x102c70642759c5a 0x87c5db43f590ca)))) (q (q (q (w 0x330a387c9a30036 0x1c3c4b38be184da 0x17cc0ef85a703aa 0x134c59041d58552) (w 0x22ec68041d583aa 0x2ca4293470f82ea 0x113c228832111aa 0x19c4398893f084a)) (q (w 0x754682870f0cde 0x6740d185f10a86 0x7560ef840b02fa 0x31b41948b070f81) (w 0x2d4246ac40b07ea 0x23540568a050926 0x109422784510642 0x19bc3388973127e))) (q (q (w 0x77c20581d50e1e 0x1eba0eac17d033a 0x2c1c11286f10cb2 0xaa43c687ab0516) (w 0x341468180ef0be6 0x67420581d501ce 0x32a0eac1df0346 0x332c081800d05d6)) (q (w 0x268c656828b1846 0x9d246ac5f30552 0x75446a801b043e 0x18e43fe42758346) (w 0x2ca615788d59b8e 0x18e43e2840b1b45 0x102c68a8a4496a3 0x33fe31c87c51052))))))) (q (q (q (q (q (q (w 0x2ca417f82eb0ff9 0x9d40ce817d19fe 0x228431c88a89a6f 0x31b269bc2751a6e) (w 0x1b1c44f835f1afe 0xf440968d430d6e 0x22943e5878b10ca 0xbdc46c82108d6f)) (q (w 0x217a363cc9903de 0x18e43e287851c3a 0x134c36386b71a87 0x34dc2f7896f0c6a) (w 0x9d40d2819d02fa 0x134c6a781208d6f 0x17bc4d18635033a 0x33fc45046c785f6))) (q (q (w 0x28fc3374cff8c72 0x227c517840b09d2 0x174445487ab112e 0x7b40a080c304de) (w 0xb54169812503de 0x143422740c38be2 0x194c49f85b504fa 0x2b6c33786710e62)) (q (w 0x1eac41788970816 0x9be68288a90f96 0x30a286c1ef1879 0x17c43fe826f044a) (w 0xbec0d1819d02fa 0x18d435b86c705f2 0x9d40ce817d19fe 0x25da061c6b70d8e)))) (q (q (q (w 0x33fc53381ef0dfe 0x134c6c7860d0242 0xbec36380c3096a 0x6940ce817d0d6e) (w 0x11ac35c40c384ea 0x2ecc409426f88ce 0x86e10c821a88cf 0x11ae1528c350c31)) (q (w 0x2ed235bcd5909c5 0x57c00d46c785de 0x131c1c385928dff 0xe1e1e986f50e46) (w 0xf4e1e08497098d 0xedc297856909dd 0xc0048102947f 0x30f61db8860986b))) (q (q (w 0x2f620f80bd1375 0x236e31f845b11b5 0x2ed267fc2ad1769 0x60c69bc7c71446) (w 0x35fc0c387a69aff 0x5f468e88129aff 0x35642704d979c16 0x3876092817a9b47)) (q (w 0x1e1a716c8fd02f5 0x196c3d38d97030a 0x1f1c0c084668cb7 0xc141808bb505e2) (w 0x196e32d8cff02fa 0x2ed202fc00900bd 0xd640204d978546 0x68453084e48083))))) (q (q (q (q (w 0xec61c683b09c8b 0x28fe1058209147d 0x2afa723c2030ca1 0x25e47374abf854e) (w 0x360404881b692f3 0x33561208cd49c93 0x40a66bc63319ad 0x9040d94e4b97aa)) (q (w 0x393e146828b039a 0x33442e9894713f9 0x39462fa852e928f 0x27f272cc1cf1789) (w 0xa8c14549fd8ba6 0x1a442864e5b8c66 0x5ea72ec4b517e2 0x2f342274dbb9b76))) (q (q (w 0x18cc329893f04fa 0x100c2058b60979b 0x28dc4c14b618c66 0x39d64788ada9cbf) (w 0x2cba351c6a31661 0x279a73bc44f1282 0x25cc162849103ce 0xcac19184a30d42)) (q (w 0x1b8c3fc8ce30cde 0x79e1b3812d00fe 0xdda251ca370921 0x2fc400d4a37871e) (w 0x39de07d8e7699c7 0x25ee03f897b165d 0x39e630c8265138d 0x7ec001809118ed)))) (q (q (q (w 0x9dc00d41f783ee 0x39ee5e58b4698ef 0x5d273ec1cf0035 0x85c00d4e7f9a0a) (w 0x25064a0844a9d03 0x305a741c2210035 0x13d44d54e858dde 0x6a27ac5cd0b92)) (q (w 0x3bc4bd49ab91e6 0x3a262848a109d0f 0x3a1a745c9650035 0x246c00d4e8d8652) (w 0x3a462cc8c769d1f 0x2aea749c8fd0e1d 0x2dc21c6c56b071a 0x3a56430840b13ca))) (q (q (w 0x3a5e578834b0a4d 0xd2c19c802d11e5 0x13c474a434b8a46 0x207274ac4e70a47) (w 0x1dc0bd80fb031a 0x7947144e99842e 0x1c5c47c86571d32 0x219274ccdd907b6)) (q (w 0xa643cc8da70ee6 0x70c0e7881d1a22 0x139c4318e951d32 0x24e432988310272) (w 0x6c6ec83db12a2 0x3a6625a8e029d2b 0x79474dcbf71779 0x3a642c9855d0432)))))) (q (q (q (q (q (w 0xf6c52d87170caa 0x376442f885910ba 0x135474a84e7077e 0x139c29184b5100a) (w 0x3a5a291c4b51bb2 0x12d431985231852 0x3a5650587dc8a47 0x376442584b509aa)) (q (w 0x217c42d8533077e 0x148e29184b510c6 0x13b4193c3270a1d 0x8640d28e949097) (w 0x11543044e95896a 0x14fc432879309fe 0x19542ca85930a7a 0x211449c8a5b117e))) (q (q (w 0x3a6612782910fb6 0x218274ec7cd09c9 0x1ee42528ccf19c2 0xbc44188ba910ca) (w 0xc043ee82db05d6 0x218c6ec81a50c66 0x3a643ee4ba9896a 0x376474a88631752)) (q (w 0x18ba5d4c4b510be 0x124c10c858d0746 0xe8e1ed895110ca 0x12d45ca8a371d15) (w 0x123c1af8e8a8b1b 0x1bbc24987b9025a 0x2e746df857311f2 0x217c6ec8a5b0caa)))) (q (q (q (w 0x163251bc86510c6 0x28dc25884af141e 0xe8c5ce85731b7e 0x217c4328a5b0caa) (w 0x2ea425a8dd910c6 0x15cc5c4458d899e 0x3384703862f10c2 0x21942498dd910c6)) (q (w 0x102c58488bc941f 0x22f6432886113ca 0x2b8409289fb1039 0x2bb440e448d891a) (w 0x100c27a8cc7044a 0x17442ff8601091a 0x217c6df8e1b0b22 0x2a52246cdd910c6))) (q (q (w 0x13c42b98767169a 0xb6c45e848d1712 0x1ccc4a88655141e 0xe8c55986ef0ca6) (w 0x23e449c83db14b6 0x124c6ec885f10ca 0x12d4319858d10b6 0x21921d1c4cf1752)) (q (w 0xcf43e687b919f2 0x2184202837d1226 0x1bbc5858759091e 0xe8c41888f90272) (w 0x215c31984b90926 0x12d46ec8859108a 0x1bf21d1cba90132 0x8940d088311676))))) (q (q (q (q (w 0x17441458799198e 0x113430280e701de 0x2acc45f8291103a 0x23e449c8749144a) (w 0x100c43186330912 0x123625a840b10c2 0x2a2c37e862510c9 0x331c11288310272)) (q (w 0x181407385d10516 0x22fc148881d089a 0x1d245128ab30dde 0x100c31988f91272) (w 0x13d625a840b10c2 0x3ec3cc88f71039 0x163642c80e701de 0xd1c19f848d09e9))) (q (q (w 0x123625a8863068a 0x331c2e48a411039 0x20c40cd84e5086a 0x1bbc56d8a8b0f72) (w 0x100c31988f90cae 0x10d625a840b10c2 0x37fc14c871b1a21 0x218c3cc8463103a)) (q (w 0x331c5c285ec89eb 0x66c272835709ea 0x1ee419081251062 0x2b6c226848f1516) (w 0x195c55986ef0ca6 0x118c31988f91272 0x12d43cc80ef10c6 0x39143cc8435063e)))) (q (q (q (w 0x244c1bd837d0702 0x102c2028861091a 0x211442b84b90806 0x26425a886310b2) (w 0x12362318b24886b 0x4dc47484270eb1 0x1b4c35686450f9e 0x3e419f891307c6)) (q (w 0x1144225844901ea 0x68472284e506f6 0x23e4559848d0f32 0x2645d483a3086a) (w 0x1f6c42288570972 0x3764431885f10b2 0x31420d0c523096a 0xa44145830104be))) (q (q (w 0x255435687cf1c4a 0x211442b8759084e 0x1de41ee83d710b2 0x112c0738ae1103a) (w 0x25542ec88648747 0x18cc1d181370c8a 0x218c3ed884510ae 0x3d43bc83dd07ae)) (q (w 0x6a1d1c44b01f2 0x28e442d8291161e 0x383443243dd91d2 0x218c1ee83a3032e) (w 0x112c0738ae1103a 0xe8e47c86ef096a 0x276c4aa83431255 0xb6c53143438c8a)))))))) (q (q (q (q (q (q (q (w 0x12741a180530d92 0x215c09c8c8f0922 0x23e437787db108a 0xd0c59588308687) (w 0x65c2728a6106f6 0x23e437788651c1a 0xe8c40e80f501f2 0x1d8c570844b0892)) (q (w 0x13921a1c4b510b2 0xd0e1a184510346 0xe8e41881390eb1 0x3140608bfb007d) (w 0x133c26582a71656 0x201417681b4807f 0x1bbc39988bd1c1a 0x219447c893907b6))) (q (q (w 0xe8c2678a2110b2 0x3161a184b50926 0x12bc0dacda714fd 0x31420588610806) (w 0x217c6ec85230342 0x29121a1c633096a 0xd0c40e87b90302 0x1de447c8657007e)) (q (w 0xfe25a8dd90342 0x172407d822511f5 0xc042f6881d0522 0xb6c2578a23157e) (w 0x219467c8ccf0f72 0x133c01f88310272 0x218420186330926 0x6843cc80c50816)))) (q (q (q (w 0x12d442f8dd90a46 0x139423981b4807f 0x21842018633032e 0x6843cc80c50816) (w 0x376401f885f0a46 0x129467c403f896a 0x219401f87b9036b 0x31420588610c66)) (q (w 0x376429181a10f32 0xfe25a883110be 0x12d40cb8a210fb9 0x6042c68a848687) (w 0xd0c3dc812d0ef2 0x3142058861007e 0x148c6ec885f0f32 0x216a01fc4b50342))) (q (q (w 0x22b42e884f1119e 0xb6c70340c5998e 0x218c42f89fb018a 0xa644f440c59bb2) (w 0xc84062881d09ea 0x1134201848510c2 0x2544092848d19a2 0x2a1455988bf0ca6)) (q (w 0x273447c893907b6 0x42c0c2846301de 0x18cc0d08779007e 0x12d46ec886310be) (w 0x39746f0800a807f 0x7bc25a84f1143e 0x323c0be8d3e818b 0x2acc3778175084a))))) (q (q (q (q (w 0x68620581390cae 0x7942738d2f042d 0x9f416385b50386 0x68434c86a50e6e) (w 0x3ec09c840b0456 0x1a2c0f54343896a 0x7fc029837f06de 0xb1c1618c8f0922)) (q (w 0x1ce439b86590dde 0x336a1b7c1390b6a 0x8ac40e43a399de 0x15441b782250746) (w 0x218420584e709de 0xf764d7838c8747 0x7ec4d4881d0686 0x85c00180050062))) (q (q (w 0xe8c697852f178e 0x2184418803f0c66 0x15641854343896a 0x12c211834106fe) (w 0x323c24882c71b92 0x1cc40bd8ae1089e 0x195c55986ef0d42 0x8ac13e86990d2a)) (q (w 0x70c0e7881d01f6 0x20c409c88570686 0xd0e25a88610816 0xd041bf84e90615) (w 0xb1c6e4804b0846 0x2b842278c8f0922 0x1bbc350873102f6 0x1a6434a86571566)))) (q (q (q (w 0x4e407d822b04fa 0x38bc63a430b8816 0x15c44e38209054a 0xaa43068b42854b) (w 0xb0c2d982db0ba2 0x1bc437586590e66 0x2d0c269861a8747 0x144416d85310552)) (q (w 0x1cd432c88e30586 0x217427485b50e72 0xe8c248835f054a 0x4e401f88590c66) (w 0x70c185881d0816 0xa9625a88571062 0x186a161c63910c9 0x18cc26883510e16))) (q (q (w 0x68416188f88747 0xaa414583a301ce 0xc2c40e82a5044a 0xfc42b86330386) (w 0x12d442d885f1062 0xc2e23b870a854b 0x98c23583a38c2e 0xf8e31982891876)) (q (w 0xe8e31983a30c31 0x1cdc0d084d50601 0x4e43518b3105b6 0xe8a0d0c4b51062) (w 0x3ec01f81a10ba2 0xa9401f83e3103a 0x12d443083431396 0x8ac16188fa8343)))))) (q (q (q (q (q (w 0xa44154881d01f6 0x20c401f885f0342 0x68600d84b510c2 0x1f72152c2c310bd) (w 0x12d401f8343855e 0x10d625a87dc87c7 0x37e46fa866d0ee5 0x25b417884f110ca)) (q (w 0x18341d184710602 0x12d431985e51a9e 0x10d41f181a1007e 0x17943ee43a38216) (w 0x10d625a86331a6a 0x12d421a83a30f31 0x6861f181a1007e 0xc021d1ca2f0f31))) (q (q (w 0x1ee40ce82ed0686 0x68401f84b515b6 0xd0c33e87988687 0x23c401f84b50c66) (w 0x12d442f82c30c62 0x18cc50e861a87c7 0x10940778798886b 0x38a2239c45108f6)) (q (w 0x2acc22744cb9816 0x148e478834289eb 0xfc0d08a0d0fb9 0x2b6c6e04559896a) (w 0x112c16a86e511e2 0x100c47a85c301a2 0x3bc22881a10ab2 0x12d401f847b0f32)))) (q (q (q (w 0x1c5c4a884ca8ab3 0x219431c8dbf07b6 0x1dc70e44cb90be 0x3ec40288f30ea6) (w 0x14440e184c1103a 0x18c449c88f113e2 0x18e426584f110b6 0x18642e885bb10ca)) (q (w 0xfc42f86330ab2 0x6841f184e70a62 0x11c452c44c1896a 0x2e945d744cb8c66) (w 0x163626081a10ab3 0xefc249817d09c9 0x3ec4958e37150a 0x2f0c6a28243103a))) (q (q (w 0x18e425a8633024a 0xb5c16d8a6a8b77 0x139424387248b87 0x1c5c1df84930abe) (w 0x3ec1ed892b1c6e 0x34c20b45ed8c72 0x7942f6881d115a 0x21746df85bb0b86)) (q (w 0x178c43286390b1a 0x130426586190ba2 0xfc25a885f0c66 0x34e1f185310342) (w 0x5f40cb81250745 0x89416d84e505aa 0x38dc2d9862b0926 0xfd423986190ba2))))) (q (q (q (q (w 0x1cc44a886571566 0xf6c47c83bf12e6 0x219431c8dbf1256 0x68401f885f0c66) (w 0x218420583e30a62 0xe8e25a885d01a6 0x11cc3cc85230dc9 0xfc31986191a6a)) (q (w 0x34e25a80d310c2 0x20140f78a670fb9 0xe8c25a81a101a6 0xacc1a1879881a7) (w 0x34c01f88f90cae 0x12d442f82c3096a 0x34e5e18d44807f 0x102c0d0cb3f07b5))) (q (q (w 0x12446e98da88587 0xc8c4b984a1093a 0x1d941ed87f50656 0x97c2e4434386ce) (w 0xf8e31983a384da 0x11ce319893505fd 0x2212260c1bf05d6 0x21f44b683430816)) (q (w 0x13e43f1884918ca 0x132e284831b063a 0x1af4355840b0685 0x2ed45d787210352) (w 0x271c006800b000e 0x371c31c8ca91bbe 0x32a431c84cb0353 0x13ec5b844cb9b8e)))) (q (q (q (w 0x6c42b045238a02 0xc241a14561835a 0x158420587650a46 0x148e1b383db0e2e) (w 0x22722b0c19d0e29 0x34143d182af19a2 0xbc451185610602 0x2acc58387c3033a)) (q (w 0x102c1ed88f912e6 0x30945d282d28b1b 0x9742128c2719d6 0xc046828291055e) (w 0x16ce0ce82f11446 0xab43e489470f19 0x37da2ddc291055e 0xb6c17587b50456))) (q (q (w 0x694597876c8b87 0x16ec2e1830102fa 0x16ce2d987b301f6 0x68c3b687e90f19) (w 0x113a2ddc17d034a 0x170e248817b074a 0x1ed4145813901ce 0x16ec18082eb04be)) (q (w 0x2c1c2d982a10ac2 0x36d22d9c6330816 0x16ca2f6c2eb1a62 0x25cc32b8ab30ca6) (w 0xf6c47c89390d42 0x12d426585230b1a 0x2cd4162458d8c66 0x2afc51082db107e))))))) (q (q (q (q (q (q (w 0x226c3d3835f0346 0x129452b8adb091e 0x16ce2b087c7025a 0x5f40c084671415) (w 0x2d3c2264467948a 0x70c23188d7008e 0xa441578d11114e 0xbc451183010f4e)) (q (w 0x3ec23387c7033a 0x2acc32985b31056 0x1a844b989510cae 0x16341ed88f91272) (w 0x119e31984b50996 0xd0c3e080eb1bc1 0x1eb43de83290602 0x25cc583844f0b76))) (q (q (w 0x2acc6bd865707b6 0x100c1f140eb91f2 0x6a075c0eb0602 0x60458f434398ea) (w 0x16ce17680b28b1b 0x18060f7821f1d35 0x39aa312ca0314b5 0x1312336cc3f0f9a)) (q (w 0xbb416b467d8932 0x1a561328c828d17 0x29aa351c2af1b9d 0x105a355c5750c72) (w 0x34c16a46bd81a2 0x131a069c23d1bc2 0xfc26e44c787be 0x1bae23c8ac08dcb)))) (q (q (q (w 0x19b2378c1d11b01 0x234c475466d832e 0x14ac40383ba8e37 0x18961b386248e4b) (w 0x2eda39ac2ad12cd 0x102c64a473785de 0xed239cc81d104e 0x1344dd4763871e)) (q (w 0x184c54580b9083a 0x5dc00a86ef165a 0x4ac54288f90cae 0x107636d8a3d068a) (w 0x1ae2309cd810035 0x9123b9c45308b2 0xf0c35c424594fa 0x253c21247db8792))) (q (q (w 0x2a523f4c45d0992 0x279c22448058ba6 0xd361a68b44900f 0x271a422c3b90776) (w 0x204410e82131416 0x1dc440807f0f0a 0x13841a684e290af 0x217c01f83b90776)) (q (w 0xd3603b888110ae 0x118c42bcda10879 0x294c41e48bd9146 0x22f461580c3119f) (w 0x6740be834f01de 0x124c19081a30f4a 0x341446748bd89ae 0x10e46b787450186))))) (q (q (q (q (w 0x135c1c788bd063e 0x68c0be88810926 0x114442b438f86be 0xeec190838f09ba) (w 0x204442f803f0772 0x68c3c287a500fe 0xd340be81a5033a 0x35ba1a6c077077e)) (q (w 0x1d1a1c7c8811ac6 0x27dc3d2818b0d96 0x35bc228888108f6 0xe3e25a84e3071e) (w 0x1b2e2498da1091d 0x10f42288d4f1b8d 0x22844b9848f073e 0x62c56d8b510cde))) (q (q (w 0x1f142528da10f4a 0x311413681a890af 0x220431988571ad2 0xe3c42f8d6f114a) (w 0x224242bc3bf069a 0x2bcc45083291712 0x62c1cc8b510822 0x114423d89f70f4a)) (q (w 0x229442b84e109c6 0xe3c42f88810f8a 0x62e6b783bf069a 0xc020d4c2f10351) (w 0xe3c42f81a91652 0x358c4528633069a 0x35bc0c583bf1102 0x107c0a9418b90de)))) (q (q (q (w 0x129424741a981b6 0x22940ce87c50252 0x4a40bb866f12e6 0x6743e2817d069a) (w 0x2bca094c86f0316 0x1b921c7c345067e 0x22041bd83c513ee 0x2740d44399877e)) (q (w 0x36c22b81110896 0x3bc1c783990d76 0x21fc42686430d96 0x6743e281a50f0a) (w 0x35bc2fe81a30f4a 0x199433789730cce 0x5f40bb8671127e 0xe66437818b069a))) (q (q (w 0x107e07784570221 0x12b406d8153013a 0x6743e281a50f0a 0x19bc33381a30f4a) (w 0x5f40bb86710cca 0x254c08844ad869a 0x187c0a8411181de 0x364088809d02a6)) (q (w 0xf843fc832b0c8a 0x213433c89550daa 0x6943c2887f0fde 0x68c3d2819d0f8a) (w 0x19bc4b986670252 0x5f40bb86710cca 0x62c1cc84ad069a 0x25cc1c78a9d10de)))))) (q (q (q (q (q (w 0x5f41a681770cde 0x21bc0c581a30f4a 0xd406d841e813b 0x1b4c36b86450d62) (w 0x6746d0809c81b7 0x368204ec86f0316 0x446437818b033a 0x23427685511a85)) (q (w 0x1aec33d87110e0a 0x10f422b83110cf2 0x17f42d3887f109a 0x102c6dd408d9122) (w 0xe7c04688a101de 0x1e140ce839d0796 0x35bc0d187a5034a 0x19c44f8809d06fa))) (q (q (w 0xd340be811102ee 0x2c1a046c86f0316 0x1ad406d8643081a 0x23406dc38f07c2) (w 0x1e1443f87ef109a 0x1e940ce87c5034a 0xdf46b785fd0346 0x19943378973013a)) (q (w 0x5f408881770ce2 0x236437818b069a 0x21fc3f7884d01b5 0x6743e281a50f0a) (w 0x35bc2fe81a30f4a 0x19bc4b9809d06fa 0x4440bb86710cca 0x21bc0c5834d02fa)))) (q (q (q (w 0x22842788db881b7 0x104400880350042 0x21fc3f789e70816 0x19ec077839d0f8a) (w 0x10f46dd84570622 0x19c443f884d01de 0xe3c06d839f02ee 0x6943c2808d0be2)) (q (w 0x17f40d187a5033a 0x44404e837d1ade 0x21bc0c5834d02fa 0x6a422b844a8043) (w 0x2134077838f16ea 0xdf40d187a510fe 0x24fc3378667013a 0x5f408881770ce2))) (q (q (w 0x1f140108067069a 0x62c0d28785033a 0x8404e836910de 0x8c08c803c8043) (w 0x186c1ae83bb014e 0x11dc2a3833309c6 0x6a011c4b50be2 0x17e44a5403d8b66)) (q (w 0x2362748b7080cf 0x1cea04ec2eb1b8d 0x1bca06dc09d039a 0x2282088c13d027e) (w 0x17cc2fb8d6f1616 0x257c25282a11c9e 0x22944408cad1b8e 0x4443e28125013a))))) (q (q (q (q (w 0x336204ec1cd01b6 0x220465640db9972 0x4661518dc68223 0x4643d284631c3d) (w 0xa3c14885f31146 0x2745138111050e 0x4661508dc6813b 0x85c5ea80590de5)) (q (w 0xbac58a4129813a 0x1bcc02c81519102 0x335416c8129039a 0x35bc0154129813a) (w 0x22044a2812882a7 0x38d2094c09d19aa 0xb5c141821700b2 0x4a604e812905a6))) (q (q (w 0x83c1058c0702a5 0x546094811902a2 0xa220c5c63302a5 0x22040c581a9995a) (w 0x36c379418b8232 0x7b40a8818b039a 0x371a094c1290232 0xa2463a80db04da)) (q (w 0x17cc04e8ae50de6 0x6a206dc1190252 0x27444080db005e 0x27609485f30232) (w 0x4a42f981110511 0x299c6e340db8232 0x2740f680db18ea 0x1f0a04ec1190252)))) (q (q (q (w 0x2dca06dc89f094a 0x2b8a088c12105d6 0x2e7208cc82b0cb6 0x11144c641519b12) (w 0x6a602686448317 0x2d0a141c22b159d 0x3454700428f9cda 0xd3649887ae8623)) (q (w 0x23e21aec22b1a26 0xa84260438f8c72 0x22840ef88a68733 0x7aa1cfc6390c6e) (w 0x68c3d341eb8d12 0x3b455743e190e2 0x10f603b8e808823 0x367a222c9cb17e1))) (q (q (w 0x9744e344ad819e 0xd644f944c18602 0x4721acc11b023a 0xec2053c11f014e) (w 0xe4c6ac43b180ba 0x1962f980648727 0x1c2c18a835709e5 0x8d412185f300ca)) (q (w 0x17cc4d18cac80cb 0x61c3d042818502 0x2644435435790d6 0x2b140cd8d7689e7) (w 0xca46c1461f8f9a 0x27604e88108c87 0x21ba333caa30f01 0x3214437467996b2))))))))) (q (q (q (q (q (q (q (q (w 0xaac624467b9b0a 0x2a2155c5f31346 0xf7c43c85330ea2 0x328c4348df11956) (w 0x87409485031112 0x8d4121801b08e6 0x11ce17f830102fa 0xbfc239821f14a9)) (q (w 0x87c14e4473846a 0x15d41aa429d8036 0x32ac5d7887919e2 0x1ff45da8ca91c12) (w 0x4a4112863318a2 0xa7400d82350486 0x25f423982db0592 0x13a4653887c8253))) (q (q (w 0x18243a088ed0b62 0x14a4236887918d6 0x32943c885050a0e 0x2ed46548cfd1922) (w 0xa4413f82a718a2 0x894319897d0252 0x32b2094c2350486 0x4a42fe82a9167a)) (q (w 0xe646cd41298c66 0x7cc06581bc846b 0x366c4d082eb1316 0x18cc2fe8b3d046a) (w 0x8d400d40cb8552 0x18cc2fe8b3d03e7 0x38dc44042358552 0x29b4104876919e2)))) (q (q (q (w 0x223465280c919ae 0x6fc284850314ea 0x22046958df0853b 0x17c10f821d0306) (w 0xa740d981ed05b2 0x12ac3538757123e 0xa2416d82ed0f7e 0x2ed437486330516)) (q (w 0x22340df850314ea 0x18fc4058cdb0a12 0x242c17f405f9112 0x7cc434880b00be) (w 0x17e11a81290c66 0x22020f9c21f0499 0x245443c81f31c4a 0x1e7c31f846d18d6))) (q (q (w 0x140c282888910d2 0x17c1538291046a 0x6c1508ca083e7 0x17e094805f03e6) (w 0x366a094c6331901 0x1f920f9cbb705ea 0x8d6262870111e2 0x324214ec0e702e9)) (q (w 0x30bc11a43558e2a 0xd540be81950f52 0x25f402f88410932 0x25f420e42359156) (w 0x12643fb8851110e 0x17c42087c91156 0x8d611a87c90306 0xa9c182821d1bb9))))) (q (q (q (q (w 0x328a1aacded02fa 0x1c64284831d12da 0x1e4458882db03e6 0x1c546548633030e) (w 0xd5438a87fd02fa 0x339a0f9c01b02fa 0x1c541aac7fd0932 0x97c72d439983e6)) (q (w 0x8e43d787c688e7 0xa741454529844a 0x102c47886590a52 0x116c262892d0e02) (w 0xa7609c82a10c66 0x39c45482391cb5 0x1f2c4968a2d0816 0x288c09c829d0286))) (q (q (w 0x28f214ec23512fa 0xa7411a897d185a 0xe262e98388853b 0x8d40f9829d06a9) (w 0x154c29d429d92fa 0x1eac6f989770272 0xbc4511819905fe 0xa7424c89ad0732)) (q (w 0x8d40f983550542 0xe3c41e429d92fa 0xd5415082f112ce 0x210c24c84c5123e) (w 0x8d40f9897d053a 0x1c3a1ccc05f0036 0x18cc11c828b01ce 0x20fa294c2a100be)))) (q (q (q (w 0x1ed458385290816 0x1c0447883550732 0x126426286f50dce 0x7cc4be829d1086) (w 0xa743f8805f046a 0x23f46eb41f380be 0x326c25b429d80ee 0x48c10f85a3022e)) (q (w 0xd56319854b0e8a 0xd544be81b51ca9 0x21d43dd8cdb0516 0xb6c178825f04da) (w 0x33f415088330c66 0x362c557439980be 0x18cc11c828b01ce 0x39c557452982fa))) (q (q (w 0x544439453b82fa 0xa2c1048d6d175e 0x343c32a853b051a 0x21ac4e588751b16) (w 0x864294886f0c66 0xb1c0f28e4a82a3 0x1ebc3dd8a230272 0x21d445d866f0d42)) (q (w 0x2c3c11b822501ce 0x5f40a881cf19b6 0xe644b38c550602 0x20cc3198cfd0542) (w 0x13bc655415180be 0x336c2358a010472 0xe661508633039e 0x17c4198d8b0a75)))))) (q (q (q (q (q (w 0x1eec5b08b068a53 0x259c178826d10ea 0x33f4150852902aa 0x39c45d866f12e6) (w 0x14a602f883302fa 0x21cc5ce86551a1d 0x9b40af854b10d6 0xc0443a886f0432)) (q (w 0x21a43198123060a 0x33f415081510ae6 0x234c3918b9c8a77 0x3154439897f0432) (w 0x97c435886f18f2 0xa2c587815504c6 0x33f4150853b0a52 0x54631981510ae6))) (q (q (w 0x195439988df173d 0x8245d78a5b1272 0x8d44cf8219043a 0x8e463c8c551396) (w 0x8940aa826304be 0x18cc146828b161e 0x542294c2a102a2 0x1b3468741f383e6)) (q (w 0x18cc6fd8679188e 0x2c1c3da453b9b16 0x1bd43cb86e71446 0x102c1ef8d2b0fd2) (w 0x20f441f88430eee 0x2f4c511853a8b63 0x14ee6c586db11ba 0x362c29d85531b21)))) (q (q (q (w 0x102c24c8c9e8a77 0x14ec4bb88a10cf3 0x14ee6c582190b62 0x14ec556898f0e59) (w 0x39c150815100be 0x5f4294821d043e 0x165c057453b83e6 0x18cc2a58355096e)) (q (w 0x69c61a831900ea 0x152408b804108fe 0x7cc34a854b0e8a 0x18cc178866b0a52) (w 0xa8429d82ff04da 0xe6404884b68083 0x14a437b8117037a 0x18cc602821f046e))) (q (q (w 0x1d61508041039e 0x2a45f383e91969 0x153c61483351b0a 0x14c40a88235185e) (w 0x20c46f387768153 0x1bec32c8655058e 0x361409284c90e02 0x26c40398a3f02ce)) (q (w 0x151c228847f0632 0x362c05487450866 0x1d7c5e285310ad2 0x334c01889c503ca) (w 0x17c0818c351c96 0x8dc0df815f02a2 0x98c112821f0432 0x69c66d823904c2))))) (q (q (q (q (w 0x8740be852900ea 0x1040e78633180a 0x152c0f940418542 0xc14180826d02be) (w 0x6fc15080410246 0xaac6cd40418c66 0x6c0f980410552 0x1d668b8d508083)) (q (w 0xeaa054c4991b21 0x5146b140af87a2 0x271a081c81d007e 0x8741824117936e) (w 0xe1417f4151834a 0x27dc30d415f97ee 0x18cc2f9802a82cf 0x386211ac63503e7))) (q (q (w 0x23e439186570b2a 0xd34534423791a6 0x371c31e8c908473 0xb1e10e801a8557) (w 0xcd611a80e31add 0xa3411280e70471 0x8e615485f31846 0x17cc6a78d710d45)) (q (w 0xa846ba8300869b 0xe6631b87fc86ab 0xe7c45443e99922 0x17cc4be81f28867) (w 0x14ee4be802a8a53 0xac2cbc63710c5 0x8d671182348b63 0x1a2654289030df9)))) (q (q (q (w 0x7542d8c5b110c9 0xcd400d821f060a 0xaa42d841d5846a 0x23c1dd41d583aa) (w 0x14a62948634846b 0x9342c18c5901d1 0x3a61f785a319ca 0x9b407480e30ed1)) (q (w 0x3014294819d176e 0x7540fc8967060a 0xcd400d821f049a 0x19bc566886081d3) (w 0x1e646fa863712e2 0x68c16d84a510c6 0x21943dc817d0c1a 0x282c62a825f04da))) (q (q (w 0x4e431982a10ac2 0x1f7407484b51062 0x297c0748041096a 0x75401f804083ab) (w 0x267c0f940e981d2 0x17c31a41d58be6 0x29ea0eac0e903aa 0x32c2032c2a900ca)) (q (w 0xa0414481cd1976 0x17cc15489a31992 0xfc0748153039b 0xa0414641d583aa) (w 0xaa4140c5f31846 0x7560ea801a851b 0x332c14580cb0c69 0xaa44d1828d195a))))))) (q (q (q (q (q (q (w 0x3982065c0e90be6 0x2ffa146c2eb0732 0xa344b3433587de 0xac0ea80e90036) (w 0x7e40ea40cb8196 0x17b2065c0cb0036 0x18cc3ee8cad0542 0x3a402f84b510b2)) (q (w 0x32a44ad405f8196 0x17dc50c81170197 0xa2c4fd82650486 0x1312074c2430bee) (w 0x24c00d41d588b6 0xa3628389c683f3 0x8a065c0cb138d 0xc5c2f0402387d6))) (q (q (w 0x14a61518a348733 0x19f2263c641098d 0x129436745b18c76 0x11ae2f9846a8bc3) (w 0xe1a2f6c63713f9 0x18cc06943878c82 0x183631b8bc081a7 0xf3a1c9c24d0725)) (q (w 0x61474643cf8312 0x1ac60c38d948cfb 0x2a9a35ac6391c6d 0x3bc0b946cb8c76) (w 0x2f618680bc82e7 0x40a207c30d081d 0x18fc4c041039046 0x11e63980468c7f)))) (q (q (q (w 0x35ba0f3c18103cd 0x17bc35146cd9652 0x1b3e31e8e248d47 0x2012369cd171cf1) (w 0x5fc0b946d58c6e 0x1b5e3208e1082e7 0x1a023c5fd008d 0x150c35f46e5855a)) (q (w 0x1ba61948e768d7f 0xee2379c0fb1bb5 0x2bf212dc8b304b6 0x10429d46fb85c2) (w 0x69431b84148a77 0x16ea20ac17d0346 0x39d431845bb833a 0x16ea37ec76b0eda))) (q (q (w 0x1fc47e817d15ba 0x6740d1805f0dfa 0xe7a2ddc53b034a 0x3154201840b07c6) (w 0x1fc19483e91b76 0x1e2444a80ef025a 0x105445587a90f92 0x6740d1805f073a)) (q (w 0x35bc10f853b034a 0xa841f4439f8b76 0x35bc10f839f180a 0x295c44e439f8b76) (w 0x6a20ac8ab0f92 0x5cc3e5439f873e 0x1e220b9c8ab0f56 0x361a37ec78b0c6e))))) (q (q (q (q (w 0x19fc337843312e6 0x5f431b87c915ba 0x1bf403f839f033a 0x17c29d81a50b76) (w 0x5cc33f84328e23 0xe7c37e807f0e22 0x6740d1805f0b76 0x32421cfc53b034a)) (q (w 0xe7c09145bb8542 0x37c2388cd6f0cff 0x3ac233471580fe 0xa2c073807f0f16) (w 0xa842b0830104be 0xac02f81f30e2a 0x48c1cf853b0e22 0x118c367402b873e))) (q (q (w 0x73c3cf887901d7 0xa9c2dd81231b8e 0x282c10a8bb70522 0x14ec03b821d02a2) (w 0xae00d839f0056 0xa8642086371085 0x119e6338c690015 0xaac3fe81f30995)) (q (w 0x7ce33f805f073a 0xaae3c38b330f4d 0x7ce1cf8e4d03e5 0x17c1ce85610995) (w 0x16ee29d86330cfe 0x19fc0c684f11955 0x1dda0c6c39f03e6 0x195c56e81b50302)))) (q (q (q (w 0x39bc3e0471191f2 0x248438cc7c50eda 0x17c0c68a5b0e22 0x19fc64486330056) (w 0x1c4600d85bb03e6 0x1e1a396c1811b55 0x1c643968777045e 0x1a844b989511242)) (q (w 0x132a38cc3db14b6 0x1c4438c81cf06aa 0x17c1ce801b0b76 0x18cc0f9802b073e) (w 0xbca265c67f1912 0x87468e85bb1416 0x6c1cf84cb03e6 0x24dc15381728997))) (q (q (w 0x7cc015839f1152 0x3ac3d541738996 0x63444b88ab114a 0xa9c14884cb0cfe) (w 0x282c0b9853b02a2 0x3ae1cf801b043a 0x1f2c3c581811209 0x19fc0158d6f1086)) (q (w 0xae07584cb03e6 0x132c01585610ff9 0xae33f81530a76 0x1eac3c583d10cf9) (w 0x17c43a8925034a 0x3ae31c86410056 0x10602080e30055 0x2d0c49b826d0a95)))))) (q (q (q (q (q (w 0x17cc28580eb051e 0x38e0a4802b0552 0x2cf45a186ff0609 0xac2f982a90bfa) (w 0xa7c22b811281d7 0x6ec06c869d0d76 0x1a403589bd0cba 0x1a412787fc80d3)) (q (w 0xc8c05180a1006e 0x3a1c33286630656 0xf4410d86710ce6 0x6943c580ef02f2) (w 0x24943d580eb02fa 0x214c3fd888b112e 0x17f402f827110ea 0x18e4320802b0552))) (q (q (w 0x32bc144406981c6 0xaa42fe8b3d1c12 0x324a035c02b0be6 0x17c050c875034a) (w 0xd54136834281b3 0x3ae5a1893701c7 0xac2f982a901b2 0xa3a06cc6390c82)) (q (w 0x18e403480d90142 0x524015805f0c82 0x286690889080d3 0x1fc0be8da102ed) (w 0x36602f81a50f0a 0x8402f81cf0141 0x20f411c801b1bc6 0x3643398921013a)))) (q (q (q (w 0x22940d2878500fe 0xac02f817d1b16 0x3aa010c0690292 0xaa40a48021051e) (w 0x1f12010c02b0be6 0x1aa034c7cb0c72 0x8402080690ac2 0x17cc071806a8043)) (q (w 0x2760158b430552 0x1f043c0899b0b19 0x6740d280211546 0x28604e845100be) (w 0x3bc3c6858d0ed5 0x249401080a10272 0x2740ce81a50056 0xd3403540a180be))) (q (q (w 0x317445b40d98056 0x70c32b88e301ce 0x11ac47c8a5b0516 0x842f9890f04c6) (w 0x1be4298874500be 0x5f406c802b0552 0x286050809d033a 0x2cba06cc2e30d11)) (q (w 0x20e403f8d0312f2 0x249402f80a10eee 0x2740d2817d0056 0x22945d580d88143) (w 0x17cc05087c5107a 0x5f4010802b0552 0x8e2050c09d033a 0x20f445280d99cfa))))) (q (q (q (q (w 0x6740be802b0f8a 0x2be2071c0a1013a 0x8dc2988c2b09a6 0x5f401589250042) (w 0xac154821b033a 0x38c1e880a1013a 0x3643c5402180be 0x284010876d0eee)) (q (w 0x6740d2817d0056 0x39f41404021813a 0x17e01582a90042 0xac2f981cd00c9) (w 0x86020805f0042 0x346202fca7d1cdd 0x6945be406594fa 0xc14037806a813b))) (q (q (w 0x8401582a91686 0x8652f802080df 0x1aa050c4d50b45 0x1c74020806f17c2) (w 0xac15485f30042 0x37b40f0879a8043 0x1064ea85b08057 0x207c3cd8ad310e5)) (q (w 0x1be7098c8680d7 0x6a06cc1391061 0x1eca071c077162a 0x3b454240eb825a) (w 0x1892089c81f0f36 0x362c42a886d1c4e 0x54e12880ba8293 0x10720b9c27d04f6)))) (q (q (q (w 0x10443cc418d8936 0x21920e6c81d1062 0x29244b041e18932 0x85a0f9c23d05d6) (w 0x288c14d421b9c92 0x2fd400d4237996e 0x15ac14685708473 0x124405b847c8503)) (q (w 0x19bc3388973127e 0x1bdc6cc40b78816 0xa2631982a30a52 0x3a02147c0fb1049) (w 0x11d4575429f8386 0xaa6201844a854f 0xac21a1c5e5174d 0xd0c14042b18bde))) (q (q (w 0x2b845f4828e869b 0x187a1aac44b0892 0x2d121cfcd6307f6 0x308469e89bf0dd6) (w 0x174435a441d896a 0x11ae30785ca8893 0x6a265c40b1461 0x17bc4ff450d8a1a)) (q (w 0xd4c2ce870a8a53 0xb5c25682d286a7 0x14ee38a87dc895b 0x1f0a2a5c1391a01) (w 0x2a122b0c7830302 0x2c040ba456b825a 0x207437187748b3b 0x2a1447c80fb0cae)))))))) (q (q (q (q (q (q (w 0x33ac45a89e08b77 0x19c4329866f0d42 0x183e49d8e668b97 0x1eca30fc4eb16e1) (w 0x682320cadd15c6 0x19762058b0b12ea 0x19f660c8c2909c5 0x1eca33fc27500d1)) (q (w 0x2c52344c2990042 0x1a243c6447388e6 0x1dec31d839a8d13 0x1bae2d388b08d3b) (w 0x37c437bc2af17d9 0x295a1cdc39b0dfa 0x68c3b5812d1cbe 0x843ba869d0736))) (q (q (w 0x27242a186fc8737 0x168c2d2857304ee 0x84c03b8bdf077e 0x1e14376821f1242) (w 0x7944998c170036 0x1ddc2f082e3025e 0x12941b380210736 0x22ec09c80b68737)) (q (w 0x25d447d40b781de 0xe5452645e1950a 0x4ac6db43959222 0x1db43bb87750c72) (w 0x209a34ec78b0f0a 0x17d45e446ed97d6 0x1bfe1758dbc8df3 0x2332388c2eb13e9)))) (q (q (q (w 0x306c18f471986ea 0x126446d471d9196 0x35cc2ba88968e5b 0x13cc56f473b8abe) (w 0x220a279c86f10da 0x140628084fb16be 0xe263c483890f15 0x229c45484811135)) (q (w 0x2e4c00d44819126 0x1eac7098a2e8e8b 0x1d7e01489c08eaf 0x351406880cd01d1) (w 0x90e12185f7115a 0x1e061ba8ac70add 0x1fa6001809118dd 0x7ec00181d700b5))) (q (q (w 0x6a3fcc21f04ee 0x119451d4805811e 0x1fa400d480b894e 0x215e02880ba9023) (w 0x34943c98b771a51 0xa4c1e68a3b1016 0x181429e874f0e46 0x1b52405c8d30e82)) (q (w 0x234c37a84c30b16 0x35e417087b4911b 0x162c31582570ca2 0x16243d687bd1c76) (w 0x391a2c5c1e30522 0x22b6315859304ae 0x15fc3c982510ba9 0x348c2c588ad0aea))))) (q (q (q (q (w 0x18140f1853d1a4a 0x1edc3d687bd11d2 0x1c8c34484a70ba6 0x1ccc469874f0e82) (w 0x1eca2c5c63d1272 0x15fc459c0211a52 0x12ec6928b4b115a 0x1d043a7858b08d2)) (q (w 0x1eb43de88d30e46 0x12ee2e9863d0f6e 0x1ef43da82e11165 0x27e43e442e18f5a) (w 0x1eec3e484bb08b6 0x1e4c12985d48977 0x18f43038cc50a7e 0xba2129c57f0ba6))) (q (q (w 0x94c12b82e1056e 0x15f435c86bb0d52 0x338436a87330afe 0x1edc3d687bd1272) (w 0x94e2e986b50c7a 0x119423488d30e82 0x12ec3dd87c90c7a 0x234c446809485c3)) (q (w 0x18f43dd84bb05c2 0x2dc204ac7c90ba6 0x194438384eb080e 0x1b5412b857f0f26) (w 0x1edc3d687bd19c2 0x78c2e986b50c7a 0x23a431e86090c0a 0x1f2431e88e70ba6)))) (q (q (q (w 0x8640d182fc84af 0x1e3430385950522 0x18f4237853d068a 0x115412942e185b6) (w 0x3384391874105c2 0x174c31e825711a6 0x1ae2129c0950f92 0x12743c942578942)) (q (w 0x38c2170c7b70f5a 0xb84315859305b6 0x27e430282910526 0x137c2708451077e) (w 0x1d3c3a087230926 0x174c0d1863d11a6 0x2de2170c0210f66 0x113c5b8874d0652))) (q (q (w 0x1284291840b084a 0x1ecc170803f01f6 0x16243db87bd0042 0x2acc12980950ba6) (w 0x2563e4863d11f2 0x1a243c6846313f1 0x1d2204ac7c9012a 0xa5c6a581c50316)) (q (w 0x18f4318869b0a66 0x13841f284de8317 0x1eec0ef87c884a7 0x2daa170c63b0c6e) (w 0x7d2174ccaf1952 0xdc42c185a30b72 0x149a1f2c3e71a76 0x2d9c59c440788d6)))))) (q (q (q (q (q (w 0xe6c3b642498492 0x1c142eb861e8737 0xda41b3864d13be 0x11be17c8bf688d7) (w 0x2c545d787111395 0x12ee0f789d7043e 0x6b40d88c970fd5 0x11bc39a8bb68a7b)) (q (w 0x2fdc181458b849a 0x162e126858b0b73 0x25f447e81251cfd 0x162c15a8155149e) (w 0x175617689670042 0x69a020c46d0081 0x11b60be858b0baa 0x11b4237838512cd))) (q (q (w 0x282c5db446d849a 0x19c45aa88708bab 0x264c4b189831492 0x1eec40f879b10e6) (w 0x174c38d45d792fa 0x15aa020c0410f4e 0x1ea441687c901da 0x70c49e40418082)) (q (w 0x264c2eb80ed0422 0x7cc020881f0f36 0x25f43b48269102e 0x9340108385176e) (w 0x67c2d9817d0a62 0x35417b829108da 0x11bc4b34041977e 0x10612680d50082)))) (q (q (q (w 0x207c3cd869310e5 0x15ae048870288db 0x16ce0d681b10ab9 0x1ca45ef82190e11) (w 0x1ec424e8c168baf 0xca40e087050d76 0x220c42787f30656 0x10142068ab88c13)) (q (w 0xf243048765075a 0x37140f285d70786 0x1fcc01f83670c4a 0x24a42ba8883109e) (w 0x296c4ee88f90dde 0xf0e45488a10866 0x1f1c0768a930f4d 0x85c03b858d1c5a))) (q (q (w 0x18e437881d110c2 0xf26010882b1152 0x26bc519858d1879 0x16403084f71402) (w 0xf242d481b90f8e 0x2af416b8bb3024a 0x18e46768e631932 0x272c0f788a11152)) (q (w 0x30e451e41b99202 0x13de57c88928793 0x2bfa2c6cd5d138d 0x27740b0460985b6) (w 0x229a0b0ca5b133a 0xf1c35c461f88b6 0x9bc51e88dd092a 0x9be47c891f07a6))))) (q (q (w 0x1382344cda31239 0x22c474e46938d6e 0x2e424846a988f6 0x23e43778133150a) (w 0x10610f80408173 0x23ca35bc12d0f8d 0x218238dc02f0052 0x265c6968787165e)) (w 0x1e9a3a6c81303da 0x7ad9c02 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(13,174),(16,183),(17,1121523315909451977),(18,109961297395849),(21,123155772538913),(30,12550643857),(31,131956496654414),(32,8892384608998661677181),(33,122407908650548009959440401),(34,74961665795207331362258976),(35,8929305122037949988920),(39,94911671576630870917136428),(42,66498447197151379519078544),(43,78623671582742),(45,96768768655499),(47,4722875446257688649742),(50,8634112124784478904334),(51,1040432131183337622),(52,131951865372700),(53,74961665777190734366769202),(55,12766200854581995339868),(56,56825417187140972093513867),(58,616568496804060427642066960529),(66,193138594659002634868287946758),(68,174245177351909006016041879820547385737248),(70,4722888963655520280658),(74,9150287690829002579996),(78,132506252148881),(80,8892393616750088159393),(83,65288783350142316842197135),(84,576529478290202656),(86,1085491220020134095),(87,12322933991431280402446),(89,103365838348433),(91,549708249222798811627669159961),(92,70373710495763),(93,282270278373146871828672757766),(94,2028471242300489109506482273075206),(96,8154433759264942268552),(97,75263934148117033045467265),(98,601709892008019879543866613935),(101,1108019111076970667),(105,1094498969231777973),(106,132502963740832),(107,567622228614437842636289078378078121730074),(108,113262180548635),(109,128653330301021),(112,16309346526),(113,15302295567),(114,15705358563),(116,1094477526070411414),(117,100066027552795),(126,93702598165047054264844328),(127,1085464276884332678),(128,16174669984),(129,5050914270538022510648064725336118),(130,12215058583),(131,1121529913046163637),(136,1026944422649233561),(137,67706561197879582607540250),(139,1026923531794210970),(140,1288162546549669902),(144,125356876398748),(145,1974432),(148,1099011914909606109),(157,614088989948030818806362538136),(161,123153624801369),(162,1026944424327389391),(164,8855491120852516995114),(168,123707407589521),(169,282270278373169389826809610246),(170,132503299317935),(171,136347495702621),(175,1121521664091619503),(176,4503209977633647570298163704365078),(178,544988887132012576),(179,75264709114055404201541816),(185,51509897194785923004818461721001803782),(197,13208413754460270420009),(198,316942876781513336416477904925),(208,576524531696025650),(212,117570803266390011985125382),(217,91819019944070),(218,9076892529351683694621),(219,98416089710726),(220,8929305124791158956146),(221,14905419600110310195234),(222,99515601338502),(224,194621209362531),(228,34758831188952051053969430),(229,1324114368224616454),(230,62266542718687526106284064),(233,74357461319984127709397126),(234,12987084355170791555104),(235,126456052375686),(236,576523981134954575),(239,136905372737650),(240,113256207982670),(243,264949394467417556619406581777),(244,19949416044135956002979846),(245,1819512526527094794),(249,9003105585496197554332),(250,102266259726474),(251,8634112176470049112235),(252,13892706439),(253,128655344099466),(254,1053944579064422538),(258,70372435427354),(259,851283146125320246),(269,7637758287067730985106),(279,940939013525417482116043071517),(280,11289668611578937106450),(281,11289920815357093109778),(282,8191291231262276444305),(283,123157450194977),(284,129207784521915),(289,133605830910135),(290,576519583088377935),(292,544749839051600474697813344396),(293,1089971177462849682),(294,16175112368),(297,68917073752787109704630425),(299,123315045737121698873409602),(300,102266393854108),(301,71637267527380069558861966),(311,1010197761372883679792179970073),(313,13577366650333038387277),(314,136905372737697),(315,1035927981665935530),(320,129207784521908),(321,4722884429266077171738),(322,69520835371025862400606240),(324,8228072115123816439946),(326,15906275499),(327,126456051843095),(333,123155772473377),(334,644085119417843741),(335,11409670183),(336,136351925149754),(338,131955220815950),(339,9187586561774341161113),(340,188030649040918),(341,10552627564844235505690),(344,1121529912375025817),(350,13577366650333038239821),(353,70376529748018),(355,1450129),(360,68915671597550781978534031),(366,14020088512500382261301),(368,8892033275996763209756),(372,9187586566722345009332),(387,101166882226237),(389,9187559540726467141849),(392,562995037089275929),(403,1612345848116297801),(406,2066283061724913541134),(408,12027736546106405347334),(410,132506520920271),(417,136905506963637),(421,581901642305974649086738391215),(422,1121529913650462922),(424,1121531561172869304),(425,128108541386929),(426,12618608887593540714578),(427,1035951069798907937),(428,564567458592767445992035500180),(429,57128423450335020332531856),(430,4612203964823819755545),(439,34760528465062063891767346),(441,38689205292379183065022486),(449,4237315833064222388369022851401518292576829506),(450,1121521663957401775),(451,15200626076826045120544),(452,13651707586425211207696),(453,129661279064764051601571852),(454,1062978719844016334),(455,28723617905),(457,132505983983792),(458,1121528813870227632),(460,1121528813467541680),(461,5756032738070379487248),(463,75264044999740250368745617),(465,1108019113090326709),(472,14027415695),(481,8929305119296016236651),(484,599230684468409194123639881760),(487,4722803382616336842769),(489,12987084341975443939360),(493,3408000),(494,1080993118353498318),(496,1089959628160892952),(497,1094497319091937461),(498,72846451601408981753872522),(500,16644472961),(502,8892330556458291241158),(506,1558358731237777486),(507,1026944424327389329),(515,5050929131259361297941719007412402),(519,284756435243629658348332335110),(520,576493191587692569),(522,12766263920367928016975),(526,68917073685208373128274065),(527,10330559504839539326984),(528,921139219441970303187357696050),(530,188024206589974),(532,8302034753247350333593),(536,190223229730842),(537,133056007512178),(538,9187523507530931601592),(542,11409866767),(546,73148683092340885102649482),(548,1103450635766685788),(563,15772270772),(565,11693407051768969978597781925316265693724090187782),(566,614085966046746495933110550566),(567,1026924631440089249),(569,564568062502270435742046142606),(570,1121521666105114777),(574,188024206590022),(576,911198831244134089774303420464),(582,188024609194009),(591,1085496168560591049),(593,157785422118938),(598,846779545692635279),(605,8671005667914660831374),(608,1026924081147371680),(611,12987016787981905428497),(613,4722911482203949424665),(629,194620672491619),(630,194621209395299),(631,16242262243),(633,896341132625904374340834295882),(634,235850747658262),(635,1121529363021316198),(638,1693423836756484184),(639,2535600817311215543840439949131810),(640,24832262245),(646,1058470169864003740),(650,1612345298024783910),(653,74660061741312600339505294),(654,128106460790951),(657,576529479498555471),(658,135803042185383),(660,75264635376625302669820104),(666,123707407638685),(669,113261778436111),(670,199027308748835),(672,891425031574052344718489354278),(677,12483526683),(678,136355080093896),(679,136355549880520),(681,648580475258642513),(683,7708172342585058639872488351555610),(684,131957167767739),(688,1053928084376207393),(689,2068998919981883390543564107759622),(693,74961038556363733322481784),(699,153825742750172195952898288657786420150278),(704,12766687193307663761441),(706,15906717917),(707,16108069068),(709,1085470326346080409),(710,1121521664158687392),(715,1117005965943611470),(718,414376247842521110),(724,1022419930287661190),(728,1585335794821431328),(729,199018853261347),(731,1292591922296774670),(732,1026923531190263968),(733,7600878292673944092698),(734,136905506840755),(735,517962337806917646),(736,134702725243034),(737,104584702257686419651903510),(741,86746921329209985479163926),(746,125356138160288),(747,100951578393818680345100367),(750,9187586567821520969938),(751,12215287862),(752,56826413180662680903745558),(755,8634076139976448901318),(756,124525262923408076350095440),(757,136355885252768),(758,13872514559911175585817),(768,1085496718114906287),(772,10737918009),(774,4612231017209721741341),(775,34758794277440158672560150),(777,113810863341703),(783,1117025756146049113),(786,576520133112619050),(792,3539072),(799,7464521016090145353291259355865136),(800,1288129559455334414),(801,1540294301392166934),(802,14351864145614343323654),(803,2329668603827925542803029412029136331589442111276283396130),(804,14647012050793696149510),(805,14315123789751604543522),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3481969),(811,3514655),(812,3547451),(813,16241279009),(814,6936818015221639438428),(816,12483723322),(817,3481873),(818,3449113),(819,69518547866643542013296656),(820,1558298802887548957),(821,8228076619823022727303),(822,8892357587953001930905),(826,940945656935814670477473579088),(827,190223229878298),(828,4612203985714809143318),(829,1080987069696835665),(830,9150666052578712469664),(831,9187491947144671141916),(832,3186983),(833,3285287),(835,3186987),(836,72846082666528057452789920),(837,102815746990234),(838,3186995),(840,846779546028187787),(841,8892344075503913009312),(842,1121531562716274869),(843,1121519463256268896),(845,3547447),(846,594267440622912095752905261072),(847,75264524628598619127906464),(848,3416379),(849,136905507012789),(851,14020088512500852293692),(852,41377211440803830062539842121656148121),(853,563013732679901244),(854,3187015),(855,71032878431577794735104200),(856,8590729241),(857,3318087),(858,563013732679901276),(859,133051376877595),(860,15052993570294320398402),(861,14942313105852063088706),(862,14228807835),(863,9187586566722344648880),(864,9113718514638158160014),(865,136901748301977),(866,1035908187906162790),(867,1089975026223128690),(868,576493741612023834),(869,563003285641101341),(870,16107643009),(871,544997684231733304),(872,103366643810474),(873,9187586568370605498539),(874,563016481593196636),(875,508960090113040416),(876,1089951383434608754),(877,576514084792041504),(878,134706416558269),(879,9187505493132019638479),(880,75264709159087551580405920),(881,1288072926284955665),(882,125356741959815),(883,3383643),(884,3800398617788012560401),(885,9187586566721338155123),(886,8634112154473641828406),(887,3514715),(888,1040445325121503367),(889,1540287702913114167),(891,136901748498592),(892,1094503917571063974),(893,114852675792886373519155245),(894,136349106577424),(895,133603213615258),(897,1116972981198831736),(900,11812552719),(901,131957033582792),(902,1121529913180700884),(903,1288131758478589974),(904,133603213615274),(906,98965710823439),(907,3416427),(908,8670969627573507973259),(909,1058448728514551943),(910,8966176092744169758924),(911,114852565094406983399596124),(912,1053922586415644778),(914,4706091024657837483500576341147825),(915,614091710584585833374241366214),(916,563012083009585200),(917,270248416054059033),(918,68727597703248),(919,103916332589212),(920,3416435),(921,3449203),(922,1085470876437438617),(923,8412566580757278351517),(924,104580717400733506196652058),(925,896338106400127619160892588074),(927,68725987016736),(929,8486502187386772472008),(930,113811265994887),(931,1013423729370775712),(932,576527279736946744),(933,68725986951200),(934,708174849383199195832867094550),(936,136354475704409),(937,1058448728716075162),(938,13208337187768711716887),(939,1288131758210908192),(940,70374918864922),(941,5030631860934739883213973156462736),(942,1094503917571096746),(943,999913480378310791),(944,8486502192334641946826),(945,8191349778607792300230),(946,576505837582368838),(947,1108019114164330709),(948,1117025214444388528),(952,123623216890462264228954122),(953,15052993577442018426946),(960,8707921670763091452043),(968,12080840728),(969,2535600816102142132265419658395682),(982,10552627564842221756445),(983,1414199006430904349),(984,1823994135250690054),(998,1026944424931295389),(999,103375185313602399072010312),(1001,819735405792378934),(1003,837749804301860922),(1004,125356406628498),(1005,123314603015258981840576578),(1006,13825900622),(1008,1008886590141939808),(1010,157234122457113),(1012,8486434621845811880075),(1014,68917073752784910748811421),(1016,1117015865373171770),(1018,576519582350196815),(1020,8892384612297129509039),(1022,1474684),(1024,102816485294234),(1025,123709823770769),(1026,13892722831),(1027,6936831699055900621963643819474950),(1028,38689205292380284388638749),(1029,11693407059938073197408824780746662272599322976290),(1030,9113741038131101425834),(1031,8597223191920176914602),(1032,1035941726299537547),(1034,1108019114164297941),(1058,68916963067817418620002446),(1061,108211921663782136115421257),(1067,282272998751415932072799461382),(1111,196819561537571),(1116,9150621011627119288416),(1117,157234122457110),(1119,3449209),(1120,1585329197751664657),(1121,123157785346075),(1122,9076843046387410452654),(1123,1058449279075868826),(1124,38689869415704834083127318),(1128,126456320278555),(1129,3383424),(1130,16107602049),(1132,1121529912375050407),(1133,66526963794000),(1134,576514084523606048),(1136,594245071879327059109264850984),(1137,3481959),(1138,4722884455657577693222),(1140,544999334170386520),(1143,576522881690370096),(1144,3547423),(1146,14564352146),(1148,3506304),(1149,576491542320398358),(1150,2351232),(1151,157234122645536),(1152,1080993118353318063),(1154,70372703862798),(1155,1094477525801844870),(1156,8486322025257252348046),(1158,1288082823433101326),(1163,103914385932346),(1164,71032915207958055708082318),(1165,8486322025257252274310),(1166,1085491219751624864),(1167,3514721),(1168,3481935),(1169,576517382521610254),(1171,8892344075504450085024),(1172,3514703),(1174,38689205310397982976507930),(1175,262466865186225991416331493382),(1176,2580767),(1179,837770697841574044),(1180,3440768),(1182,2066283055127843782678),(1183,3449175),(1184,157785824837654),(1185,396355252263272470),(1188,2066283061724913516558),(1190,1117015865104736310),(1192,3416445),(1194,14315123807345938333762),(1195,896312544523829383),(1196,609140252769467065641412591762),(1198,135256239546546),(1202,1062978718233223343),(1203,132503769120943),(1204,34758831188952051322503190),(1205,124807925784691),(1206,1108019665061036244),(1207,16510623951),(1209,3416411),(1211,11879284848),(1213,2951834874649145163793),(1214,16644833409),(1217,1288059731944095769),(1218,131951596937240),(1219,1080993112984207494),(1220,1085463728604979342),(1222,13208413754460270542886),(1225,123155772080155),(1226,135255299866738),(1228,1117025214578606256),(1230,70370891841550),(1233,136905708314808),(1234,9076640358562769608851),(1235,132505715417264),(1237,129205166981262),(1238,15033663581),(1239,16108069073),(1240,1080987070167130256),(1241,8634076139426088599690),(1242,15906717900),(1243,102816753819802),(1244,190229135458330),(1245,2028448957264014187361744988487686),(1249,13651153631026661179442),(1251,15302295723),(1253,16242229475),(1255,67706118485021866007650355),(1256,129207784136843),(1257,129207784038539),(1260,55616380669045303061651592),(1262,3481963),(1263,247613398214211335395356065798),(1264,11585073225236054728730),(1265,616568496471861390734070620314),(1266,1117025762320228430),(1267,30226207992195121533763590),(1269,1121531563520761913),(1270,14020088508102268911676),(1271,13577366650333239574576),(1272,3449191),(1275,1121521666642092236),(1276,563016481593032760),(1282,1085491219147604166),(1283,1085496717980852429),(1284,12349341745),(1285,12148146336),(1286,1121529911972421813),(1288,1085492869623087313),(1289,9187586567272167833812),(1290,1013431976446238880),(1291,9150598492535645274264),(1293,1013431976714641568),(1294,1013432526269022392),(1295,1058470171071824010),(1296,102816485212313),(1297,12147990681),(1298,70374650331191),(1300,1108019114164265138),(1301,576514084523401245),(1302,576514084523188246),(1303,157232310468633),(1308,576527280542253112),(1310,576514084792107040),(1313,68727195050058),(1314,157233854021661),(1315,1292566082363932698),(1316,9003105586046356021395),(1317,13356005721448725102666),(1318,1121528813870252208),(1319,102816283861146),(1320,103366442328217),(1323,1558314197728223261),(1325,3473536),(1326,8892344075504718160017),(1327,1974449),(1330,1094503917638443206),(1331,134702725243050),(1332,1288061931168702486),(1335,1558314197057093658),(1336,101167217770653),(1337,3023201),(1339,13577312604388663763017),(1340,16617053865335653569010875946061873158),(1342,2744448),(1343,9150693079674101858514),(1344,576504187979350030),(1345,2028448958170856148560897942634506),(1346,70370891874326),(1347,7969822190145161560087),(1348,576504185160384529),(1349,190221686227003),(1350,103916063924278),(1351,9113741025488798302407),(1352,157233854021658),(1353,102816686514329),(1355,16712098014),(1356,190223229878346),(1357,172627352576042),(1359,1914089222441812010),(1360,70374650331158),(1361,576517383058481174),(1362,8966198612941531087050),(1364,12987052816778052313120),(1365,995365892903338016),(1367,70372703862806),(1368,8929066404873044705419),(1369,3514711),(1370,136901010129049),(1371,1288072925882269703),(1373,1062978719843991756),(1374,103366643761299),(1377,1121531561642729653),(1380,1974501),(1381,101717040635958),(1384,13208413754460270772294),(1386,4722911482202137485337),(1387,1558308694733742091),(1388,157239759601690),(1392,188022394601527),(1393,157233854021646),(1395,927853687049093319),(1396,74357904041848494076903570),(1397,1121531562716496025),(1398,170428060852274),(1399,8966176093294126809288),(1400,9076843046387410649288),(1401,396355252263264270),(1402,9076838540037728886919),(1403,614092617278932528298211213510),(1404,16711999710),(1405,70370891874329),(1407,12617777209),(1409,9150693079674101596338),(1410,1032480683002443316612723081298),(1411,190223900885021),(1413,70376462450714),(1414,1080993118353473740),(1417,7464543302641319599575046349004908),(1418,125356406595726),(1419,247613398214211335395356106770),(1420,4722830402015078047769),(1421,792729753094414482),(1422,235851150409750),(1424,15503966391),(1425,8670987639222433071242),(1427,247613398214211334845600251910),(1430,576514083785015322),(1431,1288072926284922897),(1435,2535581007851665260734022372622370),(1437,12349341757),(1440,75264709154581202704203936),(1442,1026942225639629000),(1443,8929070911221921120426),(1444,1540287703315791951),(1449,1108012517093924999),(1451,30225396254380090508771338),(1453,1085492319867273425),(1454,8929305058264664907793),(1455,203417436708962),(1457,74962366992199753001500882),(1458,1094504467595583690),(1460,1504253408134668358),(1462,1094477525197996179),(1463,564568668182836511250916311197),(1464,576524531696156754),(1465,123707676074137),(1466,2271877492634163252127011237855298),(1468,222108463186019),(1469,125357010428043),(1471,132503500464273),(1472,128108541304966),(1473,1108012517094400166),(1474,842273747780214938),(1475,16617053865335653605904364093481017350),(1477,1089975025887764626),(1478,8929066404872709161106),(1479,38689205310393581574504470),(1480,170436315250743),(1481,932341891634348167),(1483,72846193360510996046315680),(1484,134706416484541),(1485,203417369329699),(1486,13577348635934797389872),(1488,129207784546474),(1489,111225898279992691517685777),(1490,15772115115),(1494,12322934001327489499150),(1495,131957167767722),(1496,1666395091227172914),(1497,1089968428347703312),(1498,16241819762),(1499,125356406603951),(1500,130305752514731),(1501,842269349062525062),(1502,846779546095444138),(1503,132506856521904),(1507,9076838540037661704326),(1509,102816753819818),(1510,1042415336883305605417190965270),(1511,14832787602),(1512,1080977166776803345),(1513,10469777501),(1515,8892375604000980631728),(1516,1008908581582118970),(1517,282281160255261575416230772770),(1518,1504261104783188038),(1519,1504261104783187982),(1521,100062068449334),(1522,13355960682153647923242),(1523,1089950282781990928),(1527,30226208005707572233650182),(1529,102816485294240),(1530,1058470170803527855),(1531,1026924631440097455),(1532,135255434240206),(1533,14832705692),(1534,1013431975439237276),(1535,16175112400),(1536,9003105606939358675099),(1537,96768768532615),(1540,12987016787981905813536),(1542,1085496168560730313),(1543,576504738070741006),(1544,576519581544865806),(1545,1896078671618916402),(1546,125909182193688),(1547,1558304301116940314),(1550,954879133305340103),(1551,72846451650961772264423600),(1554,1116994972370542650),(1555,1116992773347287094),(1556,136355549880529),(1559,136354475475033),(1560,1080981022584717456),(1561,128651182596171),(1563,1053925882802741337),(1568,8634076139426289926282),(1569,1121529913046352050),(1570,136904298692761),(1572,1121531562515234968),(1573,1103511113872875695),(1574,8855364996965891448886),(1575,12416393270),(1576,15302295731),(1577,1053944579198673062),(1579,927825094242934862),(1581,13356005721448724906026),(1582,1612345848116142118),(1583,96768767614991),(1584,224308023345251),(1585,114912791191690),(1588,15772459214),(1590,126457662636103),(1592,135255031488673),(1595,126456052449450),(1597,9150693078025170075814),(1598,247605237042488134778759692312),(1599,1117019159747502185),(1605,9150639029324163661929),(1606,15436513382),(1607,190221686292539),(1608,16644472952),(1609,79173159346191),(1611,1630361895557521450),(1612,1058449279075877039),(1613,8892272009660383592600),(1614,8412728729584041926801),(1615,414376249654509590),(1617,136355684065397),(1618,136355683663989),(1620,1859764),(1622,125356876423347),(1623,15302295719),(1625,8929151952371149840465),(1626,1090003059340124272),(1627,123155504037921),(1630,9150404784419448447030),(1631,9150675031733708955702),(1632,914334090999971996),(1633,9187586568371209437345),(1638,136901345673373),(1646,1040432681274720431),(1647,9187573055923462799541),(1648,563016481593065532),(1649,1058470171071963274),(1650,1085495068646301872),(1652,511805451490984386646572033744089213370402),(1653,11437499272096421175318),(1654,124807120625834),(1656,15704948842),(1657,1117026313553305780),(1658,16174776504),(1659,1292596872448065586),(1661,73148276912643758413807648),(1662,15033860192),(1663,133053323354226),(1666,12215058455),(1667,100953939941889616323723278),(1668,1013431976446206097),(1669,86321931616272),(1670,102266795671575),(1672,170428060852262),(1673,1288061932712206361),(1675,136905708314840),(1677,8412728729038312677529),(1678,103365838373009),(1679,123707676024977),(1680,1504258905759932430),(1683,846779546430816403),(1684,123617129618052973334986786),(1685,12987070839973862440977),(1689,14351864159359312551942),(1691,133051175551004),(1692,563012083009732650),(1694,1013428677307007121),(1696,68917073752784907527233681),(1698,1108019114163978386),(1699,1396207697397170198),(1700,544755279439176704205920641168),(1701,11437526317883373985814),(1702,2213875024314650247182),(1703,136905506881717),(1705,14351864157160289263626),(1706,13872496542763753201720),(1707,10588949045255738941466),(1709,133052719431794),(1711,75264044999740253590356128),(1712,75264044999739703767072925),(1713,75264044999740253589995677),(1714,950361788171845811),(1715,9187505493132355174557),(1716,1121531563521876121),(1717,74357904082392436937375878),(1719,16644964481),(1721,4722884455657577725994),(1726,3288653839),(1727,133048558166049),(1728,932341341542989959),(1729,188024206442518),(1731,190223901155357),(1733,16107962497),(1734,1049461873043996824),(1735,136904567415000),(1737,8928926761944420720733),(1739,1089972826931404914),(1740,9076626847211648532614),(1742,79171347521552),(1744,131951865233435),(1746,8412719703145078530198),(1747,15234998425),(1750,10470252679),(1751,16443539635),(1752,819708464401399840),(1753,102266795638811),(1755,4722884429816101527578),(1761,9187586552975630729397),(1762,13356005721448725102671),(1763,16107602032),(1764,1666395090622832695),(1765,128649974784093),(1766,73753441132048326315131060),(1768,1292565532004139034),(1769,190222692925451),(1770,837755299107913761),(1771,1288061931168702478),(1775,135256239538356),(1778,132503500431505),(1780,1008909682369298465),(1781,1035911485299933273),(1782,85772108308513),(1783,136351925075995),(1784,12080775184),(1789,83571206004825),(1790,72846488427326089379152024),(1793,1080992567254687822),(1794,10552654602935479763064),(1797,133053591822450),(1799,104580717400719213216890962),(1802,8929151952371149709393),(1803,576493190044164118),(1808,1094500066394595482),(1811,1080992568462647392),(1813,84122303995937),(1814,70370489188366),(1817,837748700830187535),(1820,12080873500),(1822,837753100084912186),(1823,702645111263797276),(1824,133049564938337),(1825,133057081647218),(1832,1094501718212264102),(1833,85772108693537),(1835,157232109068302),(1836,1040455772025577647),(1840,136352126951544),(1841,133053592068210),(1842,123157987172448),(1843,1288061930967343126),(1844,68917073752780512433537177),(1847,12322934004626023915534),(1848,1108012517228658868),(1849,1053925883809448025),(1853,8929070911222122463402),(1854,15503646887),(1857,16174686353),(1858,1932103070188691482),(1860,1103514414958149841),(1861,129758144315579),(1863,1035927981263011974),(1864,8892398124748231852202),(1865,837755301188075542),(1867,9076843046387410673870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255438283250381 0x1e403e86450c9a 0x2f7c5ee87870836 0x1fcc1df83fd1422) (w 0x1e64428883109e 0x21c203ec53f17b5 0x375a0e0ce410866 0x1b22192c7af1262)) (q (w 0xb8c409821303ca 0x22a40e087c70256 0x12ac1f047b7907e 0xbe441580d71a26) (w 0x23c40108b1505f6 0x204c442863107b6 0x22a43db817d0256 0xa7441f87c70382))) (q (q (w 0x20fc3e381c102fa 0x221414ec46f01af 0x68c12943e19026 0x67406b47b7896a) (w 0x12d442284e28f7b 0x84102882a902f 0x35c12c48458382 0x33fc1c282b484b3)) (q (w 0x2ecc01081511416 0x5f404c8813110a 0x22b6010882a911b 0x1e1c15581811a6d) (w 0x103407a85c28557 0x195c44682aa8b87 0x293a155c1c111f2 0x20fc34582ed0982)))) (q (q (q (w 0x49409681390f8e 0xaae442817d0556 0x2e1403f8ae31055 0x168c11089c70f0e) (w 0x325c2b9857900f2 0x7bc44d83c30c4a 0x22a4409888503ca 0x277449084b510c2)) (q (w 0x70447c865714b6 0x1f1c09981250556 0x1e609c883f025a 0x20fc03c86c705ad) (w 0x49409681390f8e 0x1e454888ac80f3 0x70447c86570556 0x1144555816280f3))) (q (q (w 0x39c4ec80a7014a 0x35fc42281251c82 0x3740c9807910e2 0x204c04580870db2) (w 0x35fc7208056814b 0x20fa053c07910e2 0x35fc42280dd8272 0xb520b1c07910e2)) (q (w 0x9f411281630e6e 0x8540e18125110a 0x29c49c86531026 0x21c47208d7f108a) (w 0x2e1406e40a780f2 0x494053882b176a 0x1e44388d7f108a 0x9840388288814f))))) (q (q (q (q (w 0x2214239828b176a 0x1c60c986331026 0x29403880fb1055 0x211409280a701ce) (w 0x1c603c88711afe 0x2ed409289b701b9 0x21c46bf884500e2 0x211435b878700f2)) (q (w 0x1c603c88711afe 0x1ec10a81c302e5 0x213c4ce80770092 0x29649c86531026) (w 0x39046bf884501f6 0x1d32053c07910e2 0x36943358d9901ce 0x29c4158d97134a))) (q (q (w 0x18cc4098885056e 0x23e432b80711afe 0x37403c88711c82 0x1e44388d7f108a) (w 0x187c3198aea80e3 0x1c8c10c85950a62 0x35fc46e845111a6 0x29e03c88711c82)) (q (w 0x1c40538e431141 0x1dc403d864e814f 0xf5409981370ee6 0x220c42787f30f0e) (w 0x1e44388d7f108a 0x37404c8bb281bb 0x1c447c86571026 0x29c03c88711c82)))) (q (q (q (w 0x2ecc10f8b5c80e3 0x126445440a79026 0x35fc7208071147a 0x21c2038c07910e2) (w 0x22a41e480790932 0x1e44388d7f1c82 0x18c4d9407180e2 0x1dc08c4063877a)) (q (w 0x3762f8861e80f3 0x1e4c29b84f7114d 0x20fc02782270ca2 0x15fc01081b91056) (w 0x213c3f985930c4e 0x1c8c03888131106 0x16241ed86a111a6 0x2ea027c8a90aa2))) (q (q (w 0x9f400882511a66 0x8540e181d71a22 0x3ec54880770092 0x116441589550232) (w 0x213c3f980dd0be6 0x18d432d88131106 0x195c46e84230952 0x22a449c865311f2)) (q (w 0x3904038865b0db6 0x390432d88dd0c3e 0x13c4f7889a8177 0x255435c86871152) (w 0x22842ca83870692 0x204c441884f043e 0x1b6c21188d30e46 0x86432d8e4111ba)))))) (q (q (q (q (q (w 0x8d43c3404f8176 0x204c1e683df10c2 0xa7205dc3bf00e2 0xe14505896716fe) (w 0x29342d18277051a 0x3760108813110a 0x23c10a85250c69 0x22841e680bb10c2)) (q (w 0x1c4409878701ba 0x8402780a7077e 0x11bc17880d68177 0xa341c28a0b12ce) (w 0x228452685a304ee 0x204c44280bb07be 0x8402780a7077e 0x6646c98cfa8177))) (q (q (w 0x229c25c865b033e 0x38544548d5b0176 0x289206ec04f014e 0x23c1dd832108b6) (w 0xefc72080711026 0x2ec45380211056 0xeea05dc0dd009e 0x1e40b1c2150a3a)) (q (w 0x1e1c1ef88a10b4a 0x29c01080dd0176 0x23e432b804f077e 0x13e72080711026) (w 0x229a053c1630b49 0x195c47f40bb95f2 0x196c20840dd91f2 0x1c457c41638382)))) (q (q (q (w 0x20fc32d80dc82e7 0x22840b988a70c7a 0x6e40388b211056 0x87c64c40dd9026) (w 0x5ce06e8e631026 0x9620c9c1c31a21 0x374409821f1c16 0x35c181419982e6)) (q (w 0x211206bc19902e6 0x35a0b9c65b0256 0x35e40980dd043e 0x75e1c989270f99) (w 0xc6421b83fd00a9 0x75c5cb84e109be 0x21c406e8071110a 0x87c06b8199009e))) (q (q (w 0x35c0ce80dd1026 0xf8206bc04f10e2 0x21c418282ff033a 0x45c41f40dd809e) (w 0x45e09288850256 0x45c3e3819d1ab5 0x195c08c80770426 0xa44688893d0d32)) (q (w 0x204c32d81c301ba 0x20ac07d804f10e2 0x1a0c0e541178042 0x8cc00f80370d1e) (w 0x2fc22681150f0e 0x282c2468463034a 0xadc45387a7049e 0x7ec1c28cff176a))))) (q (q (q (q (w 0x35c285865b110a 0x16c108804f10e2 0x9e4688893f0cca 0x19c4329882b01f6) (w 0x45c10a80770232 0xa4440980dd0042 0xa6405d403781ba 0x398c05dcb730f4e)) (q (w 0x20ac027887100e2 0x385a05fcbb50042 0x196c17887c70382 0x1c407d80bb022f) (w 0x84415804f10e2 0x229a05dc83f176a 0x2fc05d41198186 0x6740b987c68177))) (q (q (w 0x46205fc04f10e2 0x13c43888130c7a 0xbe405f883f0bc2 0xdc10f88a10cb6) (w 0x20ac07d80bb1026 0x7042f040bf8042 0x84415865b1cc6 0x1a6c0c9852a8233)) (q (w 0x18f455086310642 0xabc453867d08c6 0x45c5b983010f4e 0x3ec05f8119107e) (w 0x13c43884ef00e2 0x22845da80211056 0x35c01b8813043e 0x1ca445440378176)))) (q (q (q (w 0x204c10c821f1142 0x29205dc3bf1136 0x29632d8a850256 0x1e9c3c380ed0866) (w 0x6740d181a50f8e 0x2fe05d804f10e2 0x1d240238531177d 0x1e9c58c886081af)) (q (w 0x35c4538ab50dbe 0xdc449888508a2 0x13c43883050522 0x35445040d78382) (w 0x35c26f849313da 0x22a40e088d30e9e 0x204c05f830305b6 0x226c027887100e2))) (q (q (w 0x9c403c40bb8176 0x153203cc63111e2 0x13c438803703be 0x2ec409821f0b4a) (w 0x195c0d187ac817f 0x1fb43e388a9071e 0x21c4038888509c6 0x2fc45080bb009e)) (q (w 0x32cc03c83b881ab 0x27b416d8d1d0cea 0x70446987230e9e 0x124c26b8b451152) (w 0x21c40388813110a 0x228405d889b009e 0x211203cc0d5017e 0x196c0ce87c7025a))))))) (q (q (q (q (q (q (w 0x21c405d807909c2 0x18d203cc071009e 0xe643b440bb8bf6 0x3b405240bf843e) (w 0x34240ce87870f8e 0xa64367845109c6 0x224c027887100e2 0x29610c8079006e)) (q (w 0x58206ac1a31cd1 0x49c03d886103d2 0xb9c4ce8a890092 0xadc4f680ed1306) (w 0x1ef424987870f8e 0x138c26e8d09033a 0x234c3a7865b109e 0x22842ba863111e2))) (q (q (w 0x226c4098037017e 0xc4c06a87a71152 0x1c4027887100f2 0x29424040d7910a) (w 0x22844698723114e 0x1e9c4098037017e 0x21c403c831301aa 0x2964428071009e)) (q (w 0xc4c05289f701ad 0x2214027887100f2 0x1e1c03f8d20814b 0xefc1f583fb10c2) (w 0x224c0278871014a 0x23e44948079006e 0x1e602788710866 0x228401b805f1125)))) (q (q (q (w 0xfac43083f900fe 0x13c43883fb0f0e 0x24043de40a58382 0x272c02788711026) (w 0x1ef443840bf806e 0x56446340d7809e 0x17ea08bcbfb02ba 0x18d408b84dd08ee)) (q (w 0x13c438807101ae 0x204c03c8271006e 0x87c4d340d7814a 0x13c4388071124e) (w 0x1b3a08bc0d71026 0x1e9c22881198532 0x357c45380d509c6 0x29406b81171142))) (q (q (w 0x21c403888850626 0x29601b8893009e 0xdc13880710175 0x58c3d340718bfa) (w 0xc04136861d08f6 0x1c2c5da883f055e 0x204c10f81b9017e 0x229c0528079006e)) (q (w 0xde027887100e2 0x204c442838501b9 0x22b403888a7006e 0x13e6768cdc806f) (w 0x5ea038c185165d 0x52c35340798272 0x174c35540a5829a 0x10e421685c88177))))) (q (q (q (q (w 0x35e53e8bdc817f 0x255206ec6f9006d 0x130a08bc495092e 0x1eaa093c4970782) (w 0x33343c8414b8c76 0x1dd403f881c829b 0x1e2403f886282b3 0x52e0a5879a82bb)) (q (w 0x5863c4818910e5 0x58e3d280f11051 0x5ce2578a111ac5 0x21920c9c1bf07d1) (w 0xd4c27141998b2e 0x1b8436e86330c3a 0x1e120dcc301060a 0x20a20e0c78b0c72))) (q (q (w 0x886010882f0c72 0x89e67e863b0ff9 0x8ce43f86391115 0x1ea211ac0e1006d) (w 0x89a128c7ab0c6e 0x18ec417425985d6 0x36ba138c021103e 0x18dc41642798a12)) (q (w 0x18e43d54289905e 0x225c31c88908517 0xa260108288851b 0xa76419863b1085) (w 0x1eea155c2e10f95 0x2252170c7cb0c76 0x1a221c3c8970c6e 0xee21c9c4b507de)))) (q (q (q (w 0x18dc44e439987de 0x173c01b43b9913e 0xf0e2e581748783 0x22621e4c3210a55) (w 0xda1f0c89f0c72 0x100c27385ad1886 0x58c078828a87f3 0x37420b1c2210042)) (q (w 0x6fc46a428b8256 0x10ce2f881b8885b 0x10de41e86391085 0x2c7221cc2eb05fd) (w 0x18dc44344738806 0xabc11344819116 0x344c09585ca891b 0x12a603f8e6e892f))) (q (q (w 0x87c26bca0b07d1 0x29a27bc01b1ade 0x1fc0cc83ef096a 0x87c4be802100ee) (w 0x2bca292c01b1ade 0x72c34286b30662 0x77401c80350a16 0x11444d381150a9a)) (q (w 0x664672866504a2 0x9ec00d8d6f043e 0x14940bc86710ca6 0x25f407d81a50dfa) (w 0xd627b817d0512 0x18d42b38a8f0769 0x84401a84dd0b0a 0x19c4329827b0386)))))) (q (q (q (q (q (w 0x69437e852502f2 0x37f40be828901f6 0x33941f784f7033a 0x35bc10f897d096a) (w 0x281201ac1990036 0x9da01cc9b50722 0xb1401b81e501c2 0x22ac16d812b06ba)) (q (w 0x259c21c87c91082 0x8401a82910532 0x5e433786a104a2 0x3ec0d286fd0a4a) (w 0x13dc0ce817d0512 0x12d400d8d6f043e 0xd61f4897d0332 0x87c010880f04ed))) (q (q (w 0xaaa08ac01b1ade 0x3534160812b0456 0x19bc350819d1ade 0x69437e852502f2) (w 0x5f4144897d01f6 0x1d7420a419989ee 0x1741158299006e 0x70c04b827d04f6)) (q (w 0x9dc108821303a2 0xbac150819903ca 0x35bc10f802105b6 0x25cc0ce82510036) (w 0x5e433886530cde 0x3ec0d286fd0a4a 0x13dc0be828912fa 0xe1a02ec035073a)))) (q (q (q (w 0x173472884030dd2 0x314c6758565006e 0x84413481550542 0xe7402d8097005a) (w 0x9ec0e18215006a 0xfa402e89670522 0x14940bc86710ca6 0x25f407d81a50dfa)) (q (w 0x87c27b817d0512 0x157a0eec01b1ade 0x7740f783b906ce 0x9ec0e1821103ca) (w 0xfa402e89670522 0x6c6b7821f0ae6 0x19c4329866f0e2e 0x69437e852502f2))) (q (q (w 0x5f4144897d01f6 0x29e202ec03509ee 0x9ec0d7822d003e 0xa441b58363065a) (w 0x3844b383b9006e 0x9442408bf703de 0x2844cc86710ca6 0x5e433989210752)) (q (w 0x64c508841b0a4a 0x168c1df897b0612 0x6c6b7821f00ba 0x25f407d81a50dfa) (w 0x13dc0be80350512 0x16c37c81fa8327 0x9ec67581c3006e 0x66416d89670522))))) (q (q (q (q (w 0x194c0f281930542 0x266429281790ce2 0x168c1df897b0642 0x6c6b7821f00ba) (w 0x25f407d81a50dfa 0x13dc0be80350512 0x1742d080a1022a 0x35bc10f897d09ee)) (q (w 0x28a401b40358036 0xd40d184d680b7 0x6c6b7821f12fa 0x186421984de806b) (w 0xc0413680351a9e 0x28654b803680bb 0x9da08ac3850609 0x6c10f81938042))) (q (q (w 0x9ec14886be8333 0x3b40bc86710ca6 0x150c1ca82a70296 0xd40be81990be2) (w 0x1dc10881c3049a 0x9c400d821f0426 0x52c24683048297 0x52e00d821f006a)) (q (w 0x9340a582750229 0x52e01a801b043e 0x6660a586cd0609 0xbca0c9c1930035) (w 0x236401b41af8186 0x10b423784370456 0x9ec14882ff04fa 0x1dc0bc86710ca6)))) (q (q (q (w 0x3ec0e1817d0426 0xd40a581990442 0x101a0eec01b0422 0x145c0ee84510552) (w 0xdc112893f0a3a 0x10b423784370456 0x9ec14882ff04fa 0x1dc0bc86710ca6)) (q (w 0x3ec0e1817d0426 0xd42f882110442 0x52c0cc801b0326 0x31c430d41dd8042) (w 0x194c13d829103ba 0x70c03b81790ce2 0x64c2f882110426 0x6c0cc817d01f6))) (q (q (w 0x52c1108d8b006a 0x19fc30784368327 0x3ec0ccc19d0186 0x31141808037130a) (w 0xd401086950d46 0x235436682211b16 0x6a0eec01b0296 0x8468282210332)) (q (w 0xd46c5847b130a 0x4ac0e441998296 0xbc41758069086e 0x8840cc830105b6) (w 0x11ec68288d50d9a 0x8401a814b1b16 0x72638680368333 0x10b46c584710332)))))))) (q (q (q (q (q (q (q (w 0x70c0ee85170296 0x8820eec0350be2 0x10da128c14b0c1e 0x67433f825114ce) (w 0x3114180898501f6 0x186456180371732 0x362c0e181dd1a9e 0x52c46a86cd0442)) (q (w 0xc020eec0350be2 0x362c01082eb0186 0x6c0a588d50d9a 0x53c20f4289806a) (w 0x4c051809f0086 0x192c0dd86810396 0x27844bb885305be 0x864119812b06ba))) (q (q (w 0x1dc28588d5049e 0xa2421b81dd042e 0x26140c28221006e 0x6c0c9821d0382) (w 0x362a009c1ab0296 0x52c46a86cd0a6a 0x9f40ed80128087 0x194c332822b1292)) (q (w 0x311433986630ce2 0x19bc35089e105b6 0x77410b80771bae 0x64c10e81c10302) (w 0x10c034812b0442 0x362c01b8289086e 0x3ec00d80350296 0xc02009c14b0442)))) (q (q (q (w 0x17c42f286cd1986 0x4c46a80351b16 0x79c152409f8296 0xbe43958747035a) (w 0x283421b809f05b6 0x112c37c840307c2 0x19c4579893f0642 0x27dc72b898501f6)) (q (w 0x17946a78d6908a2 0x77410b80770026 0x8846c580350be2 0x60446a842d0466) (w 0x8740e0804300d2 0x4e0a5801b0326 0xd4351830b1a9d 0x4c0a588d51b16))) (q (q (w 0x375c0958d56813f 0xbac14f843700ee 0x60446a822105b6 0x8740e0804300d2) (w 0x64c04f80370332 0xa12051c14b0036 0x136c21b835d016e 0x28c18084350186)) (q (w 0x11dc23d870b130a 0x362c01a802108a2 0x1a40c086cd0442 0x64c10e81c10086) (w 0xdc009814b0036 0x33dc73340a3813e 0x3ec4c284e90456 0x299c62283e1086e))))) (q (q (q (q (w 0x18742e8826d175e 0x1b341108d8b006a 0xa34021806911aa 0x27c4e580370296) (w 0x227a05bc0a30026 0x1cf421084e90ada 0x1cc44f082df0ca2 0x19bc0d581c50d42)) (q (w 0x399c095825106ba 0x8cc01a85fd0456 0x10c03488d5049e 0x27c4e58037051a) (w 0x2dc38583130b0e 0x88407d89850026 0x30c21b40438296 0x31141808043029f))) (q (q (w 0x1b346c580350042 0x1392021c14b0036 0xd4c02182f90372 0x4c04f80a3016e) (w 0x52c6c581930d9a 0x18cc6e14013806a 0x362c01a84df138e 0x10e00986cd085a)) (q (w 0x353c21b8497006d 0x88407680350872 0x67433f8985035e 0x10c04fc2f90346) (w 0x362c36680350042 0x8404f40438036 0x1b346c580350036 0x353c31986e0813f)))) (q (q (q (w 0x10c04f89c700ba 0x362c00980350d9a 0xa2c7334043885a 0x17600981e50456) (w 0x271c6a78037029e 0x67433f89850042 0x4c216858d01f6 0xd46c58043188a)) (q (w 0xd2021c2210036 0x6c10f824d022a 0x9d46a78226813f 0x28e01a8043013e) (w 0x195c5718c5f12d1 0x79411582c10d4a 0x5f400d821f0026 0x27c13a827101f6))) (q (q (w 0x96414e40b7806a 0x28c01b80b7816e 0x87c24682ff05b6 0x10c04f82750036) (w 0x9d412c4043806a 0x89a051c035013e 0x10ac24682ff0746 0x10c4d381df08fe)) (q (w 0x45601a85ef0b4e 0x52e034872b086d 0xc1416d819d0186 0x4c0f2801b05fe) (w 0x362c23d89850042 0x53e36680350086 0xa740958a4714d1 0xbfc17082db0146)))))) (q (q (q (q (q (w 0x9c4246819501f6 0x27c0ef811502fa 0x4c0f28035029e 0xbac0a540a38b4e) (w 0x4c0f282db05e2 0x10c6c5847b130a 0x134c0704115806a 0x1a8c38581150b1a)) (q (w 0x362c21689c708ee 0x4c01a801b043e 0x2da051c0a30086 0x9d424682ff05b6) (w 0x28c01b8035013e 0x174034409f829e 0x8840518037033a 0x362c23d8163130a))) (q (q (w 0x27c10f80350086 0x45418040438036 0x4c4e384370086 0x27c10f842d0d9a) (w 0x30c2c640438036 0x10b44e3804305d6 0x4c04f821f1b16 0x4e010801b006a)) (q (w 0x1dc48d403591fa 0x23e432b81770042 0x10e009850b000a 0x1ea4439841d0f11) (w 0x5f40bf81830302 0x2a4202ec7c91112 0x19c4168069806a 0x3240928043112a)))) (q (q (q (w 0x10e09e805d019e 0x49401082051059 0x398416940678026 0x19c4329827d044a) (w 0x15e0098056813f 0x5d2051ce6105ad 0x8441681c3013e 0x85a04fc0a3024a)) (q (w 0x10c04f8d810ad6 0x28a04fc0fb0146 0x17403340438086 0x1e22033cc9105de) (w 0x46c3d48185043a 0x1a44381802f004e 0x20b404f817d00ba 0x3244656825d04c2))) (q (q (w 0xb4c10d8b1b1112 0x10e02180a300ce 0x19e0098c111139 0x27e10e8e611931) (w 0x16ea051c1ef0145 0x39ec021830102fa 0x8400981ef0df2 0x111411e87d8816f)) (q (w 0x10c05180cf1112 0x22c01680b703de 0x33c64c8703041a 0x28c02c81250596) (w 0x25c1758006805b 0x28c02c80431112 0x27c0f7802d05a6 0x22c0438702805b))))) (q (q (q (q (w 0x2254213808c80b3 0x13bc2048e590fea 0x3ec41680e9006e 0x49409b864512aa) (w 0xeb43718321003a 0xf14490865701ce 0x23e454480b90796 0x221c428806714b6)) (q (w 0x4c44e83670fee 0x228c10f85b8810f 0x19c04383d102fa 0xb4431888900ee) (w 0x22e5b68036810f 0x8740be88890b71 0x1fd2046c0870f12 0x296c49083ad088e))) (q (q (w 0x27e009886306ce 0xe044aa849d1155 0x7409b8645013e 0x195c1d68177067e) (w 0x296c47c899d1242 0x1fdc443885100ce 0x2c4431889d06ce 0x1e2402c808d0026)) (q (w 0xb60168077010e 0x90414382a3138d 0x3ec077882d0f52 0x10c10780e71112) (w 0xb404880930e06 0x174177830280b3 0x1644e3899d02fa 0x222401680430416)))) (q (q (q (w 0x10fa016c01300ee 0x37c4008a6701a2 0x21e66f82e880b3 0x139424984490251) (w 0x139c0f285d7077e 0x24842ba8dc50c4a 0x2360098a5b13ba 0x2bdc55d85990425)) (q (w 0xc5418c81f113a6 0x98c11f896d037a 0x14742788c6908ce 0x2c32048c6331ad6) (w 0x27e2788c690e4e 0x34c051c6331bbd 0x61c0a640b189e2 0x2ad205bc17d1bda))) (q (q (w 0x23c25b40c3843a 0x34440ac40c98036 0x1860308c62819f 0x256206fc1d10035) (w 0x3860108633082e 0x1c6038807f0b6d 0x28e2688d8f0145 0x3a625a86331ce1)) (q (w 0x119c3fe852319e1 0xdc25a87dd022b 0x452051c0130146 0x23e208ac013096a) (w 0x148c452411b8026 0x23ba0a5c0131132 0x4c4ce414d8026 0x28e15780a2829f))))))) (q (q (q (q (q (q (w 0x134405184d51681 0x5346e341638c66 0xc14180821904da 0x14c430c84d5077e) (w 0x18cc26880a30c36 0xe5c02a40a382c6 0x58e133826502d2 0x12d40df811510b1)) (q (w 0x25b20c9ca1102d3 0x2d6c0c980371d12 0x14244b641938c66 0x3a4a0ccc6330a06) (w 0xbc40d7cd051ca6 0x842688301023a 0x8fc2e480c7019a 0x28c2f580e10c66))) (q (q (w 0x6ba063c01309aa 0x133406382ad02c6 0x31e00984d50042 0x28c063819919e5) (w 0x394c543817a818f 0x152c34e85bb00fe 0xb6c65482f104d6 0x135426884b50602)) (q (w 0x195c01b8193007e 0x4c063802111f2 0x3414729870e81c3 0x47601082ad02c6) (w 0x9ec06780791031 0x14b41908d8280f3 0x12d431980790386 0x195c49c893f0ca6)))) (q (q (q (w 0x2dc2067c01311f2 0x3ec417840b197e 0x3841488c29019e 0xdc0c984e71396) (w 0x4c0518021018e 0x3ec0ac8d06819f 0x31ec071806481c3 0xa4408e80790386)) (q (w 0x5a401f84cd0c66 0x24e432980c7006e 0x33c1c680e10cae 0x24a426a8193135e) (w 0xefc01080a311f2 0x322a03cc013096a 0x14c474b8c7f0a46 0x1e418282190b2a))) (q (q (w 0x1c8c067838d0296 0xefc25a863311a6 0x64c4d7803f0146 0x4c063803709aa) (w 0x16ec5718db280f3 0x31e00988f90cae 0x30c400d821f0ba9 0x135425a8079063a)) (q (w 0x33e046803680f3 0x4c26a84d10a46 0x7bc5f98b1481c7 0x4043c280e30f06) (w 0x1e426a80770036 0x1e2c3bf84b50ef2 0x277c22a844a823b 0xcac24481638266))))) (q (q (q (q (w 0xeac1d48e2d0646 0x23e449f8929023a 0x28c3c483bf1272 0x1dbc25a87790efa) (w 0x476009877501f6 0x2c6c2cd806112c9 0x133425a80591002 0x284423381ef09a2)) (q (w 0x16625a8c6900f2 0x6a030c0131245 0x26bc745405980b2 0x11544ef407980f2) (w 0x1641af80788327 0xefc08e807f181e 0x279c0b140598026 0xda41b0817b10f6))) (q (q (w 0x2f7c29e83230656 0x27741d583a901c2 0x296c49f86571252 0x164033893911f2) (w 0x1fc05183bf096a 0x48a02cc013023a 0x16602c803f09aa 0x2543e240678042)) (q (w 0x19343d885c280f3 0x79431284ed0e0a 0x6c404080830e12 0x19204ac013061e) (w 0xfc1df84b507ba 0x386009806707fa 0xf7444882451131 0x12d404a82190b26)))) (q (q (q (w 0x24fc4698723077e 0x38437786571272 0x19c1fe803f11f2 0x23444840958026) (w 0x13441df8245112e 0x19c1fe803f09aa 0x322c44c408d8026 0xe342b98094823b)) (q (w 0x3a5c046811d012b 0x28c25a86330a62 0x58e2d3806707fa 0x2562d384b50129) (w 0xca44f88d7d0a25 0x22644478939029a 0xefc046809500ca 0x58c03383fd007e))) (q (q (w 0x153c74b40658026 0x12d43198065012b 0x19c1fe83fb0146 0xff425a83dc80cb) (w 0x3174447416380ce 0xd9c39d41af823a 0x35f40a641b98026 0x3840dc811d035e)) (q (w 0x24e44f880a3077e 0x58c0a58a5b13ba 0x19c1fe803f006e 0x79404a811d8026) (w 0xff405184b50c66 0x2520d7c06707f6 0xfec05184b50c66 0x322a04ac06707fa)))))) (q (q (q (q (q (w 0x8642c9814d0aaa 0x254070811d0e12 0x1c8c0b1814b035e 0xefc032803711a6) (w 0x19c1fe803f0146 0x174c5b840658026 0x33ca04ac0130816 0x2bb4148830104be)) (q (w 0x28a41128021104e 0x21f41fb8095006e 0x1354319889d113e 0x194c03280670146) (w 0xda070c0131272 0x23444a8897012a 0x18cc1228c291d2e 0xfc05183bf096a))) (q (q (w 0x384032806707fa 0x1242032c01302c6 0x170a046c13706d2 0x80c03640e18266) (w 0x18bc1c58593025a 0x197c250857d091e 0x20432786490d72 0x21dc07089df0752)) (q (w 0xdc27888910fce 0x24fc32b89290dde 0x23e404a87230e9e 0xc2427388d31272) (w 0x4c19583230652 0x193c12b848a80db 0x1bbc070808d13be 0x24e447c893f0cae)))) (q (q (q (w 0x225427880370816 0xcac03688870fee 0x4c18483290646 0x23616d8d1e80db) (w 0x19c4208139058a 0x2b4441c411d8146 0x234033414b907a 0xdc278814b1536)) (q (w 0x27c432c811d012a 0x259427389390c62 0x6c4d7856f03ca 0x106c03683a706be) (w 0xfc032850307ee 0x28c033809907fa 0x20ba036c013077e 0x139c4218dc90042))) (q (q (w 0x23603284f1006e 0x3ec570860304f5 0x13c296882f0386 0x2341a581ef1852) (w 0x102c5b885b5044a 0x139c31984f1006e 0x6c45587330ca6 0x24a449c893f00da)) (q (w 0x19425a80a311f2 0x13e009806707fa 0x31fc44b8c6d0a1d 0x139c03688a5009e) (w 0x23e4494893913e2 0x28c03383fd00ca 0x542027c013096a 0x117c4ef406d8522))))) (q (q (q (q (w 0xce41d38a250022 0x14b2046c0130642 0x34440e1808d0a9e 0x1bbc070801b00da) (w 0x194c49f86571252 0x23e444e87eb10f6 0x18cc07188271272 0x140c1fb841b07f6)) (q (w 0x28c03383fd007e 0x13c07284b5077e 0x1b6010801300ca 0xea40708579170d) (w 0x2774191832b0ab6 0x24fc32b89290dde 0x23e452d80d706ce 0x1fbc43f88991272))) (q (q (w 0x106c273806d109a 0xfc032850307ee 0x13c1df806707fa 0x2042bb406d8026) (w 0xcac5ef80e10ab6 0x24a437789dd0646 0x296c06b893f0cae 0x227c619893911f2)) (q (w 0x222c3fd8853114a 0x106c273804f00da 0xfc032850307ee 0x4c1df806707fa) (w 0x1962788342809f 0xda033c5f7006d 0x8f401b406d8bde 0x28e11f8036811b)))) (q (q (q (w 0xda06bc5e5006d 0x171401b40e38b8e 0x52e2e48036823b 0xda0a6c4f1006d) (w 0x169c2774163920e 0x6e62d3824a835f 0x13120e0c0130991 0x4c30541d18026)) (q (w 0x77e009860483bb 0xda0f3c0130c0d 0x169c20c41f18826 0x836009858e840b) (w 0x18ba110c0130c51 0x4c2c842278026 0x8f6009862a8467 0x18b211fc0130985))) (q (q (w 0x17d401b42418026 0x9462d385fa8497 0xda12bc5e3006d 0x4c2ca4247848e) (w 0x9862d389ca84b3 0x28f2138c5a71425 0x29fc01b42758026 0xa1e00988fa850b)) (q (w 0x24b2144c01306e5 0x4c512428b8026 0xa765b18036851b 0x1d9214fca65006d) (w 0x4c46942a18026 0xa960098a388547 0x24e2153c0130c61 0x4c1ed42a98026))))))))) (q (q (q (q (q (q (q (q (w 0xb2e0098a5a8557 0xda16fc0130fe9 0x4c54242e18ece 0xc2e0098afa85d3) (w 0xda117c013045d 0x25b401b430f96ca 0x76600981d88647 0x1b82196c815006d)) (q (w 0x4c46e43318b4e 0xd4e55280368697 0x2ac2083c107006d 0x169c36e435d8b4e) (w 0xd8e600803686c3 0x2e8a1b5c01311c9 0x292401b43738026 0xe2e2d38be6870f))) (q (q (w 0xda1c6cb03006d 0x4c36d439195de 0xe5e0098b8e872b 0x32d21d1c5a71945) (w 0x169c65243ad8b4e 0xee65068036876b 0x2a021e5cae9006d 0x4c2ab43db8026)) (q (w 0xf866a2803687bb 0x35ca1f4c75d006d 0x4c51543fb8026 0x102600984fc880f) (w 0xe0a209c0131459 0x4c59643838026 0x106600986c8882b 0x1ac220dc0131191)))) (q (q (q (w 0x169c5a3441d8026 0x10866e68036883f 0x222213c0131b6d 0x169c02340898026) (w 0x10b60098904808f 0x1d22219c0131011 0x4c58244358026 0x10e60098aae886f)) (q (w 0xda1e7c013079d 0x169c5c5443f9c42 0x111e0098758888b 0x6d601b80130369) (w 0x2792224c5bd006d 0x4c1e9447f8b4e 0x12060098b0a87a7 0x39ea246cddf006d))) (q (q (w 0x353c01b44978b4e 0x34e06980368987 0xa0a062c0c5006d 0x4c20842838026) (w 0x13160098aa28823 0xda264c0130a45 0x4c31244cd8d46 0xf8e1f1803689a3)) (q (w 0x2c4a0c6c0130319 0x4c12244d38026 0x75600981d4848b 0x2a8226ac0131c59) (w 0x4c33344d78026 0x2a600980a889b7 0xda094c129006d 0x169c5c640cb8196))))) (q (q (q (q (w 0x68600981a089df 0xda02fc01300bd 0x4c37d44f192ba 0x13f62ee803689ef) (w 0xda289c0130b75 0x4c2f043438686 0x148e0098ad48a3b 0xda035c01300d5)) (q (w 0x4c0e641f383e6 0x132e00984ca839b 0xda089c0130225 0x4c32e45258a52) (w 0xd361a680368a53 0xda296c6ff006d 0x1c7401b45358e22 0x11b6009846c8a7b))) (q (q (w 0x1402161c0130585 0x4c13745018b4e 0x15362d386a884df 0x202a235c01308d5) (w 0x90c01b45558026 0x2e600980b88487 0x49a05fc0bf006d 0x21c01b40138026)) (q (w 0x49e1588036810f 0xda048c091006d 0x2c401b409f813e 0x6660cc80368163) (w 0x139201bc065006d 0x1afa02cc4df00b2 0x126c4394065843e 0x155e151874e8563)))) (q (q (q (w 0x15962528e850235 0x129417183dd0589 0x1744120412f825e 0xb2c2748a9e85c7) (w 0x15ae42d885d07bb 0x20c22bbc2a30e45 0x15f641e88330dae 0x8f22c2c1830f85)) (q (w 0x259c2d082db0ae6 0x34141744573843e 0x16360d18d048b0f 0x10922c7c47b1a09) (w 0x11442c8c11b1566 0x207c0c186ca8b27 0x163c41787b308a2 0x1294353458f8b26))) (q (q (w 0xb941738c7c8b2b 0x1f4441080ef0b2a 0x77c0f1874f0f66 0x27e465e82a30e82) (w 0x1144417858f105a 0x114408d8ab3084a 0x674546830083c7 0x78c22889f90522)) (q (w 0x163e682859085cb 0xb94416859588f6 0x11442c742e588a2 0xb96172882e8b1f) (w 0x5da0f1c6c303c5 0x45c322813715ae 0x3e40b28275067e 0x1bbc32b859101ea)))))) (q (q (q (q (q (w 0x2f8c2c041658236 0x11f40f1882d02ca 0x208408d8ab30dde 0x207c228881b0fa2) (w 0x10743ca41e385ca 0x78e0f1858e8b03 0x207a2c7c0b30ffd 0x1ffa2cbc7b30306)) (q (w 0x1ecc0c0877502a2 0x5fc3ca8acb0b2e 0x10ec1ac45978f66 0x288c2ef43598632) (w 0x52a2cdc5970877 0xbc42c745a1844a 0x1e542ef81850eea 0x2ca2c7c5970b36))) (q (q (w 0x35022cbc7ff151a 0x34140a7459b8336 0x163c68284388b4f 0x15e68280568b6f) (w 0x8d419087e91365 0x2acc03b87ff089a 0x163c08d8591029e 0x16e610388c6889b)) (q (w 0x163c17487ff024a 0x34142db8819089a 0x169a226c4b5184e 0x16de3ba807f0b1e) (w 0x11342ddc81d0b2e 0x12bc25481028b7b 0xb942cb80590eea 0x28241b944a99052)))) (q (q (q (w 0x2dbc02c43739052 0xdcc40e803f0b87 0x14cc39188230132 0xa8c3a08d550522) (w 0x165c3ba40999052 0x12a44168cbd0132 0x20a41c7892905ca 0x266417819d104a)) (q (w 0x2b41b9c1590b4d 0x2fd440c44a98b1e 0x1fc683842d0b4f 0xe622e2c58f073a) (w 0x163c2e2881d00ae 0x2a6202bc11b1252 0x1bbc54c45c586be 0x169c41345c78236))) (q (q (w 0x20740ac8367085a 0x115c2df45a78b1e 0xe741cc8b7500ee 0x15c2e3837d0b4e) (w 0x46c37787ff0b8a 0x12e42c7881b1042 0x1e543ba858904c2 0x124c3e684cf067a)) (q (w 0xb9441181970952 0x122a02bc0990b2e 0x76407c882d0326 0x1bbc37580e10816) (w 0x46c31986571566 0x1f340a7833d124e 0x16440e81590926 0x2642cb8057123a))))) (q (q (q (q (w 0x208c3e88821104a 0x25202bc2e50b1e 0x1534383882d09d6 0x34142648771032e) (w 0x1f44319804f105e 0x15c28588231036 0x1dd43718137165e 0x163c08d86570b2e)) (q (w 0x2643368d048133 0x165c3ba8159165e 0x195c40e858f1046 0x95400040998236) (w 0x1c1427585af0b6a 0x4dc00e84890f62 0x10b45ef83a9016a 0x56459786e3015e))) (q (q (w 0x163c40d87d10eea 0x46c4948657103a 0x1dd41e882a90e66 0x2644148597103a) (w 0x1132000c0570a16 0xb9426f819715f2 0xfac3e684b500ae 0x113204cc8230002)) (q (w 0x138c3f681970046 0x12d402b82e51046 0x170a000c0010132 0x12d40ce8d670dbe) (w 0x15e2cb88230047 0x15c04cc1590859 0x15e2cb88190b1e 0x165c0ac858f018d)))) (q (q (q (w 0x94c68d85c2815f 0x208c2cb844d032e 0x2bc02b80c7896a 0x208c103843e80af) (w 0x144c092800100ae 0x163c02c847b018e 0x100c14240af8b2e 0x209c24f82df01ca)) (q (w 0x201c22a86b88327 0x3e449f81370c9e 0xaa428983c5016a 0x2d60308329029e) (w 0x1514062814d1189 0x20b40c980b5104a 0x163c40d87d11042 0x284419e84930eea))) (q (q (w 0x56440e86331046 0x2d409385de816b 0x15c2cb866d123a 0x1f3423c84af0002) (w 0x15a05ac823015e 0xd7c1a941278d86 0x24844128d070752 0x5641e882cb00c2)) (q (w 0x20a409380c7103a 0x1dd405784b1016a 0x16f4030c0010b2e 0x2d648088c4815f) (w 0x163c4118d6106e5 0xd7c0a6834c824f 0x209c73783a9104a 0xf4433980711242))))))) (q (q (q (q (q (q (w 0x34140818b2f00fe 0x2bc093805908e2 0x165c3ba858f1052 0x16603087950002) (w 0x1a7c25a8159029d 0x177a038c58f1046 0x11dc2a4861501ae 0x1b468280710f9a)) (q (w 0x18400088230b2e 0x16603085bd00b2 0x207402c81970b6d 0x16ea030c597018e) (w 0x1b44b78059032e 0x10fa02cc00100c2 0xac43e4406185da 0x21a40c187be80e3))) (q (q (w 0x31e68e801a815f 0x3e3f08189001d 0x1dfa081c45b0d9d 0x49e434879f0322) (w 0x63e6f8818f1c71 0x16020c8c5d10b41 0xb9440f882308ea 0x81e1a383268327)) (q (w 0x11f2142c40b0f9d 0x64c49f882d02ca 0x1f4441084510552 0xb9440f858f1036) (w 0x25540d4843082cb 0x4e419f801d01ea 0x11f42c8842d092a 0xaac1a5893f12e6)))) (q (q (q (w 0x208422882750552 0x207c2c7881b0fa2 0x20640b2837b05ca 0x3c42c8401d83c6) (w 0x20cc0788cea82cb 0x2c9c2454193903e 0x78e5e984808353 0x46a158c15710e5)) (q (w 0x97417f42df89ea 0xc542a3827085cb 0xc04136893684e3 0xd362528676864f) (w 0x21f21b9c55713d9 0x140c42c8abb048a 0x20da1bdc5070636 0x8941158125149e))) (q (q (w 0x208c24982870902 0xc7418d84b30042 0x5f417b851c86fb 0x33ac1be883709be) (w 0x1a6c159879f01e2 0x17cc4118633054e 0x1424282861d0522 0x5943cf437d80da)) (q (w 0x208c1be845108f6 0x20da0b2c06d0be6 0x120429489c30576 0xaa416d87330816) (w 0x59444483b519c2 0xaee24981bf0ffa 0x220459b82931aa9 0x138c1df837b066a))))) (q (q (q (q (w 0x115422f879f032e 0x21243f1845108c6 0xdf60b288890c66 0x148c1488a510f3d) (w 0x3ec6a5837d054a 0x222418e831b0966 0x208c1258c8d02ca 0xa9c34d82bb00ce)) (q (w 0x88416d82a9117e 0x6fc3fe82ab12a2 0x297c44042218926 0xc0c1df820d0637) (w 0x195431981a309c6 0x114423185ff0f3e 0xb6c16581651112 0x1b3c18d437d8c46))) (q (q (w 0x222418083030522 0xc6e0df8c8d02ca 0x2ffc14c86cf1101 0xc6c0d184d90f3e) (w 0x222416d822106fa 0x92c64687fd02ca 0xaec0338823037e 0x2cdc383884a8443)) (q (w 0x1e4c0c5857f1a52 0x2b2444086cf0aea 0x323442487e309f2 0x19c41181bf0496) (w 0x176c11382a913e2 0x254424982410bb2 0xc6e0b288890556 0x21243f1818b09fd)))) (q (q (q (w 0xdf4564888086fb 0x89c120831b08be 0xaac4f889510442 0x1ff40b288890552) (w 0x6fc1258c8d0926 0x19e15d80671046 0x2c1c22884290f7d 0x102c265879f15c2)) (q (w 0x8860b288890c66 0x24fc1da80670ffa 0x6fc15589730552 0x305426f42bb82ca) (w 0x191a18dc45108c6 0x355422a845f0526 0x21243f184f911d2 0xaac4a888bf0a66))) (q (q (w 0x27c40c582cb0caa 0x18cc18d418b8552 0x17a218dc1651112 0x1e7c0d184e1077e) (w 0x18cc18d86cf0532 0xa8c0b288890a66 0x6fc15d824b191a 0x8441142bb80ce)) (q (w 0xdec64642bb8576 0x167c1df81bf0bf2 0x220419a85070a0a 0x1c54690431b8576) (w 0x14142cf83bf037e 0xb2c49088590a0e 0x92c1da822086f7 0x24fc4b9837b10f2)))))) (q (q (q (q (q (w 0x1ff40b282a90556 0x167c1fe8067037e 0x220419a85070a0a 0x19e18d88230576) (w 0xf720b2c12b084d 0xd7c52142218aea 0x19c43485030502 0x21a2140c1bf0ffa)) (q (w 0x6fc3fe80670e96 0xf343a188588577 0x21f42748a4b06be 0x18cc18b88810502) (w 0x32343fe806710d2 0xefc0df82ab0e2e 0xaec1df8bff0503 0x1cfa15dc06d0be2))) (q (q (w 0xaec0df87fd0ea2 0x6a15dc06710d2 0x129c3c988810ae6 0x77c16d86a7047a) (w 0x2544148829315fe 0xaa415582a5117e 0x17e41da88230ea2 0x21243f185050496)) (q (w 0x6fc3fe806710d2 0xc5e44482bb02fa 0x9341118e2b024d 0x49e15d806710d2) (w 0x2bfc59b82db044d 0x25442ed85d9052e 0xaac0c5843507b2 0x21243f184990e5a)))) (q (q (q (w 0xaec0be87fd10d2 0x8441180670ea2 0x323409388810a66 0x49e44481bf062e) (w 0x12ac6f28281047d 0x19c43487bf031e 0x1bd42f882bb0ffa 0x11440df806d0546)) (q (w 0x141409382b30c3a 0x2ec443e418b8a12 0x8ac16081e50ada 0xb6c0c586c3106e) (w 0x141c28182b30602 0x17c464682bb02fa 0xa9c32c85f31046 0x49c03682a90e66))) (q (q (w 0x11742c8418b837e 0x208c0c5879f01e2 0x21a4093806d0be6 0x49e31a806780ce) (w 0xc8c03381690c69 0x19c18e85090a06 0x19c5c884f082d3 0x62e41182a90ca6)) (q (w 0x6fc2788d651329 0x345c3a8418f80ce 0x5a403381bf08a2 0x2b44444416984ea) (w 0x12e401e80ae847f 0x6fc3fe849902d2 0xf40c4877e807b 0x6fc3fe849902d2))))) (q (q (q (q (w 0x19c15989a2807b 0x2be25c80671892 0x20dc411822b0585 0xf40c780af0746) (w 0x12d4093403d8042 0x1c52057c03d10d2 0x19c5fc4127834a 0x11441464169815e)) (q (w 0x37c40d284e3031f 0x208c56488811cde 0x323469083bf0652 0x248442c81bf02d2) (w 0x8401e88690596 0x4540cc424d815e 0x216401e8869063a 0x62a0ccc1bf015e))) (q (q (w 0xf443481510522 0x6fc38a801b0042 0x66412680af10b2 0x21a40df81268317) (w 0x9340578859007a 0x1c5442c41278332 0x66412681bf015e 0x16b403a823e849b)) (q (w 0xa34576844f08a2 0x9340a8829101f6 0x2b2444081270316 0x5a464683290332) (w 0xaa434d893f13e2 0x2bc42c801b054e 0x84411803d10d2 0xf60df831d00ce)))) (q (q (q (w 0x20cc45d81390945 0x1d62a582e880cf 0x6a057c1431155 0xf403041278a36) (w 0xef425a89b080c3 0x2f3c3db4143876e 0xf40108105019a 0x19c22d8940820b)) (q (w 0x89412480450e1e 0x51c039805b046e 0x360438d85690842 0x1d7c319801b0a4a) (w 0xde406e81050802 0x100c073814306be 0xa4018802f0006 0x2f3c47a80210212))) (q (q (w 0x10bc18c8315040a 0x300a014c0cd082e 0x424014801b043e 0x300a014c021019a) (w 0x424014801b043a 0x1e5a014c021019a 0x8ac609402f830e 0x1b143eb84e90552)) (q (w 0x29cc69540318e42 0x2dea022c3df13de 0xf45db4067807a 0x33601e831e80e7) (w 0x271a082c03d0289 0xf43574109807a 0x51601e829c8287 0x2a006c03d0019)))))))) (q (q (q (q (q (q (w 0xf4003400b807a 0x51e01e86c0800f 0x1f620b4c03d18a1 0xf41fb418b807a) (w 0x6fe01e8bd68333 0x2c52102c03d05a1 0xf45fb423f807a 0x93601e8c9c8493)) (q (w 0x482140c03d1b49 0xf421f4121807a 0xaee01e87cc853b 0xe12161c03d0919) (w 0xf40e442d1807a 0xc5e01e866c8393 0x442062c03d0189 0xf43004111807a))) (q (q (w 0x57e01e815e8637 0x96a18ec03d195d 0xf4372425b807a 0x59e01e8166863f) (w 0x205a19ac03d073d 0xf429e4379807a 0xdf601e846e86f7 0x1eda129c03d04a5)) (q (w 0xf425d4385807a 0xe7e01e84c08733 0x2c21d1c03d0d3d 0xf407440b1807a) (w 0x75e01e81d681d3 0x5ca043c03d010d 0xf406a4173807a 0xd6601e835881ab)))) (q (q (q (w 0x8a1dac03d0b35 0x39941804023807a 0xf161578cfc807b 0xbac26681651065) (w 0x1eec1198cfd0a62 0xc0401e821905b6 0x389c2bb83c5060a 0x5964378021103e)) (q (w 0x87403b8cb7029d 0x31ea1e2c211042e 0x8645ce886b0496 0x139c505887310de) (w 0x17b41e281e50aba 0x9ec0e188751c4e 0x22fc32987230e2e 0x3b415482a30556))) (q (q (w 0x21b440f82ad0f36 0xa440b288730042 0xf43dd43c599fa 0x1e6c0768e67007b) (w 0x8440f811b0cae 0x2e7403e823287a3 0xbf415c82191a72 0x174413684f70d56)) (q (w 0xb7439180e3071a 0x2a4203ec2a30e9e 0xc1449b821d046e 0x139c2ae82bf1b4e) (w 0x195c43387df00fa 0x21cc15587170236 0x389c1e8881f10ea 0x840b283c51066))))) (q (q (q (q (w 0x2e7203ec86d10de 0xc1443582b98432 0x1ebc01e42bf8496 0x196443a807d007b) (w 0xa8c39182bf054e 0xf144198e2710e6 0xf203ec86f02ca 0x21d4419807d044a)) (q (w 0xf61e282a70cb2 0x8242ae84e718f5 0x33f4435853503ca 0x21cc4378219173a) (w 0xafc01e830500fb 0xa8c3918e2710e6 0x5941e282ab0e2e 0x2ea01ec86d10de))) (q (q (w 0xf1443a803d1676 0x21b4437816510e6 0x87c5058cfc807b 0x87c168403d807a) (w 0xdf42a187f882cb 0x840b28967177e 0x1da20b2c21f007a 0x38a15fc165043e)) (q (w 0x145c03b83250456 0x38e108880d0426 0x4ac07181e50831 0x97c178826d0f76) (w 0x2efc1be8cfd1066 0xf40be881f10ea 0x259c16d8021043e 0x10443a40e3857e)))) (q (q (q (w 0x1cd40e1846c8083 0x2efc67e8c530a62 0xf417b81650042 0x10602080e3043e) (w 0xc7c03588570225 0x7945dd855f0022 0x176c2e98387177a 0x22fc38b8d550ba2)) (q (w 0x21d471382a90556 0x5f442382d110e6 0xadc436804110de 0xbec148802110d6) (w 0xdca035c03d05ee 0xb6c1768875135a 0x21b4020886f05fe 0x18cc3b040e380d6))) (q (q (w 0x1aac2e884d30c3a 0x8841af805316ae 0x14c429b810709e6 0x8cc1df867b10e6) (w 0x21d47138729173a 0x21ac07282b710ce 0x1c5c1518723049e 0x33f4436886f0556)) (q (w 0x38c10c821d05f2 0x14e020803d00d6 0x1eec0ca84870b0d 0x3f411481bb05ce) (w 0x1f7c1bf86bb0d0a 0x142c0be8867108e 0x8440f82a90ca6 0x157c0f2849680d7)))))) (q (w 0xd24211853f00d6 0x1b5405d89f903ce 0x1c5c15488bf0ba6 0xa4443780210556) (w 0x6b85fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1013409982253522998),(3,1474695),(5,1474699),(6,1474707),(7,8264798949741574537249),(9,1585320401054589005),(13,174),(14,119309226369078),(16,183),(17,9187491972435183640720),(18,109961297395849),(20,14161666199),(21,123155772538913),(22,1116995523670302840),(23,837753100084658209),(24,4746653355892999837050313785360439),(26,287),(27,1121525515335147634),(28,8892398125297652326598),(30,1053965469852368992),(31,131956496654414),(32,1085496168090558560),(33,9150517408498885935224),(34,37783101309056309732311057),(35,8855473049823051710520),(39,15101321425),(41,8634112177568218472544),(42,66498447197151379519078544),(43,1013412182954844214),(44,123707273224246),(45,1108009767442727026),(46,9150517401900540690465),(47,508963388043436046),(48,102814874550386),(49,8634076139426088837262),(50,9187586566722344648879),(51,12684861579),(52,3691249690),(53,21925100600958215472336328092968917546310065545312),(54,16712130674),(55,12766200854581995339868),(56,1117015863360159837),(57,12081037487),(58,102265050628118),(60,9150666010240803037212),(62,33618574431092687776247669574055016134053133639776),(66,193138594659002634868287946758),(67,9187586566722344910962),(68,20605488388512722794080815482061471776),(69,842266599142613106),(70,102816485367922),(72,337599158784320571013638536198917788319858),(74,68727597850722),(76,7600878292669313761312),(78,132506252148881),(79,74962256311735309267681394),(80,16711925874),(81,99517816004722),(82,114852565094406978030247963),(83,596754201993319784273983955086),(84,68725986779168),(86,1085491220020134095),(87,136354475245657),(88,1058472920991883378),(89,103365838348433),(90,609139043548598649766651846838),(91,136899399000097),(92,4966318099),(94,2028471242300489109506482273075206),(95,1108007018663657586),(96,8154433759264942268552),(97,1121492525221355665),(98,71032915311554042082484338),(99,12617777297),(100,123160268775567),(101,1107984476326420594),(102,14228750536),(103,4564094347367044905296932207681615),(105,1017936123883069554),(106,1013431975909359769),(107,136905640812658),(108,113262180548635),(109,128653330301021),(110,1058472919313989746),(111,15503515783),(112,1558433506752323603),(114,15705358563),(116,127008694329524),(117,100066027552795),(127,1085464276884332678),(128,16174669984),(129,544997684231807032),(130,123709286916303),(132,1474731),(136,123707608760473),(138,1013432523785396303),(139,14315123814493904764994),(140,4464621029226359218201),(141,428),(142,1108019663920054386),(144,12550832284),(145,1974432),(147,9113777068031323283598),(148,1099002568859426930),(151,114860719424487788259008541),(157,614088989948030818806362538136),(161,8671005666267071373512),(162,9150643533480191475826),(163,1112510618559701134),(164,8855491120852516995114),(165,1108019662846050418),(166,129208120270962),(167,2147663886),(168,123707407589521),(169,282270278373169389826809610246),(170,132503299317935),(171,136347495702621),(172,927841588460568591),(174,1117005966950203407),(175,136901748457647),(176,1117015862554853409),(177,842271545871089778),(179,9187586561774139834552),(180,1474739),(185,75264524615086170910752925),(197,12081062034),(198,30226724455986042302103581),(199,14563196983),(200,1108000964906729523),(201,767590531065842703451736703001),(204,123709286916241),(208,63779392602162),(212,57491139286464334366475779370234560518),(215,15705333875),(217,91819019944070),(218,1107954235460771869),(219,98416089710726),(220,819754100241612915),(221,14905419600110310195234),(222,99515601338502),(223,1085495068646342832),(224,1585320401054597152),(228,136904365998194),(229,1324114368224616454),(230,7600896327964785492000),(232,1585320401323098144),(233,74357461319984127709397126),(234,1585333595798208544),(235,72846082666535202197864605),(236,63228831531087),(238,1693419987324829752),(239,1693419988130267224),(240,113256207982670),(241,85769625280538),(244,19949416044135956002979846),(245,1819512526527094794),(248,117112149532786),(249,9002853380618127114354),(250,102266259726474),(251,8634112176470049112235),(252,13892706439),(253,128655344099466),(254,1053944579064422538),(258,6899879516919020281999),(259,1612345298024800329),(262,1657386792527921232),(269,7637758287067730985106),(272,4612203994514123972650),(275,1711436585126035516),(279,114860719424487788795879453),(280,11289668611578937106450),(281,1657386792527921200),(282,15503966322),(283,123157450194977),(284,129207784521915),(286,1711436585663037500),(287,12081029262),(288,1711436585662906428),(289,124257364795506),(290,58830784954447),(291,102816350888050),(292,103916399624367),(293,16577781874),(294,1013431972486389905),(296,1117028512710443123),(297,8302034753246746378393),(299,136905641074802),(300,1657386792259289136),(301,8744756606617729450126),(304,15436898419),(311,123314123386399516724035609),(312,9187586561223780016243),(313,13577366650333038387277),(314,53332488683552),(315,1035927981665935530),(316,2007219),(320,1004405533522993302),(321,517946396431958042),(322,103375185372156891211874376),(323,30790016974870),(324,3579064711049474424854),(325,3579082729849385910298),(326,5906153527),(327,126456051843095),(333,123155772473377),(334,103366643630194),(335,1058473471284658290),(336,45085278945350),(337,413),(338,66528238829624),(339,432),(340,420),(341,416),(344,136354475212893),(348,13577600841912312234087),(349,123709890822301),(350,13577366650333038239821),(353,16510255218),(355,1450129),(357,424),(360,136901614239919),(367,5503500310),(368,1108009767979884658),(369,1711502556964552764),(370,103366241181872),(372,2147696662),(387,101166882226237),(389,2147696665),(391,1062978720179503218),(392,562995037089275929),(395,1085491220153868441),(397,132506923262127),(398,1474727),(399,12416393351),(401,1108019663920070770),(403,1103484175636496540),(406,1108009767711449202),(408,75264709064509208478875763),(410,9187491980680044454033),(417,136904365744242),(421,53332220182560),(422,1558314198264684570),(424,1121531561172869304),(425,8855495628300301713522),(426,12618608887593540714578),(427,1035951069798907937),(428,8154420248466060157078),(429,57128423450335020332531856),(430,6899902034917157068915),(432,134705007009907),(433,9003029042994028437618),(437,517972787932479526),(439,34760528465062063891767346),(444,8302030243050049241230),(445,1058472920589369458),(446,103916399616161),(449,517249969260297448407461202620828797698114),(450,123709823770777),(452,13651707586425211207696),(453,648584874647511056),(455,28723617905),(456,8671014676764458287218),(457,1085491219147391136),(458,53332488618016),(459,3579082725447983906838),(460,1058472368820052110),(461,5756032738070379487248),(463,103366106898592),(465,9187564039927511089312),(470,1080930438875078768),(472,14027415695),(474,1013431976445845649),(476,1121511768487010418),(480,1108009767241400434),(481,53196979079923253616263190),(484,1044962122310926407),(485,74357276780479199505956978),(487,436899746691629073),(489,1585320400450592800),(493,43435675926542),(494,517973337956999210),(496,1108009765093654642),(497,1004418178309595250),(498,72846451601408981753872522),(500,1058472919582457970),(502,8892330556458291241158),(506,1558358731237777486),(508,1121494170394583091),(509,517972787932512298),(515,53332219977757),(516,206716307021912),(519,284756435243629658348332335110),(520,32439284269081),(521,53332219764758),(522,53331481591834),(524,32989308600346),(525,4243188036700492529686),(526,794649),(527,6936818044912748806259),(530,188024206589974),(531,517946946456313882),(534,3959685134),(536,190223229730842),(537,3579064712150798041117),(538,66527433523256),(539,126035128903324304725999698),(540,3959685142),(541,100066095472694),(542,11409866767),(546,851280397144834163),(547,6174687258),(548,136903359094898),(563,15772270772),(565,1393953121746632968303263586001536476629843974),(569,235859404849174),(574,188024206590022),(575,1117005965138223182),(576,7718273050),(587,6936818046562150465651),(598,846779545692635279),(609,136903694655602),(610,56630755057686),(611,12987016787981905428497),(612,68727195131983),(614,136904768397426),(616,59380809195562),(618,1745010702),(619,5906153494),(621,8486150840636548497424),(630,194621209395299),(631,6899902032168378056819),(638,9187586558474799693938),(639,2535600817311215543840439949131810),(640,24831221861),(646,1058470169864003740),(649,927841588460388378),(650,1612345298024783910),(657,544999332492271641),(660,846779542068420700),(662,102816485163122),(666,102816485294194),(669,113261778436111),(672,891425031574052344718489354278),(677,12483526683),(679,136355549880520),(681,648580475258642513),(682,1393961290849851779346119016398115351862632482),(684,131957167767739),(688,1053928084376207393),(689,2068998919981883390543564107759622),(690,563008782595235866),(693,70730646877534465519370282),(702,72543814246066556087255072),(706,1053928081825996833),(709,1085470326346080409),(710,123707273256983),(711,12214255649),(712,7718240278),(713,14563565590),(714,9187491977932741435480),(718,414376247842521110),(724,1022419930287661190),(728,1585335794821431328),(729,199018853261347),(732,71031291804394381372506166),(736,134702725243034),(751,12215287862),(755,8634076139976448901318),(757,136355885252768),(772,10737918009),(774,4612231017209721741341),(777,113810863341703),(799,7464521016090145353291259355865136),(800,1288129559455334414),(801,1540294301392166934),(802,14351864145614343323654),(806,14942159955973048975366),(807,15089733908562725388294),(809,3449143),(811,3514655),(812,3547451),(816,12483723322),(820,1558298802887548957),(828,4612203985714809143318),(829,1080987069696835665),(830,9150666052578712469664),(837,102815746990234),(838,3186995),(841,8892344075503913009312),(843,1121519463256268896),(845,3547447),(848,3416379),(854,3187015),(858,563013732679901276),(861,14942313105852063088706),(862,14228807835),(865,136901748301977),(869,563003285641101341),(872,103366643810474),(873,9187586568370605498539),(874,563016481593196636),(875,508960090113040416),(883,3383643),(885,9187586566721338155123),(886,8634112154473641828406),(887,3514715),(888,1040445325121503367),(889,1540287702913114167),(891,136901748498592),(901,131957033582792),(903,1288131758478589974),(906,98965710823439),(907,3416427),(908,8670969627573507973259),(911,114852565094406983399596124),(914,4706091024657837483500576341147825),(916,563012083009585200),(918,68727597703248),(919,103916332589212),(920,3416435),(921,3449203),(922,1085470876437438617),(924,104580717400733506196652058),(927,68725987016736),(929,8486502187386772472008),(930,113811265994887),(933,68725986951200),(937,1058448728716075162),(938,13208337187768711716887),(939,1288131758210908192),(941,5030631860934739883213973156462736),(944,8486502192334641946826),(945,8191349778607792300230),(948,1117025214444388528),(953,15052993577442018426946),(960,8707921670763091452043),(968,12080840728),(984,1823994135250690054),(1001,819735405792378934),(1005,123314603015258981840576578),(1006,13825900622),(1010,157234122457113),(1012,8486434621845811880075),(1016,1117015865373171770),(1024,102816485294234),(1025,123709823770769),(1026,13892722831),(1032,1035941726299537547),(1111,196819561537571),(1116,9150621011627119288416),(1120,1585329197751664657),(1121,123157785346075),(1122,9076843046387410452654),(1128,126456320278555),(1133,66526963794000),(1136,594245071879327059109264850984),(1137,3481959),(1144,3547423),(1151,157234122645536),(1152,1080993118353318063),(1156,8486322025257252348046),(1158,1288082823433101326),(1163,103914385932346),(1164,71032915207958055708082318),(1165,8486322025257252274310),(1166,1085491219751624864),(1167,3514721),(1172,3514703),(1175,262466865186225991416331493382),(1183,3449175),(1185,396355252263272470),(1190,1117015865104736310),(1192,3416445),(1194,14315123807345938333762),(1195,896312544523829383),(1203,132503769120943),(1205,124807925784691),(1207,16510623951),(1209,3416411),(1219,1080993112984207494),(1220,1085463728604979342),(1222,13208413754460270542886),(1225,123155772080155),(1237,129205166981262),(1238,15033663581),(1239,16108069073),(1241,8634076139426088599690),(1243,102816753819802),(1244,190229135458330),(1245,2028448957264014187361744988487686),(1255,67706118485021866007650355),(1256,129207784136843),(1262,3481963),(1263,247613398214211335395356065798),(1265,616568496471861390734070620314),(1267,30226207992195121533763590),(1269,1121531563520761913),(1272,3449191),(1276,563016481593032760),(1282,1085491219147604166),(1283,1085496717980852429),(1285,12148146336),(1290,1013431976446238880),(1291,9150598492535645274264),(1293,1013431976714641568),(1294,1013432526269022392),(1295,1058470171071824010),(1296,102816485212313),(1297,12147990681),(1303,157232310468633),(1314,157233854021661),(1317,13356005721448725102666),(1323,1558314197728223261),(1326,8892344075504718160017),(1327,1974449),(1335,1558314197057093658),(1336,101167217770653),(1339,13577312604388663763017),(1345,2028448958170856148560897942634506),(1349,190221686227003),(1350,103916063924278),(1352,157233854021658),(1353,102816686514329),(1364,12987052816778052313120),(1369,3514711),(1371,1288072925882269703),(1373,1062978719843991756),(1374,103366643761299),(1384,13208413754460270772294),(1387,1558308694733742091),(1388,157239759601690),(1392,188022394601527),(1393,157233854021646),(1395,927853687049093319),(1398,170428060852274),(1400,9076843046387410649288),(1402,9076838540037728886919),(1404,16711999710),(1407,12617777209),(1411,190223900885021),(1419,247613398214211335395356106770),(1422,235851150409750),(1424,15503966391),(1425,8670987639222433071242),(1431,1288072926284922897),(1444,1540287703315791951),(1449,1108012517093924999),(1455,203417436708962),(1460,1504253408134668358),(1465,123707676074137),(1468,222108463186019),(1472,128108541304966),(1473,1108012517094400166),(1481,932341891634348167),(1485,203417369329699),(1488,129207784546474),(1490,15772115115),(1494,12322934001327489499150),(1495,131957167767722),(1496,1666395091227172914),(1500,130305752514731),(1501,842269349062525062),(1503,132506856521904),(1507,9076838540037661704326),(1509,102816753819818),(1510,1042415336883305605417190965270),(1512,1080977166776803345),(1513,10469777501),(1516,1008908581582118970),(1522,13355960682153647923242),(1527,30226208005707572233650182),(1533,14832705692),(1534,1013431975439237276),(1540,12987016787981905813536),(1542,1085496168560730313),(1547,1558304301116940314),(1550,954879133305340103),(1551,72846451650961772264423600),(1554,1116994972370542650),(1555,1116992773347287094),(1556,136355549880529),(1559,136354475475033),(1561,128651182596171),(1563,1053925882802741337),(1568,8634076139426289926282),(1573,1103511113872875695),(1574,8855364996965891448886),(1575,12416393270),(1577,1053944579198673062),(1579,927825094242934862),(1581,13356005721448724906026),(1583,96768767614991),(1584,224308023345251),(1590,126457662636103),(1595,126456052449450),(1597,9150693078025170075814),(1606,15436513382),(1607,190221686292539),(1608,16644472952),(1609,79173159346191),(1611,1630361895557521450),(1612,1058449279075877039),(1613,8892272009660383592600),(1615,414376249654509590),(1620,1859764),(1632,914334090999971996),(1648,563016481593065532),(1649,1058470171071963274),(1650,1085495068646301872),(1652,511805451490984386646572033744089213370402),(1653,11437499272096421175318),(1654,124807120625834),(1656,15704948842),(1658,16174776504),(1662,15033860192),(1666,12215058455),(1669,86321931616272),(1670,102266795671575),(1672,170428060852262),(1678,103365838373009),(1680,1504258905759932430),(1683,846779546430816403),(1685,12987070839973862440977),(1694,1013428677307007121),(1699,1396207697397170198),(1700,544755279439176704205920641168),(1701,11437526317883373985814),(1705,14351864157160289263626),(1716,1121531563521876121),(1729,188024206442518),(1731,190223901155357),(1734,1049461873043996824),(1742,79171347521552),(1744,131951865233435),(1747,15234998425),(1750,10470252679),(1752,819708464401399840),(1753,102266795638811),(1762,13356005721448725102671),(1763,16107602032),(1765,128649974784093),(1769,190222692925451),(1770,837755299107913761),(1778,132503500431505),(1780,1008909682369298465),(1781,1035911485299933273),(1783,136351925075995),(1789,83571206004825),(1790,72846488427326089379152024),(1793,1080992567254687822),(1794,10552654602935479763064),(1799,104580717400719213216890962),(1811,1080992568462647392),(1813,84122303995937),(1817,837748700830187535),(1820,12080873500),(1822,837753100084912186),(1823,702645111263797276),(1833,85772108693537),(1849,1053925883809448025),(1854,15503646887),(1857,16174686353),(1863,1035927981263011974),(1864,8892398124748231852202)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf4035815f10e5 0x21d4029803d10da 0x33f2035c0411c4e 0x1ac54881250a5a) (w 0x46c32b803d02fa 0x1f2035c021103e 0x14c467e824b099a 0x1f643782190466)) (q (w 0xc8439286330a4d 0x12403d840f05be 0x6bc07d8a9115c6 0xefc1a383d700fa) (w 0x1ca43bd867b0a62 0x1ac10c821d0466 0xaac32b87230e2e 0x219c3ef811b0546))) (q (q (w 0xf40be8021103e 0x21d4029886d10de 0x10e2020c0411c4e 0x8440f805381f6) (w 0xf4020883302fa 0x10607d82de807b 0x1ae10f8a2300e5 0x1ee10f82d100c9)) (q (w 0x10203ec2491931 0x18d2020c30d0612 0x8440d40bb809e 0x37c06e40418082) (w 0xf84224809081c7 0x246125814d0796 0xdc02d8c1f013d 0x287c23382090146)))) (q (q (q (w 0x12d406280910012 0x92c0e98235009e 0x38c06e829f029a 0x59c0a240378042) (w 0x2e840668b8304fe 0x2d2048c14d0496 0x2441e58145010e 0xddc00483e1082e)) (q (w 0x92c0668333069e 0x5345d0837b07d2 0x112427e4091806e 0x534125809100b6) (w 0x6cc1ba8390813f 0x92c63d854f0066 0x2b457340a3829a 0xdec1f481f10146))) (q (q (w 0xb8418a80371742 0x27c0a6824b0122 0x24413c805a813f 0x27c0a6824b023a) (w 0xccc1b880cc80b7 0x92c1a182c28123 0x30740a2409f829a 0x2aec189809f813e)) (q (w 0xc3c01b814d0122 0x12d41d784dc8123 0xc6419682e11576 0x534125830f0122) (w 0x8545914091806e 0x2d4c01985990162 0x137419c83910006 0xd4c0568315006e))))) (q (q (q (q (w 0x16c04885670632 0x92c0a6832d05c2 0xda051c24b0176 0x7d204fc0a3013e) (w 0x23141f082430012 0x6fc191820904f2 0xc4c5c1834f06a6 0x159c01b814d0496)) (q (w 0xde051805b0122 0x12d412d820f0035 0x2442b38037013e 0x31ea02dc0a300b6) (w 0x281c02d824b0392 0x28c01b80cd013e 0x98c0844037829a 0x92c191800907c2))) (q (q (w 0x90c0e781fc8013 0xb3c164829c80b7 0x92c1f084170796 0x16e01b800900b6) (w 0x7ec06982470195 0xdc004823500b6 0x2bfc68840098496 0x16e02b82a70d36)) (q (w 0xc9c2f5861115e1 0x133c25a824b17f6 0x90403740918252 0x16c377895105b6) (w 0x39f4249811b0556 0x70c004808b0122 0x105c35e8005178e 0x133c25a824b05c2)))) (q (q (q (w 0x2601b81290ba2 0x4a41e0826301d1 0x5da004c24b0012 0x8fa02dc081026e) (w 0x24603b806f9002 0x27aa04fc2ef1a4d 0x68414385910ba2 0x1e6c07682e88147)) (q (w 0x1be0f7806e815b 0x2d613a84391065 0x9f4688804902a5 0x23c434d8a9115c6) (w 0x154c45240bb8082 0x1bd40e0873f04ea 0x38fc0e840c58546 0xba437a812d1326))) (q (q (w 0x36c440f40cb8546 0x37631982c2819b 0x20743cc83110f71 0x642b140e390ca) (w 0xb7c22c80490266 0x102c2c8814f05d2 0xd040ef40ed8082 0x77207ec5390a1e)) (q (w 0x2da44dd41078a66 0xf6c24584910092 0x102c22f845513be 0x14543f341138082) (w 0x70208ec1ab0362 0x67c061412988ba 0x16c6a981168187 0xd2c13a8657078e)))))) (q (q (q (q (q (w 0x2a0a0a2c0410236 0x98411c414d8082 0x1dc092806e82a7 0xbf20afcae31522) (w 0x13a444c4165858e 0x6561568dc682cf 0xaea0d0c63304e1 0x4120d9c25308f2)) (q (w 0x6fe27184df095e 0x5340c741b38366 0x124c24e84a109ca 0x65e0cb81b2831f) (w 0xffa0d9c0fb0b21 0xd4412b8199020a 0xacc6b484e3142a 0x4160d1806d08f6))) (q (q (w 0x193a0ccc0410c99 0x10435d41c18082 0x73e02089548393 0x1ec20e8c0410c89) (w 0x10427f41d38082 0x79e02081e883bb 0x354a0f4c04119d1 0x1041c141f18082)) (q (w 0x226020808883eb 0x1f6a0fdc0410ee5 0x1040c641fd8082 0x2160208084831b) (w 0x11aa108c04104dd 0x1042aa42298082 0x10602081168473 0xa1a08bcbbb0035)))) (q (q (q (w 0x2a320c8c2a50322 0x842c642438042 0x1962f88064848f 0x21a03dc5f100f5) (w 0x5cc1d140878496 0x6360c1818c82e7 0x1dd2125c5890c7d 0x94e414881f098e)) (q (w 0x229212bc0ef0989 0x8040f3425b8dae 0x79e1b38c970ab6 0xf9c2c1878107c9) (w 0x7b60f6801a8403 0xa1c08d85ab1639 0x97e14c80f10a46 0x6419f83810179))) (q (q (w 0x2a4409482750092 0xa8c37a8187121a 0x2acc078844b0cae 0xfb43a140bd8236) (w 0x534250848a8253 0x218c14c8798829b 0x9be505807284c7 0x9c61828a0b0569)) (q (w 0x6243c24279843e 0xa76249848084ff 0x120214fc4b51365 0x5bc0b68425097a) (w 0x116422989de854b 0x76420580e10542 0x1bbc55986570652 0xca41ed42a18236))))) (q (q (q (q (w 0xd040e88040856b 0x121c1d383a90032 0x9d215fc05b0266 0x73a16ec1cf08ca) (w 0x16c0f8814508ca 0x5da0a2c11b0cae 0x87471541f1806a 0xb840be826e85c3)) (q (w 0x61c3d442e18036 0x109c304828685cf 0x2cc00d42ef8456 0x9a412e814a8167) (w 0x1e603c87ca84bb 0xbde71c818319f9 0x3a17cc03d0035 0x6a007c0070016))) (q (q (w 0x80c11342fb86ba 0x83411981bb097e 0x176413981dd0392 0x236c310820c8377) (w 0xa4c0ef81bb07b2 0x25443918741052e 0x116c15582a3086a 0x7261788cf08377)) (q (w 0x5960e4817d02c9 0x5960b282ad19e1 0x5960b281870f45 0x16140b281890f05) (w 0x7260cc81ea82cb 0x2a440eec12500c1 0x227c2d8870111e2 0x3ec20987c302ca)))) (q (q (q (w 0x20ea0efc021104e 0xe3c0fa41eb8872 0x19bc32b839712a2 0x17443e18a45025a) (w 0xacc03686190d86 0x114c22d8459113a 0x77c44f8dcb08a2 0x209c07d816510f6)) (q (w 0x3ec0b281eb0042 0x1f0a036c021104e 0x116c096889d0d86 0x5946e5841b0b3a) (w 0x102c010882701f6 0x372c64f41df80da 0x1b420581df1076 0x8441380fb02ca))) (q (q (w 0x135a0efcc3700db 0x77c43d87eb017a 0x209c03687a301e2 0x4cc17440bd8042) (w 0x5c00c836a83bf 0x7d6115827c83d7 0x1b4a101cdfb0f35 0xb5416c82db05c6)) (q (w 0x4e40518e3d044a 0x1d3c01087951a0a 0x18cc24082a3024a 0x1e6c24c8c2f08a2) (w 0x278a106c40b0406 0xb0c113c633136e 0x341417480cb024a 0x18cc0548e3d0042))))))) (q (q (q (q (q (q (w 0x80c3cd849908a2 0x30bc05b8c2f041a 0x2dc3cd40cb8f36 0x83622e80ca8407) (w 0x46c32b87e50195 0x273c11381088467 0x20cc05681251326 0x18cc119840b0146)) (q (w 0x207c0788c2f08a2 0x28e10680cb0042 0x840c986f719f9 0x5f461782a70d36) (w 0x28c065845d021e 0x33f422884c28147 0x28e10680a3185e 0x309401088ff184d))) (q (q (w 0xfd2056c11b0cae 0x8468240cb80fe 0x63c24541938872 0x57407083a50336) (w 0x22ac43187f71c0a 0x46c3778ab30cae 0x190c2648b7882bb 0x1eac3cc81d3012a)) (q (w 0x640ae84630f1e 0xba46c180490882 0x846138d05029e 0xaac55987310a02) (w 0x28c25a804f0236 0x1f544ef814c812b 0x102c20880e105be 0x28bc02486ef1566)))) (q (q (q (w 0x53c041811b0cae 0x28bc38780d900ae 0x140408d8657096a 0x34143ab82ab0e62) (w 0x1184051811b0cae 0x186202bc02108ae 0x53631989b70b82 0x57625a81150fb9)) (q (w 0x15c1858125029a 0x15e051809508a2 0x49400d806f0f45 0xba4264879700ee) (w 0x1e643ca88ff029e 0x46c32b80570f56 0x28c25a80211a0a 0x1be19581a880af))) (q (q (w 0x1fdc6c1840b01c2 0x118c22b810d10c6 0xb6c2948c24812b 0x33842058c8f0ba6) (w 0x12d404a87a90f56 0x13c0be84e50926 0x1bbc559865708a2 0xaac39885010236)) (q (w 0x198204ac0570146 0xcc4157858f19d6 0x1a6c0be86330042 0x494240418f854e) (w 0xb541b086d28337 0x8940cd863305b2 0x63c010858f050e 0x13c0be84e50926))))) (q (q (q (q (w 0x43404a84510146 0x54a0c7c057021e 0x1e8c1af82bb0342 0x1324245878d0f2e) (w 0x1e642058b07191e 0x1bbc04a818f0f56 0x139424984b50236 0x28c027805702fa)) (q (w 0x15e4268405788a2 0x74444e81e5039e 0x6c041815f0122 0x53c32b8125026e) (w 0x309c08d82e903be 0x1fdc07780ad0042 0x115c455888710c6 0x28c25a846308c2))) (q (q (w 0x10e4719814e8123 0x54e06c82e8812b 0x210c41e80cf1075 0x33e22884cf0872) (w 0x33c272819d00e9 0x13c2288087006e 0x26240fe883c80eb 0x277c0e081c3074e)) (q (w 0x20c19487770176 0x4dc00d807700fe 0x1f5441a88391032 0xba40ef814f1252) (w 0x1d408d82a70872 0x1d425a815280eb 0x115c23080ef0042 0x1d604880a300ae)))) (q (q (q (w 0xba416181250299 0x54e07780cf8c66 0x1d20afc22507f1 0x15c228809102a6) (w 0x2a440ee878c80eb 0x195c0108c27148a 0x1d402b80ad0236 0x1d40c987968123)) (q (w 0x8468280ce80eb 0x15c228809100ea 0x100c03782de80eb 0x2acc377814b01c2) (w 0x46c2f582250cae 0x1f2461384af050e 0x218c3fb817f0042 0x15c25a8633110e))) (q (q (w 0x13c0be84e50926 0x43c08684510146 0x1be03a845708c6 0x114431984c30585) (w 0x2ada037c06f00ae 0x2a2c6478bef0886 0x303415d40918272 0x371452b87a50f1a)) (q (w 0xdc0048e7309ce 0x13c0be84e500ae 0x12d43cc87ab08a2 0xaac38b811b0dde) (w 0x2b6051806f00ea 0x180c18082db0481 0x17ac0a540cf8522 0x33c1438225017e)))))) (q (q (q (q (q (w 0x37ac19482df0806 0x846138d05015a 0x18cc3d482a30e9e 0x5f4272849300ae) (w 0x1eac228804f00ea 0x28c25a806f0f32 0x1e3419e82ba815b 0x15c31981b50122)) (q (w 0x1d40be84e50926 0x1e3c3ce8451009e 0x195c25a87990f56 0x28c037811b0dde) (w 0x139c6e287a48123 0xdc00480870f46 0x13c03a817d09ca 0x12d43cc87ab08a2))) (q (q (w 0xaac38b8057015a 0xb0a004c0a300de 0xca416f84030772 0x8468280090f42) (w 0x1e6405680910f2e 0x28c25a805700de 0x3bc21280098c66 0x21ca02bc11b1566)) (q (w 0x11cc0c8406f85ce 0x3c403ac6330236 0x1074439881f0532 0x21e01080570012) (w 0x1642048c29900e9 0x95c44a40a38012 0x9e400d40ad90c6 0x33e048858e817f)))) (q (q (q (w 0x67418082f101d1 0x43412e80e8821b 0x2acc702844b0806 0x3bc010811b0cae) (w 0x21c25a8633015a 0xba2056c0570012 0x15c048805901d6 0x846828009015a)) (q (w 0x8468280cf010e 0x21e0048057015a 0x2fbc0e08c61040d 0x2b611c89f88123) (w 0x33e3d580090e7d 0x28e0108d050145 0x49409680610f19 0x21c21c82e90f2e))) (q (q (w 0x1860108d050146 0xc0420183e30f21 0x1d4559829115c2 0x1e543d480090236) (w 0x1840be80870146 0x2d2030c0211a0a 0x2acc174844b090a 0x363430b40758236)) (q (w 0x4940a689b70856 0x18cc03a83b90616 0x18406b80ef0012 0x21e00c808480eb) (w 0xcfc14286ad0081 0x9d41a58ab308fa 0x1d416140b58236 0x287203ac0a30c66))))) (q (q (q (q (w 0x3ae26182af07c6 0x139c0af8d470a5d 0x3ac07440ef8c66 0xaa449f844b0806) (w 0x15c0108d050012 0x43e0308075021b 0xd5420180eb0585 0x15c31982a9127e)) (q (w 0x84087800900c2 0x21b203ac075096a 0x1a5c01540bd817a 0x1d40be8061016e) (w 0x150c26682c28057 0x43401540b78c66 0x27426d410d80c2 0x100c38582f101c6))) (q (q (w 0xabc07584770602 0x5f400484c3099a 0x18402b858f01e2 0x12d4010810d030a) (w 0x15c16180750056 0x33c3cd402b8c66 0xac03082030056 0x371405b87a480af)) (q (w 0x1c5c34d8ae101de 0xa9c3d183211566 0xdc146811b0556 0x341426287a10146) (w 0x1eac3cc80210f2a 0x1840158057096a 0x66434240098012 0x53411f402b8396)))) (q (q (q (w 0x10c44978176806f 0x46c3778657082a 0x36cc2dc864080af 0x154402b812502e2) (w 0x3e407a811b0cae 0x1dda030c0fb0fa2 0x1c42ce4075965e 0x1672038c125027a)) (q (w 0x27c3e48157025a 0x10c5dd8c9100e2 0x253422d80fb0816 0x2f3433840718036) (w 0x3ec115840b11fe 0x139c1b7409d929a 0x253404e822b0816 0x19c42738bcc813b))) (q (q (w 0x3ec20588ff06de 0x3ec0fa409f8456 0x2bc07d86788147 0x10426340af929a) (w 0x70205bc1d1010a 0x10540fd80f501f2 0xda05ac0b501da 0x5d40a7812500ee)) (q (w 0x3b201bc11b0cae 0x73a067c7e7051e 0x77c0e883fb06ca 0x102c6e981e503d6) (w 0x22743fb80fb15c6 0x1bbc32b894d0086 0xaac39885010236 0x3ae1ec834a81c7)))))))) (q (q (q (q (q (q (q (w 0xda077c0fb006d 0x18cc30a85310eaa 0xde22882a913e2 0x1bb401b85d116bd) (w 0x1cc400d80e301de 0x210a01bc4510556 0x1eca071c82f11fe 0x1392077c0591b0e)) (q (w 0xb7c228816b053a 0x46c559817d08fa 0x164c27240f18816 0x122c218849302d6) (w 0x5f44328c330816 0x8a2086c11b0dde 0x46c55986430656 0x102c5cd85910682))) (q (q (w 0x11fa087c2ab0e62 0x217415d84370dd6 0x122c099810f007e 0x13942498e0f0902) (w 0x102c078859108a2 0x46c377817d0c66 0x43415587310a02 0xd32027c04f096a)) (q (w 0x1643d940a5814a 0x25345e9828a81e3 0x436010840b103e 0xf0c087cbd90b39) (w 0x152c205810d01f6 0x1ac03d821f00fa 0x2b5c216407b8012 0x207c40c8db3016a)))) (q (q (q (w 0x1cc45cd811b0dde 0x230a03ec40b0556 0x1f407d8a9101da 0x195c39885011736) (w 0x1f6205811b0556 0x1b9c06186f504a5 0x126c2198669013a 0x102c25b839d0012)) (q (w 0x1eca04ec021103e 0x2440c809d0876 0x152c087409d8042 0x3b65118660816b) (w 0x27407d809f016a 0x102c25b839d0012 0xedc4d7856e813b 0xbac2568cc11232))) (q (q (w 0x24040f78da70242 0x154425b809d0012 0xc745e3407b80f6 0x18cc5118da7000e) (w 0x282c11f409d8012 0x3a04fc21d0192 0x2d611b800f801a 0x1ee03d817d013e)) (q (w 0x27e00481a30201 0x84505821d0a25 0x152c00481a3096a 0x1ec25a809d01d2) (w 0x43608880088193 0x1e243bb840b0c19 0x35a403c81810f16 0x282c5b9821d04da))))) (q (q (q (q (w 0x27c00481a30c66 0x43406480e9021f 0x1ee03d84b5013a 0x102c14580af0fe1) (w 0x841568065135a 0x1ac2a5807b007a 0x162c10f80730012 0x1f2032c009043e)) (q (w 0x12dc1ce850b0042 0x1c420380cc815f 0x1dd2038c02100f2 0x84414882f008a) (w 0x494228814c8193 0x32407d859d0836 0x67c036840b00e2 0xbac17f82191442))) (q (q (w 0x26b425b8009055a 0x42424b406d8242 0x1b45118a9305da 0x2bc036c0210012) (w 0x18cc25b8af500ca 0xb8403d803d035e 0x19603d8009007a 0x13a038ca910e71)) (q (w 0x152c39c807101f6 0x46c32b86ef021a 0x1ec03284b5013a 0x207a027c01b0042) (w 0x8417480fb03c6 0x18401840658a96 0x1c2ef840b0872 0x33f40058661001a)))) (q (q (q (w 0x12dc1ce80651446 0x2400d804f0042 0x2d410e826e8017 0x162a018c01b02fa) (w 0x186004801b043e 0x7541a28453006d 0xe74067839504ea 0x240415186f5007a)) (q (w 0x12dc030801b04c2 0x8402780310016 0x288c003806c806f 0x240401e8037135a) (w 0xc4005826100c2 0x2e004801b009e 0x1c3c03b8a23047d 0x38c07780fb15c6))) (q (q (w 0x8408d86570dde 0xde00d800b0012 0x2c0048a23021d 0x27c01f8115006e) (w 0x57201bc01b0016 0x240d180371442 0x6343d9400b8016 0x20843e8881f1032)) (q (w 0x152c17480fb006f 0x116c0548088809f 0x196054882e80c3 0x209441080891059) (w 0x1ee29981ba80db 0x840048a23009d 0xc400586330586 0x18cc51182c2809f)))))) (q (q (q (q (q (w 0x912044c00b0012 0x228c44a889d079a 0x29143e4409d90c6 0xa9c4a6845b11e2) (w 0x2a601089ad04ea 0xa40a082810fd1 0x312c3a9814b01a2 0x18cc069808d01ca)) (q (w 0x372014c00b0012 0x6c25b80290016 0x35c0544029809e 0x13c00d800b03e6) (w 0x2c31982c30062 0x23600580b08063 0x22404680310079 0x224014801b009e))) (q (q (w 0x30240ea88628053 0x13b40e087068063 0x20640da87b2809f 0x2c319854b1522) (w 0x8408d865701c6 0x27c00d408d8112 0x240448110813f 0x23604680a98052)) (q (w 0xa2057c409110d 0x2c1c3b6409f813e 0xf8c0a884030f16 0x6c1618b73055a) (w 0x18cc2a584d500fe 0x46c377800b0012 0x234010858f01f6 0x224014809f007e)))) (q (q (q (w 0x2e59080098152 0x210440c8aa90289 0x46c48f83d3106a 0xe8439640299066) (w 0x3ec02c403f94de 0x23600482348113 0x179a04fc0090c69 0x228a054c0090ec6)) (q (w 0x5e2018c1d50062 0x152c24040b181ee 0x3460048a5c8193 0x34e1e682bf1811) (w 0x38432180f90225 0x24a432b81d90652 0x35e08d86ef1566 0x204262845f13cd))) (q (q (w 0x124415a816f0106 0xb7c22f8b1681bb 0x127406e84831692 0x195c55980e10942) (w 0x38e194811b0dde 0x305c1b38b6901b9 0x5c4c640e98652 0x117c220817b13ce)) (q (w 0x122422740178886 0x3482086c329056a 0xda40b780f90122 0x24a408e80e9098a) (w 0xaa44f8811b0dde 0xda400b8091881a 0x195c1518723057a 0xaa44f88533115e))))) (q (q (q (q (w 0x46c377848f088e 0x2d2404880dc802f 0x1bd422d80d70026 0x46c3778ab30546) (w 0x2460048af88027 0x282041c0830161 0x164c1da40b18012 0x36459784390eee)) (q (w 0x195c07d8a910e1e 0xaa06ec0090236 0x20ba015c1db0356 0x1bbc32c80e9845e) (w 0xa8c08d82a70e9e 0x206401080010f66 0x1ee206ec02101ba 0x8d2087c85d025e))) (q (q (w 0x1e5a06ec00901ba 0x7043bb82110186 0x20d40ef8b2f0036 0x46c32b805b0faa) (w 0x20cc418808301f6 0x46c32b80dd00a6 0x74402082dc8223 0x20c02d802903be)) (q (w 0x20cc4188aa907a6 0x14c41a87d51082 0x46c37a86570222 0xa606e80210546) (w 0x10b412180b302b1 0xa40108819006e 0x342c3b5402981ba 0x4c4015827c806f)))) (q (q (q (w 0x1e5c015c22b19d6 0x360c228801904be 0x2acc0ce8197037e 0x12415486530236) (w 0x1060048def0a96 0xba4461845b0b21 0x53c1748def0082 0x10607d80290a16)) (q (w 0x24011819d0669 0x2457c80408047 0x1f4077882e8083 0x142c010811b0dde) (w 0x8d40208029073a 0x315c43140298012 0x16e190847c8083 0xfbc18b819d0275))) (q (q (w 0x1a84087407d8012 0x1642059c95112e6 0x87405a40dd8fe2 0xa4405ac17d060a) (w 0x3ec115828701df 0x33aa087c0210b1e 0xaa432980dd01de 0xa4010858f01f6)) (q (w 0x3c10e807281bb 0x37400d400f9446 0x37a417a807281bb 0x37405a82b3055e) (w 0xbba06ec01b0052 0x163c07d817d0272 0x446010802901df 0x6fc42180a500f1))))))) (q (q (q (q (q (q (w 0x444420859108a2 0xa8c08d874f0dde 0x842c780fb02fa 0x29600480dd0052) (w 0x23c40183f106f1 0x1e5c0cb87b48227 0x243bb81850302 0x84011854a822b)) (q (w 0x45405282ef0263 0x5f400d80dd0226 0xa4010858f01f6 0x210c2e980ac814b) (w 0x20f441988410fe2 0x43c41a87d51062 0x29401080290b1e 0x2b60048af90036))) (q (q (w 0x25c1d580670f71 0x7942718217077e 0xb6c26b82c108a2 0xc040e18011003e) (w 0xa44051802b02a2 0x19640b6812b026a 0xbbc14389290ca6 0x5f408d82a9054e)) (q (w 0x163c115801b01f6 0xffa008c0090042 0x7e00484e11436 0xa405280110159) (w 0x3b43da40118a16 0xae0c281810f2e 0x137c1da84930191 0xac3bb859108a2)))) (q (q (q (w 0x3ec0be80ad0022 0x2401480210b1e 0xbc007801a8023 0xff43bb40679baa) (w 0x6c10f802b0d26 0x5f400880dd0222 0xbf2008c0090052 0xec055815b063e)) (q (w 0xee0b2886c8053 0x4600480110469 0xb1404bc291060d 0x84c0e181e504f6) (w 0x5f426a8077042a 0x1964154865301f6 0x28e010858f054e 0xbe6ea80ed005d))) (q (q (w 0xd62052c4511a79 0x246a012c0c1004a 0x2ae00483bd12ae 0x8400d80650079) (w 0x288c646406580a6 0x634060c7c1015b 0x32643b87e70f42 0xbba060c0c106ad)) (q (w 0xabc3c840dd81f6 0x1f22076c0b50566 0x40c076806f001e 0x61c0c180b50522) (w 0x2d40ca87a4801f 0x60c0608187001e 0x4400d8065007a 0x53c00c898c801f))))) (q (q (q (q (w 0xaa44f880f7038e 0x12c0ff81c88033 0x109c14180f3035a 0x1a440f403d802a) (w 0x3d415080568097 0x209441087d1103e 0x195c0bb8015007a 0x44010811b05d2)) (q (w 0x3e09c800f0aa2 0x208441480611059 0x440108053104a 0x3e004800f0142) (w 0xba400780fb103d 0x13a007c1390042 0x11a4075403d8362 0x15e09c80dc809f))) (q (q (w 0x18601080ef001d 0x9ea032c1870191 0x7940e18419012e 0xaa43298213042a) (w 0x1e2c03d827e812f 0x8743be876f02c2 0x5f40508065012e 0x3ec26a80770312)) (q (w 0x6c00480210b1e 0x3c00880610272 0x1dec04d825880cb 0x28410c821d1172) (w 0x1c8c2c7817d012e 0x2403b80210546 0x230c03084d50036 0x3ec008806510de)))) (q (q (q (w 0x3e010800f0b1e 0x29a030c0211b65 0x19600483f3011e 0x194c0a78c5f04f9) (w 0x2ee413b408f8552 0x18204dc5a30252 0x9c5c9406180a6 0xf3c08f881d01fe)) (q (w 0x20bc17984ab04d6 0x259c03587b3043e 0x846278de50eea 0xba401080e71a0a) (w 0x84029800f003a 0x1b2c417401d80c2 0x84682806b0f66 0xefc04d881c804f))) (q (q (w 0x250c14484c50642 0x74050894d004e 0x87c029882500c2 0x2400780110042) (w 0x9e461801d8036 0x9c00e80210095 0x6c0be8100803b 0x3e00e800f004f)) (q (w 0x3c00ec0211a19 0x20c406986d68097 0xa8c37a87d5106a 0x20f408d89290cae) (w 0xd944f3844680c3 0x15d4537849914ee 0x46c37782a30e46 0x6402780b680d7)))))) (q (q (q (q (q (w 0xe740ef80a11082 0xba40a780610092 0x20f415186f50096 0x4441c87d5106a) (w 0x3c41980211032 0xcbc146404f8012 0x8540e187f10176 0x1dc00d821f0142)) (q (w 0x4441c82a7029e 0x13c010800f1032 0x20cc03380090096 0x1445d6404f801e) (w 0x2102028c08102ee 0x1ddc04280c30032 0x20e43ea88431a56 0xe740ef86f51066))) (q (q (w 0xa8c0a782e90092 0x3c40c8011107a 0x1e5a00cc04b0042 0x3c4198019083a) (w 0x34c2be40198036 0x12c17480191062 0x20f441987d5106a 0x24a432b82a30dea)) (q (w 0x20cc017800f0236 0x1d2c48b4019801e 0x20cc053870f077e 0xa444b3811b0cae) (w 0x87c10a81c304f6 0xaa4329814f00ee 0x12c010800f1032 0x2b82017c0090032)))) (q (q (q (w 0x21042a0815f1c7a 0x1c4c3cb8299052a 0x20c3bb8199033e 0xc140178831165e) (w 0x8b40e1827b0522 0x1f5410f808f042a 0x13c41988191072 0x2acc32b80190b12)) (q (w 0xaa44f886530236 0xba40a7804900ee 0x44010800f0096 0x3c41980670036) (w 0x309408c8796801f 0x1c3c01181971082 0x206441c800f003a 0x44010811b0cae))) (q (q (w 0x99403940198012 0xbe0a8821d1a3a 0x2cbc00d8777034a 0x195c00c8831003a) (w 0x6641e800f0236 0xe145fe83590285 0x341402c81a3189e 0x3c01080e701f6)) (q (w 0x6421c80090022 0x407487b28093 0x1d3c377865901f6 0x84151811b054e) (w 0x2b42000c019001e 0x27c4040882d007a 0x3d4154842d020a 0x2074682832901f2))))) (q (q (q (q (w 0x407d88251052 0x642a8800f0042 0x10e400480110092 0x10408340018032) (w 0x217c42d886304c6 0x67401180be8033 0xf6007854b0042 0x24c5dc8b811409)) (q (w 0x33940538dfd04ee 0x44010821f0726 0x6c004800f07de 0x35401e80688083) (w 0x400783ef0402 0x164020403d8012 0xfbc10080d5007a 0x24000800f0042))) (q (q (w 0x87c0eb80d0807b 0x2cbc00d819d0eee 0x46c07d86570e1e 0x14c004800f1062) (w 0x1a4a020c03d0002 0x144c024c3fd0446 0x3c6d98001048e 0x240108041007a)) (q (w 0x8402088190872 0xf6128896e8003 0x5f408a80a50b21 0x37409882508083) (w 0x163c0be800f0c6a 0x2400880210002 0x842c780fb0082 0x20c2020c00f0002)))) (q (q (q (w 0x2acc02b88390c86 0x440be80410236 0x84000858f01f6 0x12e089801a8083) (w 0x40be800f022a 0x285c0a38d48809f 0x65c0df8a7105e2 0x92029c00902fa)) (q (w 0xe141568143028e 0x8fc0298e5317fa 0x28409c84d500ee 0x163c07d81130c6a) (w 0x6c004817d0042 0x3c0008041009e 0x2402440258022 0x5f4017800e8093))) (q (q (w 0xac3bb402f8002 0x288c0848bae8057 0x1df44ef404f9b4e 0x111c545807f080a) (w 0xcf424984d5156e 0x7c09c80e1023a 0x5f450b80190eb6 0x1bbc559865701f6)) (q (w 0x27c415187410236 0x85a00fc0090552 0x10640f2890906b6 0x1dc11f8b7305b6) (w 0x7c027854b09aa 0x3c050802f0056 0x42c780fb02fa 0x9400880410042))))))))) (q (q (q (q (q (q (q (w 0x5f4080801b0012 0x9da000c01b0002 0x87c62980a7041e 0xfbc00080110042) (w 0x9600d8009001e 0x20f43cb81191081 0xc48d402f9072 0x24010829f00c6)) (q (w 0x4e426a80770036 0x11441468321005e 0x8c0cb81bf01f6 0x3c0108059033a) (w 0xe00480010022 0x209c3d9812f105d 0x19643a7801d00d2 0xa9c15182e90dde))) (q (q (w 0x152c01080010236 0x26e41db401d8006 0x1144249828d0642 0x5f41f88d3d1006) (w 0x3ec2a584d500ee 0x8408d86ef0b1e 0x7dc0554023801e 0x124c00d848f06be)) (q (w 0x1bbc0118e53070a 0x3ec26a811b00ee 0xc2a5801d0b1e 0x4008800f0042) (w 0x10e401740038012 0xcd41da8d0508a2 0x8402c819d049a 0x760048011001e)))) (q (q (q (w 0x8e00780210111 0x5d421c807501b1 0x195c001801d0046 0x2344051401d8236) (w 0x6c262802f043a 0xcd41da801908a2 0x1d040ce8003049a 0x7407d80110546)) (q (w 0x24007802100b2 0x1f7438a805e8033 0xdc0568a231b8e 0x130c29d40238216) (w 0x8fc38584cc805f 0x37403b802f08ee 0x8c00f813909aa 0x3ec00c802b0036))) (q (q (w 0x8402c819d003a 0x660018011001e 0x7600c854b00d1 0x1ecc0108565105d) (w 0x8400e8827103a 0x642a580030002 0x5443978d1c803b 0x64007817d0036)) (q (w 0x2cc432401f803a 0x1fc1cd8c928047 0x7c2b0802b0046 0x163c07d82ab09aa) (w 0xc00c854b003a 0x9c2001c0210002 0x5cc18b80210446 0x1f200cc009033a))))) (q (q (q (q (w 0x76004819d02e6 0x36200fc0950399 0x8e0b688d1021a 0x6c10f80970055) (w 0x8c26a80770057 0x7408d8ab3003e 0x67418b80fb0032 0x84000801100b2)) (q (w 0x660048003001e 0x760018049001d 0x2a41bc83b30ec1 0x241f7891d09c2) (w 0x152c0108512803f 0x3c001801f0032 0x600e80110002 0xaa008c0991031))) (q (q (w 0x3ec26a80770092 0x3c01080010b1e 0x600c854b0006 0x42001c0250005) (w 0x5f40d2800300d2 0x8400c854b0002 0x16c412d4001801e 0xc40f082b108b6)) (q (w 0x3e00483ba8007 0xef2008c00909bd 0x2450b40198012 0x7e0048c40803b) (w 0x19f2011c0091365 0x2403140258012 0x2600487188057 0x6a017c20b0035)))) (q (q (q (w 0x81400d40318412 0x106124801a806f 0x6a024c1550035 0xb4400d404f847e) (w 0x15e39a801a80a7 0x6a02fc31b0035 0x86c00d40618de2 0x19e1be801a80c7)) (q (w 0x6a039c3990035 0x10c00d402d805a 0x17602e801a8087 0x6a03acaf50035) (w 0x19400d40098012 0x6e076801a80cb 0x2242032ce8300c9 0x7c19d407d82ce))) (q (q (w 0x15ec470401f8046 0x2063a5882e80ff 0x27a044c2b70001 0x884455408f84a2) (w 0xf72049c8a3112a 0x1fa04ac86b1c4e 0x61c00d407f88ca 0x25604a886c8037)) (q (w 0x204bc23b0001 0x2e94000409985d6 0x2860b180008137 0x2051c2cf0001) (w 0xbb400040a5827e 0x2a609e8000814f 0x2055c2d30001 0xb5400040ad85ae)))))) (q (q (q (q (q (w 0x2d616c80008167 0x205bc0890461 0xb2400040bb83da 0x3061668000817f) (w 0x2061c9b70001 0x2af4000408b8116 0x34617d80008193 0x2069c6d10001)) (q (w 0x26ac00040d599c6 0x3765e5800081b3 0x201bc0370001 0x10400040e19982) (w 0x39e67680008083 0x2074c5a90001 0x107c00040eb8242 0x3be286800081db))) (q (q (w 0x207bc68b0001 0x13bc000405f80be 0x406256800081ff 0x2081c52d0001) (w 0x19c00041058a6a 0x41e408800080cf 0x2085c5590001 0x1bdc000407380e6)) (q (w 0x43e4008000821b 0x2016c02d0001 0x45c00040438086 0x22604481e68003) (w 0x22aa088ca911051 0x218a089c89d18b6 0x253422d88950de6 0x297c3b4411586aa)))) (q (q (q (w 0xce0198022822f 0x1e2a08cc1f90e8a 0x42208ecd9d0e3e 0x11c617811f855a) (w 0x11e0f280930522 0x92c08e8045112d 0x3f41ea807e808b 0xdac062874b038a)) (q (w 0x1e1403e88a507ba 0x1144488829075a 0x424011824f0642 0xbfc10c82c7005e) (w 0x1c8c05e8093008e 0x238c151874f0e82 0x79404a80bb0596 0x20ba022c2610216))) (q (q (w 0x212023c8250442 0x40c084407d81e6 0x7e4027407f811e 0x22c08780b5036e) (w 0x24e047810700fe 0xa040cc4d0101 0x24c04ac2a30dea 0x43c07b82f68177)) (q (w 0x52205dc07f0176 0x8f2062c1e50136 0xa4c301845503d2 0x3ec5768d4b098a) (w 0x2b405a82db044a 0x1a6c3a0874f018a 0x215443a82a70546 0x21bc439886b0fbe))))) (q (q (q (q (w 0x24e04980bb103e 0x1dc011845b00b5 0xa9c478810702ee 0x11202dc11b1566) (w 0x1b2022c0930182 0x1b6174845b01f6 0xdb427d806b051d 0x15d42d9855f0aba)) (q (w 0x5dc174806d002a 0x277415388f103ca 0x11404981250596 0x1f2022c09b017a) (w 0xba41b68d2b002a 0x20b408988ab02ee 0xe7405e80450fee 0x277415186f503ca))) (q (q (w 0xa9c47881110596 0x5604981250136 0x5ec19080770055 0x116c04d80fb051a) (w 0xa2022c2a711e2 0x1bc02e801f058e 0x494022802d02c2 0x542c7817d0136)) (q (w 0x42a00ac1070126 0x49402d802984c2 0xb600a80430126 0x13a022c07703e1) (w 0xca027c10515b2 0x324050806303f2 0x23c4027405b8156 0x24c092802d054e)))) (q (q (q (w 0x6cc2c7402d802a 0xa6a027c04308b6 0x1cc0fc880501d2 0x29c17b405d8216) (w 0x13c02e805b020a 0x24c0838015005a 0x22445f2885e802b 0x13e4e880d4805b)) (q (w 0x32a202dc0150129 0x26c027805d820a 0x46c55981150816 0x1ec01f885a80d7) (w 0x135463685750b66 0x46c37780fb051a 0xfe22d82cb13ba 0x1fbc448801310bd))) (q (q (w 0x27422d80af007e 0xa8c3a0806b0076 0x5402d858f024a 0xae408c40138126) (w 0x1dc0398e27003e 0x3ec15184d50e46 0x207c0498125020e 0x4c435887310de)) (q (w 0x1dc0e180d8802b 0x23c447181770a22 0x13c27382a70596 0x22e4435812505f2) (w 0x35c00b403b90de 0x215401d887501c6 0x21ac43387df002a 0x494009886f10e6))))))) (q (q (q (q (q (q (w 0x1bbc21840138126 0x102c16f40158236 0x2b8c03b80230642 0x5e15388f101f6) (w 0x70420a81fb1181 0x3e43e88829010a 0x2a440bb804d01ea 0xa9c478801502ea)) (q (w 0x1ccc28082a30dea 0x34406a40158552 0x4940384023809e 0xd9434681ce8077) (w 0x11642298255016e 0x3345d88a4b0b5e 0x20a441386ed105e 0x33c20580170266))) (q (q (w 0x41c1ce8501002a 0xaa439982cb13ba 0x4c05882610216 0x20c05c8088802b) (w 0x219461984e900a2 0x42c4528897113e 0x24a415388f104c2 0x5e16589dd0236)) (q (w 0x226201fce030ad5 0xb601f83cd005a 0x122c22783a1010d 0x3ec5718133026e) (w 0xb40d680710816 0x5c3a5849917a2 0x23c455986ef13ba 0xa9c08d82cb0102)))) (q (q (q (w 0x5405882610216 0x56009801b0026 0x4c00bc0290161 0x1692009c01505f2) (w 0x3a4452f80730762 0x31da00ac56d0ae2 0x4c04d801b94be 0x8e13080228053)) (q (w 0xa601481170025 0x297c029804119e9 0x840098029005b 0x29405481bc8027) (w 0x8e01e80228053 0x6e201ecd051b05 0x184a01fc44505ca 0xdc07f40338066))) (q (q (w 0x3fa01bce8f18ee 0x3c2002c037000a 0x195c0bb8ae3025a 0x295c40e40378236) (w 0x16441387b3105e 0x43c045818a8083 0x136047807f016a 0x11e41380471051)) (q (w 0xcc747405180d2 0x1dc0394033820e 0xd4026812502ee 0x1646d6801e806b) (w 0x4940bb8a9100ee 0x46c32b8013020e 0xca00fc035009a 0x172019c125008a))))) (q (q (q (q (w 0x2a4402040458136 0x10608d86ef0cae 0x134092801f006a 0x8c009401f8026) (w 0x17c022810a8047 0xd8c02a40238046 0x9a41338e53003a 0x31c084830116e6)) (q (w 0x760be80a30182 0x2a4053818b0155 0x4c00e810501d6 0x23c01180e5003e) (w 0x5400b401d809a 0x56130801d0136 0x1f0a00fc10d0211 0x4b43e587c10442))) (q (q (w 0x11c07d82e91b42 0x79400f819d005a 0x54002801d0026 0x142002c01d0162) (w 0x740f2809b005a 0x5a00ac005024a 0x5401980178036 0x4c020801d000a)) (q (w 0x1400a8017024a 0x1600e80b1003a 0x43400f80f701d5 0x5f400884930336) (w 0x16009801d000a 0x7400284510b29 0x1600e80b10026 0x1204218836701b5)))) (q (q (q (w 0x1601080048023 0x46c32b843d02ed 0x4600883f48027 0x5605980990211) (w 0x7e40078c290a55 0x2d200bc0df066e 0xcdc0154015802a 0x25c17f8001005e)) (q (w 0x5405f81090186 0xbe200dc09b000a 0xe08d891f0006 0xc01b819d0195) (w 0xe7c01f82c70712 0x1bbc00a80bf044a 0x6c15487330236 0x25c08440038136))) (q (q (w 0x1404680150006 0xc0be839e8007 0x3fa001c015017e 0xe001810f001a) (w 0x23200ac521013d 0x2ca001c0050006 0x48c08480670092 0x49c00740038006)) (q (w 0xcdc0fc80750a56 0x43c0b4400f81be 0x7603381228037 0xc00d80030169) (w 0x20bc25284808007 0x4054807900d2 0xc0928005002e 0x1c200dc09b035e)))))) (q (q (q (q (w 0x7e08d86570dde 0x26c00181250036 0xc0408f8e528037 0x5f404d82f90096) (w 0x405480790306 0x6bc0608005002e 0xf2401e40178136 0xc04018811f004a)) (q (w 0x6bc15280c50606 0x3ec26a809b02fa 0x163c00b811b1566 0x30409280050036) (w 0x146401c40178006 0x326c5df85a3034e 0x48c52f809f00ae 0x42400080a9000a))) (q (q (w 0x3040028065001e 0x5c04d81af0006 0x26c0018125003e 0x140468017004e) (w 0x2a405289868003 0x18c4b58018801f 0x2ac064810101c2 0x264006401781de)) (q (w 0x2ebc28f80090282 0x1840078017013e 0x40018009800a 0x3e04c8ca8801b) (w 0x13c09280150025 0x140018001001a 0x18403487d2801b 0x4e09280a9014a)))) (q (q (q (w 0x20bc2ba84a50da9 0x1e40348829104e 0x49400280430026 0x4e00680010006) (w 0x1bbc32b803b0005 0x3600680130236 0x4006801d01a5 0x3b2006c00d14be)) (q (w 0x1ad2009c029014e 0x15843c2878b094a 0xbe40c0804b0716 0x5f400980790306) (w 0x1403080430012 0x26001800d0002 0x42c073800f0601 0x3e006800102fa))) (q (q (w 0x4c00380dd14e1 0x1bbc0928010800f 0x5f400080070236 0xc007800d0012) (w 0x234006817d0246 0x244002800b000a 0xa 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h95 h96 h97 h107 h109 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4018 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2063,Z3086⟩,⟨⟨(R u15 Z315 15),Z4146,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1370,(R Z2273 u107 107),Z3498⟩,⟨Z546,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨(R u15 Z779 15),(R u34 Z1916 34),Z2776,Z3912⟩⟩,⟨⟨⟨Z113,Z4042,Z113,Z113⟩,Z1218,(R u34 Z2125 34),Z3194⟩,⟨⟨Z377,Z4162,Z377,Z377⟩,(R u96 Z1421 96),(R u45 Z2337 45),Z3591⟩,⟨Z616,Z1746,Z2635,Z3823⟩,⟨Z821,Z1962,(R (R Z2907 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4063,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1273,(R u43 Z2172 43),(R u63 Z3272 63)⟩,⟨(R u65 Z434 65),(R (R Z1469 u31 31) u61 61),Z2453,Z3661⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1801 34),Z2673,Z3858⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z2013,Z2953,Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1322 82),(R u43 Z2232 43),Z3385⟩,⟨Z498,Z1509,(R Z2485 u128 128),Z3721⟩,⟨Z718,(R u45 Z1854 45),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R u18 Z981 18),Z2032,Z2991,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4026 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,(R u45 Z2070 45),(R Z3094 u59 59)⟩,⟨⟨Z330,Z4150,Z330,Z330⟩,(R Z1389 u95 95),(R u45 Z2294 45),Z3524⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3784⟩,⟨(R u15 Z786 15),(R u34 Z1924 34),Z2859,Z3916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4046,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,(R u34 Z2137 34),(R Z3198 u61 61)⟩,⟨⟨Z398,(R Z4166 u126 126),Z398,Z398⟩,(R u96 Z1427 96),Z2343,Z3604⟩,⟨(R u15 Z620 15),(R u43 Z1763 43),(R Z2642 u119 119),Z3829⟩,⟨Z830,(R (R Z1982 u47 47) u55 55),Z2920,Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4088,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1282,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3321⟩,⟨(R u65 Z443 65),Z1478,(R Z2460 u47 47),Z3682⟩,⟨Z671,(R u34 Z1813 34),Z2690,Z3863⟩,⟨(R Z938 u23 23),Z2017,(R Z2961 u125 125),Z3959⟩⟩,⟨⟨⟨Z261,Z4134,Z261,Z261⟩,(R u82 Z1329 82),Z2240,Z3456⟩,⟨(R u15 Z513 15),(R Z1521 u32 32),Z2499,Z3735⟩,⟨Z723,(R u45 Z1867 45),Z2745,Z3891⟩,⟨(R Z1044 u23 23),Z2041,Z3007,Z4006⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4030 u23 23),Z88,Z88⟩,(R (R Z1177 u95 95) u119 119),(R u45 Z2083 45),Z3112⟩,⟨⟨Z342,Z4154,Z342,Z342⟩,Z1394,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3560⟩,⟨Z587,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨Z795,(R u98 Z1937 98),(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1256,(R u98 Z2152 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z406,Z1436,Z2370,Z3633⟩,⟨(R u15 Z630 15),Z1769,Z2647,Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),Z1988,(R (R Z2934 u59 59) u61 61),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4099,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1290 18),Z2223,Z3328⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),Z2466,Z3688⟩,⟨Z692,(R u98 Z1836 98),Z2700,Z3874⟩,⟨Z962,Z2021,Z2965,Z3983⟩⟩,⟨⟨⟨Z275,Z4138,Z275,Z275⟩,Z1341,Z2261,Z3463⟩,⟨(R u43 Z522 43),(R u96 Z1538 96),Z2525,Z3741⟩,⟨(R u15 Z735 15),Z1881,(R (R Z2752 u119 119) u125 125),Z3899⟩,⟨Z1065,Z2046,(R u127 Z3049 127),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R (R (R Z2116 u97 97) u107 107) u109 109),(R Z3120 u128 128)⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,Z1404,(R u45 Z2332 45),Z3578⟩,⟨Z608,(R u98 Z1739 98),Z2628,Z3805⟩,⟨(R u96 Z817 96),(R u98 Z1948 98),Z2898,Z3928⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,Z1265,(R u98 Z2160 98),(R u63 Z3266 63)⟩,⟨(R u1 Z421 1),Z1452,Z2435,Z3641⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1794 u97 97) u107 107),Z2655,Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2008 u119 119),Z2946,Z3949⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4107,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1303 18),(R u43 Z2228 43),Z3339⟩,⟨Z460,(R (R Z1499 u95 95) u125 125),Z2476,Z3694⟩,⟨Z701,(R u98 Z1840 98),Z2719,Z3880⟩,⟨(R u18 Z971 18),Z2028,Z2977,Z3991⟩⟩,⟨⟨⟨Z304,Z4142,Z304,Z304⟩,(R (R Z1364 u31 31) u59 59),Z2267,Z3488⟩,⟨(R u43 (R u15 Z530 15) 43),(R u96 Z1646 96),Z2541,Z3760⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1903 u97 97) u109 109),Z2761,Z3906⟩,⟨(R Z1072 u86 86),Z2054,(R u127 Z3062 127),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2064,Z3087⟩,⟨⟨(R u15 Z318 15),Z4147,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1381,(R u45 Z2281 45),Z3503⟩,⟨(R (R Z560 u79 79) u107 107),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨(R u15 Z781 15),(R u34 Z1917 34),Z2782,Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1228 96),(R u34 Z2128 34),Z3195⟩,⟨⟨Z378,Z4163,Z378,Z378⟩,Z1423,(R u45 Z2338 45),Z3593⟩,⟨Z617,(R u43 Z1751 43),Z2636,Z3826⟩,⟨(R u96 Z822 96),Z1965,(R (R Z2909 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨Z194,(R Z4064 u126 126),Z194,Z194⟩,Z1274,(R u43 Z2174 43),(R Z3290 u32 32)⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),(R Z2456 u47 47),Z3670⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1802 34),Z2678,Z3859⟩,⟨Z917,Z2014,Z2958,Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),(R u43 Z2233 43),Z3395⟩,⟨Z501,Z1510,(R Z2486 u128 128),Z3722⟩,⟨Z719,Z1855,Z2732,Z3885⟩,⟨(R u18 Z985 18),Z2033,Z2994,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4027 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,(R u45 (R u43 Z2076 43) 45),(R Z3096 u59 59)⟩,⟨⟨Z332,(R Z4151 u126 126),Z332,Z332⟩,(R Z1390 u95 95),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3525⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),Z2594,Z3787⟩,⟨Z788,Z1929,Z2871,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4047,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1248,(R u98 Z2145 98),(R Z3199 u61 61)⟩,⟨⟨Z400,(R Z4167 u126 126),Z400,Z400⟩,Z1430,Z2345,Z3613⟩,⟨(R u15 Z621 15),(R u43 Z1764 43),(R Z2643 u119 119),Z3830⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1983 u47 47) u55 55),Z2922,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4091,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1285,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3323⟩,⟨(R u65 Z446 65),Z1479,Z2462,Z3683⟩,⟨Z674,(R u98 Z1826 98),(R Z2696 u84 84),Z3866⟩,⟨(R Z940 u23 23),Z2018,Z2962,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z262,Z4135,Z262,Z262⟩,(R u82 Z1331 82),Z2241,Z3458⟩,⟨(R u15 Z517 15),(R u96 Z1527 96),Z2511,Z3737⟩,⟨(R u15 Z725 15),Z1868,(R (R Z2747 u119 119) u125 125),Z3895⟩,⟨(R Z1046 u23 23),Z2042,(R Z3016 u126 126),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4031 u23 23),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1179 u95 95) u119 119),Z2100,Z3117⟩,⟨⟨Z345,Z4155,Z345,Z345⟩,Z1398,Z2329,Z3572⟩,⟨Z588,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨Z814,(R u98 Z1942 98),(R Z2883 u55 55),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1260,(R u98 Z2154 98),(R u127 Z3258 127)⟩,⟨(R u1 Z408 1),(R u96 Z1439 96),(R (R Z2380 u109 109) u126 126),Z3635⟩,⟨(R u45 (R u15 Z631 15) 45),Z1778,Z2652,Z3837⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,(R (R Z2935 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4101 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1293 18),(R u43 Z2224 43),Z3333⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2468,Z3689⟩,⟨Z693,(R u98 Z1837 98),Z2706,Z3875⟩,⟨(R Z964 u84 84),Z2025,Z2966,Z3984⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4139,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1344,Z2262,Z3464⟩,⟨(R u15 Z524 15),(R (R Z1551 u86 86) u126 126),(R Z2537 u97 97),Z3756⟩,⟨(R (R u15 Z746 15) u47 47),Z1888,Z2753,(R Z3900 u23 23)⟩,⟨Z1069,Z2047,(R u127 Z3051 127),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1198,Z2117,(R Z3122 u128 128)⟩,⟨⟨Z362,Z4159,Z362,Z362⟩,Z1410,(R u45 Z2333 45),Z3579⟩,⟨Z612,(R u98 Z1740 98),Z2629,Z3806⟩,⟨Z818,(R u98 Z1950 98),Z2901,Z3931⟩⟩,⟨⟨⟨Z172,Z4060,Z172,Z172⟩,Z1267,(R u98 Z2161 98),(R u63 Z3267 63)⟩,⟨(R u1 Z423 1),Z1453,Z2446,Z3642⟩,⟨(R u45 Z637 45),(R (R Z1796 u97 97) u107 107),Z2656,Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2009 u119 119),Z2947,Z3952⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1306 18),(R u43 Z2229 43),Z3341⟩,⟨Z472,Z1500,Z2479,Z3716⟩,⟨Z705,(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R u18 Z972 18),Z2029,Z2978,Z3993⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4143,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1366 u31 31) u59 59),Z2268,Z3489⟩,⟨(R u43 (R u15 Z531 15) 43),(R u96 Z1649 96),(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1905,Z2762,Z3909⟩,⟨(R Z1074 u86 86),Z2055,(R Z3068 u107 107),(R Z4015 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4022 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),(R u45 (R u43 Z2065 43) 45),(R Z3092 u59 59)⟩,⟨⟨(R Z323 u23 23),Z4148,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1387,(R u45 Z2283 45),Z3505⟩,⟨(R (R Z561 u79 79) u107 107),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨(R u15 Z782 15),(R u34 Z1918 34),(R (R Z2804 u86 86) u126 126),Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1235,(R u34 Z2131 34),Z3196⟩,⟨⟨Z380,(R Z4164 u126 126),Z380,Z380⟩,Z1424,(R u45 Z2339 45),Z3595⟩,⟨Z618,Z1752,Z2640,Z3827⟩,⟨(R u96 Z823 96),Z1971,(R (R Z2910 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4079,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1277,(R u43 Z2179 43),Z3317⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R Z2458 u47 47),Z3677⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1810 34),Z2679,Z3860⟩,⟨Z926,Z2015,(R Z2959 u125 125),Z3957⟩⟩,⟨⟨⟨Z244,(R Z4113 u126 126),Z244,Z244⟩,(R u82 Z1325 82),Z2235,Z3434⟩,⟨(R Z510 u66 66),Z1519,(R Z2487 u128 128),Z3724⟩,⟨Z720,(R u45 Z1860 45),Z2733,Z3886⟩,⟨Z1023,Z2039,Z2995,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,(R u45 (R u43 Z2077 43) 45),Z3105⟩,⟨⟨Z333,(R Z4152 u126 126),Z333,Z333⟩,(R Z1392 u95 95),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3553⟩,⟨Z572,(R u34 (R u1 Z1668 1) 34),Z2610,Z3789⟩,⟨Z790,(R u98 Z1932 98),Z2875,Z3918⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4048,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1251,(R u98 Z2148 98),(R Z3200 u61 61)⟩,⟨Z401,(R u96 Z1432 96),Z2348,Z3620⟩,⟨(R u45 (R u15 Z622 15) 45),Z1765,(R Z2645 u119 119),Z3831⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1984 u47 47) u55 55),Z2932,Z3941⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1286,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3325⟩,⟨(R u65 Z447 65),Z1481,Z2463,Z3684⟩,⟨Z675,(R u98 Z1827 98),(R Z2697 u84 84),Z3868⟩,⟨Z960,Z2019,(R Z2963 u125 125),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4136,(R Z268 u2 2),(R Z268 u2 2)⟩,(R u82 Z1332 82),Z2242,Z3460⟩,⟨(R u15 Z518 15),(R u96 Z1529 96),Z2512,Z3738⟩,⟨(R u15 Z726 15),(R u45 Z1872 45),(R (R Z2748 u119 119) u125 125),Z3896⟩,⟨Z1063,Z2043,(R Z3017 u126 126),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4032 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2111 u97 97) u107 107) u109 109),(R Z3118 u128 128)⟩,⟨⟨(R Z347 u79 79),Z4156,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1402,(R u45 Z2330 45),Z3574⟩,⟨Z590,(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨(R u96 Z815 96),(R u98 Z1943 98),(R Z2884 u55 55),Z3923⟩⟩,⟨⟨⟨Z146,Z4057,Z146,Z146⟩,Z1262,(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u1 Z417 1),(R Z1444 u84 84),(R u127 Z2416 127),Z3637⟩,⟨(R u15 Z632 15),Z1779,Z2653,Z3839⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2005 u119 119),(R (R Z2938 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4105,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1297 18),(R u43 Z2226 43),Z3335⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),Z2470,Z3690⟩,⟨Z694,(R u98 Z1838 98),Z2707,Z3876⟩,⟨(R Z966 u84 84),Z2026,Z2969,Z3985⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z4140 u126 126),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1355,Z2265,Z3465⟩,⟨(R u43 (R u15 Z525 15) 43),(R u96 Z1643 96),(R Z2538 u97 97),Z3758⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1894,Z2755,Z3901⟩,⟨(R Z1070 u86 86),Z2051,(R u127 Z3055 127),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4038,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1216 96),(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨⟨Z366,Z4160,Z366,Z366⟩,(R Z1415 u32 32),(R u45 Z2335 45),Z3582⟩,⟨Z614,(R u98 Z1742 98),Z2630,Z3809⟩,⟨(R u96 Z819 96),Z1958,Z2904,Z3932⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4061,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1268,(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨(R u1 Z424 1),Z1455,Z2448,Z3649⟩,⟨Z650,Z1799,Z2664,Z3849⟩,⟨(R u82 Z903 82),(R Z2010 u119 119),Z2948,Z3953⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4109,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1316 82),(R u43 Z2230 43),Z3343⟩,⟨Z486,Z1507,(R Z2482 u128 128),Z3718⟩,⟨Z713,Z1850,(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨(R u18 Z973 18),Z2030,Z2989,Z3994⟩⟩,⟨⟨⟨Z307,Z4144,Z307,Z307⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3495⟩,⟨(R u43 Z532 43),(R u96 (R Z1653 u95 95) 96),(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨Z777,(R u34 Z1906 34),Z2767,Z3910⟩,⟨Z1075,Z2057,Z3071,(R Z4016 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4025 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1095 18),(R u43 Z2067 43),(R Z3093 u59 59)⟩,⟨⟨Z329,Z4149,Z329,Z329⟩,(R Z1388 u95 95),(R u45 Z2285 45),Z3517⟩,⟨(R (R Z563 u79 79) u107 107),(R (R u96 Z1658 96) u128 128),(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨(R u15 Z784 15),(R u34 Z1922 34),(R (R Z2805 u86 86) u126 126),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1236,(R u34 Z2134 34),Z3197⟩,⟨⟨Z384,Z4165,Z384,Z384⟩,(R u96 Z1426 96),Z2341,Z3596⟩,⟨(R u15 Z619 15),(R u43 Z1754 43),(R Z2641 u119 119),Z3828⟩,⟨(R Z825 u79 79),(R (R Z1979 u47 47) u55 55),Z2912,Z3937⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4085,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1280,(R u43 Z2185 43),Z3318⟩,⟨(R u65 Z441 65),(R (R Z1473 u31 31) u61 61),(R Z2459 u47 47),Z3680⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1811 34),Z2681,Z3861⟩,⟨Z937,Z2016,(R Z2960 u125 125),Z3958⟩⟩,⟨⟨⟨Z249,Z4133,Z249,Z249⟩,(R u82 Z1328 82),Z2236,Z3452⟩,⟨Z512,Z1520,Z2488,Z3733⟩,⟨Z722,(R u45 Z1866 45),Z2736,Z3890⟩,⟨Z1043,Z2040,Z3001,Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4029 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1167,(R u43 Z2080 43),Z3111⟩,⟨⟨Z336,Z4153,Z336,Z336⟩,(R Z1393 u95 95),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3559⟩,⟨Z584,(R u34 (R u1 Z1669 1) 34),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z792,(R u98 Z1936 98),(R Z2880 u55 55),Z3920⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4049 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1254,(R u98 Z2151 98),(R Z3201 u61 61)⟩,⟨Z402,(R u96 Z1433 96),Z2368,Z3632⟩,⟨(R u45 Z628 45),(R u43 Z1766 43),(R Z2646 u119 119),Z3833⟩,⟨(R u18 (R u1 Z838 1) 18),Z1985,(R (R Z2933 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4097,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1288,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3327⟩,⟨(R u65 Z449 65),Z1490,Z2465,Z3686⟩,⟨Z688,(R u98 Z1828 98),(R Z2699 u84 84),Z3873⟩,⟨Z961,Z2020,(R Z2964 u125 125),(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4137,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1337,Z2243,Z3462⟩,⟨(R u43 (R u15 Z519 15) 43),Z1532,Z2513,Z3739⟩,⟨(R u15 Z729 15),Z1875,(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨Z1064,Z2045,(R u127 Z3045 127),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4033 u23 23) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z3119 u128 128)⟩,⟨⟨(R Z348 u79 79),(R Z4157 u126 126),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1403,(R u45 Z2331 45),Z3575⟩,⟨Z598,(R u98 Z1737 98),Z2624,Z3803⟩,⟨Z816,(R u98 Z1944 98),Z2897,Z3924⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,Z1264,(R u98 Z2158 98),(R u63 Z3265 63)⟩,⟨(R u1 Z420 1),Z1447,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3639⟩,⟨(R u45 (R u15 Z633 15) 45),Z1791,Z2654,Z3840⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2007 u119 119),Z2940,Z3947⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1299 18),(R u43 Z2227 43),Z3337⟩,⟨Z459,(R (R Z1497 u95 95) u125 125),Z2474,Z3691⟩,⟨Z695,(R u98 Z1839 98),Z2710,Z3878⟩,⟨(R Z967 u84 84),Z2027,Z2971,Z3986⟩⟩,⟨⟨⟨Z300,Z4141,Z300,Z300⟩,(R (R Z1363 u31 31) u59 59),Z2266,Z3467⟩,⟨(R u15 Z529 15),(R u96 Z1644 96),(R Z2539 u97 97),Z3759⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1900 u97 97) u109 109),Z2756,Z3902⟩,⟨(R Z1071 u86 86),Z2052,(R u127 Z3057 127),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1217 96),(R u34 Z2122 34),Z3193⟩,⟨⟨Z374,(R Z4161 u126 126),Z374,Z374⟩,(R Z1416 u32 32),(R u45 Z2336 45),Z3589⟩,⟨Z615,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2634,Z3816⟩,⟨(R u96 Z820 96),Z1959,(R (R Z2906 u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4062,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1271,Z2166,(R u63 Z3270 63)⟩,⟨(R u1 Z426 1),Z1464,Z2450,Z3651⟩,⟨Z652,(R u34 Z1800 34),Z2665,Z3854⟩,⟨(R u82 Z914 82),Z2011,Z2952,Z3954⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1319 82),(R u43 Z2231 43),Z3375⟩,⟨Z495,Z1508,(R Z2484 u128 128),Z3719⟩,⟨Z716,Z1852,(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u18 Z974 18),Z2031,Z2990,Z3999⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4145,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1369,(R Z2271 u107 107),Z3496⟩,⟨Z541,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R u15 Z778 15),(R u34 Z1910 34),Z2768,Z3911⟩,⟨(R u18 Z1081 18),Z2060,Z3085,(R Z4017 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
