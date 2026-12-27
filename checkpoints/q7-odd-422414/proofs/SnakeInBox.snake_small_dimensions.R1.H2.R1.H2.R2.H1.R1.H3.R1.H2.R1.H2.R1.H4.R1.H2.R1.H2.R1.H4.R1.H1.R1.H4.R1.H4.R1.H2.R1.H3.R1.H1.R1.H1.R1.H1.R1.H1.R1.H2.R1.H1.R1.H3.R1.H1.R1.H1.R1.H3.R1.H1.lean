import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1966243) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 15638077641) (lf 134706483585203)) (node (node (lf 43431850270727) (lf 133055940280416) (lf 43431850270727) (lf 43431850270727)) (lf 1360112928808026126) (lf 123709085573325) (lf 3391773)) (node (lf 1677910023) (lf 12685058197) (lf 12765570287955625000986) (lf 3408207)) (node (lf 1288081172219478030) (lf 846779546229620890) (lf 1892455) (lf 3539327))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 113263389532298) (lf 2039929)) (node (lf 783705509597364358) (lf 3288670225) (lf 8855446076609906966728) (lf 3162411)) (node (lf 101715094462613) (lf 101167352135846) (lf 6241869901) (lf 3490139)) (node (lf 6509830161) (lf 103916332548252) (lf 13282196222757233557544) (lf 133050571571216))) (node (node (node (lf 1138699) (lf 12483076154) (lf 1138699) (lf 1138699)) (lf 102816082649227) (lf 14027432077) (lf 1794235)) (node (lf 7674638256168252850316) (lf 63225610002451) (lf 1744981) (lf 3359031)) (node (lf 6107127819) (lf 8120639529) (lf 995415378645057692) (lf 3178857)) (node (lf 1466531) (lf 827477) (lf 6644391979) (lf 133051108442136))) (node (node (node (lf 7453250302387237781643) (lf 15369617486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 114912858267791) (lf 3260675)) (node (lf 14161207443) (lf 1482805) (lf 1720518) (lf 3506497)) (node (lf 85837127663781805736280076) (lf 1531963) (lf 123709823778976) (lf 3252619)) (node (lf 56628003282983) (lf 13490512007) (lf 132506990739632) (lf 11677319203)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 3288670247) (lf 1663051) (lf 2007157)) (node (node (lf 5301723147) (lf 1966181) (lf 5301723147) (lf 5301723147)) (lf 96218744414351) (lf 132505178595529) (lf 3473695)) (node (lf 10256632912558071889926) (lf 1499191) (lf 14832853203) (lf 3178833)) (node (lf 270365) (lf 4094124061) (lf 1612345298024710182) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 5436448843) (lf 1693419988130267224)) (node (lf 82209907429036952849055752) (lf 97318524493969) (lf 1728595) (lf 3359023)) (node (lf 828750302635278484) (lf 100617260679318) (lf 6510321693) (lf 3375457)) (node (lf 123705863905425) (lf 4094107681) (lf 136904835915977) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 837765199679471754) (lf 8707854109071898132620) (lf 7852499005)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 6241853525) (lf 3522871)) (node (lf 120407060603027) (lf 101717107974297) (lf 6376087631) (lf 3391851)) (node (lf 1384611) (lf 1876169) (lf 199018181902378) (lf 95667980976156))) (node (node (node (lf 95118293049483) (lf 136353267253326) (lf 95118293049483) (lf 95118293049483)) (lf 12684992653) (lf 114363102478478) (lf 3350935)) (node (lf 29139004497941) (lf 4094107701) (lf 14094483606) (lf 3195205)) (node (lf 8117288054694580748428) (lf 32439015923739) (lf 7718363235) (lf 3187075)) (node (lf 56628003266567) (lf 15503777927) (lf 1085497268139327664) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 113261375242286) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 50033081278475) (lf 7852679221)) (node (node (lf 81605370723237347941498886) (lf 16643981413) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 96768768688270) (lf 132505178595473) (lf 3195173)) (node (lf 10268893319) (lf 1396146674501828646) (lf 14698569883) (lf 3277139)) (node (lf 6509830169) (lf 4094124061) (lf 127558852821190) (lf 9664225296))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 32438747488267) (lf 5436448781) (lf 136905641238713)) (node (lf 97317584773263) (lf 132503030800529) (lf 12470512450370236071954) (lf 3522863)) (node (lf 1269787) (lf 3825655833) (lf 123709890977949) (lf 3514795)) (node (lf 123156108083344) (lf 175925887369248) (lf 132506789159081) (lf 10201096216))) (node (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 44535523106831) (lf 208914994659388)) (node (lf 5570256915) (lf 102816485367955) (lf 14832804051) (lf 3473723)) (node (lf 120409073868947) (lf 136901614297241) (lf 53332555800657) (lf 3285391)) (node (lf 1482921) (lf 125358554317000) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 112710479126669) (lf 126458467762266) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 53331750412365) (lf 3547567)) (node (lf 99516339626131) (lf 93091568025198314593337364) (lf 53332287234073) (lf 3342661)) (node (lf 8117414157133615890572) (lf 1414163272302936090) (lf 827491) (lf 3416479)) (node (lf 100617059377319) (lf 5973286983) (lf 63228563054643) (lf 13825761358)))) (node (node (node (node (lf 4764852231) (lf 15369355310) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 113813212455051) (lf 136905641074869)) (node (node (lf 113809185431687) (lf 136354877866086) (lf 113809185431687) (lf 113809185431687)) (lf 3288719405) (lf 132506252353737) (lf 3326245)) (node (lf 819738705199775878) (lf 101717107957927) (lf 53332555817037) (lf 3211609)) (node (lf 2214830097) (lf 499741) (lf 1908841) (lf 9664503824))) (node (node (node (lf 110511187435657) (lf 12482797626) (lf 110511187435657) (lf 110511187435657)) (lf 90067113590792198824411146) (lf 14832738507) (lf 136905574121656)) (node (lf 114910844559497) (lf 63225610018867) (lf 16309248211) (lf 3277107)) (node (lf 50031738724379) (lf 3825639449) (lf 123709890863261) (lf 3408231)) (node (lf 417827) (lf 680003) (lf 9150666052578913616040) (lf 10201374744))) (node (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 12322848423588720590862) (lf 3187075)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 14832803989) (lf 3375425)) (node (lf 981886983818403978) (lf 1116994424628740264) (lf 12986944728738332016672) (lf 3424627)) (node (lf 1876149) (lf 12027628456416746422278) (lf 132507057856721) (lf 126454307012636))) (node (node (node (lf 1171471) (lf 15033213024) (lf 1171471) (lf 1171471)) (lf 25841409253391) (lf 53331750412305) (lf 3211543)) (node (lf 954862087250813074) (lf 16443154611) (lf 1794139) (lf 3162443)) (node (lf 1288047087359016974) (lf 102816351084699) (lf 1876195) (lf 3408255)) (node (lf 100617059360903) (lf 7047159881) (lf 1666395090623021106) (lf 15033720928))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 14027399305) (lf 16309313747)) (node (node (lf 3154255887) (lf 136354475212896) (lf 3154255887) (lf 3154255887)) (lf 97318524510375) (lf 132505178595533) (lf 3359007)) (node (lf 3691192343) (lf 16443220149) (lf 12765570287955624935450) (lf 3457359)) (node (lf 1318945) (lf 1548349) (lf 1612345848116297798) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 12416524425) (lf 119860459298954) (lf 66528306077785)) (node (lf 927820697673220230) (lf 11215841098488869093392) (lf 8265082710607389065360) (lf 3244331)) (node (lf 101715631349911) (lf 101167352135830) (lf 6241869853) (lf 3539291)) (node (lf 88521223381137) (lf 103916332482716) (lf 136905372803303) (lf 136349106503696))) (node (node (node (lf 1812062219) (lf 15369453626) (lf 1812062219) (lf 1812062219)) (lf 837765199746654370) (lf 15906611405) (lf 16242131130)) (node (lf 7674638256168252850312) (lf 63225878437907) (lf 5973385299) (lf 3408183)) (node (lf 6107389979) (lf 8120639513) (lf 6510338139) (lf 3211625)) (node (lf 1859747) (lf 11953940565911115726914) (lf 199018853187658) (lf 136349643374616))) (node (node (node (lf 86321394720907) (lf 126457662455886) (lf 86321394720907) (lf 86321394720907)) (lf 12685025453) (lf 113813078204559) (lf 3285391)) (node (lf 14161240211) (lf 3825639475) (lf 14094483606) (lf 3522881)) (node (lf 121506572181645) (lf 33539064487979) (lf 15101198496) (lf 3375481)) (node (lf 56628540153895) (lf 15503843527) (lf 1085497268139327664) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 50033081294923) (lf 8121131123)) (node (node (lf 3154239495) (lf 1966309) (lf 3154239495) (lf 3154239495)) (lf 792729753094504590) (lf 114912858284177) (lf 3490079)) (node (lf 100615582834835) (lf 31339772796967) (lf 121510733439131) (lf 3244369)) (node (lf 6509830173) (lf 499771) (lf 128108608643271) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 32438747504683) (lf 6241755211) (lf 1693419988130267192)) (node (lf 79724190736521) (lf 132503030849705) (lf 63228026200147) (lf 3408175)) (node (lf 828746454143238280) (lf 1515577) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 88521156264080) (lf 3825606689) (lf 136904835915945) (lf 95667712540696))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 1417261) (lf 1695823) (lf 7315628093)) (node (lf 3422740499) (lf 102816619602099) (lf 7852466261) (lf 3211577)) (node (lf 102814874558603) (lf 136901614297269) (lf 778331) (lf 3441003)) (node (lf 1417379) (lf 1745101) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 112710479093899) (lf 123159932829786) (lf 112710479093899) (lf 112710479093899)) (lf 15906349229) (lf 114363102445710) (lf 3449251)) (node (lf 86321931657363) (lf 3825639445) (lf 66526963769429) (lf 3227973)) (node (lf 8117414157133615939732) (lf 11584825526706189451290) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 1990771) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 119858445107246) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 5302214667) (lf 112434528969722038816768052)) (node (node (lf 96216999387275) (lf 16644874360) (lf 96216999387275) (lf 96216999387275)) (lf 96768768655502) (lf 132506252353741) (lf 3227941)) (node (lf 12282175639) (lf 1396146674501828630) (lf 990912328639266970) (lf 3293523)) (node (lf 270353) (lf 4094074909) (lf 127558852821158) (lf 113259361976336))) (node (node (node (lf 110510650499207) (lf 16107618358) (lf 110510650499207) (lf 110510650499207)) (lf 3959808043) (lf 7315628109) (lf 16712106216)) (node (lf 114909770817679) (lf 1080961228892078224) (lf 14698586323) (lf 3178801)) (node (lf 1946378251) (lf 8120639543) (lf 121510733455517) (lf 3539297)) (node (lf 1335331) (lf 175925618933792) (lf 136904835670185) (lf 113259898847256))) (node (node (node (lf 13624254603) (lf 15435874371) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 43435743043599) (lf 208914457788476)) (node (lf 5570453523) (lf 102816619585683) (lf 16443416787) (lf 3506491)) (node (lf 120409073868939) (lf 136901614280857) (lf 12986944728738600517712) (lf 3482023)) (node (lf 1876137) (lf 1630279) (lf 131957302001868) (lf 123155772080156))) (node (node (node (lf 112711552868493) (lf 16107913306) (lf 112711552868493) (lf 112711552868493)) (lf 26941189349415) (lf 44535523155985) (lf 3383707)) (node (lf 99516339658901) (lf 12416622771) (lf 66526963769369) (lf 3162439)) (node (lf 2214813719) (lf 1414162721943142426) (lf 860261) (lf 3539325)) (node (lf 127005338443943) (lf 7047028807) (lf 1666395641519816786) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 126455514972206) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 120410282221707) (lf 1117027414004498644)) (node (node (lf 113811198713999) (lf 16242311282) (lf 113811198713999) (lf 113811198713999)) (lf 3288719401) (lf 123709085524113) (lf 3162407)) (node (lf 1253401) (lf 101717107957911) (lf 6510321755) (lf 3359067)) (node (lf 6509830173) (lf 103916399665309) (lf 66527500755017) (lf 15369109520))) (node (node (node (lf 110512261177481) (lf 113262180548666) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 15906480331) (lf 16712007864)) (node (lf 6493974569610265067656) (lf 63225878454323) (lf 14698569875) (lf 3309875)) (node (lf 3959644179) (lf 8120639541) (lf 1008927827197329612) (lf 3424615)) (node (lf 811043) (lf 811075) (lf 7315677259) (lf 15369175064))) (node (node (node (lf 11476885643) (lf 119860592590926) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 12322848423038629232654) (lf 3195139)) (node (lf 14161191059) (lf 8929043885775664726162) (lf 16443416725) (lf 3408193)) (node (lf 981886983751221386) (lf 1116994424628740248) (lf 123709890896033) (lf 3539315)) (node (lf 1026919682631073954) (lf 12027736542807803314182) (lf 132507057856689) (lf 16107405340))) (node (node (node (lf 1140973579) (lf 15369764960) (lf 1140973579) (lf 1140973579)) (lf 1360113478899417126) (lf 53331750395921) (lf 3244315)) (node (lf 954862087519248530) (lf 12685090997) (lf 51133398212635) (lf 3244363)) (node (lf 1288081172622163990) (lf 12550824107) (lf 1908965) (lf 3441023)) (node (lf 127005875364007) (lf 14027399367) (lf 16443662563) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16241680498) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 15638012041) (lf 16309182643)) (node (node (lf 5301739535) (lf 15435874405) (lf 5301739535) (lf 5301739535)) (lf 97318524510351) (lf 114912858316945) (lf 3408159)) (node (lf 3691175955) (lf 16443154581) (lf 12765570287405265141786) (lf 3490127)) (node (lf 2214830105) (lf 4094124085) (lf 1612345848116297766) (lf 85771570872336))) (node (node (node (lf 10134610055) (lf 12214362166) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 119860593516682) (lf 66528305946681)) (node (lf 1187857) (lf 97318524526737) (lf 8855378520966094717072) (lf 3309867)) (node (lf 101715094462601) (lf 828762948696850582) (lf 6510321749) (lf 3342685)) (node (lf 123705863938201) (lf 103915929829532) (lf 132506789404873) (lf 85772107743256))) (node (node (node (lf 2885804043) (lf 126456320278586) (lf 2885804043) (lf 2885804043)) (lf 783720904639398026) (lf 14832738445) (lf 7852630109)) (node (lf 7674638256168252833928) (lf 92484965266054652776169490) (lf 6241820755) (lf 3424567)) (node (lf 85232590957988797898440714) (lf 66524279021593) (lf 6510338127) (lf 3309929)) (node (lf 827445) (lf 1679561) (lf 199018853187626) (lf 10469269532))) (node (node (node (lf 95117487743115) (lf 16107814990) (lf 95117487743115) (lf 95117487743115)) (lf 11879686285) (lf 114363102478534) (lf 3293443)) (node (lf 14161436819) (lf 4094074931) (lf 1720470) (lf 3547567)) (node (lf 121508719730837) (lf 33539064487963) (lf 123709823778976) (lf 3424633)) (node (lf 30239724199943) (lf 13893165191) (lf 132506990543024) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 6107537483) (lf 66528306159701)) (node (node (lf 5301723143) (lf 16241279077) (lf 5301723143) (lf 5301723143)) (lf 96768768688294) (lf 132506252353743) (lf 3522847)) (node (lf 10268893331) (lf 31339772796951) (lf 14832853195) (lf 3260753)) (node (lf 2214797329) (lf 33539064504349) (lf 128108608413863) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 3154485291) (lf 6241787981) (lf 1693419988130136120)) (node (lf 88520417992841) (lf 132503030849681) (lf 63228026183699) (lf 3440943)) (node (lf 828750302635278472) (lf 3825655861) (lf 123709890978005) (lf 3440993)) (node (lf 123156108116120) (lf 175925887434800) (lf 136905372803273) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 13825065027) (lf 9597722763) (lf 9597722763)) (lf 3288703019) (lf 44535523139655) (lf 208914994790492)) (node (lf 5570224147) (lf 100617462112403) (lf 5973385237) (lf 3359035)) (node (lf 120407060603019) (lf 101717107875993) (lf 778319) (lf 3457387)) (node (lf 1482915) (lf 1876173) (lf 893005) (lf 102265050841116))) (node (node (node (lf 112711552835723) (lf 14630559834) (lf 112711552835723) (lf 112711552835723)) (lf 15906218125) (lf 113813011087502) (lf 3482023)) (node (lf 99516071190675) (lf 7852204085) (lf 53332287332377) (lf 3260741)) (node (lf 8117414157133615939724) (lf 1414163272303001642) (lf 126459139874978) (lf 3375485)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 64329148555315) (lf 1335363)))) (node (node (node (node (lf 1543626759) (lf 123156980039726) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 99739700883462732043010058) (lf 136905641320661)) (node (node (lf 113809185431691) (lf 16108011622) (lf 113809185431691) (lf 113809185431691)) (lf 96218677297294) (lf 123709085556881) (lf 3260709)) (node (lf 12282159251) (lf 1396146674501730326) (lf 1810525) (lf 3342675)) (node (lf 6509830161) (lf 499765) (lf 127558852591782) (lf 119856431841296))) (node (node (node (lf 110511187370119) (lf 133053121708086) (lf 110511187370119) (lf 110511187370119)) (lf 3154468875) (lf 6241755149) (lf 136905574121656)) (node (lf 97316510998665) (lf 1466419) (lf 16309199059) (lf 3211569)) (node (lf 3959660571) (lf 66524279136297) (lf 121510733389981) (lf 3309923)) (node (lf 319523) (lf 581699) (lf 8855486620552901755048) (lf 119856968712216))) (node (node (node (lf 10403045515) (lf 1966147) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 12322848423588720623686) (lf 3129438)) (node (lf 10134659219) (lf 133603213631667) (lf 14295916693) (lf 3522875)) (node (lf 981870491076804746) (lf 136901614182553) (lf 12986944728738600517664) (lf 3359091)) (node (lf 1482925) (lf 56630151028807) (lf 131957302001836) (lf 10469810204))) (node (node (node (lf 112711552966797) (lf 133055537627226) (lf 112711552966797) (lf 112711552966797)) (lf 26941189349391) (lf 53331750412361) (lf 3244303)) (node (lf 117108525703317) (lf 12685058227) (lf 66526426767385) (lf 3211591)) (node (lf 2214813711) (lf 12685107379) (lf 893029) (lf 3359103)) (node (lf 100616656707719) (lf 5973352521) (lf 1666395641519816754) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 16107552814) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 120410416439435) (lf 1103514964915290292)) (node (node (lf 113811198697611) (lf 16644964472) (lf 113811198697611) (lf 113811198697611)) (lf 3288719377) (lf 132505178546321) (lf 3211559)) (node (lf 48932092846089) (lf 101717107859607) (lf 53332555816989) (lf 3391835)) (node (lf 2214797329) (lf 103916399599773) (lf 66527500754985) (lf 126453501706256))) (node (node (node (lf 900812294115631238) (lf 119859250413626) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 14832771277) (lf 1990875)) (node (lf 7674566190327676371080) (lf 32439284424723) (lf 16309182611) (lf 3326259)) (node (lf 6107127827) (lf 66524279119897) (lf 1008927827197329564) (lf 3457383)) (node (lf 1368227) (lf 630857) (lf 7315677227) (lf 126454038577176))) (node (node (node (lf 13624369291) (lf 123159127523406) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 114912858300615) (lf 3219847)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 1098999269653364884) (lf 3440961)) (node (lf 1286173) (lf 1116994424628641944) (lf 15101296848) (lf 3309941)) (node (lf 1368103) (lf 13893181639) (lf 132506789224625) (lf 133051376877596))) (node (node (node (lf 43431850270731) (lf 126458870415456) (lf 43431850270731) (lf 43431850270731)) (lf 1360113478899417102) (lf 53331750363153) (lf 3293467)) (node (lf 1237015) (lf 12416622741) (lf 50033349713947) (lf 3342667)) (node (lf 1288081172622163982) (lf 12550824091) (lf 1941733) (lf 3473791)) (node (lf 127005338427527) (lf 15638012103) (lf 16443662547) (lf 15436374118))))) (node (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1044949476249747592) (lf 1099011914909499570)) (node (node (lf 3154239499) (lf 15436914790) (lf 3154239499) (lf 3154239499)) (lf 97318524477583) (lf 123709085573321) (lf 3440927)) (node (lf 3691175943) (lf 9002857885867424759956) (lf 121510733439179) (lf 3539279)) (node (lf 2214830097) (lf 4094124077) (lf 1612345848116068390) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 113261912113206) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 1679437) (lf 66527500640313)) (node (lf 44532435656719) (lf 132503030849709) (lf 8855446076609772716176) (lf 3326251)) (node (lf 720660063086346376) (lf 101167352037526) (lf 6510321741) (lf 3318163)) (node (lf 123705863938193) (lf 4094107697) (lf 132506789404841) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 16107651130) (lf 5033287691) (lf 5033287691)) (lf 837764100167843978) (lf 15906480269) (lf 7852630077)) (node (lf 1204243) (lf 92487031301390908245950482) (lf 7852433491) (lf 3473719)) (node (lf 102814874558611) (lf 94300641405253634983526424) (lf 794719) (lf 3342697)) (node (lf 10773348927599370633250) (lf 1745097) (lf 199018852991018) (lf 10940022812))) (node (node (node (lf 112709673787531) (lf 133054732320846) (lf 112709673787531) (lf 112709673787531)) (lf 15906250925) (lf 936862535504150670) (lf 3326211)) (node (lf 7748434236364146507923) (lf 7852171315) (lf 1622166) (lf 3178821)) (node (lf 6936696433977169445004) (lf 33539064422427) (lf 1859683) (lf 3449251)) (node (lf 56628540203047) (lf 127007486173319) (lf 132506722107568) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 11677491246) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 6107553867) (lf 7852679253)) (node (node (lf 5301985295) (lf 16242221170) (lf 5301985295) (lf 5301985295)) (lf 792729753094504590) (lf 123709085573265) (lf 3178789)) (node (lf 100615582834823) (lf 31339772698647) (lf 14698569931) (lf 3162451)) (node (lf 270361) (lf 4094124085) (lf 127008828350631) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 15369420854) (lf 13356032135) (lf 13356032135)) (lf 3959791659) (lf 7315529805) (lf 1693419987324829752)) (node (lf 97316511015049) (lf 132503030833297) (lf 12470404363979179180050) (lf 3457327)) (node (lf 828750302635262088) (lf 3825655849) (lf 123709890977997) (lf 3490145)) (node (lf 123156108116112) (lf 175925887434784) (lf 136905372803241) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 14630469699) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 44535523139599) (lf 208914994790460)) (node (lf 3422773267) (lf 133602945179827) (lf 7852499029) (lf 3391803)) (node (lf 120409073885339) (lf 136901614297257) (lf 1843297) (lf 3539307)) (node (lf 1417385) (lf 1876181) (lf 892973) (lf 113260167282716))) (node (node (node (lf 95118293082253) (lf 15369715802) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486540) (lf 1712209) (lf 3514795)) (node (lf 117108257235091) (lf 7852236853) (lf 66526963769417) (lf 3293509)) (node (lf 8117414155484147122316) (lf 1414163272303001626) (lf 133056209641634) (lf 3391869)) (node (lf 88859811120682653817520134) (lf 5436416071) (lf 64329148424243) (lf 13825064995)))) (node (node (node (node (lf 2617368583) (lf 11677769774) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 120410416455883) (lf 136905641320629)) (node (node (lf 96216999387271) (lf 133056342933606) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 132505178579089) (lf 3309861)) (node (lf 12282159239) (lf 1396146124410372118) (lf 53332555817045) (lf 3178841)) (node (lf 794657) (lf 499757) (lf 127008761233574) (lf 123154966773776))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 3959775243) (lf 14027432139) (lf 16712106168)) (node (lf 114909770817677) (lf 32439284441139) (lf 14295916691) (lf 3162419)) (node (lf 6107144219) (lf 66524279136281) (lf 123709890928797) (lf 3359079)) (node (lf 352291) (lf 614467) (lf 9150634525732254580904) (lf 123155503644696))) (node (node (node (lf 11476787339) (lf 16241279043) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 12322848423588720623630) (lf 3162371)) (node (lf 10403094675) (lf 133602945163411) (lf 16443482325) (lf 3350935)) (node (lf 981886983818403986) (lf 833265998702641304) (lf 12986944728738600452128) (lf 3391859)) (node (lf 1876141) (lf 56630151012359) (lf 130307430383788) (lf 15369207836))) (node (node (node (lf 918828891648401546) (lf 136354072559706) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189316623) (lf 44535523123217) (lf 3490065)) (node (lf 810733705035423890) (lf 12148170901) (lf 12691900403601361141784) (lf 3342663)) (node (lf 1812127759) (lf 12685107371) (lf 958565) (lf 3383707)) (node (lf 127005875314855) (lf 7047094345) (lf 1666395641519685682) (lf 15033172003)))) (node (node (node (node (lf 10134560903) (lf 133052584837166) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 119860593524939) (lf 1117027413064843444)) (node (node (lf 113811198697607) (lf 136355683172466) (lf 113811198697607) (lf 113811198697607)) (lf 3288702993) (lf 132506252353681) (lf 3309863)) (node (lf 84122774184073) (lf 100617327796375) (lf 6241869909) (lf 3473755)) (node (lf 6509830169) (lf 103916332548268) (lf 13282128667113555558440) (lf 16107307024))) (node (node (node (lf 900812294652502150) (lf 123157785346106) (lf 900812294652502150) (lf 900812294652502150)) (lf 102815948431499) (lf 15906513101) (lf 1990843)) (node (lf 7674638247921714299016) (lf 63225878470707) (lf 1089990970819895442) (lf 3375413)) (node (lf 3959644171) (lf 3825541145) (lf 1008927827197264028) (lf 3539303)) (node (lf 1400995) (lf 696397) (lf 7315480619) (lf 16107372568))) (node (node (node (lf 13624500363) (lf 13825253454) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 114912858300559) (lf 3227907)) (node (lf 12013723795) (lf 8929061901273685835922) (lf 14161600663) (lf 3473729)) (node (lf 85837127663781805736280084) (lf 1116994424494424216) (lf 15101296800) (lf 3342709)) (node (lf 30239724216359) (lf 15503794375) (lf 132506990739664) (lf 136349911810076))) (node (node (node (lf 1140973575) (lf 16107962464) (lf 1140973575) (lf 1140973575)) (lf 1360113478899384334) (lf 12396576851988690042896) (lf 3326235)) (node (lf 1677910035) (lf 16443187381) (lf 12765570287955625001034) (lf 3359055)) (node (lf 1288081172622131214) (lf 12550758555) (lf 2007269) (lf 3506559)) (node (lf 127005875298439) (lf 13490512009) (lf 134706483716307) (lf 1966115))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x160a450c4b909c1 0x11a2451c3b50776 0x1382452c46d07f6 0x1cda453c58307a6) (w 0x1ddc34147378eee 0x5ec454c6d90d07 0x1cec3b386ac9157 0x22b627987bc8d5b)) (q (w 0xec2457c7770db1 0x13cc3df48b19152 0x5ea459c89d10fe 0x121423448b58286) (w 0x19c437148b78136 0x2264456887c8dc7 0xecc33786e0915b 0x1d9c3b248b98d16))) (q (q (w 0x20fa36ec6dd0ecb 0x1ddc35448bb8286 0x22fe2a38558917b 0x1952460c6830e51) (w 0x1dd2461c6730eea 0x231e39488c58eee 0x232e2ac88c98caa 0x1a5a366c7770d99)) (q (w 0x23360e386ef0e4e 0x19b439e48cf8786 0xc8a469c58911a3 0x23143b148d5842e) (w 0x1aa246bc655118b 0xcac19146a9915e 0x236e10d85b891b3 0xf4246ec02508d5)))) (q (q (q (w 0xc8a242c4850916 0x1a3246fc10b05ae 0x1cc433b468d8ce2 0x23860f3827a8cef) (w 0x19bc3bfc77f0ca9 0x1a22472c68b11c7 0x1f6a473c6af0ea6 0xe243e848e98712)) (q (w 0x77419448eb875e 0x44427348ed8b12 0x23c60a1817c91df 0x152c43548f3832e) (w 0x8cc13e48f58a8e 0x65c0c9879691ef 0x23ee1f1887091f3 0x1a3c35bc7690d6d))) (q (q (w 0xc42163c1c7058e 0x16342db48fd8666 0xe2c1d648ff87fa 0x24061fd84e6875b) (w 0xfac481c48307a1 0x40c0bf490587f6 0xbcc16c49078322 0x242636686d885b3)) (q (w 0x65c1c583af06da 0x243624685de9217 0x18ea487c1fb0b25 0x22a40bf49118b46) (w 0x12342b149138762 0x197438c84f6922b 0x1c66339876c8cbb 0x1b84397c7310e5d))))) (q (q (q (q (w 0x1c0a48cc557122f 0x24763be891b8ea6 0x1c1248fc4990ac5 0x19ac36247058e62) (w 0x230646085569243 0x248e3b787710db5 0x53400849258762 0x1ddc38d49278292)) (q (w 0x24ae33786d29253 0x1a14496c7710d9d 0x24ae4958720925f 0x249e3f589271079) (w 0x52c3fac7f50021 0x249e493814f028e 0x42498c7f90021 0x121c1e847eb8fd6))) (q (q (w 0x24d61f184649267 0x1952499c52f1265 0x19ae335877b8ef6 0x9fc336c66d0d5d) (w 0x2c0ab46df8dbe 0x12041e8415782b2 0x1b643bb86c082b3 0x1a1a49bc3150d83)) (q (w 0x1f9c00846879242 0x24e63a9877c8fcf 0x9fc357c6550d5e 0x1ac633886b09277) (w 0x1dba49ec1fb0651 0x19bc345493f8ee2 0x20ac19988828cdf 0x1b2c3b586908d17)))) (q (q (q (w 0x198c35c4941838e 0xf0a331c6950592 0x19a434c49438dce 0xbac4664669838e) (w 0x245c1d842eb8786 0x233625d84e48d33 0x25160de81c10651 0x1bfa36fc6df0761)) (q (w 0x251e39486ff8eee 0x1a224a4c7710e39 0x253622c894b9236 0x19761e1865d0dd1) (w 0x253e408894d02fd 0x11ac23280590141 0x14bc0ab806092a3 0x153440849538872))) (q (q (w 0x255e0fd829492ab 0x19541d888af0ee9 0x1f224adc39912b3 0x984146495d8732) (w 0x257e24682a70bca 0x5fa4b0c54d10d1 0x25041a348b99172 0x1f8c00849419122)) (q (w 0x25164a2801092c7 0x21f23f8c7f10021 0x15a444049658a8e 0xbdc07d49678a8e) (w 0x25ae2a3887a92d3 0x21aa3fcc5470ff1 0xa424b6c7d3026e 0x25c604e896f8482)))))) (q (q (q (q (q (w 0x25ce13f88e702fd 0x13924bac9050bcd 0x6f41014977896e 0x178420085b68407) (w 0x4d43ec49798bca 0x23940bf497b908a 0x15ec2bf863492fb 0x1f4c291886a92ff)) (q (w 0xf1c1e584a69303 0xe441198370894f 0xd740e8835a9307 0xd7614e83b286b7) (w 0x2ea3acc7670eb1 0x1d524c2c05100ae 0xf9423549878eee 0x262e49183ae9313))) (q (q (w 0x12cc1e8498d8ca2 0x1d5c3b886c2931f 0x1c6638c87548d87 0x175a3aac225080d) (w 0x1b641d749918afa 0x2656484836e9327 0x1da432b4997875e 0x71c001868f1333)) (q (w 0x267611682351337 0xc4a4cfc7710ead 0x1792361c5f50d86 0x8cc14049a1852e) (w 0x1d5c3b887389347 0x9f435483b08eaf 0x269614e838b0d53 0x195e32c86570005)))) (q (q (q (w 0x17da32cc02d08d5 0x96c12349a78c16 0x1aae3b886aa9353 0xccc3e146cf8d9e) (w 0x24241b849ab8662 0x20824d6c3af1213 0x202a4d7c84b0466 0x12241e849b18666)) (q (w 0x26d60f382809367 0x1622338c6710da9 0x153442e46d583ce 0x8a414a49b78a8e) (w 0x26ee2a387b69373 0x424dec5471055 0x1b0418947f98ff2 0x43427146c1875e))) (q (q (w 0x1c3c3b4868e937f 0x151c40a49c1838e 0x1d363a9874c9387 0x98c14849c58da2) (w 0x85414849c784ba 0x272e15f836e9393 0xdc24e6c2330b8d 0x1d224e7c5c7138a)) (q (w 0x27142e249d18ee2 0x19c41b649c586e2 0x9f4355874893a7 0x172c2ef46ab8b92) (w 0x1c3e3b4870e8e93 0x1da437c49d58dce 0x24ce29689328df3 0x15724ebc55f0ac6))))) (q (q (q (q (w 0xa743cf49d9891a 0x139a4eec81d13b7 0x117427349df87ba 0x13941e884d10aba) (w 0x1d9c39d49e193be 0x1d9e46a82028e77 0xf4246ac3e308d9 0xf7423249e38a5e)) (q (w 0x279e01784e693cb 0x75415949e98056 0x179411085b693d7 0x172c4d049ed8bbe) (w 0x27c615a832893df 0xf424f9c1cf06bd 0xbfc30e49f589a2 0x278a4fbc6330c76))) (q (q (w 0x117427049e38a5a 0x27ee2cc863a93f3 0x8942da49fd8656 0x18ea4ffc6330c6e) (w 0x1d342e34a018442 0x56624381589407 0xca2502c48d08c9 0x1ea400847678ece)) (q (w 0x19cc3b686528f53 0xc4cc86e68ce7 0xaf44cd46e78786 0x13442af42b7856e) (w 0x72400842bd89ca 0x266624c83d08393 0x281e319857f13ed 0xca2504c2331389)))) (q (q (q (w 0x10f42af4a0b85aa 0xcac1904a0d8ac6 0x15b62bc856c941f 0xee0e9803b07a1) (w 0x14fa34cc6990aa9 0x11b229ec53d0796 0x26541d8453f80ba 0x18cc11286369423)) (q (w 0x2856041878c9427 0x198c0e34a179016 0x28663b886848cc7 0x231632a88c50c59) (w 0x23242aa4a1b8c16 0x287e4a48778943b 0x146c510c65509fe 0x10443734a238a86))) (q (q (w 0xfec2ca440b8816 0x1a1c0bf44118802 0xe641d745958626 0x157c0d384a48d0f) (w 0x28961e583c70aba 0x17e22ebc4430bad 0x1c6a513c5c906d2 0x1372339c4ff0ce6)) (q (w 0xffc01f4a2989be 0x28b61118a2b8046 0x1c72517c5a30bcd 0x140c45a8a199432) (w 0x124c4cc4a318286 0x103c09b85029333 0x177c13385d69467 0x4d40bd4a358bce))))))) (q (q (q (q (q (q (w 0x1e0c0c387a4946f 0x28ee1f184e89473 0xa5251ec51b0a05 0x15423449c99392) (w 0x19ac3624a3f80ba 0x23940bd466b8626 0x290603180608d8b 0x290e0fb85a70b25)) (q (w 0x1eaa522c4750ab1 0x1de432a4a478322 0x292e2948a1c9493 0x1de2526c51b1439) (w 0x1dbe32a876f0ee2 0x1bc41e14a4f8c9a 0x29463b6864e8de3 0x1cf632a89390e79))) (q (q (w 0x44c3d549398b06 0x2956237855c94a7 0x155a491c9230ca5 0x11a43948a5788de) (w 0x296e1c5880c94b3 0xdcc52ec6710f01 0xfac2704a5f8caa 0x1b2637286c894c3)) (q (w 0x1b96270802d09c9 0x298e234802908c9 0xc5a532c02508d9 0x1b945304a678d92) (w 0x29a61a7863a94c3 0xc84191802b0405 0x29b63be865494d7 0x29be221843f0ab9)))) (q (q (q (w 0xc8a317c8d70c5d 0x85c31d48d781c2 0x164a538c5ab0b26 0x1bac1e14a7383ee) (w 0xf9e1f385968dd7 0x236e2c888db0b2d 0x155a53ac5a30c65 0x4345234a778e52)) (q (w 0xdca3f1c7e30022 0x65c2ab4a798286 0x1dd43bb872914f7 0xc405e47758caa) (w 0x29f610d85b48eef 0x140a53fc6090ca1 0x1bbc1e14a818286 0x2a0e2a586548ddf))) (q (q (w 0x160c2c4820d0b41 0x139408687aa841b 0x251c2ab4a8589e6 0xf0a4a3c08508ae) (w 0x1cc439049d593aa 0x297652e86548e63 0x160a38dc8af0e35 0x1dc0b748af8b32)) (q (w 0x2a2624689ec950f 0x294a52eca5d06dd 0x155a4d8c9b10686 0x231e28d8a83118e) (w 0x1454464c8c90aad 0x195450f850094a7 0x2a0e1f184e0943f 0x1c82545c5a30bbd))))) (q (q (q (q (w 0x2144be472191c6 0x247648e865491c7 0x10dc2ae4a8d88aa 0x4dc2804a8f8872) (w 0x19543bc87710e3a 0x1c7629c87c90a2a 0x11623bcc08502f9 0x1d4c273870307a6)) (q (w 0x19544be877d01fa 0x25340be4703810a 0x2143c54753810a 0x36606c89688efb) (w 0xb722b6c1c30ad9 0x6f410042dd8382 0x81e0de82068403 0x187230dc57f0c35))) (q (q (w 0x70c2b7461d8afe 0xb6e0e082da8adf 0x91a121c1bf0485 0x6fc1224247837e) (w 0x8160de8204848b 0x23fa16fc1c105bd 0x15fc30f48ff8af6 0x9260df82488c3f)) (q (w 0x16e22dac57b0b69 0x15f42e945b98af6 0x17562be85d48ba7 0xb622dbc57b0b6d) (w 0x6fc4d442d98382 0x167e2b9859e929b 0x10521edc3b507b5 0x15cc2d04415876e)))) (q (q (q (w 0x184e2bb86128b43 0xb12164c1b90591 0xee425742c58372 0x12c61dc84b0895f) (w 0x7ba11cc1b70471 0x6d40f641ef836a 0xf661da83d883db 0x241a2b5c1bb0ad5)) (q (w 0x4344bb49078a8e 0x22d62a588b492d3 0x23ca4d4c5431479 0x6e416348f38a8e) (w 0x25064038940858f 0x254a512c5371449 0x6dc4ce49538a72 0x102e1db840a933b))) (q (q (w 0x1d4a51ec5431499 0x151c46347538a9a 0x253e4aa894e918f 0xa332c6650005) (w 0x196c00146678cce 0x197e32f80028cb7 0x71a001c6610005 0x1a440e346618d1e)) (q (w 0x1a4634981c68d1f 0x71a349c695038d 0x1afc17841c78d2e 0x1a5637483c285e3) (w 0x19521e1c6ed0785 0x1dc434046558f02 0x1a5e3b486f28d03 0x1a8234dc7690d35)))))) (q (q (q (q (q (w 0x1dac32d46a18ed2 0x1a3e3b5868e8cb7 0x197a34ac76b0d29 0x1d84348465f8ec2) (w 0x1afe3b086ea8d23 0xa374c7510e19 0x1d4434940038ea2 0xf0e3a883c28d27)) (q (w 0x1c4a33ec7270cf9 0x1c9c33246eb8e4e 0x1bb639386ee8ccb 0x1a9a33fc6d70cfd) (w 0x1b5c35e46a78dae 0x199e36b86668d7b 0x420dec1bd0021 0x70c00841cd839a))) (q (q (w 0x6ce0d980108387 0x420dfc1bf0021 0x72c00841c18382 0x1b5e3f680108397) (w 0x42377c7fd0021 0x200400846f3900a 0x1c4e3e380108e1b 0x42393c8090021)) (q (w 0x240ed40118f12 0x3600681da8013 0x15aa007c00f03b5 0x15ba0edc5710776) (w 0x86c47f456b8af2 0x1d462a58a308adf 0x15723b0c44512a5 0x252438047698872)))) (q (q (q (w 0x73c2db85e68e03 0x27b43b5c99104ce 0x20742e58a888ee3 0xdbc366876d0ca6) (w 0x14dc3e481390722 0x20723c0c8190a2a 0xad43c0878993b2 0x18dc18d82d88f03)) (q (w 0x139453080df0f02 0x181c409881907a2 0x1e062b6863f101a 0x29823e3c54b1185) (w 0xf443c084d70f12 0xe9c31547819032 0xf4425a87808fdb 0x80a3c0c63d1032))) (q (q (w 0x240e040218042 0x124c40e47fd801a 0x1e42a5897c9003 0x12040c1841908d2) (w 0x283407e80df12c6 0x181c27286e514c2 0x201640987810ada 0x152c400871d0ab9)) (q (w 0xe241d7471d8952 0x204c38e87809013 0x103c510471d900a 0x23fe22185e4900b) (w 0x12062ae848114c1 0x254e2cd859d119d 0x1f1e40987c70ed9 0x1f243e383990ca1))))) (q (q (q (q (w 0x1c7430485150a72 0x12063c084810f02 0x1e0600380e10ecd 0x171a3e3c8c30db1) (w 0x17f42404a2186ce 0x3f427244818e3a 0x28c633286ba8e3b 0x5f2240c63d0901)) (q (w 0x108a526c45b1296 0x11ac2328a8980b2 0x2a4e54188109523 0x177c2f382671321) (w 0x13841e98a8c952b 0x2a6625a8a82952f 0x1d4254dc3970cd1 0x115423785630306))) (q (q (w 0x138427283d301fa 0x4e4281871f1236 0x145429b84d10f92 0x29d254ec40f101a) (w 0x12d454b4a9f8c2a 0x103c54e855d08de 0x18fc40c83d11022 0x120454c863d1026)) (q (w 0x2a4a54bc81907a2 0x204c54b84b50a92 0x20641e884810c7a 0x127c3be84569527) (w 0x148c5194a9788de 0x2a8649183b0953b 0x296a48ec91d08ad 0x1f1c1d94aa38c7e)))) (q (q (q (w 0x103c49a8810954b 0x199c38a4aa78812 0x3c00489628e2b 0x2a9c2404aa9801a) (w 0x140a240ca93087a 0x4e428a84810e42 0x18fc40685390f92 0x200454941399526)) (q (w 0x28d209cc1390aba 0xad446c44818b46 0x172c14b8aa09003 0x23662d185df0bce) (w 0x4e4549c63d1025 0x2a862a588128273 0x116209cc1390c7a 0x102a553c08107ae))) (q (q (w 0x1f1c1d74aab895a 0x194c2e585e4955b 0x1dbc3284aaf852e 0x175c0e785b69563) (w 0x298424689ed152a 0x207440c83d109a2 0x17cc2dd864c9567 0x116a55ac93f09fe)) (q (w 0x252454e4ab79236 0x2a0c4088ab99492 0x14dc3e484d11566 0x20641e8852d1026) (w 0xf4429688130a96 0x17bc3284ab39032 0x206c2b489388bdf 0x13841e9881d14ea)))))))) (q (q (q (q (q (q (q (w 0x166409c881f09a2 0xf4426b8ab30c66 0x14b4409854b1032 0x194249cc81907a2) (w 0x182c2918399124a 0x2ace07e84e6924b 0x6f255dc1370f91 0x1bb43a24abd804e)) (q (w 0x1a3c3a1859e957f 0x2b0e02c89629583 0x2a5a562c4b314c1 0x253a54bc77f0e0a) (w 0x4dc3e481a70efa 0x1df640881830d8a 0x1df24a7c40f1519 0x138427283d301fa))) (q (q (w 0x1574237855f0f12 0x289455d85048efb 0x103c3bf8a970e62 0x1df4254855d1022) (w 0x1e2440c83d11272 0x4d43bc477d9272 0x1ad439282a30a56 0xcec2e6868f0cd2)) (q (w 0x1944327820f04ae 0x1a341c583b1075e 0x230c32a86d90eda 0x60c2a787e1102e) (w 0x1e24408452b8c16 0x204c320880d0a56 0xf44260855f0efa 0x207c41089391032)))) (q (q (q (w 0xad42fa452b8272 0x2a363c489548e4b 0x2982295c9390a56 0x12a42724a9789a6) (w 0x18dc2d18a969577 0xe2c1d7832b0c76 0x2a5e0c188c30db2 0xcac563c6090c6d)) (q (w 0x1392565c6511593 0xe2c4ac4acd863a 0x3f425984e4959f 0x28943e481350d8a) (w 0x157c320880d0306 0x204c49c881907a2 0x24e42af8a970efa 0x2034295881907a2))) (q (q (w 0x1e243be88130c82 0x14ae49c8a8d1272 0x3943c0477d941a 0x1e2614b89248f03) (w 0x110c29c85e50f92 0x60c40e84930aba 0x2084409852b0efa 0x177a3bec139103e)) (q (w 0x12a427049398b32 0x2aa2512c4ff07a6 0x27542584a8d9032 0x2a5e00c83da93ab) (w 0x18a4554c2130b3d 0x12a44024ad1918a 0x5d42ab4ad394c2 0x1c14397850308ae))))) (q (q (q (q (w 0x103c524877f1292 0x2a361578a8c95ab 0x115c22a86f5152d 0x2b5e27785510d2a) (w 0x12fa56cc19f075d 0x2b6e27384e101c2 0x16942c84add87be 0x199a570c3df15bf)) (q (w 0xf4c0a0845b011a 0x1c143f0880f09c2 0x1dfc398840f0a06 0x1bc440284ad0952) (w 0x13bc2758ad508e2 0x2b8e410880f102e 0x1934572c5990e91 0x1dec3b2860b0c52))) (q (q (w 0x154c2378a49127e 0x2084571877f0e5e 0x44c1004ae3903a 0x2b8a574c02b15cf) (w 0xf7c2c84ae38a36 0x2bb638884b095d7 0x11c428183c3027a 0x20145248ad51292)) (q (w 0x13ac4078817081e 0xfec2ef4ad589de 0x2b8c56a4aef87fa 0x7fc2cb4ad59042) (w 0xa5c1d94ae387d2 0x115c54b845495e3 0x2bce0cb8a1c952f 0x139a56ac51b15aa)))) (q (q (q (w 0x1d945684af58226 0x2b4634a87430ef6 0x2aa63148aa90c59 0x2aa257bc30d0589) (w 0x12ba554c6950e86 0x2be62fa85f301a6 0x2b4423a81970ab1 0x1cbc40788170c16)) (q (w 0x207a568c5810efe 0x204c4108ad10c7a 0x2b46292852715aa 0x250c387856915f1) (w 0x205c30586290b36 0x1dec3b28759101e 0x2b4440d85250a4e 0x204c31e881f1042))) (q (q (w 0x4445234ad195aa 0x12ec4b147e38fc6 0x2bee1c5864e948f 0x15a456b8afd8b76) (w 0x203c40b8641101a 0x204c305852709d6 0x1d6449f870515f2 0x1c3c3bd8a490efe)) (q (w 0x205c293860b1286 0x2b5e27584ef101e 0x139a57fc0fd02f5 0x2c0e2c18b0187a6) (w 0x2c16219842b0b85 0x20845688ad515ad 0x2b54409863d103e 0xebc48b855495a3)))))) (q (q (q (q (q (w 0x19443208a5a922f 0x182c4098a49127e 0x204c568863d103e 0x1c5252dc82115aa) (w 0x17cc2fa8af901a6 0x1624020862303d6 0xf4c4b1880b0b06 0x139427086e50226)) (q (w 0x13ac3f0880f150a 0x195a38ac4f30f56 0x364095480b8082 0x165c1fe8592950b) (w 0x24e649c858295a3 0x5ea56ac3e909cd 0x1b641d94ad79182 0x4440868962960f))) (q (q (w 0x2c2e4cc85609613 0x17a2510ca210a05 0x18943284b0d8b96 0x1264249852a961f) (w 0x296c40a881d0aba 0x14c44ae8ab09623 0x296c40a8b110a2a 0x2576410881f0c16)) (q (w 0x2c4e1e383fb15b5 0x2b7258ac91f0ef9 0x16645864add878e 0x18ac3268297161b) (w 0x1b8c3b2893f0766 0xd0c32a877b1492 0xf1c2a081a50f56 0x60c2ad877d078a)))) (q (q (q (w 0x182c52d8815162a 0x207428a8821103e 0x20723bec95d1622 0x20543be8139123e) (w 0x1f1c343495d94b6 0x14c427287c91362 0x60c3be88210972 0x296c40a8b1112ba)) (q (w 0x1b8c55183ae8f93 0x2a524d8c3430caa 0x2aea2d2c3c50b4a 0x26c43d54aa381fa) (w 0x20843e48541034a 0x1df409c83c7078a 0x2054588895d0306 0x14cc1e8477d94b6))) (q (q (w 0x182431a47c98a6a 0xebc328832b12bb 0x1ccc39586e3127e 0x168c46c846f0aae) (w 0x164401782008e57 0xbcc16e48d98b26 0xca24d8c329064e 0x2bc42f44a5b93ce)) (q (w 0x2c4619583b295e3 0x177c10e8a8d0945 0xcac31a4b158bc2 0x2c662d683d0962f) (w 0x2b52575c5a915d5 0x135c4fb4b1b822e 0x2c7e2d18a75163b 0x27da590c2971621))))) (q (q (q (q (w 0x2b32591c3c70b5a 0x18ec2c988d90966 0x2b362d18a7113ee 0xeba523ca4709c1) (w 0x16341934b258716 0x2b3440e4b2789ce 0xec2566c77d1032 0x15ac5664b298716)) (q (w 0x17141b1864e959b 0x182458a85f50b96 0x18cc31d83cb0c32 0x2064591881f13ee) (w 0x1b142298a2686c7 0x1dec3ac856912fa 0x250a229ca4913a2 0x109c22987e31016))) (q (q (w 0x17e41e8860f0586 0x12a425980fd0be6 0xf5c1ea84e109ce 0xd8c2cc858307a6) (w 0x20643208b23101a 0x112c3f0880f102e 0x230c3b685690efa 0x27443bd87590e76)) (q (w 0x2054566881b1492 0xd8e409881d103e 0x114e1e3840113ed 0x114c3c584950a55) (w 0x157c0c188190e06 0xd8c3be855d08de 0x198435082388e07 0x14ac591881c8d43)))) (q (q (q (w 0xd8c40987030a5e 0x17ca1b1c8190efa 0x15a4381c77b0eb2 0x202e16983288fc7) (w 0xd2c31b4a27822a 0x2cae181861c959b 0x4b2596c5ab14d1 0xf2c2954b2f806e)) (q (w 0x74430e4b31878e 0x1b9a599c9ff0b6a 0xf5c1ea80490b9a 0x15a42c185c90b86) (w 0x26a440e85a31036 0x12b4398873b13a2 0x1dfc3bd8a490956 0x1f844078817100a))) (q (q (w 0x146c207881f0efa 0x20723f0c59906c6 0x186432685cb162a 0x18ec1e383cb0c12) (w 0x230c3b689f70c66 0x146c3be844b1032 0x1f8640a87e106c6 0x27dc58ac5a31039)) (q (w 0x1f84598877d1032 0x2cde1e98ada966b 0x2cdc2c18599140d 0x206c2b4877b0e76) (w 0xd8c40f84f9166a 0xd8e3f08b310efa 0x28f23f0c4ab1555 0xe2c34c4aab833e))))))) (q (q (q (q (q (q (w 0x2cd63ac877a8d33 0x2b3259bc46f0bc9 0xe2c3954acd8c2e 0x193423787488e57) (w 0x146c394876d0aa6 0x168c53a86091186 0x1d2640a877d103a 0x115258acb150ef9)) (q (w 0x3444ea847507e2 0x20142e689a90986 0x18cc304864d081e 0x1dfc3b687050e62) (w 0x17ac40788171186 0x205428d877d06c6 0x2b4a3a4cb150e92 0x1df4225881d0b5a))) (q (q (w 0x1d263a488150a36 0x115426183f113a9 0x8745464ad38aa6 0x11bc23c85e90f16) (w 0x17344d480d115a6 0x172c40e840f100a 0x18ec30486170c9a 0x1c1439887490c66)) (q (w 0x230c3bf87290eda 0xd8c2f5880f102e 0x2a4c40a851b0efa 0x16b454a474986c6) (w 0x206440e8999151b 0xd8c09c83c51662 0x16421b1c77d0e92 0x50c4d4474987c6)))) (q (q (q (w 0x2a4e2b485828efb 0x24d4569c3d31036 0x2b4c2704b1588ca 0x288c569c4a91506) (w 0x23c259ccb150812 0x204459dc46900f2 0x2ce44084b3d86c6 0x1dec39d859906c6)) (q (w 0x186431b4b39903e 0xa8c34786b4967f 0xf9446e84e68d6b 0x172c2ef881c91bb) (w 0x1824461876d0c9a 0x13fa59ccb390c66 0x2b4e58a840915a6 0x16ac2738ae90b2d))) (q (q (w 0x1dd2574c3e30e92 0x1dd640a8b3908de 0x2ce62d785a30405 0x64420b8a571629) (w 0xf442cc87290e76 0x1d24461877b0f56 0x12cc2b58ae915d6 0x204440f88191506)) (q (w 0x1dd4409881506c6 0xf2c54a881c94af 0x291a574c81913ee 0x2c542c1841d07a6) (w 0x2ba2523c8dd0ad2 0x11bc40f8a470b32 0x1dec394873b14f6 0x204c1b188111186))))) (q (q (q (q (w 0x20543ba8a571036 0x2374561846a8eeb 0x139a52bc3e3126a 0x2a0c1f18a5701c2) (w 0xf1c1ee8ada94af 0x2b0e02b846894f7 0x2ba61b18a571021 0x13cc2738b090f55)) (q (w 0x2c2646e896295d7 0x1cb43b2860b0c51 0x207c41088150aa6 0x2ba43ba846f0b32) (w 0xd8c408856b0e92 0x1eac0028ae68e5b 0x1eae2798aeb09ce 0x1d242cb821b0e5a))) (q (q (w 0x1dd4410881507c6 0x1cb61b188110ad6 0x1942077c0ef01cd 0x2bfc2724ae78c16) (w 0x17cc2e184a909fa 0x2b4c4f686230b96 0x2bcc53d881d032e 0xd8c40888191026)) (q (w 0x1dfc398866f0ad2 0x27443bd87590e76 0x207c410881b1492 0x17cc3118a4695a7) (w 0x13e457987150952 0x15a41b1881115a6 0x206c3bd87590e76 0x1e2a38ac81f1042)))) (q (q (q (w 0x155c40e8491032a 0xd8c408871508de 0x1bd238ac8c30e52 0x1cb438a46958d2a) (w 0x161238ac775102a 0xb1a396c59d03c6 0x1024234477585c6 0x2b4e1e98582948f)) (q (w 0x1d76376875d0c25 0x11a2574caf31029 0x132c3ae4aeb80f2 0x4542724af385de) (w 0x2bcc3264b41897a 0x10ec2ef4af38ca6 0x2cee20c8b3a9687 0x1d224d9c4831365))) (q (q (w 0x168c53a8a830bfe 0x18dc18d8606968b 0x2d1e25a861509ca 0x2c262418b3b1611) (w 0x2a361e884891519 0x13924f2c48913c9 0x16fc1b94b3b897a 0xfd44ea8af301a6)) (q (w 0x140428185570986 0x24b44a4893f0e52 0x50c47886850d06 0x1e404a878b032a) (w 0x109c31e84691026 0x258c4068a8d0832 0x20645a0863f168e 0x15b42f5880f102e)))))) (q (q (q (q (q (w 0x204446e8821168a 0x16ec453437386c6 0x204c584877d097a 0x166431f863d101a) (w 0xfd457985cb0bbe 0x17ac40788170aae 0x19bc461876d0e52 0x1dec39d877f0e62)) (q (w 0x20444108b451036 0x1df60cb842706c6 0x181c31f80df05b1 0x185416cc4e50c6e) (w 0xdcc3be8a8d096a 0x20845a2856d1032 0xb621b9c3631022 0x2a3425a8615168e))) (q (q (w 0x2d142b683730906 0x20841b188111032 0x207438a881515d2 0x1df610e85e686e7) (w 0xf8c49a8a8908d5 0x295c25a89b28f17 0x2cf2453c8191506 0x172c3298a210812)) (q (w 0x20642ab846f13da 0x29244e889490c42 0x2a424b1c6550d1a 0x11bc1e28a2187ba) (w 0x1db40cb855712c6 0x203440988c30e52 0x2044453863f0c7a 0x10ec3b548a786c6)))) (q (q (q (w 0x258e5a18a948ed7 0x20523b5c76b13d9 0xdcc40e8715114e 0x1c5621c89f486e7) (w 0x5f2453c6b90589 0x8dc09f85c7008e 0x8de2d18748808f 0x105c2c185991529)) (q (w 0x27d6235846907a6 0x13a4231c4630a25 0x19141b485c494af 0x295c25485f30bf2) (w 0x25f40be80fd0262 0x206c2b489f500f2 0x1ca42ac846f046e 0x27444cf873b0d1a))) (q (q (w 0x29243bd86551186 0x2074320880d0a2a 0xdcc28d88130ad6 0xd8c408881f102a) (w 0x11c20a85c286d3 0x2aa42e586f90ad2 0xfdc23785df1286 0x1ca431485590b32)) (q (w 0x230c4e887650d1a 0x182c524877b0caa 0x203c40b83691042 0x190440685270a4a) (w 0xdcc28d8813103a 0x11e1b1881f102a 0x2a3425989f90a25 0x1e409889f50906))))) (q (q (q (q (w 0x1dec39d897d0d8a 0x24142cc8b1486d3 0x12cc28783e513ee 0xda407e84e509ce) (w 0x1dec40d873b0ad2 0x207c2b58819046e 0x1eaa1b4c3631022 0xf8c3a485970b4e)) (q (w 0x15a459a8af88f57 0x250c38787ab1036 0xda4410860b09de 0x14544078817008e) (w 0xd8c40885270a4a 0x146c409856b103a 0x11e40f881506e6 0x263a1b4c3f70b05))) (q (q (w 0x1b023d5c4830912 0x20361c586c1857e 0x146c409863d008d 0xf9a023c81506e6) (w 0x384541437383fe 0x28ea1f3c3e309ce 0x18da40bc0e301ba 0x854100481b863a)) (q (w 0x20540cb8046931f 0x20560ac8562808f 0x20641b188111662 0x13824fcc047034e) (w 0x49a52bc3dd097a 0x5642ae4a89821a 0x20440238b311553 0x2542574c81906c6)))) (q (q (q (w 0x14e429583dd11ba 0x11c598815915d2 0x27e440c83631022 0x166439e8b1493f3) (w 0x10e4537881d0bbe 0x5642ae89f90a82 0xd8c40888191662 0x24ac1b8473d808e)) (q (w 0x141e28384e09257 0x564574c3dd08ca 0x20641b188111662 0x14ae023852f0a56) (w 0x206459881590aba 0x11c39e83631022 0x5642a0855c8e7b 0x20641b188111662))) (q (q (w 0x207c09c83c513f2 0x157429580470e7a 0x204440c8b3102b2 0x1382023c04706c6) (w 0x1344530413987ba 0x14ae338837086c7 0x6f239ec4d50a25 0x139a408c02b01c2)) (q (w 0x146c34c481987ca 0x10c426682ea8d33 0x5840af820f04aa 0x5861a1883682bf) (w 0x95628d89191651 0x11a2175c9231651 0xd0c48b4431813a 0x4fc33344cd89e6))))))))) (q (q (q (q (q (q (q (q (w 0xe541d749178276 0xbb432849198676 0x1982491c395075e 0x2ca24fcc2990536) (w 0x2c561c58b099212 0x2cd609e81410cc9 0x2cf629c853707a1 0xce41d74b438aba)) (q (w 0xa6c0e34b45870a 0x343f34b478532 0x263a5a4c82f001e 0x2d224c7c027050e) (w 0xab41484b498012 0x2d3615382909697 0xa525a7c09d08d9 0xb1a5a8c9c9040a))) (q (q (w 0x253414a4b5381a6 0x7cc2c9494d8526 0x2d5e21b842296ab 0x5aa5a4c82f1691) (w 0x5c25acc0f1028e 0x81206bc16d01ae 0xa42734b5b8436 0x2d7e0f9828c96bb)) (q (w 0x2d8609b854b02f9 0x1b4c3378aeb02f1 0xa52575c9b706de 0x26f25b1c9c303ba) (w 0xe0c1d84b6593e2 0x28261c88a0896cf 0x1b442e588d11271 0x18f44b389831412)))) (q (q (q (w 0x37427246d191ea 0xf9404c846a9273 0x2da60ee827e9413 0x2dae08a81170ff1) (w 0x18ca49cc4bb1271 0x2ccc4fb4b1d963a 0x2db63ab85f29667 0x2cca5b4c6b116d1)) (q (w 0x1a4437d4b6f87ba 0x138440884e68d23 0x2dc654189b68df7 0x26925b9c63d11e9) (w 0xa9c4bc4b758106 0xcdc3614b77839e 0x234445743378c16 0xc4c30486c70c66))) (q (q (w 0x1d5c2fa46c38d86 0x18dc2cc86090b06 0x220c361832b0c76 0x2dac4de82bf066e) (w 0x190441f84e501fa 0x23d43fc89691376 0x26dc27083e507a6 0x2dcc4b385471102)) (q (w 0x1f4a19bcb7112ca 0x145429986510722 0x80c2ee82908d87 0x28fc190821b14fa) (w 0x1b0c289805500b6 0x17d415a82bf137a 0xcdc20e888107ca 0x25ac47a89b707ba))))) (q (q (q (q (w 0x1ce449f899f0a8e 0x2dcc4b385990b06 0x2dc44b284e107a6 0x270a363c63b158e) (w 0x1d5e11482330522 0x4d428985330fa5 0x191c1b849bb8262 0x274439f86710b8a)) (q (w 0x17743ab4b798e72 0x8cc4e1809d08d2 0x16642c189ff16f2 0x23d420e896512d6) (w 0x16223abc609136e 0x19c439b898316c6 0x2dd25b1c7730eda 0x3415389c30466))) (q (q (w 0x193c2e585e1043a 0x12443cb818716c6 0x28fc3e9839110fe 0x144c02a805b029a) (w 0x18cc58e86090c32 0x25945b9896707a6 0x107436389bb16e2 0x23d42a389b709c2)) (q (w 0x3da5bac33712d6 0x13740a682fd0242 0x1ce449f86c30a26 0x166431887570b06) (w 0xf4c36389bb16ea 0x2dc44b28b7312ce 0xf7419b841d0016 0x151c47a89b709c2)))) (q (q (q (w 0x16744e040f789ca 0x160c57c822f0576 0x1cdc4c3837106de 0x1dcc3b683910ce2) (w 0x13e429986c30fa6 0x151c3fb887911ea 0x1aaa090c60b0982 0x270c20a82330106)) (q (w 0x250c14a82970df2 0x16642cd81dd0bc2 0x26dc22585830b12 0x21e442888f509f2) (w 0xa5c59444dd8a8e 0x260c4e182910c63 0x137439f86e30ce2 0x194432784330b96))) (q (q (w 0x12443cb818716c6 0x28fc3e9839110fe 0x144c02a805b029a 0x3dc441860b0242) (w 0x1074320883f1376 0x23d44b383370082 0x13841e98b7112ca 0x151c5b98881136e)) (q (w 0x5243fc40f78982 0xf943e48513029a 0xf7407b83d1082e 0x23d44db896b09c2) (w 0xcde2a3887e8243 0x2dac4de82bf15d5 0x1e5c0c384e501fa 0x1b444e188b7013a)))))) (q (q (q (q (q (w 0xe4419b848308d2 0x20fc09087d3026a 0x3dc1e884170c82 0xf4c1ee8b731102) (w 0x23d44db896b09c2 0x3de5b889650a8e 0x48623289e51205 0x151c4db848310fd)) (q (w 0x23d407b84b307a2 0x7745b2433792d6 0x1d6414089b50bf2 0x17143a7874b0d62) (w 0x19042e5883f0466 0x1344e1844912ce 0x137c4b28079013a 0x119449a84690ff2))) (q (q (w 0x25ac1e8833711ba 0x12cc25d84a9136e 0x23d407b84b91102 0x279443f43378a8e) (w 0xcde2a389b7066e 0xcdc47a850f01ed 0x3de47a80f70a12 0x70219bc9370765)) (q (w 0x73c12344dd81be 0x16c4a68b51040a 0x2d5c23546ab96a2 0x1b1e07184e48d87) (w 0x1b461c385cf0c9d 0x144a37cc24f1335 0x7ec193474b8842 0x6fc0de82948e9f)))) (q (q (q (w 0xf8c02f8b508eaf 0x8023fcc46b08d2 0x23d62c885970436 0xec2367c6cf06e1) (w 0x165a0ccc3890332 0xf8c47a490387c6 0x85c16e8322926f 0x25964d8820303a2)) (q (w 0x7860f481e11335 0x17ca4b3c4b509c9 0x1a541ec496b8ad2 0x267c2fb4695876a) (w 0x26d6358827a8bef 0x221a4dbc2bf0621 0x26ee2bc857b0e92 0x11a24dec3e309cd))) (q (q (w 0x15c44cd49c18832 0xff427349c38776 0x2d5e19889ac95d7 0x139a5b1c02f0df5) (w 0x9c4d84b6587d6 0xa42cb4b6b92ca 0x182c3154b71804e 0x2dd607284e496e7)) (q (w 0x1d9a4d2c2331349 0xa7459442d785ae 0x2dee2378a4696f3 0x122454a83fd08d5) (w 0x2df62d185928913 0x2dfe2b1853702b1 0x27c25c0c60b10e9 0x9bc00649f183ba))))) (q (q (q (q (w 0x2e1626b86369707 0x1e4a5c3c5690be9 0x11a5c4c08f0106 0x1abc1404b8b92aa) (w 0x23c4be4b8d83ce 0x24ee0f3893a971f 0x2e4641d81350f9d 0x2e4e42381350fb5)) (q (w 0x19525cac1350fa5 0x2e5e1c589d393a6 0x1a9611c86650d49 0x223c00680090de5) (w 0x3400487ea9733 0x6f41464b9b9086 0x2e760068009037e 0xa4414680551579))) (q (q (w 0x2e6e0078b9a957b 0x2e7e1c0863f05b5 0x12fa5cec00f1739 0x2642285c50b09a2) (w 0x2e862f085e7087e 0x85c179831906b1 0x87410b828c9747 0x2e9e1e98596974b)) (q (w 0x1f4201ac035024d 0x21925d4c5290a36 0x13cc3d24bab88f2 0x13cc3da4bad8fbe) (w 0x2bac2db4baf90ee 0x2ece4cc85e69763 0x2ed641f851d0f99 0x115a5dbc40f08a9)))) (q (q (q (w 0x2adc38f4bb9881e 0xca238fc4ff07a6 0x182c4334ab783f2 0x157c50685409777) (w 0xe0406f8b9e977b 0x2f062b48830977f 0x2f0e1e283c70a81 0x4624c0cba91301)) (q (w 0xa4a5e2c4e50dca 0x157a5e3cb7103fa 0x15ac2c94bc98a2a 0x126c1e84bcb8c7e) (w 0xac1494495892a 0x29f431d4bcd804a 0x2f3e31b861d078e 0xc82251c3cb0945))) (q (q (w 0x15c1234bd18506 0x85c0e78ba50526 0xe40934bd3843a 0xb8c0658af697ab) (w 0xf1c4cc85a495ef 0x2f5e2d185e08b4b 0x24762a4840f1239 0x17e25ecc0790521)) (q (w 0x26642ae4bdb8eb2 0x2f7e207850297bb 0x160a5f0c49d07a1 0x1c1f54b6d96da) (w 0x1a625f1c4bf15b6 0x164a34cc54f01ee 0x1740ad4be58b56 0x123c04d846897cf))))))) (q (q (q (q (q (q (w 0xe840ea83a297d3 0x67c1988aa48743 0x15a44698a6c8747 0x2fae20085b891a7) (w 0x2fb60eb826b12f1 0xbe430080e505b9 0xbe4190460189ca 0x2fc638c864e97df)) (q (w 0x2fce27083fd14c1 0xb725fac0570519 0x2fde193832101be 0xa4a3fcc09d0ff1) (w 0x127c5c44bf597ea 0xdd41904bf9891a 0x86c1494bfb97ee 0xf142444bfd8442))) (q (q (w 0xf1421188a48913 0x30062d78ba097ff 0x4ba601c5310abd 0x23c4134c0581e6) (w 0x1bc40438666980f 0x2cae26b8b2a9813 0x175a285c0e30a15 0x15ec53e45d78afa)) (q (w 0x2a062a58a8094fb 0x1ff25acc39b16b1 0x45c55b47fd801e 0x28ce2a48a32956f) (w 0x2a723bcc54d0ef1 0x152c4784a9d8a92 0x2c8e1e48b2291e3 0x270a605c5470efd)))) (q (q (q (w 0xee44ea49c38376 0x1d762bb875c93ab 0x1a923fcc0050ff1 0x73c60046a5836e) (w 0x9562a182549803 0x254a0f0c1b503c1 0x75c5bb49538ae6 0x20162a4880496ef)) (q (w 0x242266c19f0999 0x2e6a048c65f0cea 0x7e44d846759086 0x303606e86c69737) (w 0x2d6a607c5690b09 0x1f3a608c02f0b1a 0x91a609c78508f2 0x305e02f8c1584c2))) (q (q (w 0x30561468bf51829 0x2e8260cc3c51321 0x15f42f04c1b8b32 0x7c44bc4c1d8af6) (w 0x30642db4c1f83f6 0x308602d8abc9833 0x16e62c98ad10b71 0x1572568c115037d)) (q (w 0xf1c1e584d1094a 0x30962d186349847 0xc8232cc09f0cb1 0x3c3ab4c27859a) (w 0x3400787269853 0x1722615c8930012 0x3740aa4c2d881e 0x2fd401280a2985f))))) (q (q (q (q (w 0x101401f4c318526 0x30d608983229867 0x24006800f0385 0xb2c3fe4c378af2) (w 0x30ee00781bc9873 0x2fcc61ec4d30c39 0x182c44d4c3f8c6e 0x310e12786a09883)) (q (w 0x2cca622c60b106d 0x304437d4c4789ae 0x312e25c86e49893 0xe02626c1010ccd) (w 0xc8a627c39b0596 0x30e41914c51822a 0xe02629c02b03ea 0xb2c30e4c5581ba))) (q (q (w 0x7e414a4c5785aa 0x316e0a58c4e98b3 0x314261fcc3f0c75 0x3741914c5d85a6) (w 0x2e8262fc2d30702 0x7ec1904c199832 0x1dbe3b78ae698c3 0x17d2631c1511579)) (q (w 0x134c3724bf197e2 0x2b6a633c61d18cb 0x1c1422d4c6598ca 0x1b3c13e4c698efe) (w 0x3c00481be8d9f 0x3400487f098d7 0x9fa636c861001e 0x4d43e846ad8d5a)))) (q (q (q (w 0x31c60be88f118df 0x16824e7c233139d 0x15a44384abf957e 0x2174207886a98e7) (w 0x31be0a18c6e98eb 0x236263bc40f0ea1 0x134437248d98b46 0x8cc4114c7987a2)) (q (w 0x31f62798a1c98f7 0x31fe07b883f0f5e 0x3dc4408c7d0f81 0x3c004893098fb) (w 0x91c1484c81801a 0x1f32641c005004e 0x2ee44134c85826e 0x6340c887969773))) (q (q (w 0x32260068010990f 0x1bba640c87b1901 0x221c006800f0012 0x2e660078b989917) (w 0x179a4dac9b50ca9 0xff44504c8d8922 0x29362a68a4c991f 0x9fc13d80450df1)) (q (w 0xcc40c783ae9923 0x43408881be9927 0xd4c1a58118992b 0x217264bc00b000a) (w 0x1c429d4c99811e 0x22e264dc16b02ce 0x18ca64ec29d0106 0x2e0a2bfc57f0af6)))))) (q (q (q (q (q (w 0x2a925c1c057009a 0x7544f94aa58666 0x327e495850293e7 0x328613682670181) (w 0x5f2651c51502d9 0x1bb2652c1430106 0xd0c56c4ca78a4a 0x2a6e1ca8a9a9953)) (q (w 0x32ae29385250de1 0x2912656ca9b0c9d 0x149c6534a4589de 0x32be2f58bf6994f) (w 0x16e20f6c01b03d9 0x291a658c59317fa 0x24c4b74a4780f2 0x32d63a685c49967))) (q (q (w 0xa4a65bc09d0521 0x287265cc09f03f2 0x32ac461876d161e 0x24641d78a450cd2) (w 0x230c36c88c30e52 0x32f620e88109977 0x32fe04a841d08d1 0x195a660c4c30961)) (q (w 0xa5c5674cc3827e 0x2f960f98be4998b 0x27be32989ef0761 0x331e5eb82611741) (w 0x1952664c49f0bc9 0x65c556452b8a56 0xa5c1d64ccb8a8e 0x333e2478562999b)))) (q (q (q (w 0x158c2af85370929 0x184e3af861299a3 0xa4a3afc4791191 0x41c32b4cd380f2) (w 0x50c28d8ad699ab 0x100c2f34cd78a8e 0x9c5ad4cd9880a 0x33762d68bb299b7)) (q (w 0x16142c483f30b41 0x330e09d8cc299bf 0x41466a4ce18cc2 0x338e277855299ab) (w 0x274a672c51b0ca1 0x127c2b149d38466 0x22c043866499cf 0x33ae24685e699d3))) (q (q (w 0x2c62676cca7168d 0x2c662f285e70ba2 0x2c645f0c49717c1 0x33c6119836c99df) (w 0x10bc265875d05ce 0x1b3449f86530ca2 0x1a6436c86db07ea 0x146c1c583b104aa)) (q (w 0xdb4067877484ab 0x1bc06042e786e2 0x2fd45e684dc8997 0x1dd60fd874f0642) (w 0x33ce5fa82470519 0x5b2539c22514e5 0x1d1c66f4cf58346 0x23c267cc66919ef))))) (q (q (q (q (w 0x33a45a34cfb811e 0x33fe0f88bf699fb 0x157a523ca470b8d 0x8cc3674d018352) (w 0x340e30587dc8d9f 0xb22682c3330f95 0x146c43b4d079462 0x197c33d81449a13)) (q (w 0x1bb421786528cbf 0xa0233dc32d168e 0x20ca473c17f11ce 0x11a5a4cb490b5e) (w 0x1e40ee82770526 0x33c6834d0b852e 0xa841d94d078372 0x2722687c32f1a1b))) (q (q (w 0x1440b74d11813a 0x34561cc87ce9a27 0x197a68bc32d0cc1 0x2f5a68cc089011a) (w 0xa5268dc26b04c6 0x101401e4d1d813e 0x2eae5d5879e880b 0x216a68fc4d718ad)) (q (w 0x15542ac851b08f2 0x2ac628d8ab08ab3 0x12442d782b10bcd 0x8ec15282909a43) (w 0x26ac0b087ac9a47 0x3496047817e82c3 0x3022635c00d18d5 0x12b426184290116)))) (q (q (q (w 0x1a34280850316c2 0x195450e894907ea 0x4dc28e8a491192 0x2e664478b988a3b) (w 0x30263d183330f19 0x1e52693c1bd0641 0x136c06c4d298a36 0xd763e3835c9a57)) (q (w 0x21ca696c3990fb5 0x231a697c7db026e 0x2da41934d3188f2 0x34ce1a08a9a96d3) (w 0x1b1269ac3990edd 0x1ab42c34d378286 0x3f45b446ad83ce 0xd1a5b4c97d0caa))) (q (q (w 0x7dc5fb43478d96 0x19bc13a88f08d97 0xe2c3bf8acf0a56 0x15cc3144bf78286) (w 0xcac1934d398aee 0xd9c13e4d3b83ba 0x9fc69d83b286cf 0x34f63378b609a77)) (q (w 0x552265c2af0995 0x32aa0aac005000e 0x3c6444d3f9536 0xe643ef4c898012) (w 0x350e695812e9a83 0x3516002800702b5 0x208a265c4910995 0x1c40b44d478286)))))))) (q (q (q (q (q (q (q (w 0x112406b8be69a93 0x14cc07a81689a97 0x349e0e08d268a67 0x18ea6a6c219064d) (w 0x35461aa8d4f8b5e 0x422597c34d165d 0x3cc09441098cf2 0x27e434d81ee8cf3)) (q (w 0x355603180bc9aa7 0x5b26abcc570c6d 0xafc52e4d4b9a96 0x66c0d087849ab3) (w 0x338e23a8ce28337 0x1f8628187e10a01 0x356e1a986170c6d 0x19926aec3530011))) (q (q (w 0x34143ef4d5f808a 0x209c19988689a0b 0x24007870c9ac3 0x213c4674d63801a) (w 0x233a6b2c86d0fe6 0x233e3ff888910aa 0x2e82010c2190041 0x5a26b3c5e104d6)) (q (w 0x4b2134c39f04d2 0x8cc53c4d4d9a9a 0x96e12d8c6a94f3 0x1e526b4c1e7181d) (w 0x32943c9475f8ebe 0x1f7c09a8982994b 0x2d42244d6b9096 0x8cc42340b58172)))) (q (q (q (w 0x44c5428c348173 0x35b6047883a950b 0x1f4a472c8e518e1 0x4d43c24d6f830e) (w 0x243fa4d718f1e 0x358a6b9c00f001a 0x13cc4344d639116 0x21bc6b94d758f66)) (q (w 0x35de279884a9ae7 0x11e43d184f30f05 0x35e62aa85571aea 0x1eba644c79b1911) (w 0x14a43ef4d779aee 0x35f629487ce9af7 0x35e26bfc5290fb5 0x22cc2aa4d818a36))) (q (q (w 0x6443c14d838a9e 0x28645ef4191832a 0x136407c4d8582fa 0x1b126c3c16702da) (w 0x15626c4cb8f1722 0x35e46c08d29175e 0xc7426f85969af3 0x362e21d85e49b03)) (q (w 0x1e3a032c065017d 0x5ec04187950286 0x45c0e14d8d82fe 0x5342894d8f822a) (w 0x219c23c87a09b23 0x20ec652885a9b27 0x36560728a3a994b 0x24d26cbca1b1135))))) (q (q (q (q (w 0x2fac5418add197a 0xf8c4dd874911b6 0x259246dc5b90b02 0x139c3c089b1005e) (w 0x1b2e0e886ca997b 0x2b6a6cbcd971139 0x36661f18a8309a6 0x30ee00680091875)) (q (w 0x23c6b6814310b5 0x20f26cdc17f02f6 0x169c5d04bb5976a 0x1f3409b883c9b3b) (w 0x30d430284e49b3f 0x135406c4da18226 0x44c61a84e50252 0x368e0898b2e81b3))) (q (q (w 0x139c193802f0405 0x226c6208b869b4b 0x28dc45a87d09b4f 0x2da60418b689b53) (w 0x36ae190811709b9 0x36b60fb82210b25 0x287446585291825 0x174c21f8ca09827)) (q (w 0x353401e45d38baa 0x89c6194ca1825a 0x16961e485a49867 0x29125dbc549176d) (w 0x30744bc4a458a8a 0x114e1e4845292f3 0x310a350c1b70d41 0xf1c66e4c43836e)))) (q (q (q (w 0x35360d18cd099bb 0x25d264ec1931939 0x151c56b4975983a 0xade0dc82b68a8f) (w 0x33ba56bc1d71631 0x15345c74b1983ae 0x2f3e4bf8bce971f 0x1472634c54918d1)) (q (w 0x1514671451d8a86 0x2f7e2a48bde8a8b 0x2ac258cc2af1631 0x15243f045438a86) (w 0x14760c5851c8a93 0x128a3f0c47908ad 0x369c44a44a3878e 0x9846354ab1913a))) (q (q (w 0x25244cf8ab499c7 0x20f429187cc956b 0x1e540c687b499df 0x36c60c687849b5f) (w 0x1f6a6d9c18716c1 0x6146d84db5830a 0xb4c0e041859472 0x36c60fd85b89473)) (q (w 0x25e2453c003114d 0x336401e4c199832 0x193c2918d0299b3 0x2e063278b810ca6) (w 0x66e0cd8d6f0f2d 0x292e41f8a4b0f99 0x33ca5f6cbed1831 0x340e5d08c190436)))))) (q (q (q (q (q (w 0x2fc26b7cdb50f7d 0x2aca5f8c60b0ad2 0x2eb43e94db587a6 0x2b9e6778ae6975b) (w 0x80a67fc1d119fd 0x86c46d49e793ce 0x236e3a48903137a 0x36de1c8813506dd)) (q (w 0xf4215ec2bd0929 0x36e6296852f0b4a 0x11226ddc2b514f1 0x3f4581406d80da) (w 0x2eb43e08a370ad2 0x17e44f885889607 0x139427384a907a6 0x36f611d8c6a93e3))) (q (q (w 0x36fe19084dd064d 0x2fd26e0c56913e1 0x22cc6cb4dc383e2 0x371608a88cc9167) (w 0x30c05f80630359 0x371e1a187be835b 0x211c3df838b1951 0x153c6e388b29b93)) (q (w 0xb4c08a87669167 0x22ce31f88b29b8f 0x22cc46186d91b91 0x33d60318cf49167) (w 0x329c54d8b4712b1 0xe026e4ca1d1956 0x3b40954dcb8706 0x373e08989449b9b)))) (q (q (q (w 0x1f8a6e0c1131b81 0x226c08984e50952 0x1f8e45988951882 0xe2c4244dd18c7e) (w 0x374e312860b075e 0x375619480e51361 0x65c51e863d10e5 0x24c03180c09baf)) (q (w 0x375c3f14dd98346 0x194c2dd85829baf 0x150c3b6873b0c46 0x146c51188c30ef6) (w 0x225442388730716 0x139c25484b907a6 0x1f8c6eb811309ca 0x1f022ddc8b31ba2))) (q (q (w 0x1ec43d287b50a3a 0x225a3f1c7b90f4e 0x22143ec88710a3a 0x1f0228ec7fb10a6) (w 0x34dc42d48b38686 0x17ac4b24dd19076 0x37408987a89baf 0x35dc45a8bae9bb7)) (q (w 0x1b125d7c0fd0226 0x373c3d44ddd81fa 0x377e0d181669b9f 0x7240e6811b06bd) (w 0x2f26f0cdcf1a4e 0x546af4de38072 0x16ec44e4d5f838e 0xb5e08a82d68b77))))) (q (q (q (q (w 0xf44494841914b1 0x12a425a83dd0a02 0x151a52cc4e509ce 0x296407e875116f6) (w 0x21dc42581431126 0x1cc455d85008a8f 0x1b1407e87518efe 0x1c063808bb694b3)) (q (w 0x332c52e80fd1001 0x136c0b74abb8d8a 0x12fc1e38b649bcb 0x37043ee4de789ca) (w 0x13cc09b87e31b83 0x1d645d48a1d14b2 0x11c3bd851d0e76 0x1e946e087d88a3b))) (q (q (w 0x287452c84f3026e 0x1dec39d87591752 0x2b0e02f8ac28fc7 0x11ac23483dd0ed5) (w 0xd741958b689b83 0x2546e04b69853a 0x35d42488dc09bd3 0x2e3c3dd878300f2)) (q (w 0x27c407e811312fa 0x1dec3ac873b0ad2 0x5ba6bac4f316d2 0x12fc26a839d09a2) (w 0x1d9c2728b2f1872 0x2cbe03181130346 0x2c44787a10f82 0x22b4597879c9b83)))) (q (q (q (w 0x2da46e08d75110e 0x153c0238a3d09e6 0x221e3f1800b0b76 0x32597c0931695) (w 0xa440f88dc1854e 0x25f43dd8079052a 0x37026f5c0fd0226 0xf3c1f589711a22)) (q (w 0x139427384bf078e 0x16ec51e84f31bd6 0x221c1208c5b0016 0x27c23f1c63f0fc6) (w 0x21d442d8b8f01fa 0x11bc6f4488790e2 0x35d42b488cb110e 0x1cec43a886f0b76))) (q (q (w 0x2da43ca877b0eb2 0x34d2443c7e310e2 0x12ba62dc7d11302 0x1aec3b786eb0a4a) (w 0x34c1c082c50706 0xd842fa8703056a 0x15a4305877b0eb2 0xc2446186d91232)) (q (w 0x21d444388130482 0x12be31f87e310e2 0x12bc375cdc71bc1 0xecc14b89748fc7) (w 0x139c25b87c78f8e 0x3174195811509ca 0x45440581f11762 0x12bc2dd87e31bc2))))))) (q (q (q (q (q (q (w 0xd042cd8dc8895f 0x182c50d89190c52 0x230c36c877b0eca 0x204e1a08d0c8fc7) (w 0x6dc0dc8a5f0fd1 0x256469983b2910f 0x103437886ed168e 0x230c36c89191446)) (q (w 0x13ac42088390fd2 0x8cc5cb440d89de 0x34460a187509a1b 0x12a415a8d0d0819) (w 0x19bc5d784e50ece 0x28f425780470efe 0x1024218883a881b 0x13942548a23100a))) (q (q (w 0x31fc464811308de 0x3442218c54f0a36 0x146c3bf866f175e 0x12bc2068431147a) (w 0x10c61558dc2881b 0xf141e6843b13d9 0x1f1a1e6ca9108ca 0x3754628856f0656)) (q (w 0x139427384b701ca 0x10342578de1022a 0x2d046f047c78b76 0x103620687c71a1b) (w 0x18a4327825712a5 0x182c1c58acf1232 0x1db43b186d90a4a 0x232c50e842d1186)))) (q (q (q (w 0xaac0f8828c8f8f 0x1dbc2778cec9a23 0xe2c3f18acf1232 0x3592699c8c30db2) (w 0x13ac27785270682 0x1dbc1d7864f04ae 0xe2c56787c71232 0x1b643f9884f0c16)) (q (w 0x21d443888c30eda 0x34d6257840d107a 0x254c6b283ef0b0d 0x1e526bac7f3109e) (w 0x7746ba829f1bb2 0x370614b846f17ea 0x1ed46e088df0fe9 0xebc654832b0682))) (q (q (w 0x260429385251232 0x232c56786d90e76 0x153c461877b143a 0x9cc6ba48df8716) (w 0xebc14c829b05ce 0xe2c56789190a4a 0x1cec46186d910da 0x10b432a86710ef6)) (q (w 0x17ac1848a1d1196 0x329c3284d7590e2 0x24641d78b470c4a 0x1db436c838b159e) (w 0x35d46e0c4ef1186 0x1fcc436884f008e 0x24142f14d75907a 0x139c5d885cb096a))))) (q (q (q (q (w 0x18945d7864f09ca 0x332c3b6866f052e 0x230c3bf88df159e 0x35d468684310716) (w 0x21bc438883d1a6a 0x10362dd84af081a 0x2eec42b88031975 0x200c6e444af8c16)) (q (w 0x2c3432745e390ae 0x1d644f848df8c52 0x190420649058e76 0x32a432488c493e3) (w 0x230c36c8a1d0686 0x1ec43d38d328c93 0x1ebc3de8b0d8f82 0x1d8c69c81130c92))) (q (q (w 0x33b2324c9651186 0x1fec4228b291232 0x21144b588489763 0x32a66e986510716) (w 0x223442b88031b81 0x15c45d84cbb9092 0x32ec2f9896b0776 0x1b642778dd31952)) (q (w 0x1dec3ac88c30eda 0x144c3c086489763 0x192650e8515008e 0xd0430583ed0bc5) (w 0x15ec31786290ed6 0x192448c89630b32 0x16ec4658d3908de 0x103446187630db2)))) (q (q (q (w 0x2c322f1c9f1008e 0x44c6bb88ad0f72 0x178c2798dc512ca 0x27c4206854f008e) (w 0x192607288d68bc7 0x177c65585cb1959 0x6e42cc83f70776 0x269c31487030682)) (q (w 0x1d643b6860b1436 0x1d8c69c846f0ef6 0x119425748d79186 0x237c1258c150ade) (w 0xd0468185e50bce 0xe2c56783af052e 0x144c25488d71092 0x287428a876d0db2))) (q (q (w 0x1d8c69c88cb08de 0x8bc33444af9186 0x215c4018cab0b8e 0x191430583ed1092) (w 0x18bc314876b0682 0x10244b185990af6 0x11bc48c8d39095e 0x232c36c876313a2)) (q (w 0x12be4618a49143a 0x178a3d5c7ab08d1 0x16ec20689f1095e 0x1e3c04287e0895f) (w 0xa4414b8acf1076 0x16402f841d1696 0x44c6bb47e18812 0x1944254838b09ca)))))) (q (q (q (q (q (w 0x210a46bcdd31952 0x16dc3d58975198a 0x12cc4f28b4f013a 0x218c57e8a96961b) (w 0x250c34b8569108a 0x1db438183bb0ae2 0x2a5e3bf87051186 0x193c14b85cb12f1)) (q (w 0x2a5c424838b159e 0x149c28984a9161a 0x1f8446b85150aa2 0x10c427784eb1ba6) (w 0x1c14461876d0db2 0x37843bd87590efe 0x27c42f184af1b8a 0x2592257c5bb081a))) (q (q (w 0x188c38145e38f02 0x22b43e08b030ad2 0x1dfc337854f1aee 0x188e279877b0e76) (w 0x1036206863d095d 0xee2d8803b080d 0x1474203cc5b10e9 0x10342a786eb0296)) (q (w 0x14765d784e4895f 0x213c43887e310e9 0x230c3b18a3d1a72 0x14745d785e28dd7) (w 0x221c3bf866f0dd6 0x103409884af008e 0x14765d48a1c895f 0x1472375c40d0296)))) (q (q (q (w 0x10343758de1028e 0x1f044928bac8a3b 0xa5c27281130f6a 0x2c02d814b157a) (w 0x13cc257840d0a9e 0x376c27244af8a3a 0x1474279840d095e 0x153c52c8406895f)) (q (w 0x38c6e7814b1752 0x4c428e84f3095e 0x1dba203c643081a 0x1c4c37983990a52) (w 0x53e0a7815102a6 0x292c1c582330a55 0x11bc51f44af8a9e 0x11c59788cb1826))) (q (q (w 0x4c402d814d095e 0x1bbc0d987c6895f 0x6ce3f586f30dae 0x934163860b11bd) (w 0xebc1718297041e 0xe2c52e89590a56 0x1d8c3b6846f1a72 0x230c52588cb0db2)) (q (w 0x6cc06381490a9e 0x53c0988309095e 0xa5c58880d88367 0x11c5978abd035e) (w 0x139425486231762 0x4c44618ddd0db2 0x37140a6805b0a9e 0xe2c1958cca81b3))))) (q (q (q (q (w 0x7040de87eb064a 0x13cc6e280d91bb6 0x16ec203814f0366 0x53e31f80d9881a) (w 0x3640a78a3d1ae9 0x6ce28d8750835f 0x4c432a868d175e 0x53c06c8d75081a)) (q (w 0x28fc2ac41af835e 0x2874394846f1a52 0x20f2163c8c31196 0x1a345d781b3159e) (w 0xa4414b82c70caa 0x378402a805b165e 0x16ec0d7840d0262 0x18f406c8b41029e))) (q (q (w 0x30b206cc19701b2 0x3f4692414f8ad2 0x37a20d7c8691bce 0x2da43d181af0922) (w 0x19bc0cb88930b76 0x208406c87270efe 0x124465f41af81b2 0xad42b485f88367)) (q (w 0x3f427287670952 0x1e8c0d988691a4a 0x19bc44f872716d2 0x20843bd87590efe) (w 0x3640cb85bb1132 0xa7412a41af835e 0x151a163c19710b2 0xb1c3d180950a36)))) (q (q (q (w 0x212c43b85eb032e 0xa6c1728b52858f 0xdc453c850504a6 0x22444d7840f11ee) (w 0x2084047884b0286 0x1a2449689490cda 0xb1c4348cfb0d0a 0xc2443b863f1096)) (q (w 0x3644108727032e 0x6bc31e81af0bd6 0x256461c8dca835f 0x224c4b88297054e) (w 0x21a2163c2410862 0x2cbc3d182c71a62 0xb1e43b81970482 0x34dc3bd80fd1209))) (q (q (w 0x212c44f88990ad2 0x1c9c0cb8877058e 0xb1e06c85bb035e 0x1eac2378a530a25) (w 0xc9620e809d08d2 0x337c1eb8cc30e81 0x83c5fa81dd11a6 0x2b3c6658abb052e)) (q (w 0x212c19288690716 0x15a43bd873b0c82 0x2164403889f058e 0x1c9c0cb88991126) (w 0xb1e2dd81af01b2 0xc960cb809d0a8d 0x8a43bc8b2f0f45 0x103c3918c9f0d1a)))))))))) (q (q (q (q (w 0xc94434814317be 0xe2c0cb88770a36 0x18f42dd80d91096 0x1c9c0d782c70c7e) (w 0xb1e6e381af81b2 0x21dc1638bf71095 0xc9606c8821032e 0xf7428987c91ad5)) (q (w 0x12ec2e484e90812 0x224c4d78569022a 0x274432a8671113e 0x101e44c88211492) (w 0x21a45c780fd1199 0x6bc0cb82c7080e 0xb5c19280d91042 0x20041b742c7835e))) (q (q (w 0xb5e37086d3075e 0xc961c0823b1831 0xa5c192838b1095 0x7c466583b30706) (w 0x39432483290656 0x230c36c811509ca 0xb1c0d781970b76 0x275c07b41af81b2)) (q (w 0x152c2a6885a858f 0x45c27383e5064b 0x103608b8818880f 0x12be0fc809f1299) (w 0x218a28ec54d10c1 0x32f437245478a9a 0x45c0038b9b022e 0x153443245599896)))) (q (q (q (w 0xa5410e8dbc8c47 0x19042ac46d78526 0xe2c1cc87cc8ab3 0x156658d85588dd7) (w 0x21c2389c38b1421 0x156420347518a96 0x15662a5886e880f 0x26323d5c54d0fe1)) (q (w 0x152c3fa47c78716 0x1f8e2a588728fc3 0x2fd2400c05908d5 0x18544ff4821852e) (w 0x22b631e87e2910f 0x349a466c96702b1 0x7240e6811306be 0x153443348d7880e))) (q (q (w 0x24965628b3291bf 0x1c66326871912d5 0x21d24b2c4d5024d 0xd1446749798a96) (w 0xb8c12885cd09ea 0xdc432786290c56 0x19c449f87631b6e 0x160c39f87390e6e)) (w 0x3458722 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,126455515504777),(26,7416311777694326096007),(29,596751179678757247349001887889),(35,11677712430),(50,62870636653077122505597064),(54,71334740861516989502693515),(72,1582191371073917348503010435743750),(90,71334740848004539675189385),(92,131953877966891),(107,8117414157133615882380),(108,74961887142613322434355294),(119,64383048328715367900954771),(123,1835103),(132,14462490561363849658374),(144,8892357580805170086086),(156,14094557385),(167,13355960679953819361322),(170,119857237680263),(171,119859250954395),(172,1026944424327389391),(175,212523165492200682788326650029407069528578917757329434),(176,136351656902713),(194,85772108693537),(200,83572548182049),(204,1441184319573041169),(205,123155772473377),(214,554660008236408864685138469000),(215,74961887142624318423048286),(217,1085487920612253835),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(227,14905419600110310195234),(228,92918531571846),(229,95117554827398),(230,99515601338502),(237,194621209362531),(240,2089335797133173826439968242941962),(246,10847144907794660253719),(247,10847144912192706764806),(256,819750800968704134),(257,1035923583082487942),(258,1035927981128999046),(259,1035927981531652230),(262,891425031574011810672575840326),(283,1121528813870399695),(284,10994520702001000833034),(289,102266259734699),(290,95669055742090),(291,102266125508746),(292,102266259726474),(298,2434171432086966247922534000746528),(301,1026919682966642856),(308,544750745893543643508466991252),(347,2028404386284037923462673126735878),(350,8412728722437417648273),(354,11289668611578937106450),(355,1026941125456560223),(356,11289920815357093109778),(363,129361814882669232803545114),(364,9187577560622266204342),(365,1089971177462849682),(366,1089973376486105234),(367,1089973376620322962),(371,52174511276858908223245567086349860904),(373,3984911084076289884192),(376,124523639335178673135697940),(402,14631419999),(411,2066283060625804623894),(418,2676254139765180075725932271594277083390623769),(419,118479157797546218477649944),(429,136351858475160),(430,423369154452783121),(433,1035949424625959112),(435,91276150149420264703877134),(436,13208332681419164295238),(441,1040455772629557383),(464,12685099164),(465,436900844592824345),(470,175925820325936),(481,14794739153262386675778),(486,74962293182698311858643142),(492,1468216364308684806),(493,1468229558448218118),(499,15503843475),(514,1049431081818857606),(515,12282028127),(517,2028466290842674116885172300431366),(518,13893034119),(520,127007620407462),(522,12175256455500821782538),(536,1085468127255666827),(553,136905439715529),(561,66499000698578623949652111),(576,9187564043226448634064),(578,1026937277300465809),(580,132505044328590),(586,1026944424327389329),(593,1008923428546789520),(595,1080987070167130256),(599,7637789816663504404615),(600,1522279351851835410),(613,72845418363038630533013646),(614,4464548966684787441689),(622,98416425255046),(643,121510733373638),(645,133055739748507),(654,15369617503),(661,423371354281426970),(665,66196547657538609962229900),(670,123160135155868),(671,932353984919879819),(673,63778184716348),(674,12987052816778924777545),(675,126457662455903),(676,57491443542417847953778846112267059206),(684,15369715807),(693,1982691),(694,1884387),(695,136355079839911),(703,2040037),(714,28411823044005510519111694),(719,1621353597059530792),(720,1621361843598065704),(722,132506655137993),(730,1080992019110232232),(731,1117020816129196200),(732,9150666051479267508390),(733,9150666050926625431646),(745,1080994213435416718),(746,16108069036),(747,15906611372),(753,599232500034115663481835536518),(759,14020043460559512240179),(763,1878064824006098994),(768,134702658117782),(777,15053083660431359901748),(781,136355885498580),(782,134706416484532),(783,136355885252788),(785,16107815007),(791,544992735825428536),(792,175933739196448),(804,116010826260627),(810,3539038),(811,14351864145614343323654),(812,936862533691826311),(813,14499438098204019736582),(814,297135835857880420980431011864),(815,1825580289944514897476308764278790),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,423369154989801494),(822,3481903),(823,3514655),(824,3547451),(825,32644465531862044113453116),(826,837768498281513018),(827,3514641),(828,6789217058629136621718),(829,34711779049106740402409148945044988408885317853218),(830,3318043),(831,3350811),(832,3416349),(833,3383583),(835,175925618802717),(837,1117015865104793657),(838,3547423),(839,14499591230488700059682),(840,12212194965348715659298),(841,14794739135668052885538),(842,30226244894692669781499910),(843,3187015),(844,3579078226248215167008),(845,3186983),(848,247605539200129040543652315146),(850,163425616307353245215308726278),(851,3350827),(852,2213825487468602064910),(853,69520097636387947350704262),(854,31435871654541756417302542),(855,2482270),(856,3547439),(858,247603725700719154157431570448),(859,3186995),(862,3350835),(863,14647165200672710262850),(864,34758831188952601950683158),(865,8043712772873949134986),(866,51679194202134),(867,10403102867),(868,3547447),(869,8929264565456276480169),(870,3383611),(871,2213875027614594449422),(872,208914994389037),(874,13208332681418425950255),(875,68915671633582329186009230),(878,3088705),(879,2213825487468333629454),(881,3547457),(882,1720455),(883,2028448957264014187361744988487686),(884,3285329),(885,12483526717),(886,14942313105852063088706),(887,1035908187906162790),(888,15052993570294320398402),(889,1089951383434608754),(892,16616688737389691836617105506075492358),(893,13288923274),(895,3383631),(896,1562799103845982278),(897,522480785271013458),(898,3514703),(902,131951194357894),(903,3187027),(905,265739869027041306),(906,1026942225236975816),(908,4280162598438304448594),(909,2842945),(910,1720343),(911,492728548786953075409384194062),(912,2842718),(914,1666430276203339874),(915,1116972981198831736),(917,616566985867583821208428699680),(918,13208413748962376736809),(919,3514721),(920,3514715),(925,3449191),(926,8117553797862142460053),(932,127558852821199),(933,66499000698578074529382538),(934,3481963),(935,1040432681274695830),(936,126458467762271),(937,2951834874649145196561),(938,7674750867052342616200),(939,788210208669253766),(940,3449203),(942,297140974714950986839901093940),(943,539785382037023665754508746784),(944,68010231737543660301041803),(946,3449209),(947,8486326530506415587462),(948,123709018448075),(949,74962293182703809416749256),(951,544998783139414076),(952,74962293182703809416757448),(954,1040432681274704047),(955,62870046267194771252543623),(956,1288072926284955665),(957,3440734),(958,1085495067505270953),(959,3506270),(960,1035943925054292115),(964,6530692400876118867997),(965,1040451374650351820),(980,684627416971264024),(981,927821796849270879),(995,522468138269736992),(996,1026942225773822109),(1008,981864992377716831),(1009,16107913311),(1011,819735405792378934),(1013,837749804301860922),(1014,13872496542763148877873),(1016,927821796849270862),(1018,981864992377716826),(1020,936862534161784971),(1022,1026919683100868776),(1024,936862535571259531),(1026,50583642456143),(1028,1441184320109936669),(1029,842273746773524627),(1030,4243016880121228558358),(1032,116009685147786),(1033,1441218403963764753),(1034,1026944424327372960),(1035,127007485812883),(1036,13892763783),(1037,1121530459916132503),(1040,96218408640561),(1091,75264598469620858676224200),(1104,16309248198),(1105,196819561537603),(1106,113813011112078),(1107,1338782651207984607975840436797446),(1108,2629919),(1109,1445707159580131350),(1110,16309420127),(1111,1612416766616289350),(1112,157783945510944),(1113,1089954680828477497),(1114,1288079525166710806),(1115,932357836364963985),(1116,3468240113826955182094),(1117,1008908577555570715),(1118,3383599),(1119,1585320401054597152),(1120,10588867999156358742048),(1121,3383390),(1122,544999332895195192),(1123,53332421509152),(1124,436900847076114464),(1125,436900846807679008),(1126,8966144564246968131734),(1127,72538648572195291275821096),(1128,3481959),(1129,517970588305244198),(1130,127007486197902),(1131,9150409302314673324127),(1132,75264524642109965081100456),(1133,9150675063626660593871),(1134,13960339591),(1135,133054732320863),(1136,11142297321521979711530),(1137,423381797829787665),(1138,8043483029360240492558),(1139,28411490944058791521599502),(1140,131951864815675),(1141,96722109052197495193927712),(1142,108205613165563492789141574),(1143,13288808583),(1144,1288079525166710798),(1145,1288082825849298958),(1146,8523413684433464967302),(1147,1360119526280519694),(1148,15033565217),(1149,981898531575742554),(1150,1396182408629731366),(1151,1085489020191482032),(1152,14027399318),(1153,127008761307302),(1154,15532982751266341707874),(1155,1288082823433101326),(1156,1445688469694529562),(1157,436881603206463530),(1158,1085497268139466959),(1159,1044962122311065775),(1160,136905372786872),(1161,3468258128225464664078),(1162,132506252337312),(1163,15089733922307694616582),(1164,175929981050912),(1165,3481935),(1166,50033148420110),(1167,132506252288160),(1168,3449143),(1169,1711543786435682336),(1170,616567288431679170618737672392),(1171,707150362641645626),(1172,3383643),(1173,1562782060006162458),(1174,3416379),(1175,2580767),(1176,1008886590141939808),(1177,8412728729038447321295),(1178,127007553347786),(1179,8523413689381267292294),(1180,14698111123),(1181,3800452647788931833870),(1182,1040432131183337622),(1183,3416445),(1184,614054529363309102598229131288),(1185,14315123807345938333762),(1186,824241204979908742),(1187,240188780772685958084458446865),(1188,3416411),(1189,2744607),(1190,837765749099577482),(1191,423388398121246790),(1192,7674777888649368436870),(1193,2454431560583041301546289728946210),(1194,113261375381550),(1195,1040432130981970062),(1196,51681073430560),(1197,51680267993117),(1198,136904768422005),(1199,8892344067255361183910),(1200,136353267253343),(1201,132506722107595),(1202,7859263322892843270280),(1203,16309198998),(1204,14295441555),(1205,1666395641519857746),(1206,1008926173768187931),(1207,842269899086741643),(1208,932347939015483531),(1209,28411527860064937077555214),(1210,72846340956976084891861126),(1211,14295416979),(1212,133055537627231),(1213,1035930179346415643),(1214,51679194169358),(1215,16711983288),(1216,123159933321309),(1217,1414162721741709338),(1218,6494024117452704669832),(1219,3383667),(1220,114363101986951),(1221,209460992081952),(1222,522468138336845856),(1223,100067437764751),(1224,15906472108),(1225,226503422312480),(1226,1445688469694595098),(1227,2213875032012842336282),(1228,1085492869623087313),(1229,2028404384168011861222355525255174),(1230,247607957051772772851671777286),(1231,3416435),(1232,132506990542897),(1233,1360119526213337102),(1234,265738218685734926),(1235,1666398390298755122),(1236,1558298803491651610),(1237,136349642858551),(1238,2213875032012305465370),(1239,1116994973847191595),(1240,8929061901822569136274),(1241,1085492868750647503),(1242,423364756406353958),(1243,11437499272096421175334),(1244,96218408665131),(1245,15369625702),(1246,15503843478),(1247,115462009725075),(1248,936862535705018507),(1249,29922832695026112912244742),(1250,3984938105674054058010),(1251,103915594293390),(1252,96218677321870),(1253,11585073225236054728730),(1254,1630362443702558767),(1255,3984830019282997207066),(1256,3416427),(1257,423371354281492527),(1258,34458075586179676921987090),(1260,132506252443855),(1261,131951059410991),(1262,131953073455153),(1263,13893181590),(1264,8412728721340859244694),(1265,1026944424931451080),(1266,132505044336841),(1267,1035923583082487958),(1268,1368199),(1269,1080963428250878096),(1270,74962293209726508034818248),(1271,114859759865078811290206240),(1273,136351858401432),(1274,886437913989574825051809439842),(1275,1121529363693338836),(1276,14315123789751940145186),(1277,16711614569),(1278,16710967353),(1279,9187577558973267345608),(1280,136901547139241),(1281,233653469265962),(1282,1085491219147604166),(1283,136905439903956),(1284,114363102011527),(1285,1094477526070509718),(1286,15101173920),(1287,100617260679225),(1289,16712106153),(1290,819734300642893839),(1291,819750799357165583),(1292,2842911),(1293,544998783139381304),(1294,436900847076180000),(1295,423388948615282714),(1296,981899081869263049),(1297,53332421525578),(1298,12765570287955624935495),(1299,102816619479187),(1300,9003002016999626956948),(1301,109412682498185),(1302,109413823348873),(1303,1121528813870252208),(1304,11326598117525976858630),(1305,1558296054712623133),(1306,1085495068847743184),(1307,10551960980964577091606),(1308,842273747645841542),(1309,127007687565462),(1310,53332421574688),(1311,114363102093451),(1312,61057026490673648194666635),(1313,1085494518957400233),(1314,12987052816778052313120),(1315,13356379571894910009359),(1316,3407966),(1318,2914918868503589240846),(1319,63778922938460),(1320,226507180834876),(1322,15101296721),(1323,133604555956371),(1324,423388948614873114),(1325,100617260548231),(1326,423371354281492506),(1327,423370803921633306),(1328,126457931743432),(1329,114363102478471),(1330,932356186828890247),(1331,1950088878576943126),(1332,136904768413865),(1333,8486331036855090659496),(1334,3473502),(1335,15906644173),(1336,136904701657257),(1337,1040455771153162409),(1338,136905574195431),(1339,15200554017583746646048),(1341,133055538389193),(1342,1080992019110232231),(1343,208923651702844),(1344,1558296054712582203),(1345,15503868111),(1346,7822248250200070234248),(1347,4462635249165255837419295248351370),(1348,720660062952120456),(1349,1121528814205984976),(1350,9187564041576107335884),(1351,15101173963),(1352,981899081869263046),(1353,1612351895497400390),(1354,132506722107596),(1356,133606166667471),(1357,1842027227269890082),(1358,190221619159069),(1359,1121529914053157077),(1360,119858445148206),(1361,679959),(1362,544987235649716256),(1363,100949106390483070995275783),(1364,1026944424864284879),(1365,53332421574681),(1366,51681073496096),(1367,14020610977884839313457),(1368,13651707640309671051314),(1369,1622039),(1370,126034796857415832447967314),(1371,100617260753031),(1372,51683154059293),(1374,792729753094414482),(1375,297137347420983308888509530152),(1376,259998239548003133278107533346),(1377,114363102224523),(1378,1035948325114331336),(1379,16711614581),(1380,16711065657),(1381,1711504753772953657),(1382,136905506611381),(1383,51681006321696),(1384,824252750187544710),(1385,1612398074985767010),(1386,15503376519),(1387,9187564032779745624237),(1388,1441205211099496473),(1389,133055538430150),(1390,133056410894537),(1391,1085494518957547718),(1392,132506655146185),(1393,127008761110663),(1394,132505110683753),(1395,940900323176949429703350386746),(1396,995415928132460745),(1397,15638012054),(1398,1801502528748806162),(1399,132506990485703),(1400,96722957962790931347734560),(1401,63140763971218915807341201539184787522),(1402,13289054361),(1403,1378133375638200343),(1404,111838108835827811588194388),(1405,208914994790459),(1407,1288112512864354330),(1408,1228871),(1410,199018182058061),(1411,226503153811488),(1412,2213875027614258954266),(1413,8892357587952868163744),(1415,14020070482157679116345),(1417,133055538405577),(1418,265738769112760346),(1419,136905574121529),(1420,1121528812594897041),(1421,15503646855),(1422,1121529363693338845),(1423,9187568552323835527389),(1424,175934277034016),(1425,136905439977673),(1426,175925820325920),(1427,1049465719119863958),(1428,175925820260384),(1429,134706416558269),(1430,136904701305001),(1431,1085463728873414795),(1432,123709353738286),(1433,75264561576132711257112776),(1434,14942272563556993163270),(1435,132506990280785),(1436,9187564044322335940742),(1437,16308682899),(1438,1026944424931295389),(1439,136903493353653),(1440,16308953235),(1441,1026944424058880157),(1442,1441184319908610073),(1443,14905419600110645796898),(1444,9187527987488173162550),(1445,1085463728873414798),(1446,1085463729074946190),(1447,932356186829086859),(1448,8486322025257252274310),(1450,1044962122311000233),(1451,18136064257741206744940569),(1452,8117409665079062012051),(1453,1049465169229701254),(1454,10067501191),(1455,1040428282691272873),(1456,1288079523354746894),(1457,11208310919),(1458,1035941177415876742),(1459,175934544412704),(1461,599232499111764944048062873743),(1462,35063091988392191936053318),(1463,616567288431679170618267918535),(1464,127008760782983),(1465,1693419988063158328),(1466,12013715603),(1467,9150670557827942441133),(1468,1441184319505956881),(1469,113808983597131),(1470,1121528813870399654),(1471,8412728729037641613469),(1472,114856882069391935814860860),(1473,584376614251204040031361687691),(1474,136904030462136),(1475,1666395641519857714),(1476,113259361722383),(1477,13825851438),(1478,3800452647788864684046),(1479,43433863675926),(1480,927843788289327131),(1481,131953878859803),(1482,1008892084880891931),(1483,51681006338090),(1484,1089970077414260850),(1485,73146875099735434166681735),(1486,8412526042313250930856),(1487,56826413423925238221193362),(1488,132506721845420),(1489,136351858450599),(1490,101716571013289),(1491,127008760971335),(1493,1080977169931051089),(1497,8892375604000980631728),(1498,8265123232005697019962),(1499,1504252308690165830),(1500,827006212637382408263510179854),(1501,1089984367642452046),(1502,1013429777154179228),(1503,56826413423925238221193367),(1504,1035927977571672118),(1505,121510666248348),(1506,115460935975058),(1507,1040455770549117063),(1508,15100805213),(1509,127558852501670),(1510,96768768532615),(1511,75264561576132708304060583),(1512,6789226075725338370219),(1513,102266997956777),(1514,7416311777694326096017),(1515,1121528814205984944),(1516,96768768688143),(1517,1896078671618916402),(1518,1085492869623152852),(1519,1558296054712623130),(1520,1085492868750647441),(1521,73148498570860252624437448),(1522,1121523315976298665),(1523,981896331680506002),(1524,1013423729169260689),(1525,1117024664621293736),(1526,9150670554526656102568),(1527,1103483076057931942),(1528,4464630039175399702578),(1529,128108541395150),(1530,96768768655499),(1531,423388396711698464),(1532,1085491219280551951),(1533,8929075413172348158118),(1534,128104850071694),(1535,981898531710288010),(1536,136905372336297),(1537,123709756276893),(1538,6789217058629136621704),(1539,927841582420713487),(1540,1116992772810154000),(1541,3506273),(1542,1269907),(1543,1612351895497400358),(1544,128106460790951),(1546,1067455378080784550),(1547,130305752514731),(1548,9150670554525783654568),(1549,132502963716201),(1550,16175112368),(1551,614091105974070521880817033383),(1552,792729752087707787),(1553,8855450582408893153424),(1554,1121530463808970936),(1555,828762948898177171),(1556,564555066033151200969620537478),(1557,1116991675178483832),(1558,1630356947285434410),(1559,981870491076845706),(1560,7600851288121161212048),(1561,128103306305670),(1562,101167352135833),(1563,124806650757288),(1564,8412557571359201657000),(1565,1026919682631073959),(1566,134706416476340),(1567,9187568546274843492532),(1568,133057014079605),(1569,247606446115881703097323814922),(1570,1116992770998689846),(1571,616568195199875894981846343880),(1572,128105319817354),(1574,123615100178949695544115210),(1575,6899906541816393212058),(1576,101167352135827),(1577,68915671629080378624761991),(1578,6936818042713054306451),(1579,1103498469489172659),(1580,824254950485901447),(1582,102816686727315),(1583,6936818046012461760659),(1584,1040432681274720431),(1585,8080516174183870578843),(1586,1103514964244086919),(1587,134706416222343),(1588,409871001766641678),(1589,1026919682631098536),(1590,927840490828922958),(1591,119857236893723),(1592,86446239585475346231984142),(1593,1035947768780972122),(1594,1008926177123631179),(1595,3394610780563317194774),(1596,1026942224767189127),(1597,837769589873303595),(1598,73148276912643758413807648),(1599,67706708771828323725033504),(1600,1008905284121591904),(1601,6862981525173181931655),(1602,837755298705260571),(1603,123154966257689),(1604,810742502202146832),(1605,1035926881885814886),(1606,1085495067438088337),(1607,133606300934345),(1608,3367548648892260790728930442054176270729756678),(1609,175925887426585),(1610,94018513068170),(1611,1121498024188764299),(1612,1008919572671488015),(1613,4543799557155107736773363735101585),(1614,423369154452701201),(1615,232760536037143348928926007322),(1616,495231633054083373942468378758),(1617,6936696433977169379421),(1618,5801308950768048714567620959264800),(1619,14942313113000029519938),(1621,15052993577442286829634),(1623,6863017558368784269427),(1624,74962256293718159898493070),(1625,842269899086766219),(1626,233653469462570),(1627,932341891634380939),(1628,932345739992227975),(1632,1522279352187379730),(1633,14351864159359312551942),(1635,9187564043776405405867),(1636,1085497267669303441),(1637,6510051384),(1638,175933739196472),(1639,123708950970513),(1640,1026944420837302417),(1641,96768768655375),(1642,14351864157160289263626),(1643,3579078221850168524822),(1644,8892123369431062618246),(1645,1049465169229701263),(1646,9187564041576979701936),(1647,108816532174561988472799270),(1648,2028404386283927211470834052063238),(1649,1067478468093370536),(1650,1711431636585504828),(1651,132506251952273),(1652,14942159963120948363279),(1653,1085495068646301872),(1655,981886983817895994),(1656,1414163272303001647),(1657,837766299459616934),(1658,66497856761726133561598091),(1659,123323642009937538569273382),(1660,59485386955573298366970991795922845730),(1661,10551947481162623344672),(1662,247607957051781782249547120655),(1663,8929061902373466005673),(1664,123709823328401),(1665,74962293182680717524852908),(1666,1116992773615460380),(1667,282270278373146871828672757766),(1668,1117012562409168989),(1669,51680335159311),(1671,1441182120080048145),(1672,1085468127255675049),(1673,66497856824778177679360139),(1674,113260167282749),(1675,117269494108169190139822114),(1676,1825612478804273427330400673480719),(1677,1121528813870096557),(1678,932341341542989959),(1679,1103503417291497651),(1680,1121528812259319953),(1681,842269349196734606),(1682,10551960991960700026902),(1683,828762946549137542),(1684,981863890114289680),(1685,134702188167317),(1686,16107405373),(1687,131956026343451),(1691,423388396711575574),(1693,792372905794208177751364730894),(1694,1932094270068727822),(1695,247617327739620402908436430882),(1696,136349911810109),(1697,74053495659447466765525128),(1698,119859250946183),(1699,837769592356388891),(1700,66498483964537087903039633),(1701,39216688545572550453213186462837874828),(1702,1026944420635943057),(1703,136905372401833),(1704,136905372278937),(1705,16949685320931284633034605010952142854),(1706,62870046285209169762017416),(1707,9187433414645045977267),(1708,4243174508307478405146),(1709,136905506594969),(1710,75264044819568778020069511),(1711,16616688715104353277841031299877453839),(1712,1117005969499996217),(1713,131953476337832),(1714,539769061058762446553242501160),(1715,132506721951920),(1716,13208386727914703872047),(1717,11585672273262237646895),(1718,927843781712404495),(1719,131951865561121),(1720,837755302261776400),(1721,981883686357368922),(1724,7140022264638931450027755482890272),(1725,1116978477548707933),(1726,927827291655610446),(1727,131951865110621),(1728,8523413691580491948183),(1729,871584749912845576394383261728),(1730,28413151371724347110801422),(1731,465519862336850895076083253388),(1732,62266542601562044521250838),(1733,1085481873164558512),(1734,708167595791243879978815979542),(1735,124806851911818),(1736,8117553796212875042955),(1737,8929151952371149709393),(1738,1040445325389774995),(1739,9150675063617465548856),(1740,1103514965116666063),(1741,708167596529302794111547605014),(1742,1085494515601866921),(1743,981886983817609243),(1744,133603012305049),(1745,824251651280019601),(1746,8486331036854822174870),(1747,13651680617604408205362),(1748,86446239585475346231984150),(1749,828762947891421322),(1750,1040455771018895529),(1751,981868291314892833),(1752,74962256293718160435437736),(1753,1288079523153321998),(1754,581655),(1755,172627285393437),(1756,8892371100401353335003),(1757,1414228695392411695),(1759,828762947891314822),(1762,14698340499),(1763,8486344547653704114310),(1766,6789217054780376113288),(1768,65894058065276871328923670),(1770,8929174493463661822102),(1771,569508639874179046496250413171),(1775,56825306493165181198278796),(1777,62871558931738411075223692),(1778,74054823978158554413744268),(1779,73148498570856949995421830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c4c3871115f1 0x271415d876d045e 0x1cde2b48bf10c9e 0x3a457c898705e1) (w 0x233c387833d0576 0x1cdc2e785cd1286 0x15a41a2859d0b36 0x310444d88470722)) (q (w 0x1ffc42a88890f7e 0x4c446b814d0fb6 0x44c1e9845d0a26 0x130425984e509c2) (w 0x371432084f9115a 0x222c0ac80f70aba 0xf42074c0f70aba 0x13841ee82f19116))) (q (q (w 0x3dc297852d0a12 0xcf4074889c867b 0x1c32074c623112a 0x117428981ab029a) (w 0x12cc27284e10226 0x15fc163848f02b2 0x101c07b855d1b8a 0x15fc5b742c781d2)) (q (w 0xb1c296850909c2 0xb1e07488ad01ee 0x157419ec50917e5 0x24941e3845313ee) (w 0x3dc07482c70a3a 0xa444ee40e9915a 0x3a43f142c7852e 0xd1622984a481d3)))) (q (q (q (w 0x258a2cec78109c9 0x1dc2387c76b0af6 0x110c39bca950af6 0x1dae1e683dd13da) (w 0x2a544f2857b07a1 0x1436297852d0a1a 0x3a407b848d13b2 0x3415780648ee3)) (q (w 0xd2c0d587e1012a 0x18dc08a8113145a 0x150426884d709ca 0x2d0c2d789151522) (w 0x101c4ec8a350b5a 0x1962ac80f7091a 0xf40d583511509 0x29bc23485e50162))) (q (q (w 0x2d0c03283cb151e 0x1dac51a85af0b5a 0x1dc42038559091a 0x3dc07489d9122a) (w 0x15ec2be85de80cb 0x1e062ae80f68ee3 0x1e042848bf31469 0x194074851d064a)) (q (w 0x235e1fe83ea915b 0x14741928ac51331 0x3a4456849900ca 0x70c481406581ee) (w 0x3a61f183e70df6 0xf8c1f3c46b00b2 0x22b60328407126a 0x1382492c54d1075))))) (q (q (q (q (w 0xf441ef89c58a12 0x14743c0852f0a5a 0xc94456806501ee 0x127c0d548ad915a) (w 0x1394089852d0abe 0x124c24c83d10966 0x3dc24683250a3a 0x15343c949d7915a)) (q (w 0x25545fc89a493e3 0x144c02c805f12ae 0x275c320814d124a 0x37143d584b300ca) (w 0xf44296855f0306 0x101c249851d0932 0x123424f89f1064a 0x188c203c8ad01ee))) (q (q (w 0x255625981588f57 0x26ec45680f71506 0x26963d580650b02 0x2a0c46d8d810c6d) (w 0x26946cc84e70ad6 0x1eac032840707c6 0x26ec54c8158880f 0x22b43d580650b02)) (q (w 0x1b2a032c40701ee 0x1534413440794e6 0x3743a5454d80ca 0x24444b046cb8016) (w 0x48c1c586c10666 0x139407e86cb0232 0x60c5ee84b30dca 0x124c2a6851d00ca)))) (q (q (q (w 0x157c4cc8ac501ee 0x188c28e80f70932 0x237c32089250f02 0x1b064c5864e8927) (w 0x5e22a6c3330a99 0xafc36c8a170d06 0x1941c587130762 0xccc0f3833682f3)) (q (w 0x2cc44ed88951066 0x118422e85130d56 0x1b9427284e101fa 0x276432080650966) (w 0x60c249855d091e 0x56219bc0f70abe 0x236c2ae83371116 0x3dc24989d90ad6))) (q (q (w 0x3dc24989d9113a 0x211c0bc889a866f 0x4c43558b3113b6 0x3f4230845d0a26) (w 0x1b9454184e509c2 0xcdc2bf81590966 0x123c4ec864100ca 0x157c0c184930aba)) (q (w 0x152c414417981ee 0x12343f1433780ca 0x117619280f70f02 0x152c41e417982f2) (w 0x152e09181188927 0x3a20bcc63d02f1 0x1aae49a878b0832 0x188a0bcc17908b9)))))) (q (q (q (q (q (w 0x11762a689611646 0x153607b85a50c45 0x5e42978bf31529 0x166457846cb81ee) (w 0x172c37187630c56 0x25ac38c875b130e 0x145431186cb0952 0x3dc30585630306)) (q (w 0xf442a6854702f2 0x5e4297851d0a5a 0x16a419e454781ee 0x237c2a3896113ee) (w 0x147429683d108ba 0xcf60bc80f70a5e 0xf4222ec50d01ed 0x14bc22e888b15d2))) (q (q (w 0x3dc0bc833d0a5a 0xfec4e2433d8c7a 0x5e4296852f07a2 0x117619e851d01ee) (w 0x3dc246888b1265 0xcf619e817908ba 0x1dac49a84390f15 0xc940bc80f7091a)) (q (w 0xcf43f1833d0ab2 0xa1462a87e088bb 0x124c13f8aa1013a 0x13945c382bf0616) (w 0x1e414b86b1133e 0x179439f87390952 0xbe42c18b6d08d2 0x18741e984390886)))) (q (q (q (w 0x2cac26b8adb07a2 0xcdc19586370c12 0x25e42b4832511ba 0x156422e8b1d0b32) (w 0x9fa249c179067a 0xf4403c84431342 0x139438a84d108d2 0x1ac4364831501fa)) (q (w 0x5e40f385850e7e 0xcf419b8559064a 0x4341a98dcc8a1b 0x3c156803d0356) (w 0x1fe42eb87e10bca 0x5e42b1806512be 0xc9446e85591686 0x2a8419e80f708ba))) (q (q (w 0x16bc249850d0a3b 0x16643a889790ad2 0x5e42ac8b1d16b6 0xc9422e88dd0d56) (w 0x27fa249c065067a 0x1564249850d988e 0x117446e86ab02f2 0x1472249c33d064a)) (q (w 0xf4c03c82970d5a 0x110c50284690bca 0x16bc3a883370872 0x156451a8b5b0b32) (w 0x3dc46e86ab02f2 0x19419e832508ba 0x12d426b82d8866f 0xb6622e817900ca))))) (q (q (q (q (w 0xb641e883370fc5 0x2374355856d0926 0xb6619e8559064a 0x46219bc1a51785) (w 0x295c4ef833711ba 0x1942b182d914f6 0xcf407b832502f2 0x135c54189fe80cb)) (q (w 0x1234243815909a2 0xc942ac845d00ca 0x19607b8179067a 0x23f207bc1e711f9) (w 0x60c2b141798572 0x20cc07b889485b3 0x6f40e485b881ef 0xc961f084e28393))) (q (q (w 0x263207bc0f71039 0x18ec319832b0c12 0x1f2c4c18822866f 0x117610a8c00867b) (w 0x124e46c85a30b26 0x2a7c271c4b514c1 0x18641ab863a8a3b 0x14be53a8a710b46)) (q (w 0x151e26884d70c0d 0x2d422a6cb3d0abd 0x278c2af45598482 0x188e1fd84e08c3b) (w 0x3ea355c0db01f1 0x3ee093812d05fa 0x103c119838b193d 0xa743c987950f1e)))) (q (q (q (w 0x19414b8291008e 0x34b405c852a8d5b 0xa5c1488047108e 0x19446146cb80ca) (w 0x1c063808bde8e27 0x1fd238cc83d1076 0x242239cc7f1100a 0x18414b83b30452)) (q (w 0x29bc22284390bca 0x1cfe1c5855b0306 0xad414b89950765 0x162c2b7854717ea) (w 0x1cfc2a084d109c2 0x60c5e18bfd0b6e 0xe2c2ad8771146a 0x1d2e3908bde8e7f))) (q (q (w 0x1d46032838b1559 0x1d6e4118aa51095 0xaca3b5c065159d 0x1404439478184ca) (w 0x1eae03289490f17 0x15042cb8a6f13d9 0x2f0c27084d10c06 0x5843e346038ee2)) (q (w 0x18240c185150f8f 0x181c30f81cd021a 0xfac2c5854709be 0x156c3b88a351786) (w 0xa5c3ad802d09ba 0x151c2a08a6f0bca 0xb426e83eb0b16 0x312430181831786))))))) (q (q (q (q (q (q (w 0x18fc2ad8771146a 0x2b5439c458b80ca 0x13442a08a6f13da 0x145427284a9097a) (w 0x156c2c587711786 0x208c49d88448b17 0x180e032876b1ada 0xab40d58d5d0145)) (q (w 0x180c023894d054e 0x17f42f28637052e 0x16bc2a08a6114de 0x31242c5851d0902) (w 0x2f0c31f8771146a 0x162e032855b0306 0x43430386090f8d 0x12f42c784e509ba))) (q (q (w 0x1bec4f481bd07d6 0x60c5e18515129a 0x1b2c55246038c7e 0x1946378833113a) (w 0x18fc0c186030492 0x2ae43e642498b16 0x194301c83d1076 0x1c4410786928c3f)) (q (w 0x2ca4491824d0aee 0xebc32884c70962 0xdc4258c0d30372 0x24fc3d586d906de) (w 0x31c43428683125a 0x17ac263c38b18de 0x1b2e032863f0c3e 0x1ce6014802509cd)))) (q (q (q (w 0x9243adc0790d95 0x60c31f85150c3e 0x8cc58a42498b16 0x1efc05c8b568c3f) (w 0x20cc30f89db0352 0x31244a68b8b18de 0x187e1c58183066e 0xe443e78bdf0fa1)) (q (w 0x1a14496894906e2 0x1f1e0328c6f1b52 0xdba30fc63f0c3d 0xe2c1b887ab0962) (w 0x1a0c36c893f125a 0x19426344b18d0a 0x17ac30f8079098f 0x162c12488470306))) (q (q (w 0x1ab2124c63f0a2a 0x1b641b88b290452 0x162e3428683125a 0x1cfc6b087791811) (w 0x162c6388b89008e 0x31bc31f81570a2a 0x187e03281830716 0x1ab611487610a81)) (q (w 0x5845e289ad09a2 0xe2c637861f0352 0x187e005863f0306 0x1a0c49f86d913dd) (w 0x1941c58c710d0a 0x60c28a861f00f2 0x152c31b461f8ab6 0x29841f585fd09ce))))) (q (q (q (q (w 0x180a2a5c7710902 0x156c5e1854b0c3e 0x92400580050c7e 0x214604460380ca) (w 0x1eac36d83af1ac2 0x36a407e84e50952 0x1941c58c6f0b16 0x12a43d586da8c3f)) (q (w 0x6a40b08bc5075e 0x60c1c586cb0c3e 0x1e2a30fcc6f0c7e 0x1941b886d30e62) (w 0x2c28a861e8d97 0x187e0c185150eb6 0x12a460889b90d95 0x11c07e84e509ce))) (q (q (w 0x31bc2c58b891b52 0x1b2a2c5c0650716 0x1ab625484d10d5a 0xcdc2c581a9178a) (w 0x17ac28a838b098e 0x187c005863f0306 0x1454263807918de 0x180c42381830bd6)) (q (w 0xca2124c63f0492 0x139427386050ade 0x1fc463b87f48b17 0x296a301c0fd022e) (w 0x180c27289450c0a 0x8cc5c546039682 0x187c59781aa8c3f 0x3f408987c70452)))) (q (q (q (w 0x187e0c186030b16 0x139c58c81130355 0x2b342d783eb001a 0x28d4002851d0902) (w 0x187c28ec55b0ee2 0x156c5e18771146a 0x14540c182490c06 0x3f435684e48c3f)) (q (w 0x131c03c84b11b52 0x18fc2f585150716 0x60c301806518de 0x131e124861f0a2a) (w 0x187e0328aff0b15 0x1fac302811714b5 0x187c240851d14c2 0x2d042ad8183146a))) (q (q (w 0x1a34423863f1086 0x1f3409b8a330e46 0x924263883d1076 0x9265e1863f0a2a) (w 0x151a263c2330f8d 0x1374051894d0b1e 0x3364097451d8c7e 0xebc14b832b16be)) (q (w 0x8a436c838b1652 0x2f146d487c70d06 0x131c023851d0016 0xf3c63c84d90a2a) (w 0x139407e8a61141a 0x13442708bc3093e 0x1941248563177a 0x64c0c487848a3b)))))) (q (q (q (q (q (w 0x158c24f851d0a8f 0x12c46d4451d8492 0x1f42258c06518de 0x62403287cf129e) (w 0x17ac1e980fd0962 0x158c237851d0a2a 0x2ef426884e109ca 0x4dc38c451d8492)) (q (w 0x18c22c7c83d0f9a 0x8a40fd828d0db2 0x36a43e380470d06 0x18fc237858f098e) (w 0x61624f818500ca 0x44c0c28d6f0961 0xf4c07e858f0a3a 0x134453084e109ca))) (q (q (w 0x9242b18bbd08de 0x18fc2f585151786 0x25346c68b8a830b 0x1a3400289e9004a) (w 0x3f425e86550232 0x2cf41fe8aeb09c2 0x6940d38771146a 0x18fc0c281830ab6)) (q (w 0x50c3a5424980ca 0x2664258c86f10c2 0x14541248563098f 0x92603281850a6e) (w 0x34dc4be80850f29 0x3f4432851d80ca 0x9240c18185034e 0x20cc4d583ae8b1f)))) (q (q (q (w 0x19432a86e30716 0x18cc1fe8b3c8c0b 0x139c2fe86050afe 0x60c0d2858f09ca) (w 0x37422c7c249030a 0x140228ec0650a3a 0x21cc302c0650286 0x1384254877f0e62)) (q (w 0x2cf230fc06507f6 0x163c2b1861f0962 0x19412481850a2a 0x12c625488048493) (w 0x26642d28a3517e6 0x2cf441d85370a2a 0x92441e88471086 0x1472124c1850c7e))) (q (q (w 0x28d459e8aeb01fa 0x60c2ad81a70ee2 0x131e03284c68b1f 0x1454263858f0ac5) (w 0x1de43cf44c78a6e 0x12a430287230d1a 0x50c63b80fd09ca 0x69c2c7c86510e6)) (q (w 0x61426385150306 0x1c8430245a58c7e 0x44c254858f1b5e 0x12941fd890109c2) (w 0x222c24a44a580ca 0x14542d28563094a 0x131c12485390a6e 0x238a124c63f030a))))) (q (q (q (q (w 0x69c575878f01fa 0x266448f8a350306 0x1944218b3d0a6e 0x614124883b108e) (w 0xb8463641858c7e 0x13c427682a70eba 0xa5c12a8699008e 0x110c19585e5131a)) (q (w 0x14ec31b8427087a 0x16bc5f984d10bfa 0x133443483370e56 0x213442d87b30716) (w 0x6142f5851510ba 0xe2c266424980ca 0x1b8c66685e484ab 0x13fc33987230b96))) (q (q (w 0xeb219bc0650716 0xe2c36c876d155e 0xcda263c8c3094b 0x28945db4337881e) (w 0x19420786ff1252 0x50c28a8a58899b 0x162a2c7c06510b6 0x16960898da106a2)) (q (w 0x131e032868b098d 0x187e032814314b1 0x19430f875f10d5 0x61447c85150b1e) (w 0x64464387b68c63 0xe2c0b08cca8323 0x23c49d4673898e 0xa5c402882910e2)))) (q (q (q (w 0x91c5a585e51716 0x2c6400287390886 0x12f4268854b0a76 0x12042d68bf30952) (w 0x18fc28a81a30ce6 0x6142c786310a7a 0x152e0328771146a 0x56c02a8c330179)) (q (w 0xbf417d8c9b1a8a 0x14ec31b844506ae 0x2fcc25e84d10bfa 0x145433984810b5e) (w 0x614318853d0c7e 0x11162a58771146a 0x21dc199838b1995 0x12f630f886b1052))) (q (q (w 0xcac1a983371ae5 0x13442fe8b190c6e 0x12042d78bf30952 0x28d42c78445097a) (w 0x61431885150ee2 0x217466b885a866f 0x31dc464886a888b 0x134427280fd088a)) (q (w 0xcdc237843d0a76 0xcde03281850a2a 0x131a222c19710b9 0x22f425244bd832e) (w 0xab45c5808f11ee 0x110c19585e5052e 0x13442fe853b0c6e 0x28d425e848117e6)))))))) (q (q (q (q (q (q (q (w 0x111431885150ee2 0x1c02252c185066e 0x65c43544bd8286 0x13841e984bd098f) (w 0x11bc21e853b09a2 0x145419b8445094a 0x134458c4337830a 0x21dc12a87b4894b)) (q (w 0x3f463b825590d6 0x152e03285a50b16 0x2b345f984a50019 0x9242a584810b5e) (w 0x28d42d285150c06 0x61431883370ee2 0x65c0c787b68903 0x28d42d28481094b))) (q (q (w 0x120619b81850ee2 0x92212ac06504a9 0x29d412a84bd088a 0x139453083d30226) (w 0x14ec26884d709c2 0x1204237843d093a 0x18c40c28515066e 0x1942668a768493)) (q (w 0x65c30f887284ab 0x614124851510fe 0x130c09e89d48493 0x17ac4028a1d14b2) (w 0x2c6433a433780ca 0x11c423a83368903 0x20f428a819704aa 0x61441f88411076)))) (q (q (q (w 0x1daa0c2c63f0492 0x1943904249852e 0x1f4219bcbdf04ab 0x63c3d244bd8312) (w 0x14ee0328a1c899b 0x19464981031155 0x162e30b8a748a97 0x2874665893f161d)) (q (w 0x2e322c7c0651492 0x23043bc45a580ca 0x23fa2fec06508f2 0x24ac302443d887a) (w 0x16bc53446038286 0xcd40f183148c0b 0x187e1a88c34866b 0x2322318c57f13fd))) (q (q (w 0x1ce43bb467380ca 0x13360c484cc8d33 0x126c356c1a90ac5 0x1b2e1f088ee8937) (w 0x1b4e0cb81890fa5 0x2a2236dc2ad0525 0x50c1b7470181d6 0x1c860b083b28e33)) (q (w 0x2922391c06512b1 0xd0c3da473f80ca 0x18dc19586868e97 0x1e740f3878c8eb7) (w 0x1dde23c89468ebf 0x1aba3c5c1cf1b39 0x1943bb46af80ca 0x1eae0328d848eef))))) (q (q (q (q (w 0x1f1e15782b10ce9 0x1c7a3f0c4eb13a9 0x19427284e70952 0x1f8e0cb883e8e3f) (w 0x165a3fcc1b11b0d 0x116a1f4c3e903fa 0x1fc240ec065081e 0x1dda455c14b028e)) (q (w 0x9040df4777832a 0x23060c98778915b 0x230e44a81e71065 0x1dea464c4d70c61) (w 0x194552477b80ca 0x237e0cb888291b3 0x287a477c1971055 0x103c3bb48ff80ca))) (q (q (w 0x29841b18be28eef 0x2eec4344901830a 0x24a656e8b3c924b 0xa5c03c81dd051d) (w 0x1b241d9817f062a 0xa3e03286e30d1a 0x24ae1948ab715a1 0xca419582b5132d)) (q (w 0x5ea499c1fb0e9e 0x1940bf417b80ca 0x1556032855482ff 0x6020bec06502f9) (w 0x194281418180ca 0x140603285008a07 0x155a27fc06509fd 0x1942a9455780ca)))) (q (q (q (w 0x141603285048aa7 0x116222bc06508ad 0x19422a445980ca 0x116e032845a88ab) (w 0x25f2489c0651225 0x1944b9494780ca 0x22e603288b8929f 0x16524acc06512b5)) (q (w 0x19450d459580ca 0x257e0328a3692b7 0x2312335c0650cd5 0x19432a48c580ca) (w 0x1dfe032877e8cab 0x297a4b0c06514d9 0x194362496b80ca 0x25ce0328aa68d8b))) (q (q (w 0x11a395c0650e55 0x194465404780ca 0x25e60328b969197 0x1c0a469c06511a5) (w 0x1941d1470380ca 0x25f60328bb88747 0x31c24c1c065149d 0x1943b7498780ca)) (q (w 0x262e0328a5c8edf 0x26d24c6c06513a5 0x19449d499580ca 0x265e0328d0a9277) (w 0x3272295c0650a55 0x19447149a180ca 0x26960328d8291c7 0x35624d5c06517ed)))))) (q (q (q (q (q (w 0x1946cb49ad80ca 0x26e60328ca4936b 0x2392473c06511cd 0x1946d448e580ca) (w 0x274e0328d8c938b 0x18ba4ebc0651af1 0x1946c4462f80ca 0x27c60328d9a93d3)) (q (w 0x3624fbc0651569 0x1941ae40d980ca 0x16ee03285ba86bb 0x34924ffc0651a6d) (w 0x1940d74a0580ca 0x6be0128c5880cb 0x2a72506cd3d0efd 0x278c4804a1184aa))) (q (q (w 0x287614880469437 0x1572013c0270409 0x28c1494a1f93c6 0x144a512c20517ea) (w 0x336c1484a2d8966 0x22d46424a33851a 0x10f42a04a3782f6 0x77466f454197ba)) (q (w 0x292e042817e9493 0x1162527cd4d0fb9 0xbfc61e4a539b6a 0x5a252cca751222) (w 0x14c44944a5b80c6 0x13b427886f09253 0xd5e17f835694bb 0x11762d1845d1795)))) (q (q (q (w 0x297e47888a91649 0x18da534c775008d 0x33ca536c34b17de 0x107446a49f393e6) (w 0x664454817c94e3 0x2542354199826a 0xb361668c509153 0x27524bbc11512ed)) (q (w 0x190443a49d58986 0x29de047845894e7 0x155a036c5d100d9 0x1bca53cc4710a32) (w 0x10dc2504a89822a 0x2a2608b8a888943 0x5ba54bc3990fb9 0x4d40be4aa184da))) (q (q (w 0x2a9e07f8666954b 0x22fa556c21d19fd 0x1b9a557c6830e52 0x1be255ac4c501a2) (w 0x324024801b0416 0x5fc0be827f04fa 0x1be6174868d0d62 0x199a55cc4bb1475)) (q (w 0x9f4064801b0092 0x22f4502817d04fe 0x28ba55dc08f0d06 0xec2567ca8b04ce) (w 0x1be637183b30df2 0x2b4637186b11a75 0x18ec1fe8a7d064d 0x219a56ac35109ce))))) (q (q (q (q (w 0x1a3432a4add88ca 0x1e82578c18115d3 0x2546aa4afd8326 0x223c0c48a4e95ff) (w 0x293e57e81971102 0x1cfa57ec7130db1 0x2c6104b03927e 0x2c3e114852a961b)) (q (w 0x293e527818f0f81 0x25aa588c2970e45 0x24c6914b2b8466 0x347404e81c09663) (w 0x1b0e361846c96a7 0xc8c0fc82d30379 0x9044954b57864e 0x2da61e98a7696b7))) (q (q (w 0x1e7a50cca190a09 0x23445494b6d810a 0x1c1c346817c96df 0x340048c289717) (w 0xd541a98c6a971b 0x2ea615f8846972f 0x18ca367c0790d9d 0x115a5d6ca7517e6)) (q (w 0x16b42f34b8b9716 0x15742378456975f 0x1eac34485151236 0x2c1a5d8c40f02fa) (w 0x20c0be4b078e26 0x211449d88229773 0x24bc1b84bbb91ee 0x20fc40487d2925f)))) (q (q (q (w 0x264e3898992977b 0x2f0e339896d0d89 0x27164e28a371079 0xd7251bc3831325) (w 0x1d643bd419d833a 0x152e0c7854a978b 0x1cfa5e5c1890f9d 0x12442f245f78bee)) (q (w 0x280e501896097df 0x15525f8c91f0a99 0x95c3294bf78a36 0x304e2d385e697fb) (w 0x308603884970189 0xd5e31983570c75 0x2942614c74d12c1 0x9c1464a518e26))) (q (q (w 0x39416d40278522 0x311e172866281cb 0x2b02624c1fd1a39 0x6945f84ac18422) (w 0x3156382877e9897 0x280a4c7c98f08d5 0x33c0a24a03881e 0xe741cd8b9c98b3)) (q (w 0x31c6207850498b7 0xa02581cb030ca5 0x8bc4cd4c778172 0x5f41b88045002a) (w 0x24b43bf866f0d8a 0x14a4339499b8e7e 0x2c0e1c58b0298f3 0x278a642c60b1305))))))) (q (q (q (q (q (q (w 0x286c2ae4c878932 0x20260c48808993b 0x1f6a64fc5690e05 0x24143bd4ca58312) (w 0x18fc44d85691136 0x1c32482c1fb112a 0xc9a654c1470296 0x98c6b14cad920a)) (q (w 0x2e9617d828d174a 0xa5c3cf8193160d 0xcac14a828d0126 0x32ee4828241195a) (w 0xa3465ec297160d 0x25c3cf81930656 0x32b416589050dae 0x32ec169870d1116))) (q (q (w 0x22543ac8da6997f 0x1b5c2b58b710ef6 0x1c3416582b51116 0x22746568cbb05a6) (w 0x32fa505c9051416 0x282c1a78d630476 0x358a505c2cb195a 0xca21a4c349069a)) (q (w 0xa2a1a6c9051416 0x63c4a3807916b6 0xd3418d831d01fa 0xd246b187bf043a) (w 0xa5404982b2920b 0xe02505c24117ea 0x289c0e6824100aa 0xd3418d831d004a)))) (q (q (q (w 0x7445054b5b85f6 0x282c49582949417 0xc6c18e890516b6 0x1546174905869a) (w 0x2e940d783811952 0xc7444586410dae 0x8ec0ea834d0636 0x62436246d7920a)) (q (w 0x4c465487db120b 0x3f414a831f0702 0x238a505c34d035e 0x24c432879f0326) (w 0x1c345058b5b813a 0x6bc36b80fd18be 0x34bc48241af869a 0x3f44458c5b0fb6))) (q (q (w 0x148c3b74905869a 0x98c6b1839b0fb6 0xdd419081f1120a 0x226c43981af0706) (w 0x227436b863f0c82 0x282e62e870c920b 0xd3436b82411b55 0x7e45054ba5920a)) (q (w 0x241436b8241174a 0x45408b870c920b 0x18da5d2c34d1417 0x64c4a34ca98606) (w 0x32ee03c8946995b 0x3f41208b5b0529 0x238a5adcba5069a 0x316c432879f0a8e))))) (q (q (q (q (w 0xa1c04e80930702 0x90407e888b00aa 0x7c41a6831f174a 0x25bc5d2434d96b6) (w 0x32a46b1434d869a 0x241436b834d04c6 0x9040d78b5b03e2 0x6244ac41af974a)) (q (w 0x1b5e61485c8869b 0x23aa482c3331095 0xf42475c83d097a 0x50c423496f92d2) (w 0x299c32a4b5b90e6 0x2e9615f896a94cf 0x170a614c2ab16bd 0x5f265fc3b70776))) (q (q (w 0xcb4197838719c2 0x2c1c391868d020e 0x26f2662c655128e 0xe143304ccd81fa) (w 0x336e0bb8cd506de 0x1b143358cc31a2d 0x195433882b719b6 0xe1c1978089011a)) (q (w 0x1b641d883b3198a 0x40c4ff42b78e26 0x2f560d18bd4998b 0x2b609580ad0251) (w 0x116a66dc14702cd 0x20c4a74ced811e 0xc8c15a898a929f 0xc6c1658c3e9a17)))) (q (q (q (w 0x30fe59682d5013a 0x355a686c911035d 0x345e31d85b5078e 0x25fc3fe4d238636) (w 0x3434691828d054e 0xc7c18d82cb187e 0xa9c3fe4c3f8482 0xb2c688828d1a1b)) (q (w 0x34962b4887c9a47 0x34c659e81a70abd 0x348a699c1171471 0x127c66c4d358482) (w 0x13343698565025e 0xd343c24cd98306 0x157436989470106 0x34de14b82af0bba))) (q (q (w 0x1f7269ccb8710e9 0x34e669c8137170e 0x34e43ec813710e1 0x336439f86c5133e) (w 0x182468f8d2b1a6e 0x1407e82b50c6e 0x11c31d85af0ffa 0x34d416a82cb1222)) (q (w 0xc7c699831b12fe 0x379462b4cd98c82 0x1a462bc6371a3e 0xdf45fd8cd900d3) (w 0xb5431d85af0ffa 0x34cc18d897f0596 0x280468b437d863e 0xc6c18f89570516)))))) (q (q (q (q (q (w 0x30fc1be8d330482 0x134c25f4a019a66 0x30fe500804697f7 0x159266cc1130999) (w 0x5b40358063068a 0x18da1a2c14b167a 0x89c1a284cd1a86 0x34ae0c1897f0b66)) (q (w 0x345c2d4834519b1 0x34cc16a863b1a56 0xc6c0c1837d12fe 0xd1408984a4868b) (w 0x23c3d58872868b 0x18dc61e84e099b3 0x142d585b307d6 0xb2c18d863b1a66))) (q (q (w 0x34bc66c45ab85aa 0x3366320898110ca 0x1ff466c814b00d1 0xdf469982cb0b56) (w 0xd1461f831b12fe 0x16ae69683b080d3 0x1574270846f16d1 0x3f450286891236)) (q (w 0x30fc31b8c3d10ca 0x18dc68f834506fa 0xc6c16a82cb00d2 0xd165fd863680d3) (w 0x157a034c37500d1 0x52c52d46898306 0x1ff60c186d311f2 0x21fa5b4c19710f5)))) (q (q (q (w 0x10042504bab9756 0x160c2b4889a8803 0x128428d88fa8943 0xf4c3bd873b10fe) (w 0x18dc68f855e8943 0x18c62b4c3f8636 0x30fc36988f90296 0xdd40c1831b1a66)) (q (w 0x315e2b58902987f 0x30fc66cc0fd1975 0x34ae2ae81ac9a3f 0x123c250855710fd) (w 0x44c2708d2b08de 0x1dfc397863b0b32 0x12864bf850d068a 0x251c4bfc0830f3d))) (q (q (w 0x89c32084a11a57 0xb4c68b82210b66 0x18ec61f8d3301fa 0x1a416a80470636) (w 0x315c68f837d1402 0x1a616a8069063e 0x2a921bec7650ef5 0x23c2250c07915d2)) (q (w 0x146c3bb45b395d2 0x280607e8d0a8eef 0x18ea61fc1a7199d 0x7c46794d0b86a2) (w 0x10dc2354d17973a 0x4c40b4443788da 0x34b66288d269a3f 0xc9a500ca010d89))))) (q (q (q (q (w 0x4542744d3380d2 0x34ce69983209a6b 0x34ca69bc5af0bcd 0x338a0fac1f5069e) (w 0x22a44a84ce38afa 0x25461e48cdc9153 0x333a66ec0071b8d 0x1dc451a4d398352)) (q (w 0x27b63b889ec946b 0x221a58ec57f1639 0x6542fe4887878e 0xd8e1e383628bfb) (w 0x2b020ccc1890331 0x144544ac18ae6 0xee1e3803a9153 0x2cca55ac3b91569))) (q (q (w 0x15fc2864b338afe 0x19ee1d3867a8a1b 0x221a06cc62101b1 0x37c5ba4887879e) (w 0xee24e803a81bf 0x2b5224ec1150b39 0x22c40be459d8226 0x11a458c083053a)) (q (w 0xa645604ad5811e 0x334e14b8cd296eb 0x282269dc1050591 0x17fc2704d3d890a) (w 0xc6e18d84e48bff 0x350e3ef8a9d10ed 0x141427f81311945 0x35160ee8d329947)))) (q (q (q (w 0x165a6aac3311325 0x40c4144d5783f6 0x13c0b84d598f6a 0x5aa027c15b02ae) (w 0xd0c425415784d2 0x8543c542698f5e 0x8845af42018402 0x50c41d421596aa)) (q (w 0x50c638422190b6 0x35762c6863a96ab 0x261e4c38d9f02f9 0x19726b1c05502b5) (w 0x161c2c283f10ae2 0x2c0514d759146 0x25f44144d77800e 0x3606574817c9af3))) (q (q (w 0x360e0ca84790ce5 0x2f7c207817508ad 0x60c0b686d29b0b 0x241648288229b0f) (w 0x362641983331139 0x21dc6c6c3331649 0x366619589929b2f 0x2192557caaf02f9)) (q (w 0x4340734d9b811e 0x36861a986369b3b 0x2b02027c04f02d5 0x4c43624da792a6) (w 0x34361558d0c9b53 0x5b25a9cb530529 0xe2c1754dab80e2 0x1a5e34b874085d7))))))))) (q (q (q (q (q (q (q (q (w 0x30405f81a31455 0x36be03c845a9457 0x1c8a69bc2ab1a6d 0x11d465549dd93ba) (w 0xa8a45fc555117e 0x2ff623a8cab17fa 0x27920afc3f502bd 0x20061ee89b31002)) (q (w 0x6aa6dac0eb19b5 0x175c2ae4dbd8c3e 0x370e5458acf1b83 0x2c9e0898351164d) (w 0x1d6e32a86e30eb5 0x49a6e3c40f08ad 0x367a6e4c12d05fa 0x8cc2954d9f98de))) (q (q (w 0x373602c84489b97 0x20a26e7c1930f19 0x64c37c4d479a8e 0x222442a89db0f3e) (w 0xf9c49a4dd18ffe 0x57c2aa43e791ba 0x1ca41d883af0aae 0x1a1434186810db2)) (q (w 0x18f40c2415f8712 0x1a162f58b228d03 0x10a6214842f0b85 0x82e109820b0b09) (w 0x10be5eb843f145d 0x24d60c18b0b11f1 0x2c2e1e889b3175d 0x24261c489091011)))) (q (q (q (w 0x23825d7c5691089 0x1d1c2d04dd38466 0x376624d89e28b43 0x30b402483d70dcd) (w 0x10a41f784ad0956 0x20142b48bdf08b6 0x1d3448d840f1b8e 0x1b9e3bf873112c2)) (q (w 0x5d422c83f10aa5 0x1dfc339891b0e5e 0x276a2a9c47512c2 0x10126edc48f091a) (w 0x64c3cf4227844e 0x1e0c3cd8c4a880b 0xa4a3cdc18f0326 0x16645694c1f983e))) (q (q (w 0x37760a1850495a7 0x1e846f0c0830df1 0xa746f04de590ae 0x37a61cc87d89bc3) (w 0x15aa6f5c19710fd 0x378432a4ded8c7e 0x2e6e0038b9a9bdf 0x274c6f8c1a719a1)) (q (w 0x1dfc362866f1b3e 0x37d64d588709be7 0x5b21e6c9b30799 0x1d603a826f0886) (w 0x1562137c005095d 0x25d2221c005013a 0x34344b883eb078e 0xc9c0fc8c350596))))) (q (q (q (q (w 0x3202257c11316ae 0x328454281a501b2 0x75c1e78893007a 0x90459784af0792) (w 0x30d4165856f16ae 0x44c19381f103f2 0x12fa1e4c11309ce 0x4ac27284d50c82)) (q (w 0xc9c62e83c90042 0x8661a82d50226 0x7e411d82a70519 0xf260c487d685ab) (w 0x151c0c18563057a 0x133408982bd8da6 0x19c5618060879f 0x19e04a8a3f0832))) (q (q (w 0x27aa257c49b0c39 0x18942a1455983a2 0x32c22b7c9930a76 0x16e230ecb7103fa) (w 0x266a112c593044a 0x32c186882d104a 0x1b1415082e3036e 0x1dac4c9852b1316)) (q (w 0x17fc57046258716 0x29d454a83d107f6 0x168c60e842f153e 0x30ec61b8b7c8bff) (w 0x240c2ee898e8faf 0x20624bac3e30e92 0x240c49b898f8056 0x10de21b83d093d7)))) (q (q (q (w 0x6141f3c3e307cd 0x2a1454c89b2950b 0x1df431d4a99830a 0x1264271477d8b5e) (w 0xf1c2714b579332 0x188e3118a6089c7 0x10de1f189bb086d 0x2b924ddca83096a)) (q (w 0x6ec6164ae588de 0xa243614c37836e 0x330a650c90307c6 0x37de0bf817b00fe) (w 0x6ee0db81bb0b89 0x321e2af8c870ac5 0x3382357c6af04f9 0x1d345234ce1968a))) (q (q (w 0x369a523c961128e 0x94c26783f708e2 0x231431788cb05de 0x200c4c98c7d160e) (w 0xd0c0cf854f10ae 0xb9a177c7c109e6 0x2234592862f874e 0x2c94198862e918b)) (q (w 0x1b8c44682990536 0x207c11986550ce2 0x67c32a86e31652 0x37e632088489b4f) (w 0x2fba6d3c7c11b4e 0xb941884dfb8b96 0x1bc444b866903ce 0xa5c14c829b145e)))))) (q (q (q (q (q (w 0x13c4490846f08e2 0xe8c4c9889f09da 0xbbc29d877b0ce6 0x226c44688571006) (w 0x1f040cf881f0662 0x260c1ca861289e3 0xa6c5f785cb1536 0xe8c4c984ed052e)) (q (w 0x22344018c7d0a76 0x207c198889b0a9e 0x146c2788867033e 0x13c66d387c110ea) (w 0xb72309caab10e9 0x80c06f82f91a66 0xb764888a6b0c6e 0x337405f80950395))) (q (q (w 0xa5c42487dd00de 0x2bf41d98b250d0e 0xcac1a58b99159e 0x12443be803f05ba) (w 0x227c53d840d1136 0x1f040cf861309e6 0x184e27888351b4e 0x67c5fb8a9b14b9)) (q (w 0xcac1d98ad90536 0x207c44688571006 0x1b643bf872f033e 0x351413d4a6b8e26) (w 0x207c1c3824f1092 0x145c23a86f084f7 0x29e452e853b1196 0x1c8a555c77f0e5e)))) (q (q (q (w 0x19b440f829904f6 0x2a6c56c427b92c2 0x1b6440186690672 0x215c4468aab0e26) (w 0x1cbc53c8a6b04f6 0xbbc44f88750efe 0x13c441a861310ce 0x13c63e0819f1b4e)) (q (w 0x184e14d833f160d 0x1f040cf881f09e2 0x297421a80a889e3 0x19dc33988cb023a) (w 0x149429d40a98efe 0x11ec23e8a5d0dda 0x9ec33481c70152 0xd0c19c8835113e))) (q (q (w 0x200c1ae83a30656 0xa740cf888d10ae 0x13c43e0881f0f42 0x67c1ae87a08153) (w 0x1f0427880a9067e 0xe4c4c940a9903e 0x4cc32b89f90672 0x3fc0808df10fba)) (q (w 0x23c5c786f902fa 0x37843d0868d111e 0x19544018857111a 0x1f040548881149e) (w 0x3f46f9411d903e 0x2ce450f83271a66 0x227c20685e712a2 0xcac1a18835052e))))) (q (q (q (q (w 0xebc649889b0e46 0x219c24786e3111e 0x22346f087a1023a 0x293c32a880310ae) (w 0x2a4440881f0f82 0x4746f88a96823b 0x293c32a8de10f42 0x215c40180a91102)) (q (w 0x2a640f888f111a 0x226c3d0849f0d59 0x476054881f053a 0x1be40478d3910cd) (w 0x215c401811d1bca 0x1954054881f111a 0x334282411d949e 0x1dfc398813d0d8a))) (q (q (w 0x6cc50486f2833f 0x9ee063819f10ea 0x226c24884690812 0x2734424435d949e) (w 0x146421988750c82 0x207c44688571286 0x4744b0874d1102 0xe5c0f08d748727)) (q (w 0xfe444f8911112e 0x195c1c983bd09de 0x155c46584c906ba 0x1dfc39788810236) (w 0x11a4204877b0e76 0xcac054889b0922 0x21c583872305d2 0x195442b86f90116)))) (q (q (q (w 0x2234401811d149e 0x36441a435d903e 0x13dc1f183e50666 0x2a408e88810236) (w 0x112c1fa847f077e 0x78412c85c68727 0xf8c44b858704f2 0x1554216847f07ee)) (q (w 0x195c38487170726 0x1dfc39780a51102 0x25843a6877b0e76 0xf4c23484090896) (w 0xba444d849108d6 0x22c0438b070e46 0x293c32a88570df2 0x207c4468803023a))) (q (q (w 0x1024527827b06ba 0x96644d849108d2 0x9ee08e851b1101 0xf941ee896f0de5) (w 0x6cc20b80a9111e 0xba6248846b08d2 0x30403880630845 0x140c09b87dd0346)) (q (w 0xa5c174887504f6 0x2a4234840904b2 0x226c248877f0e62 0xcac51b8cda84b3) (w 0x3ac09380ad0156 0x2d8442487dd0346 0x19bc44080a911e6 0x25404c86f30efe))))))) (q (q (q (q (q (q (w 0x96403c894701fa 0x5a213dc11d149e 0x49c5ea80ab0f92 0x37e2055c1a301d6) (w 0x21d405587dd154a 0x1bcc054888f04f6 0x251c07e80950132 0x96403c817d0262)) (q (w 0x2663bf866f149e 0x4a40b5832b146d 0x1bc01d8b988157 0x30c06283d10052) (w 0x68c44780311842 0x1d40b2806c84b3 0xe401b83d11732 0x304062805700b2))) (q (q (w 0x2f8412c86f300c6 0x223c07580f501e6 0x130437840758346 0xe0c2388a9b1936) (w 0x1f244c986730aa6 0x4a4055832b0a2a 0x223c0d1807517aa 0x3f444d88810152)) (q (w 0x1be414d8297171e 0x2234401865510ae 0x219c047817d0262 0x474527881f0132) (w 0x21d203ac77f0cde 0x4dc55280a99bf2 0x23c0be80750fba 0x1dfc337809910ce)))) (q (q (q (w 0x37ba03aca4f103e 0x293c44688571006 0x1d640f80750f42 0x84c1fc8627157d) (w 0x2ae5278da88133 0x15ac22189751135 0x47603a8241196e 0xc7c0b2cb670701)) (q (w 0xa5438986d9023a 0x293c65b809d052e 0x3f405580750482 0x1e45a5889a8157) (w 0x219c47189470f42 0x90407e8a4f0156 0x13740b240ab80ea 0xa4414a82970056))) (q (q (w 0x251c36c813100f2 0x3f403a87130d8a 0x5961418ba0823b 0x10242e689d51445) (w 0x1e44468469148e 0x231c1fa846f128e 0x84e5278875147a 0x219c53c89d51009)) (q (w 0x28f428d83f50426 0x1ca44468875118e 0x8a43208a4f0e26 0x2ac37980c7023a) (w 0x226a109ca4f01fa 0x11bc32c8d93055a 0x96652780750ce6 0x76c23a83d5176d))))) (q (q (q (q (w 0x195c39a86d71286 0x2cd428b84fb10ce 0x21d4361813d0a32 0x1c1444688571006) (w 0x96402186410efe 0x945e686c5128e 0x1d41098013005a 0x2ac08e822901fa)) (q (w 0x293c08e402d949e 0x10e4554411d8156 0x123423484230796 0x1904055888f1136) (w 0x76a109c02d1102 0x19944a1873507aa 0x130403e80810cae 0x26646e38bb70f42))) (q (q (w 0x215c401846f093e 0x1e8203ec88f111a 0x1f42f282ad1496 0x280c2e585cd1136) (w 0x1d41098867185a 0x1bcc06380fd149e 0x21d408e82290156 0x1dfc382866f0c82)) (q (w 0xb444089610e9a 0x1f607e8a4f1976 0xcc43e081a51809 0x2061958d33106a) (w 0xd0c41a810f0f81 0xaac44d40ab8666 0x2ac44f80811732 0x1c8c58383990fba)))) (q (q (q (w 0x2f3414a82970476 0xb44408a4f00ea 0x1f4012801f0056 0xccc3ba8834805b) (w 0x1dac4c982970656 0x1f6424838b00ea 0x28c2040c0fd02fd 0x219c17282c90112)) (q (w 0x4144cb8ccd0622 0x200c362817d020e 0x1954364868d10ae 0x341c0a08a728157) (w 0xa42087c36110ae 0x4d41c88075161e 0x92208ec8490fba 0x1284424811d0306))) (q (q (w 0x47642487dd0306 0x76e0a4814d0de5 0x24f2109c38b0a55 0x17c361424985e6) (w 0x2a9c52e425988da 0xb262d18cc684f7 0xba62c383d30df5 0x98411e85e10b32)) (q (w 0x1e4148829303ba 0x83c317435d80ea 0x1d74592876b0da2 0x8142c3830907e2) (w 0x2e64641859905c2 0xb2444b835d1742 0xa44149822903ba 0x1cec446885700f2)))))) (q (q (q (q (q (w 0x24b4389876d0db2 0x190442486210e7e 0x232c26485271802 0x21d444d80750ef6) (w 0xd7652786730a36 0x193c10782570c5d 0xe2c592876b0c12 0x814184834b0c6e)) (q (w 0x2e64123800517ea 0x1b645278075111a 0x1cfc49687130eda 0xba21c9c2291092) (w 0xba63bd873b03ba 0x1ce454489b31449 0xf4c27384e10966 0x2ce0598075111e))) (q (q (w 0x219c4d9845f0e79 0xba414980b308b2 0x17840b6816f0b32 0x97411e825f0bca) (w 0x84c098839304c2 0x258448d888f0452 0x300432088490a2a 0x226c03a8c790fba)) (q (w 0x293c339851b10ea 0x2312059c89706ba 0x1824368864f0b7a 0x26410786370b0a) (w 0xe2c592876b0656 0xa3401381dd0612 0x223442b88970166 0x1c4c3b686d90e76)))) (q (q (q (w 0x1904424873f125a 0x232c26485271802 0x21d444d80750ef6 0x26652786730a36) (w 0x359c5d084db1541 0x2f5c53a83d103b6 0x2642178bc70b46 0x226c28a888f1646)) (q (w 0x31e43ee856b00ea 0x293c339851b10ea 0x293c320807c8133 0x76e19989928167) (w 0x19045cd42139536 0xc4212ec0d90226 0xcd40f18b251a76 0x200c48c82130666))) (q (q (w 0x1dec4908a4f111a 0x97441a87130db2 0x32ac35d80b3112e 0x13cc27787c1194e) (w 0x146c43a8099113e 0x232c03a888d10ae 0x36204cca4f0ce6 0x139c3a78327005e)) (q (w 0x146c59480a88167 0x293c3398099052e 0x319204cc7130db2 0x1f04095822707ca) (w 0xc1419188350746 0x18dc31d864105f2 0xa9c1558d931732 0xcac04c8075055a))))) (q (q (q (q (w 0x2ca4424802d160e 0x2a652787130db2 0x179430485cb1305 0xcac23780a90c6e) (w 0x2642a88a4f160e 0x2cc41a40a99136 0x1d4054889f11b2 0x21240168b070656)) (q (w 0x293c38986d91652 0x2a451e8a728153 0x1c4c36c8b291092 0x113456e40a9949e) (w 0x84e204846f07a6 0x71c6538af30a75 0x1e8414f847d08f6 0xa4c671809b05c2))) (q (q (w 0x200c0ee8209051a 0x1db4527888d10ae 0x172c69b86210e26 0x2a414b80750bca) (w 0x1a52113c09908de 0x743d084c108f6 0x10ec65d809b1616 0xf4c1f7846508d6)) (q (w 0x223422582270b0e 0x1dec39d8a4f111e 0x166451788970bca 0x26423780750bce) (w 0x251a113c0a9052e 0x1144527825d9566 0x264113886707a6 0x94c3598bfc84bf)))) (q (q (q (w 0x6c4e186570cce 0x31c0be89470096 0x338c04b82e10de6 0xa345fa829308b6) (w 0x160c0ee8209132e 0x364c23c825f0b0e 0x225c2cc822710ce 0x34dc51785e50bce)) (q (w 0x9c444688571006 0x1db43bd873b149e 0x19bc4b0891b0e26 0xa5c04c846f0efe) (w 0x197a113c0750152 0x41c3438b25081e 0x293c42b88030666 0x7ec405425f8096))) (q (q (w 0x97c41a80d900fa 0x31c0be89470102 0x25c43386f308b6 0x293c03a809b0126) (w 0x258448d87130db2 0x89c44f877f0cde 0x13ac29d425f80f2 0x11ec0e38ca70dda)) (q (w 0x2464409829f08fa 0x362174c7130db2 0x225a1aec1f903f6 0x41c2c3810f0156) (w 0x212412986b50422 0x23f459283af062a 0x7741ae88350666 0x2484138825f0526)))))))) (q (q (q (q (q (q (w 0x1d414b877b0e76 0x1e8438986d91232 0x2a4113889f05d2 0x215c4468a4f0132) (w 0x11435240ab9006 0x191c08785c702fa 0x23f418a8107020a 0x1ad410882090c56)) (q (w 0x2c941d7884904a6 0x223442b88030666 0x24843b2807504e2 0x19bc4b0874d0ef6) (w 0x1b6452789190efe 0x202c03e410f8e26 0x1bcc06c82ef0216 0xa4c04d809710ce))) (q (q (w 0x43c41a835d17ea 0xba43d080ab0426 0x215c4018227113e 0x2645278075111a) (w 0x1d644d80a9052e 0x1f61498c1108d5 0x266594871b1351 0x2eda03ec07d0bcd)) (q (w 0x247c59e40a998aa 0x264c1b2866a8157 0x2cf454b410b8d8a 0x27bc03a8881111e) (w 0x294a087ca4f0a2a 0x293c109ca4b010a 0x1dfc38286550d1a 0x1e84246886708de)))) (q (q (q (w 0x89e03a8881093e 0x4745928c4b1165 0x1b64527888f1092 0x220411385630e26) (w 0x2bac54a411d80ea 0x2c8c44f811d005a 0x1db436c810f078a 0x2204113855d0e26)) (q (w 0x3432016c89b00ea 0x1d66308775059e 0xb2087cd1b073d 0x1f0c305811d8c7e) (w 0x2bbc31f8ada844f 0x1e9459e85310a6e 0x193432885cb0732 0x197a12fc7bb0a2a))) (q (q (w 0x115c6e380c90826 0x574042877911c6 0x195434687b10f4e 0x6ac0c189611236) (w 0x11bc24f878312e6 0x157c4ec855d0f66 0x25843b6891b04be 0x1ef411383610e26)) (q (w 0x19440c18bc8844f 0x1db40b0838b164a 0x1ebc32a87130dc6 0x12d4311425f844e) (w 0xbbe4ec855d17ba 0x27b41c9ca6f0e6d 0x18f40c2848d077b 0x97c305802d05de))))) (q (q (q (q (w 0x1ea21dfc7bb0f86 0xf1c1fbca571002 0x61424688dd077e 0x182c01682ef0c7a) (w 0x97e3e187bb04be 0x1ea41de83c71001 0x97c20687bb1682 0x1dbc016425f891a)) (q (w 0x1ebc1c587c304be 0x17a212fc515044e 0x1c8c0c28297191e 0x1dbc0c185cb005a) (w 0x286c48f84991606 0x1f0c3dd851504be 0x89e11387af0716 0xb4254860b193d))) (q (q (w 0x27642ae82ef0c46 0x1ef43dd87c3044e 0x1de427d8456844f 0x246c4028183010a) (w 0x1ed432a89610d1a 0x188c25987830952 0x157c5ee846f093e 0x97e3d987bb0aba)) (q (w 0x97c50d86811645 0x2c8a12fc2270f76 0xefe3dd83c707ee 0x2a3c23480b10355) (w 0x1d6a058c3d10a82 0x24540c189d909ae 0x287c59e87a50162 0x245424688dd077e)))) (q (q (q (w 0x1eec113825f13b2 0x89e24683e68163 0x2b6a12fc8a11531 0x1384268825f1b72) (w 0x172c642425f8aba 0xfde0c18788877f 0x1f0c1fb83bf0bc9 0x1ed4542802d163e)) (q (w 0xf7c59e89e30f4a 0x15742b1851504be 0x247212fc0b10f76 0x2c411387b3010a) (w 0x97c24f878308de 0x127c4718782877f 0x1ecc07e8c870306 0x1ed425984e5044e))) (q (q (w 0x2c412f8999077e 0xcac3ba40b18f76 0x97e0fd8bf4844f 0xefe1c58acb1649) (w 0x250a058c0b10f7d 0x25e21fbc5170a32 0x18f40164435857e 0x113605887b68873)) (q (w 0x11463c68085104d 0x11663d1808510d1 0x337a22fc1030161 0x11ac5c444658e82) (w 0x17ac321447d80f2 0x128624684688933 0xf32278c5690059 0xf362db83c707fa)))))) (q (q (q (q (q (w 0xdba279c27113d5 0x2d3a1c6c38d0576 0x205c1f1872700ba 0x18f427886d689ef) (w 0x102444c822904b2 0x13c61f2809f08da 0x13c6278898f1a39 0x289c14a82410e4d)) (q (w 0x14661e988d289f7 0x2d3a274c0e309d2 0x13a4393805d0a32 0x18fc01684fb03ba) (w 0x2d42274c4f71132 0x13a45a844fb80f2 0x1dfc337817d00f2 0x160406e80070262))) (q (q (w 0x220c66787a289d3 0x1f7c0c1818b030e 0x2262274c14709d2 0x13da274c4e9102e) (w 0x234c01644f79892 0x2d3c31f81dd07a6 0x226404e805d052a 0x146427887268a33)) (q (w 0xbc36144f189ee 0x2272017c09f1a3a 0x227227bc28d0556 0x13dc143821b1742) (w 0x227227bc1cf1392 0xe0401382d11a1a 0x160427b889318be 0xa5c62d451989d2)))) (q (q (q (w 0x36cc0c987df0e46 0x224c03c809b0f46 0x1954346864110ee 0xb3461545378706) (w 0x146429b89c716a2 0x146600384f70b02 0x14dc32083e30d85 0x146444c800b09ee)) (q (w 0xe0426e8d948a83 0x1c28c88990a82 0xd6226ec4e90016 0x271a1acc2d305a2) (w 0xe0417d8c2b0a6e 0x13a427b84dd06b2 0x1c9a26ec4f106b3 0x123444e402f805e))) (q (q (w 0x1941e9888308d6 0x1444c844311a6 0x17745f544e9813a 0x13a41f1859108d6) (w 0x32dc14a81dd09ba 0xb42b5802f013a 0x13dc1ac86410c7e 0xd6648e8876805f)) (q (w 0x170c40286450e05 0xf8e20789610e9a 0xf5c35f83690151 0x1b5c11c86a50d46) (w 0xda63bd873b081e 0xd6428a8a551105 0x1240228bdf1352 0xf8c25684ab06d2))))) (q (q (q (q (w 0x1d342e185cd0b9e 0x1dfc4b086d70e62 0x19042b48877081e 0x216444c863f005a) (w 0x21a413883611122 0x24c39343e3805e 0x312c22f4097812e 0x133c64f44dd9126)) (q (w 0x12ac6ab88051132 0x20dc31f802d0ad6 0x50432b894309ba 0x1de41e9801d0fbe) (w 0x2274441845b1b66 0x11e4239891b0cde 0x1dfc471819f08ee 0x224442c835912c2))) (q (q (w 0x64c43b840f100e 0x11ce320886900f2 0x11bc0c1856311bd 0x1904434807906b2) (w 0x133e59d802c88ef 0x224442c83db0dce 0x116c00e80fd100e 0x21a420789611236)) (q (w 0x10b428f894287b7 0x195c33386f707b6 0x5f41f7801d0282 0x251c48d866f08b6) (w 0x21641ac89610efe 0x21dc20788071122 0x25c23b80c710d2 0x1e432084730f46)))) (w 0x12f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,74962293182681267817603225),(19,8486322025807343861928),(22,1982578),(23,9150517408498885935224),(26,7416311777694326096007),(29,8892249488366194991249),(35,1425454),(39,544759510679549847462585991314),(50,9150620989089882620001),(51,936862535705043083),(52,1121499123834839191),(54,72845898136035275971076235),(58,73451135912689120964960431),(62,72845455409661261185933454),(64,157240296472590),(72,1582191371073917348503010435743750),(75,9150512904899258343544),(76,29319808766374983864942618),(84,50033148420166),(85,8892357587952934846621),(86,6789090952341408063631),(88,15100739608),(89,6789226074074258546785),(90,71334740848004539675189385),(92,131953877966891),(107,8117414157133615882380),(108,1035928528602734689),(111,1466515),(114,1089987120515678387),(116,127007485673606),(119,64383048328715367900954771),(123,93700606493217123155779634),(125,64078972100324597892792456),(132,14462490561363849658374),(133,265743168031686678),(135,9187564043223831101620),(142,1532018),(144,8892357580805170086086),(156,14094557385),(167,13355960679953819361322),(170,119857237680263),(171,66497783078335928956305556),(172,1026944424327389391),(175,47688082829932397457917331615655370778),(176,136351656902713),(178,8892375574860365389991),(188,11437526324480443850790),(189,157232310468630),(190,157232310468622),(191,157232310435854),(192,157231907782670),(194,133605495619790),(200,123155504037921),(204,265738768240222222),(205,123155772473377),(206,30789479899153),(207,50032745381907),(214,554660008236408864685138469000),(215,131953946189999),(217,1085487920612253835),(221,24294293539),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(227,14905419600110310195234),(228,74962256293718157952106630),(229,95117554827398),(230,99515601338502),(237,66524480462880),(240,2089335797133173826439968242941962),(246,10847144907794660253719),(247,10847144912192706764806),(250,1121499123834757255),(256,8892371075109162901638),(257,1035923583082487942),(258,1035927981128999046),(259,1035927981531652230),(261,1612345298024603689),(262,891425031574011810672575840326),(265,12323713114717175414801),(266,1040455770481967273),(272,981897980947316763),(274,9150666051479267647654),(275,1040432131049119801),(283,1121528813870399695),(284,10994520702001000833034),(289,102266259734699),(290,95669055742090),(291,102266125508746),(292,8523229028602338467990),(298,347),(300,981898531509198990),(301,1026919682966642856),(302,13287817230),(303,1040432131049119883),(308,1116994972370288697),(311,932347389729431687),(317,16617317561419301641822431885672923142),(327,130872677099352133174820886),(347,247611886577249404253492232224),(350,10470211617),(354,11289668611578937106450),(355,1080957378722119729),(356,1121528813869990059),(358,101167352160403),(362,8892172917275381571719),(363,129361814882669232803545114),(364,15101198369),(365,1089971177462849682),(366,616567288468365468441265897606),(367,1089973376620322962),(371,52174511276858908223245567086349860904),(372,2454419179369148992811811387736081),(373,486439341250707488),(375,8966203113792178233564),(376,131955624083656),(397,115461137555635),(402,115462211027079),(410,11437526317883373985814),(411,50583642431514),(414,94907539848284707880296474),(418,9187568539678109270162),(419,118479157797546218477649944),(420,1080965627676819609),(422,393245),(427,1121523862779265176),(429,136351858475160),(430,824254950284402785),(433,126458669998286),(435,91276150149420264703877134),(436,9409531960983423572471253197195041100431450325002),(441,1040455772629557383),(446,377),(454,11585073224685896048666),(457,74962293214230107460862152),(464,12685099164),(465,53330005327897),(470,175925820325936),(478,9150670554529072283848),(479,14020966784795389943840),(481,14794739153262386675778),(484,15369207841),(486,614091105863399089379644924072),(487,12282200097),(492,1468216364308684806),(497,9150620991290315456632),(499,15503851727),(500,127008761045127),(507,117269494288334069109948482),(512,8855486617253091852491),(514,16107307041),(515,8929264587446643253417),(517,2028466290842674116885172300431366),(518,13893034119),(520,127007620407462),(522,12175256455500821782538),(532,199018181959757),(535,1121528813870227632),(536,1085468127255666827),(538,63225878470698),(539,8523350638987691802726),(540,1794162),(542,132505983885488),(545,8486434621845811880075),(546,123159127375905),(550,10201333784),(552,927841588460568591),(553,136905439715529),(554,1504246261309063238),(555,1504246261309063182),(556,1117005966950203407),(557,1504245711217672206),(558,1121528813870080169),(559,123705259122711),(561,66499000698578623949652111),(562,117279012911864392695742502),(574,936857583808274447),(576,616566985167008414058402684986),(578,1026937277300465809),(580,132505044328590),(585,9187564043226314096814),(586,1026944424327389329),(588,14631256179),(589,123708548259985),(590,126456119541907),(592,1085491219147604110),(593,1008923428546789520),(594,15033630753),(595,1080987070167130256),(599,8412728727934975811729),(600,116004651491407),(606,119857237147681),(611,123159932780577),(613,72845418363038630533013646),(614,10470228001),(615,10067533938),(625,133606099558606),(633,1040455772629549103),(637,8486322025257252208655),(639,1558296054712647754),(640,1558296054712647706),(641,1558296054712582170),(642,1558295504352788506),(643,121510733373638),(645,133055739748507),(646,9187568551774012547272),(654,65894058065304357844549654),(661,32989308600346),(663,75264524642109967161540760),(665,66196547657538609962229900),(669,53332488683552),(670,123160135155868),(671,932353984919879819),(673,63778184716348),(674,12987052816778924777545),(675,10470162465),(676,57491443542417847953778846112267059206),(677,32989040033817),(678,1026944423521681565),(683,1585320401323032608),(684,131953543487632),(693,1982691),(694,1884387),(695,4464548965585208705056),(703,2040037),(709,1121529914053157045),(711,544988887400284192),(714,2066283061724913516558),(718,1121528264047124633),(719,1621353597059530792),(720,1837534625711849512),(722,463901001343385614),(725,1441283832623267872),(729,50031738748942),(730,1080992019110232232),(731,1117020816129196200),(732,9150666051479267508390),(733,1117024664419754081),(745,1080994213435416718),(746,16108069036),(747,15906611372),(753,599232500034115663481835536518),(759,14020043460559512240179),(763,63779392602162),(766,436899746691629073),(767,1121529914053157040),(768,134702658117782),(769,3394610782212651966506),(770,136905372393641),(777,25841274978329),(781,136355885498580),(782,9150666051479267565703),(783,136901480038553),(785,126457931768014),(786,819687569922146321),(792,1121530463741853896),(804,116010826260627),(810,432),(811,14351864145614343323654),(813,14499438098204019736582),(814,297135835857880420980431011864),(815,1825580289944514897476308764278790),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,30790016974870),(822,3481903),(823,3514655),(824,3547451),(825,53332488618016),(826,837768498281513018),(828,6789217058629136621718),(829,4237277715955412646778460564567175162835099682),(830,3318043),(831,3350811),(832,16309264590),(833,3383583),(834,136905372541043),(835,175925618802717),(836,15101296673),(837,1117015865104793657),(838,3547423),(839,14499591230488700059682),(840,12212194965348715659298),(841,14794739135668052885538),(843,2957639),(844,7674566194725924208775),(845,3186983),(848,247605539200129040543652315146),(850,163425616307353245215308726278),(851,3350827),(852,2213825487468602064910),(853,954879131560116373),(855,26391433527310),(856,3547439),(858,247603725700719154157431570448),(859,3186995),(862,3350835),(863,14647165200672710262850),(864,522476934429868064),(865,981898531508961418),(866,2147696662),(867,10403102867),(868,3547447),(869,13490135175),(870,3383611),(871,5276039053497388621850),(872,208914994389037),(873,15033663521),(874,13208332681418425950255),(875,6577274922),(877,1085463728604979342),(878,3088705),(879,2213825487468333629454),(881,3547457),(882,1720455),(884,3285329),(885,12483526717),(887,1035908187906162790),(888,15052993570294320398402),(892,1072086299601816100144589045774),(893,13288923274),(895,3383631),(896,720662262310920328),(897,63779392733266),(898,3514703),(902,131951194357894),(903,9150670554527931392200),(905,413),(906,1026942225236975816),(908,1414180314800414770),(910,1720343),(911,5534437603311664840718),(912,11807033199947459985440),(913,4026925088),(914,1666430276203339874),(915,1116972981198831736),(917,75264524642039040540368928),(918,13208413748962376736809),(919,3514721),(920,3514715),(924,1171591),(925,3449191),(927,416),(932,127558852821199),(933,981868289771388985),(934,3481963),(935,1040432681274695830),(936,3959881760),(937,2951834874649145196561),(938,7674750867052342616200),(939,788210208669253766),(940,3449203),(943,8486322008206566809616),(944,68010231737543660301041803),(947,8486326530506415587462),(948,123709018448075),(949,3959816224),(951,66528171753532),(952,16175112400),(954,1040432681274704047),(955,53332421500945),(956,1288072926284955665),(957,420),(958,136905372598441),(959,428),(960,1080961228623446157),(965,132506654736553),(973,1085491215791685665),(980,684627416971264024),(981,3394610780561505206286),(995,8892168412026620747834),(996,1026942225773822109),(1003,75264524642111064458494120),(1008,2454453842597533747582325095989266),(1009,123157785034785),(1011,819735405792378934),(1013,837749804301860922),(1014,13872496542763148877873),(1016,927821796849270862),(1018,981864992377716826),(1020,4543725271080200331882919317602444),(1022,8265132239754171080737),(1026,50583642456143),(1028,175925820325917),(1030,4243016880121228558358),(1032,116009685147786),(1033,1441218403963764753),(1034,1026944424327372960),(1035,127007485812883),(1036,13892763783),(1037,1121530459916132503),(1038,1504252308622983182),(1040,96218408640561),(1091,1121529913986040021),(1105,196819561537603),(1106,113813011112078),(1107,1338782651207984607975840436797446),(1108,936862535235518603),(1109,7600900817820719300686),(1110,842269349062525062),(1111,1612416766616289350),(1112,270241818313179153),(1114,1288079525166710806),(1115,932357836364963985),(1116,252227969559478286),(1117,1008908577555570715),(1118,3383599),(1119,1010265461218782103974638534688),(1120,157235464585233),(1121,1080990366620311591),(1123,53332421509152),(1124,9187559539076595622088),(1125,53332220182560),(1126,8966144564246968131734),(1127,72538648572195291275821096),(1128,3481959),(1129,63228831383590),(1130,127007486197902),(1131,1049465170840576134),(1132,66524144861216),(1133,9150675063626660593871),(1135,136354475212833),(1136,11142297321521979711530),(1137,43432856961041),(1138,981870484633419790),(1139,1734183115005916004366),(1140,131951864815675),(1141,11806898094157930905656),(1142,108205613165563492789141574),(1143,123157516566561),(1144,1288079525166710798),(1146,8523413684433464967302),(1147,1360119526280519694),(1148,15033565217),(1149,981898531575742554),(1150,1396182408629731366),(1151,50583642456090),(1152,1035949424961503432),(1153,127008761307302),(1154,1116994974383554617),(1155,1288082823433101326),(1156,265743167159246874),(1157,436881603206463530),(1158,1085497268139466959),(1159,1044962122311065775),(1160,136905372786872),(1161,270242368068960270),(1162,132506252337312),(1163,15089733922307694616582),(1164,175929981050912),(1165,3481935),(1168,3449143),(1169,1711543786435682336),(1170,1117025762320228430),(1171,707150362641645626),(1172,8929264588548772438173),(1173,6752310067930112245898),(1174,3416379),(1175,1292566082363932698),(1176,1008886590141939808),(1177,571983612963129055019895357466),(1178,8892357585203551666209),(1179,8523413689381267292294),(1180,14698111123),(1181,463901001410535438),(1182,1040432131183337622),(1183,3416445),(1184,614054529363309102598229131288),(1185,14315123807345938333762),(1186,824241204979908742),(1187,2147663886),(1188,3416411),(1189,2744607),(1190,837765749099577482),(1191,1771099121151471960081),(1192,1121528813467541680),(1193,2454431560583041301546289728946210),(1194,8412728727938398822607),(1195,1040432130981970062),(1196,3221487645),(1197,66528171720760),(1198,136904768422005),(1199,1288061931168702486),(1200,424),(1201,132506722107595),(1202,7859263322892843270280),(1203,16309198998),(1204,14295441555),(1205,32438948806682),(1206,1008926173768187931),(1208,932347939015483531),(1209,12322888955985366491143),(1210,8892371099300633428145),(1211,14295687315),(1212,3959832618),(1213,1035930179346415643),(1214,100952906816085069752877070),(1215,131951059394575),(1216,123159933321309),(1217,7785513052),(1218,6494024117452704669832),(1219,10552519497145680920590),(1220,114363101986951),(1221,32989308665882),(1222,32989308665903),(1224,15906472108),(1225,4026990624),(1226,26391433527334),(1228,1085492869623087313),(1229,16616688734915927710272063885044563986),(1230,247607957051772772851671777286),(1231,3416435),(1232,30789479874577),(1233,1360119526213337102),(1234,106394622792095407274688544),(1235,1666398390298755122),(1237,50031738871840),(1238,517946946456313882),(1239,1116994973847191595),(1240,8929061901822569136274),(1241,1085492868750647503),(1242,1117025764601692216),(1243,11437499272096421175334),(1244,708167596529302821601418797088),(1245,8966158065149641080934),(1246,15503843478),(1247,115462009725075),(1248,936862535705018507),(1249,29922832695026112912244742),(1250,10552519497145680920598),(1251,103915594293390),(1252,96218677321870),(1253,11585073225236054728730),(1255,3984830019282997207066),(1256,3416427),(1257,86446239720610822038487062),(1259,871584749101432061770966245408),(1260,132506252443855),(1261,131951059410991),(1262,1080959577744703520),(1263,13893181590),(1264,8412728721340859244694),(1265,1026944424931451080),(1266,132505044336841),(1267,1035923583082487958),(1268,7600896313664087523350),(1270,9150670557827942711496),(1272,86446239810705904330080278),(1273,74960263838165128617181336),(1274,886437913989574825051809439842),(1275,15385107038258634383442),(1276,14315123789751940145186),(1277,16711614569),(1278,16710967353),(1279,50031738748950),(1280,6789226010846232313882),(1281,59379735453738),(1282,1288072927291637782),(1283,136905439903956),(1284,114363102011527),(1285,131953677492362),(1286,50029926785038),(1287,100617260679225),(1288,6107553821),(1289,16712106153),(1290,819734300642893839),(1291,819750799357165583),(1292,1292583126337929242),(1293,8486529218331325087944),(1294,96768432914478),(1295,1026944424797143240),(1296,981899081869263049),(1297,53332421525578),(1298,569514684466392652439331405958),(1299,102816619479187),(1300,9003002016999626956948),(1301,515043206896254627164032450700),(1302,990912328840593562),(1303,1121528813870252208),(1305,8597218666330316988586),(1306,132506722214096),(1308,842273747645841542),(1309,127007687565462),(1310,53332421574688),(1311,114363102093451),(1312,61057026490673648194666635),(1313,1085494518957400233),(1314,12987052816778052313120),(1316,108816532386240517144068136),(1317,1288072926284922897),(1318,2914918868503589240846),(1320,7785513020),(1324,1121529364297343187),(1325,66496823744058005491163275),(1326,123314123386405014953541657),(1327,409860005442093070),(1328,126457931743432),(1329,114363102478471),(1330,932356186828890247),(1331,30239925518358),(1332,1040432681274703918),(1334,136901480063142),(1335,15906644173),(1336,1040451924338524299),(1338,136905574195431),(1339,1504246261309030447),(1340,12986944727088460570656),(1341,133055538389193),(1342,1080992019110232231),(1343,208923651702844),(1344,1558296054712582203),(1345,15503868111),(1347,4462635249165255837419295248351370),(1349,1121528814205984976),(1350,9187564041576107335884),(1351,15101173963),(1352,981899081869263046),(1353,1612351895497400390),(1357,1842027227269890082),(1358,190221619159069),(1359,1121529914053157077),(1361,679959),(1362,1288061931168702478),(1364,1026944424864284879),(1366,8929061901823307538601),(1367,3579064711049474424846),(1368,13651707640309671051314),(1369,1622039),(1370,2028471242300489109506482273075206),(1371,100617260753031),(1372,1040451924338589843),(1373,1022662088029662530512739385376),(1374,792729753094414482),(1376,31738066224962816346259490),(1377,114363102224523),(1378,1035948325114331336),(1379,16711614581),(1380,16711065657),(1382,136905506611381),(1383,1121528813870252205),(1384,130872972157180921396854798),(1385,1612416773058781282),(1386,11677589519),(1387,9187564032779745624237),(1389,133055538430150),(1391,1085494518957547718),(1392,132506655146185),(1393,127008761110663),(1394,132498466873425),(1395,940900323176949429703350386746),(1396,287),(1398,1801502528748806162),(1399,132506990485703),(1400,1745010702),(1401,63140763971218915807341201539184787522),(1402,13289054361),(1403,1378133375638200343),(1404,111838108835827811588194388),(1405,208914994790459),(1406,321),(1407,62871780292669494613074056),(1408,1228871),(1410,199018182058061),(1411,3758489632),(1412,2213875027614258954266),(1414,96768768565387),(1416,11878760480),(1417,133055538405577),(1418,265738769112760346),(1419,136905574121529),(1420,1121528812594897041),(1421,15503646855),(1422,136905439903965),(1423,9187568552323835527389),(1424,175934277034016),(1426,175925820325920),(1427,1121524415823536281),(1428,175925820260384),(1429,32438948847642),(1430,136904701305001),(1431,1085463728873414795),(1432,842269349196734603),(1433,9187568551774012473544),(1434,14942272563556993163270),(1435,132506990280785),(1436,9187564044322335940742),(1438,1026944424931295389),(1439,136903493353653),(1440,16308953235),(1441,1026944424058880157),(1442,1441184319908610073),(1443,14905419600110645796898),(1444,9187527987488173162550),(1445,1085463728873414798),(1446,1085463729074946190),(1447,932356186829086859),(1448,8486322025257252274310),(1449,7637758287067730985106),(1450,1558295504352829499),(1451,73451135908185524089266382),(1452,8117409665079062012051),(1453,131956026589211),(1454,10067501191),(1455,1040428282691272873),(1456,1288079523354746894),(1457,11208310919),(1458,1035941177415876742),(1460,15369764897),(1461,599232499111764944048062873743),(1462,131951059656719),(1463,1914093070531223622),(1464,127008760782983),(1465,1693419988063158328),(1466,31738066224962816346284066),(1467,9150670557827942441133),(1468,1441184319505956881),(1469,113808983597131),(1470,1121528813870399654),(1471,8412728729037641613469),(1472,114856882069391935814860860),(1473,584376614251204040031361687691),(1474,136904030462136),(1475,1666395641519857714),(1476,113259361722383),(1477,2951834876848168452110),(1478,8412526041763293757582),(1479,43433863675926),(1480,927843788289327131),(1481,131953878859803),(1482,1008892084880891931),(1483,9187505471138766872729),(1485,8929061901823173116039),(1486,8412526042313250930856),(1487,56826413423925238221193362),(1488,132506721845420),(1489,136351858450599),(1490,517946396431958042),(1491,127008760971335),(1492,1080966172868272179),(1493,1080987069696835665),(1494,1121530463808798926),(1495,1035930176594927674),(1496,8301444704168245936142),(1497,8892375604000980631728),(1498,8265123232005697019962),(1499,1504252308690165830),(1500,1288055334098911249),(1501,91282385720947998554710030),(1502,96722330548270654896406560),(1503,56826413423925238221193367),(1504,1035927977571672118),(1505,67707889381447495921696790),(1506,371),(1507,1040455770549117063),(1509,113260167282721),(1510,96768768532615),(1511,75264561576132708304060583),(1512,6789226075725338370219),(1513,102266997956777),(1514,7416298266895443984529),(1515,1121528814205984944),(1516,96768768688143),(1517,1896078671618916402),(1518,1085492869623152852),(1519,1558296054712623130),(1520,1085492868750647441),(1521,73148498570860252624437448),(1522,1121523315976298665),(1523,981896331680506002),(1524,1013423729169260689),(1526,9150670554526656102568),(1527,1085497266461343889),(1528,1085492869622661277),(1529,128108541395150),(1530,96768768655499),(1531,1585320401255989280),(1532,1085491219280551951),(1533,1103514964244193426),(1535,981898531710288010),(1536,136905372336297),(1537,123709756276893),(1539,927841582420713487),(1540,1116992772810154000),(1541,3506273),(1542,1269907),(1543,1612351895497400358),(1544,128106460790951),(1545,1085494517749383337),(1546,1067455378080784550),(1547,130305752514731),(1548,9150670554525783654568),(1549,132502963716201),(1550,16175112368),(1551,614091105974070521880817033358),(1552,72845344589573134576918664),(1553,8855450582408893153424),(1554,1121530463808970936),(1555,828762948898177171),(1556,1085494515534741673),(1558,1630356947285434410),(1559,981870491076845706),(1560,7600851288121161212048),(1561,128103306305670),(1562,101167352135833),(1563,199017712181283),(1564,8412557571359201657000),(1565,1026919682631073959),(1566,134706416476340),(1567,123708950945937),(1568,133057014079605),(1569,247606446115881703097323814922),(1570,1116992770998689846),(1571,2312442301262406305528384630046738),(1573,1085492869622636697),(1574,123615100178949695544115210),(1575,6899906541816393212058),(1576,101167352135827),(1577,68915671629080378624761991),(1578,335),(1579,133056410804390),(1580,85232590958001442349342730),(1581,68915745429563624255717533),(1582,102816686727315),(1584,1040432681274720431),(1585,8080516174183870578843),(1587,134706416222343),(1588,409871001766641678),(1589,1026919682631098536),(1590,927840490828922958),(1591,119857236893723),(1592,1558295504352829466),(1593,1035947768780972122),(1594,1008926177123631179),(1595,11142914386688873906190),(1596,53331682918429),(1597,837769589873303595),(1599,67706708771828323725033504),(1600,1008905284121591904),(1602,66528171884636),(1603,1085492869623144608),(1604,810742502202146832),(1605,1035926881885814886),(1606,1085495067438088337),(1608,3367548648892260790728930442054176270729756678),(1610,94018513068170),(1611,1121498024188764299),(1612,1008919572671488015),(1614,8486529218330452672712),(1616,69823804992964681522307210),(1617,856711332602670283501880361034),(1618,16107405345),(1619,14942313113000029519938),(1620,136901882740917),(1621,15052993577442286829634),(1622,1476534286),(1623,6863017558368784269427),(1624,74962256293718159898493070),(1625,842269899086766219),(1626,233653469462570),(1627,932341891634380939),(1628,932345739992227975),(1629,9596829718),(1630,11878727712),(1631,24294293571),(1632,1522279352187379730),(1633,14351864159359312551942),(1634,409860005374984217),(1636,1085497267669303441),(1637,6510051384),(1639,123708950970513),(1640,1026944420837302417),(1641,96218407903247),(1642,14351864157160289263626),(1643,3579078221850168524822),(1644,10134609952),(1647,108816532174561988472799270),(1648,435578046347533668746836626380672511188998),(1649,130304208887976),(1650,1711431636585504828),(1651,132506251952273),(1652,14942159963120948363279),(1653,1085495068646301872),(1654,1504245711217672239),(1655,981886983817895994),(1656,1414163272303001647),(1657,837766299459616934),(1658,66497856761726133561598091),(1659,123323642009937538569273382),(1660,59485386955573298366970991795922845730),(1661,10551947481162623344672),(1662,247607957051781782249547120655),(1663,8929061902373466005673),(1664,123709823328401),(1665,74962293182680717524852908),(1666,1116992773615460380),(1667,282270278373146871828672757766),(1668,1117012562409168989),(1669,136904768413849),(1670,8892357563211104788655),(1671,1441182120080048145),(1672,1085468127255675049),(1673,66497856824778177679360139),(1674,113260167282749),(1675,68915634731086982579347628),(1676,1825612478804273427330400673480719),(1677,1121528813870096557),(1679,8117288054694178029595),(1680,1121528812259319953),(1681,596756014607177867081553363110),(1682,1035951067315855456),(1683,828762946549137542),(1684,981863890114289680),(1685,1080943078560497686),(1686,828762948696621190),(1687,131956026343451),(1688,1026944423521656977),(1689,1121499123901980838),(1690,115462009970835),(1691,1121528812326477993),(1692,123708950913169),(1694,1026937277165740167),(1695,247617327739620402908436430882),(1696,136349911810109),(1697,12766263911571834994767),(1699,981886985562406939),(1700,66498483964537087903039633),(1701,39216688545572550453213186462837874828),(1702,1026944420635943057),(1703,136905372401833),(1704,136905372278937),(1705,16949685320931284633034605010952142854),(1706,32989040082969),(1707,1040455772025577647),(1708,981884784526180375),(1709,136905506594969),(1710,1121523314164433063),(1711,16616688715104353277841031299877453839),(1712,1117005969499996217),(1713,981886983751221391),(1714,539769061058762446553242501160),(1715,132506721951920),(1716,13208386727914703872047),(1717,11585672273262237646895),(1718,927843781712404495),(1719,131951865561121),(1720,837755302261776400),(1721,981883686357368922),(1723,113259563843727),(1724,100953349646079257618071566),(1725,1116978477548707933),(1726,927827291655610446),(1727,131951865110621),(1728,2147696654),(1729,53332488609809),(1730,104584406236087860459069473),(1731,8265132240304329556001),(1732,136355549462585),(1733,1085481873164558512),(1734,1441218405171912736),(1735,124806851911818),(1736,8117553796212875042955),(1739,96723216136065094663987232),(1740,12415631392),(1741,131955220144143),(1742,7748434236364347834515),(1743,119859250954267),(1744,136905573703833),(1745,824251651280019601),(1746,8486331036854822174870),(1749,66498484090639526938230929),(1750,1040455771018895529),(1751,1504280895925338182),(1752,74962256293718160435437736),(1754,56826413324833400894414988),(1755,172627285393437),(1757,1414228695392411695),(1758,9187302805306506182800),(1759,828762947891314822),(1760,130307229089964),(1761,1121528813870391504),(1762,14698340499),(1764,815239503753166984),(1765,32989308641306),(1766,71334740861516985543000203),(1767,100065222246433),(1768,1950190589710819342),(1769,11142297323721472737327),(1770,8929174493463661822102),(1771,569508639874179046496250413171),(1772,8412728729038446862481),(1773,1013424829015400495),(1774,1558295504352788539),(1775,56825306493165181198278796),(1776,130869909619361766283935761),(1777,62871558931738411075223692),(1779,73148498570856949995421830),(1780,126454307012669),(1781,16107962401),(1782,1859771),(1783,3689646078158121992209),(1784,125359426347153),(1786,8486484114704213336096),(1787,963203791195364248659031146513),(1789,1085481321462112365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c2cc85e91139 0x26fa1acc3d308c2 0xd6444e8121096e 0x40c3e182851126) (w 0x1dec39d8a27106e 0x1d342e285cb0812 0xb42b486d712c2 0x27c39389031132)) (q (w 0x18fc2b58289013a 0x32b404b802f0452 0x1e404b809b0f46 0x23a46528722812f) (w 0x6146804359908e 0x17ba1edcccf095e 0x1c4c4c588ff0eda 0x2b3c2c587d687df))) (q (q (w 0xf240c183da885b 0xf6e36984cd0a8e 0x20ea239c08f1b01 0x11de239885b1356) (w 0x64e0c9818f0f05 0x364226ec0931481 0x299a274c41d0f92 0x9e65d282bf04f2)) (q (w 0xb225cc4b90059 0x185c01642cf859e 0x13de303802c89e3 0x15aa28cc5eb0c35) (w 0x17ec01645378bd6 0xb6e2f582da8a83 0xb225fc5eb097d 0x17ac16f44b5896a)))) (q (q (q (w 0x154630a802c85bf 0x2b6a2a9c5eb140d 0x2a7c01645558bd6 0x162e2f58b1e8ad7) (w 0x2c4a229c5eb08a5 0x2d0401645918bd6 0x17ee566802c8bdf 0x26c2303c5eb14f5)) (q (w 0x17ac59946158bd6 0x186e2f58b6a8c2f 0x142a313c5eb1639 0x17ac5e7450b8bd6) (w 0x18f62f58c408c5f 0x26d231fc5eb18cd 0x17ac46d46438bd6 0x191e2f58b808c8b))) (q (q (w 0x33fa326c5eb1561 0x221c01646598bd6 0x178e2f585e28cef 0xb234ac5eb1ba9) (w 0x17ac6f346a3919a 0x101e2f584068d5b 0x14320c2c1850059 0x17ac492450d8bd6)) (q (w 0x1bb62f58a588dcf 0x2f8a379c5eb1559 0x17ac61e47098bd6 0xd162f583448e2f) (w 0x2fea38dc5eb18ad 0x1a0401647358bd6 0x1cde5ab802c8d03 0xb239ec5eb1735))))) (q (q (q (q (w 0x17ac16e475b9376 0x1d764b3802c85bb 0xb2072c5eb01c9 0x138c01645ff8bfe) (w 0x17ae2f5892889c7 0xb203ac0750059 0x10b401642ef85de 0xf6e1ed802c885b)) (q (w 0x3402016cd5b0059 0x9341d847659bb2 0xc34330838706d6 0x19c4371832f065a) (w 0x1e26474884686d7 0x18dc30f81130c01 0x308c25f460186a2 0x139425488fe8f43))) (q (q (w 0xcde29183368f4b 0x323d3cc1b0c55 0x155a152c2a9054a 0xafc33547b188de) (w 0x1f7602d8d128f83 0x32d2400ca03104d 0x218c401c9610ad2 0x280c63985c49017)) (q (w 0x8a42e589610e9a 0xe2c2f6864e903f 0x1d342e28baf12f2 0x190438989610eda) (w 0x202c11485cb103e 0x29822f6c5cb0452 0x182c57d480b8e12 0x176c5368db0903f)))) (q (q (q (w 0x243c203829319c6 0x90c02b853703f6 0x3c40b7483584c2 0x2df414182c89093) (w 0x212c21a883690af 0xdf61be862a90cf 0x21d6482838b14a1 0xdf20b2c1650b25)) (q (w 0x1664433860b10ea 0x175441a885702ca 0x17b429b82290b96 0x164a1bec2610486) (w 0x20f241acc150bb6 0x194a433c83b1406 0x1c4c3b68c851a82 0x22062ae88759302))) (q (q (w 0x60c4eb855d18e9 0x5b40b780f31456 0x1dfc39786411102 0x338c4b0874d0b8e) (w 0x23d42c985a70bb6 0x8a42e584930402 0x16c00285ed0a6e 0x9041bb805700a2)) (q (w 0x17544c8843f0bae 0x3702100c26106fa 0x22061308991087e 0x21d632085cb10e9) (w 0x221e521834b05b9 0x338c443888110e9 0x9842ea82011486 0x17b4002837d0482)))))) (q (q (q (q (q (w 0x163423e48758a6e 0x1ac45d080bf0502 0x7744ca8655052e 0xbf401f8321008e) (w 0x338c43a816f01e6 0xf1421f82011486 0x9042eb89910baa 0x15c1be837706f6)) (q (w 0x8a4002805b00a2 0x15e2f6853704c2 0x80606d80d509c9 0x260c6428d430dcd) (w 0x15743bf87311302 0x215c21f86410b96 0x176c5e381bf1092 0x9140b285a719c6))) (q (q (w 0x111c2ea85ed0a6e 0xdfc1bb85d71322 0x15e1308057048e 0x1f3a1beca0310ed) (w 0xeba1e2c5231406 0x194c3b986e307b6 0xbf43ee86eb078a 0x2f4c67182fb0bae)) (q (w 0x47413082470486 0xf162e5822900ae 0x1f441c88c6f0a55 0xbf43ee83c5107a) (w 0x8a45e98ce305f6 0x98412385d70486 0xe4602b811d0872 0x338c60c82cf17a1)))) (q (q (q (w 0x91c2be843100ea 0x9842ea811d0486 0xeb414b8d02859f 0x2acc18a43c5907a) (w 0x20d40ee8c1108fb 0x17142b383c502ca 0x258436c86c90e9a 0x172c41487130caa)) (q (w 0x9842ea82430452 0xe44167811d0872 0x11f4400416580ae 0x77460886550d92) (w 0x8a42e585db17ea 0x47412385d50486 0x15c1c882cf04c2 0xeb4433416582ca))) (q (q (w 0x5945d082970723 0x10e411485cb0db2 0x15c13085d5023a 0xccc40041658e26) (w 0xcac16782290b96 0x20a21d6c05702ca 0xcac16783ad0666 0x59602b843902ca)) (q (w 0x172c0b2837d10d1 0x59602b84390452 0xa5c1958afd0721 0x338c27882c9184a) (w 0x264421f82431a6e 0x10e413085d502ca 0x172c1148057023a 0x176c58b83908593))))) (q (q (q (q (w 0x195460a86e3052e 0x8a42e582c9040a 0x17ec2788247000a 0x4741218d3719c6) (w 0x17540b28991087e 0x15e02b843904c2 0xf4c47d8b6f12c1 0x2a4c5b087d882cb)) (q (w 0x19544b0868d11a2 0x90c100816e8487 0x111c2eb8165126a 0x15f41e5812107a6) (w 0x298c0df809b00f2 0xddc08e864106fe 0xa145d08599048e 0x2b0c122843b08d2))) (q (q (w 0x98402b89910906 0x190408e85371942 0x120c5618247048a 0x15e02b82611322) (w 0x21120b2c8d30fb1 0x15c2ea420191a6 0x56c0b6405784c2 0x1a5427240d781ae)) (q (w 0x21146b4882282b7 0x20cc19887c08487 0xafc59542458f7e 0x98611486d6848f) (w 0x3342164c1890f95 0xb261648183105e 0x23ba167c263073d 0x37c2164cdcf0592)))) (q (q (q (w 0x114c2a6437d905e 0xb240b08b248723 0x208c1648750875b 0x10ee3208161078b) (w 0x288221fc9d91065 0x10fc59e8539090e 0x157a21dc82f0876 0x11bc109443f96fe)) (q (w 0x19bc38284478aba 0xb244ec88270efe 0x2144be447d8f1a 0x2794413454d8896) (w 0x15363bf87050a9a 0xda220fca21083d 0x10a42e188270b9e 0x5042558bc113ca))) (q (q (w 0x2a040cf850309fe 0x20c41648825105a 0x25843a6877f0e62 0x2794207882686d3) (w 0x37bc20f854d06d2 0xb2441287e5105a 0x14c42ad88290f1a 0x11f428a8b3d0a72)) (q (w 0x2fc4419837d105e 0x111a1b4c82f1066 0x20bc1be878d0bd6 0x19bc41383690592) (w 0x20ca20fc77f0e0a 0x107c1f3841f091a 0x1bfc109436986d2 0x14c40c243e78d06))))))) (q (q (q (q (q (q (w 0x2f742b582ee883f 0x20cc1b4882f083e 0x1df42d68356888f 0x111c2468c4b1686) (w 0x10fa223c82f1066 0x111c417843b034a 0x23c41be84508877 0xdf621d88230592)) (q (w 0xdf441483690871 0x69420f855e86fb 0xdf434186d9075a 0x208c21d844706d2) (w 0xeb60d2855e86fb 0xdf21f3c3e70db1 0x15521bec369023a 0x1644405443b95de))) (q (q (w 0x11f65778ade888f 0x14e64258dd31131 0x32da2a6c92d0e7d 0xa6c67c455b847a) (w 0x73c11d80268acf 0x169e3458bbc839f 0xccc31586dd075d 0x1b8439785568baf)) (q (w 0xc422edc8830766 0x420f6c31303da 0x21aa2f6c931032a 0x2c92329c7d10316) (w 0x28bc5d546dd8656 0x3f4568475188de 0x29d417f87d68fbb 0x200615582a71222)))) (q (q (q (w 0xeba433cd091105 0xf2c28c48758666 0x221e3b683be9103 0xa742f4849f1911) (w 0x75c0e981d9052e 0x17a6445857d0af6 0x22362be857b1219 0x2304644849f0ee1)) (q (w 0x7640e9888d10c2 0x1dfc337888b03ae 0x74e43788430286 0x1e6a0ebc2971839) (w 0x7660c183c919ce 0xcac1a180210f75 0x222c0eb81d90766 0x224c0e986550dc6))) (q (q (w 0x7742c940218afe 0x15ec2bc808f04fe 0x74c3a4886083a7 0x11c2f489610cda) (w 0x15ec2bc8021121e 0x75c0ec88d88043 0x222c2bf8893105e 0xcac50040218042)) (q (w 0x222c0eb876a83a7 0x8601086411086 0x8601081d91115 0x177c2378b69118d) (w 0x8443d857d0af6 0x1daa0ebc64110de 0x307414b802116d2 0x1cf2010c1d71086))))) (q (q (q (q (w 0x8444541d7822e 0x76628d83ee8043 0x2541e4c1971261 0x1b64443457991f2) (w 0x18c440d871a8af7 0x25424284668afb 0x1ea40c789468aff 0x3f42368079012a)) (q (w 0x164e089840d01c2 0x840c1881511f1 0x164c07e89470bd3 0x3f44a3473d80f2) (w 0x60c0b485468e93 0x1540268cd90ee3 0x1cf426884d50b26 0xcac14b88b88e7b))) (q (q (w 0x64c3ddcd27051a 0x1cf440881bf0142 0x103407080fd00f2 0x251a2c9c5930226) (w 0x164c236473d8106 0x20560a18a188b27 0x206e3ca878f13a6 0x267413a83390765)) (q (w 0x67c36b808b0db2 0x15a44a387130c26 0x10743ca881b023a 0x1e443c180110f3a) (w 0x12a439e84090f32 0x1c6c208875a8c27 0xa744a744118b02 0x1e8c1a189928e37)))) (q (q (q (w 0x4741c08383068a 0x1c6c18e87831036 0x17420881dd063e 0x184c074841d00be) (w 0x11ac0c984090952 0x38420681130b26 0x205445a40e981fa 0xe0c1c0878f0c27)) (q (w 0x56238dc7950e46 0x328c0b781b109aa 0x141427f8d9f0a2a 0x1cf612a80210952) (w 0x5ec19f807f19c1 0x1b8c34683b302fe 0x1ed441e83870caa 0x1cf442787f310da))) (q (q (w 0x1cf60c983830702 0x14c39e81930e45 0xa5418f871b08d6 0x17c02e8291052e) (w 0x3842068757083a 0x44c0c980e9008e 0x3f425485930812 0x6fc3dd80a081d3)) (q (w 0x3a403c80591022 0x103407080fd0326 0x282a074c5930226 0x63c65d846b0922) (w 0x103407080fd0f52 0x12920dfc0e90226 0x21fa148c1830ac6 0x134c318871b80ca)))))) (q (q (q (q (q (w 0x1214248848b0822 0xc74206846b091e 0x6fc02e80e9012a 0x2d6a0dfc0210b26) (w 0x17e469285bb00d2 0xad43bd86c50eb2 0x12a407e84110642 0x18e438d4411896a)) (q (w 0x15f4322471b94fa 0x134c20684110e36 0x122c25284b50a6e 0x11ac24784850922) (w 0x3a404a81bf0226 0x842c9805d083a 0x10466cf86c481d3 0x10340df80e91a4d))) (q (q (w 0x1343b840e981c2 0x1740b441bf80aa 0x184c41f448b80a6 0x694245457d90d6) (w 0x15fe010857e8b27 0x1c6e4a3807908d9 0x3a239ec1a314b5 0x302458340e989be)) (q (w 0x1d6e2478ddb0106 0x1dc63c68d690f39 0x1ea63cb8d290aad 0x21b441e8df71285) (w 0x146c293884f0fe6 0x232c2648d290cde 0x11aa264c6730efe 0x11bc46347bb9976)))) (q (q (q (w 0x24c40cb817e9023 0x38407e8079004a 0x137c3bf866f08da 0x25fc0ca817e902b) (w 0x1dfc337879f10fe 0x20542bf8b4f008e 0x12cc26f80fd0242 0xa52090c50f0042)) (q (w 0x184c411419584b2 0x96465b450f9052 0x14dc49b8975013a 0x21dc199810a902b) (w 0xa3c32a46138c26 0xa3e2878613120a 0x274287c25916a1 0x184e37d8815040e))) (q (q (w 0x18da103c937040d 0x2cc4322800d192e 0xac103844303e6 0x1b4c20842078042) (w 0x11b402e873d040e 0x2a4430984a7012a 0x3f437d802b0232 0x14dc070873501d2)) (q (w 0x155426884d50796 0x1b4a015c12109be 0x65202ec1830916 0x1cf44e24195813a) (w 0x134236420793a6 0x2ed2208c1690916 0x194c0c0850104f2 0x60c16484111b3e))))) (q (q (q (q (w 0x15429f4181840e 0x1dfc33787310302 0x1408c8195008e 0x135407084a901fa) (w 0x48426f855509a2 0x2f6a0c0c0e90056 0x1fac2b4877b057e 0x44425241958dde)) (q (w 0x29940ca87e6840f 0x38425481810846 0x48426f85550796 0x3a429b802b1206) (w 0x108c07e871a8303 0x48426f85550796 0x65410383c8832b 0x19ec4ac419581c2))) (q (q (w 0x20a43e883f50d0e 0x14ec42787f310da 0x1b644c084ff1786 0x1dfc39887130eda) (w 0x81e20486c512da 0x119c23789810aad 0x1c4c394896d040e 0x81e4a380790d8a)) (q (w 0xc542cc86391811 0x285c3af87710246 0x20c103873d0822 0x1ff436289470262) (w 0x19543bd86c90e76 0x142218119008e 0xac4818181032a 0x14dc26084d509a2)))) (q (q (q (w 0x12a407e85550e6a 0x48426f80e901c2 0x1eea0c0c11d0057 0x143c023419581fa) (w 0x251c337807913a6 0x15f2103c0050efe 0x10dc20483ed0992 0x1604254809d169e)) (q (w 0x12d42378485040e 0x2ba44e942078042 0x6542428207008e 0x12d409080fd0302) (w 0x8407484df0056 0x12d424288f88303 0x65601081810056 0x10640298de307a1))) (q (q (w 0x65447c80950afe 0x46426f802b096a 0x6040c180e1000a 0x642029c02101d2) (w 0x1b0a0c0c5ed0222 0x6044a3819180f2 0x48426f80e101fa 0x12d469e818180a6)) (q (w 0x1faa0cac0210056 0x6543fa89ff023a 0x14c09080e101fa 0x137c23540538056) (w 0xac25a8181090a 0x942bc402b8042 0xae02980e10056 0x9404d8cad0021)))))))) (q (q (q (q (q (q (q (w 0x14e07080fd00f2 0x1b0c090c95508d5 0x8401584df00a6 0x486010812080a7) (w 0x60623387690845 0x157c0c18d2b008d 0x123c0ac848d09a2 0x60601081210302)) (q (w 0x9408c8d390141 0x38407e80530302 0x9601584df01d2 0x60c023875b128d) (w 0x840ac84d10abe 0x9426f80fd1152 0x22a2029c02b01d2 0x157a050c02509be))) (q (q (w 0x12d426883450246 0x14c05081590966 0x9400281190056 0x14e01080e101d2) (w 0x6fc2a3859308d9 0x1914221828e8143 0x2842af81230c6e 0x12d426a84d30a6e)) (q (w 0x123c0ac848d0e2a 0x11ac204805f090e 0x14c04e8b4f0242 0xac01280050232) (w 0x12a407e80e909be 0x11a012c02101c2 0x9409c402b96a2 0x28601284e080a7)))) (q (q (q (w 0x2d0a070c56d09ed 0x12fc0c240e98042 0x4860108df08233 0x6061e585350231) (w 0x27820cac02107a1 0x840ac41bf8042 0x81e010899882b3 0x32007c021001d)) (q (w 0x84004400d8042 0x9e60108a8c8013 0x1f22147c0210b15 0x8424a43d18042) (w 0x10460108bdc87db 0x1c5221bc0211365 0x845d944678042 0x122e0108b9c890f))) (q (q (w 0x314a24ac0211871 0x845c144c98042 0x13de0108d4c89ab 0x1a8a27fc02118d5) (w 0x844f145018042 0x14d60108b3c8a1f 0x2f8229fc021172d 0x845c6456d8042)) (q (w 0x162e0108a1a8afb 0x312a2c9c02118b5 0x8412d45ed8042 0x1216010848484b7) (w 0x345a309c0211a61 0x8461d46398042 0x19ee0108d228ca7 0x287a351c0211939))))) (q (q (q (q (w 0x8468647158042 0x1d6e01087d68e37 0x307a3b4c0211551 0x8439b47718042) (w 0x1eee0108c868e6f 0xbba3b2c0210ec9 0x841e642ef8042 0x17ae01085ea879b)) (q (w 0x12ba055c0210155 0x8403a44af8042 0x10b6010842c80eb 0xa92274c02109d1) (w 0x841c842a58042 0x10fe010843e8723 0x34ca010c0211001 0x13260ea834b0992))) (q (q (w 0x1c0a3e4c30f160d 0x1f461dc83bb0c16 0x1f5e54180251379 0x1c141148bd908b5) (w 0xedc1da877f0dae 0x2a2c42c47e78776 0x11bc05385cb11b2 0x274422d8455197e)) (q (w 0xed43bf873f0e0a 0xa5c1568791076e 0x1c1467640a78fce 0x1f9e1db83b50efe) (w 0x21340538801808e 0xedc6ee40a78fae 0x23444b048158772 0x1cec4fd85829037)))) (q (q (q (w 0xed419988590ef6 0xcac05388530776 0x115457285c2905f 0x1cec48d874d0b06) (w 0xedc1da877b12c2 0x115605388530776 0x1b8c41781a10765 0x1e442f082970caa)) (q (w 0x177c24688510922 0x1dec39d85830b32 0x1d342e185cb076a 0x29c42983bb12c2) (w 0x29e22a884d076e 0x10e442782551029 0x17e20d0c11d1072 0x29c42a4255978a))) (q (q (w 0x115628d858e814f 0x9522f0c1850ab9 0x9560d083b90776 0x1dec15a873b11d9) (w 0x34cc41c479184aa 0x1c8c58383650656 0x77412a8851032e 0x20943bd873b0b12)) (q (w 0x214c1da83bb014e 0x9dc149880e902b 0x36442c8815052e 0x1e42c4811703ba) (w 0x1dec4a386c50e76 0x20940cb83bb076a 0x3f44298851014e 0xeec1da88530f22)))))) (q (q (q (q (q (w 0x21321dac0a7104a 0x1f5c42647918fce 0x8dc3e88858902b 0x68429b83b510aa) (w 0x33644ab42378f22 0x1b5c15a8229127a 0x65c1dd83b704aa 0xed442880a7104a)) (q (w 0x5fa11bc237101e 0x1b8c34683b319a6 0x203c3f3881484ab 0x177c2e58cbe876b) (w 0x166442a8237091a 0x1dec4e8873b1146 0x8de1da88530e7e 0x8de11b88011099))) (q (q (w 0xed642c87d10341 0x68429b8b7d10a9 0x29c412823703f6 0x166431940a7876a) (w 0x182439d88a3046f 0x29c42987030ef6 0xed40d083b90776 0x13240fa84fe814f)) (q (w 0x7d61ef81948343 0xed6044814102f9 0xede05380ff1899 0x17921dcc3ed0ab9) (w 0xa6c33443bb8ada 0x12cc0ca43ed8532 0x1fc43ab8ad48993 0x4840c945df80f2)))) (q (q (q (w 0x1f462528791899a 0x2822077c4b701dd 0x132427247e78922 0x1fc6497817a8993) (w 0x45455c48018286 0x22746c68846901f 0x36244c948159066 0x1f2441686f8904b)) (q (w 0x2e3c047827f036a 0x29c4b0866d0caa 0x11cc0248cd4905f 0x1240be4839814e) (w 0x2d1c66a8ce90502 0xc5406582e513f2 0x2484336866f01ee 0x25843bf882511b2))) (q (q (w 0x222413888c30ef6 0x362444e88330ffe 0x9841c040f7814e 0x17d42f982b509fa) (w 0x98639f899f0262 0xf4c31883c70aa9 0x182c44e82370b06 0x1cec44a856909f2)) (q (w 0x18a211bc6090ef6 0xfc62cd858307e2 0x264a27ec2a715ad 0x128c2a941d383a6) (w 0xed466a83f68947 0x232c29d866f08ea 0x32ba29dc0a70efe 0xf4c69a4583984e))))) (q (q (q (q (w 0x19242c181dd0b12 0x166e2548a228b07 0x10140cb84f710fd 0x192662a8a768c53) (w 0x69438082230251 0x1e244c9422381d6 0x19bc13a8aa4904b 0x211c3bf83590a56)) (q (w 0x210e65287890fb6 0x2a92426c2710ecd 0xaec126820f1abe 0x14ac41283590cde) (w 0x1ffc3bf86c51316 0x1e243ed88471112 0x10e41acc0a7194a 0x5240a88131018e))) (q (q (w 0x21fc3b2879e82a3 0x1f6c6b7818b030e 0xebc10782e6830f 0x62e37186710762) (w 0x377a173c7470b3d 0x3624321478980e2 0x25341e884628c87 0x7ec6ab8db10b52)) (q (w 0x14dc0058407121e 0x20960c787be88c7 0x26521accb9306b1 0x258433689a319fa) (w 0x1ffc063884f814e 0x10e44bc82bb1112 0x774505832890a3 0x2c4bc82b510a2)))) (q (q (q (w 0x214602380b9108e 0x2e442884351065 0x10d64238439008e 0x10140cb8c3f10fd) (w 0x248418b8017128e 0xcb43308cc30ef6 0x211c44487ff065e 0x8bc15f87c1014e)) (q (w 0x15341b7836d108e 0xe2c21c82bf01fa 0x63c4064405908e 0x3ac3df83310206) (w 0x211c21c840501ce 0x10160a884bb01be 0x19bc11484fb1549 0xc243eb877f12d6))) (q (q (w 0x2e4c3ed8847057e 0x10e40038405030e 0x31c1ac4187886a 0xcac2c144058872) (w 0x211c2b4838b1326 0x118c4b088d1112a 0x10d40c38833080a 0x61e21c81510976)) (q (w 0x61c21ac6291049 0x4342724187880a 0x61e3208186880b 0x3ac19587d11649) (w 0x282c1ac80e718a2 0x37c0a880c70016 0x10e438986d90976 0x912231c641108e))))))) (q (q (q (q (q (q (w 0x91641987bf0206 0x9146ce80eb06b1 0x211c0a880c708c6 0x12ec06f84390c82) (w 0x91639782d682a3 0xb5e0c783831aa9 0x33140c681210f3d 0x544439811d108e)) (q (w 0x118e08684ce86b3 0x133a1acc3590f7e 0xd64419800b1416 0x2d6c1c5854a86b3) (w 0x12641ac44fb908e 0x69421f454b82a2 0xd241ce816a8a9b 0xd260a380eb034a))) (q (q (w 0x2d641af83910ac5 0x69c0ce879e8723 0xcac1a487bf0722 0x1d9c62e81f70bd6) (w 0x6bc0238a0b144e 0x2c003854b05a6 0x100c2b1419d86b2 0x7de3808223007a)) (q (w 0x1c0d284f7021a 0x10fc47188648447 0x6340ce883308be 0x48411187bf0f3e) (w 0x1b1416b8260831b 0x1f5c44a82370ad2 0x21cc27d88e310ca 0x69c3cf883302a2)))) (q (q (q (w 0x117c0c681830f7e 0xd640ce88330446 0x63469786c4831b 0x6760c68ca502a2) (w 0x3f443985230f49 0x5440c68d2f0fb6 0x1ec23f418d833a 0x1afc66a870b076a)) (q (w 0x676053851707ee 0xa111c0a71339 0x29c3324003814e 0x9860538666846f) (w 0xf0a16bc0a70d7d 0x29c4a14349814e 0xe4605386f086b3 0x196a1e1c0a70cad))) (q (q (w 0x29c57943f7814e 0x13de0538b348807 0x1a9227dc0a7122d 0x29c0f04517814e) (w 0x148e053895283c3 0x32422a5c0a7194d 0x29c6554583814e 0x18a60538ce88bd7)) (q (w 0x330a32bc0a719a9 0x29c32f465b814e 0x19960538d068cbf 0x1be2333c0a71a31) (w 0x29c52e46a5814e 0x1bc60538aba8d7f 0xada37cc0a71335 0x29c32e42b7814e))))) (q (q (q (q (w 0x24605380908cbb 0x57a3d2c0a7117d 0x29c6f7415f814e 0x20960538de0901b) (w 0x229a428c0a719c1 0x29c6fb4853814e 0xba605382e890ab 0x9ea42cc0a71a7d)) (q (w 0xe5c29140a7814e 0x218604e870c84f7 0x1cda055c0ab0abd 0xd8428e4737891a) (w 0x21be0ff86148a3b 0x5f41b3c3670761 0x195433786e30d62 0x1e6c2a3487b8efe))) (q (q (w 0x186a443c8f90f37 0x19bc443817f01fa 0x2c03c809d0efe 0x186e3eb81b30872) (w 0x222e3628b95107d 0xa5c1958b0d05b9 0x144c39183af0c0a 0x36433985151af6)) (q (w 0x222c32a86e3000a 0x1bac25984e501fa 0x10dc25984e90336 0x10e4250846908de) (w 0x10743eb89e50366 0x2c3216ec6410c36 0xb74421461b9622 0x1bac30d80470262)))) (q (q (q (w 0x151c69c84cc8c37 0x186e30d888d8da6 0x1b4c2a384af0999 0x6643cf44af8306) (w 0x11c4ed88470fb6 0xb7403c8095013a 0x8f41598bf48333 0x255c0fd8cb1165a)) (q (w 0xace37982b2911f 0x14aa379c34b0c75 0x5941008893826a 0x8f41598bf503ba) (w 0x32da0b2c3d30452 0x59403089c90f02 0x14dc20e8b4f111e 0x12bc16e89dd0872))) (q (q (w 0x59630d81990dd6 0x222a100c19914e1 0xace07e88c90b76 0x12142598dd70a26) (w 0x8044528469091e 0x10e420e800b000a 0x186c0cc84af05ba 0xacc272420182ca)) (q (w 0x65420e84b30a26 0x22dc5f488a511aa 0x12bc0cc81650402 0x59616e841d0c36) (w 0x1da430b85bb10fd 0x9434a81fb0966 0x27445284e907a2 0x59416e8439083a)))))) (q (q (q (q (q (w 0x4e609c84e88333 0x1409c80250bc5 0x1e463b40258872 0x6643eb80248273) (w 0x151a012c64102ca 0x16c5a84165999e 0x27420e88d5000a 0x1dbc2ed405b804a)) (q (w 0x136431383070656 0x1bac1d0851509ae 0x12cc27f84e90a26 0x10dc15585dd11f2) (w 0x11a423788a50366 0x110c21c800b05be 0x9402d8b51047a 0x274002841d11aa))) (q (q (w 0x1bac3914199852e 0x107445283d1111a 0x94221809d052e 0x185c2f488148403) (w 0x80428984b3090a 0x22940cc86550dc6 0x2354221843908d2 0x27420e805b004a)) (q (w 0x143c51681588333 0x107404e8469114a 0x60c33985a68403 0x13a428980bb0a2a) (w 0x11bc45284b3094e 0x18bc10c805108d2 0x1b8c10281d1042e 0x2fd46088ba10caa)))) (q (q (q (w 0x145a8823d169e 0x16c21c82010332 0x27420e88d50886 0x1b8c40a4051804a) (w 0x121447c82198caa 0x7445d0862f00a2 0x2fd41028c11042e 0x2d4411e82010332)) (q (w 0x2d3c002805b0872 0x107446a844308d2 0x2e82028c025013a 0x18202dcbf51822) (w 0x28b2030c23d04ca 0x11a20ccc41d0a5a 0x66620e819902b2 0x20cc46c86170a71))) (q (q (w 0x229423484a70c82 0x235421c86550d62 0x66447c8025083a 0x806028804713b6) (w 0x132407e86731115 0x66447c851507a2 0x1904241846f114a 0x28b420e820108d2)) (q (w 0x10741008469086e 0x21fc36986728333 0x1454287846908de 0x6cc20e851309d2) (w 0x12cc24242018332 0x8040cc841d08d2 0xf1c1ee857e8403 0x6660cc841d0402))))) (q (q (q (q (w 0x66400580050af1 0x85e29885468403 0x144c2b084b302b1 0x10740c18201042e) (w 0x171a100c199012a 0x6c13086fd082a 0x3244d181b504e6 0x19bc121894702fa)) (q (w 0x27443bd873b0efe 0x19543588bbb0e7e 0x4e64618138842f 0x172c2cc8427042d) (w 0x27942f285e7032a 0x2eec14b8139086e 0x14dc49b86550d62 0x13e422584b30c82))) (q (q (w 0x11c0128041000a 0x8040cc807900a2 0x139209cc41d0872 0x85e3bf866f0102) (w 0x8040cc80790272 0x1d7c469879c8273 0x10e43bf866f1772 0x11b4250819b07a6)) (q (w 0x4c4012841d0366 0x11c09c8055029a 0x4c419e419980a2 0x54c32a8671029a) (w 0x14402380250272 0x941238846804b 0x14402381310872 0x9609c81530332)))) (q (q (q (w 0x92028c2c1062d 0x107409c805511aa 0x170c1288516804b 0x303a09cc40f185a) (w 0xd0433041999036 0x24643918b07072e 0x210a0cdc7130db2 0x1241b741b39726)) (q (w 0x10d4652420186da 0x262c18686c48487 0x9461e18660848f 0x234a097c355025d) (w 0x2ea4419426583ba 0xb761958b068567 0xb7e48882ff14e9 0x18aa124c2490e9d))) (q (q (w 0x10ac339433d9582 0x1dfc382847108ae 0xdbe29b8ae086ab 0x15221d0c2b11825) (w 0xeba1eec17d011a 0x2d1c534441d85ca 0x3fc11b4435852e 0x2341eb845a88af)) (q (w 0x129e40e887288db 0xa5c156882f008d 0x5f40ce83dc895f 0xfdc084419d8d8a) (w 0x23c445a808d0213 0x146c64244c9876a 0x14ec275835889af 0x1dfc33783b50cae))))))))) (q (q (q (q (q (q (q (q (w 0x11c423a819c86b3 0x6763bf87310cde 0xe141c382090d69 0x136643a88d911fa) (w 0x3722274c6a50ca9 0x237a287c1110062 0xfdc37a452d8ede 0x14d42c8841e8a73)) (q (w 0x152632b8af08a77 0x3ee07d896509c9 0x15222b0c1dd062d 0x77c0f286610cb6) (w 0x9f413f82310456 0xd20f2c6550d62 0x110405d40358222 0xf843aa40c38186))) (q (q (w 0x1c403781950012 0x8c639c80bc8457 0x14d213ec1830d31 0x9f447c85650d96) (w 0xcc118427d8306 0x12940c985650a6a 0xd2019c18304fa 0xd62b2853502c6)) (q (w 0x4b409380f50455 0xd447c80310a1e 0x60c01982910222 0x44401880fa8067) (w 0x60c01984cd0a8e 0x65c43e4031800e 0x8c00f84e68067 0xa5410e825a803f)))) (q (q (q (w 0x46419240238526 0x5642af85310a6a 0x49c018800701ea 0x7c0c187910222) (w 0x60c3c8811101f6 0x35a01ac01f000e 0x361c28884bf023a 0x11043728007000a)) (q (w 0x4b410e800904c6 0x1b2c0ca80c30a1e 0x44409380f50e72 0xc436984a5003e) (w 0x60401a818311f2 0x1c36586e5032a 0x44409380f5090a 0x1b4c252801f0306))) (q (q (w 0x26018803511f2 0x7e25d81490a25 0xe7c13583bb0485 0x14cc0b680f3059e) (w 0xf24031814d0e7a 0x12940048183003e 0x11a00fc8f90da6 0x137417683ab03ca)) (q (w 0x5cc11486510f82 0x262c4bc876d02ea 0x21e41c582bf0e26 0x23e43f186d30fee) (w 0xc600483c9032e 0xb24089850909c9 0x1a0425285150062 0xf240a6801f004a))))) (q (q (q (q (w 0xf42018c6d30012 0xc408680eb17aa 0x23e436984a5003e 0x5b407982ce803f) (w 0x141c018c0630e7a 0xe405e80bb07f6 0x16420d8533032a 0x1b4c252818300c6)) (q (w 0xe4380403591f2 0xbd40ab40bb87a2 0x12ec6ce80bb02d6 0x60c01a83c901d6) (w 0x23e436984a50012 0x5340a483c8806b 0x24369801f006a 0x7c2988688803f))) (q (q (w 0x13343b28546806b 0xfa00fc01f006a 0xd605e80c1043e 0x157a05dc38b1359) (w 0x1dba061c43f0a76 0x252c53b40d78716 0x44609084cc81f7 0x1f3208ccc6f1359)) (q (w 0xf3c16481190312 0x7c09083db0dd6 0x26b41d487c08293 0x7c0c180c282c7) (w 0x2a20a4c1490a8e 0x111400f84c708de 0x1382054c3d30292 0x347c0b1416b896a)))) (q (q (q (w 0x139c27080fd09a2 0x15b407a816b0306 0x18c2528af50592 0x11a0b9c8f90da6) (w 0x5cc12141758516 0x5243f180090792 0x43427341738152 0x52425280a902e6)) (q (w 0x12d42a880e08153 0x23e42488dea81c3 0x15342a341498152 0x2a40a4848f0326) (w 0x14e02989de8153 0x5ce2b281498a6a 0x6060c188f90a8e 0x245402985351949))) (q (q (w 0x62605481830aca 0x2d2a0c9c09b008d 0x90c04d89ed182e 0x2a40c0809b08d2) (w 0x79606f8766832f 0x2bc2db85e70485 0x60c2bc8701006e 0x2be0c086d30012)) (q (w 0xcac0f389b7099d 0x3ac0f281290592 0x11c0048183021a 0x44c6dd876683cb) (w 0x30414b8dd30592 0x2bc0f283c900c6 0x1ac43648197008e 0x60c39f8655125a)))))) (q (q (q (q (q (w 0x1b4c05481810012 0xcc00f84c70fc6 0x1c041e440af8312 0x1b4c057803915fe) (w 0x60400481830312 0x44425240af8152 0x2be0548181015e 0x10ea088c0a905b1)) (q (w 0x2a412189ed078e 0x1c4c3b6881f0b96 0x4443f1801f11be 0x62633483908303) (w 0x31405e8d630061 0x139c1f583ff032f 0x614054818303cb 0x118c1e48063003e))) (q (q (w 0xf6c00480af0fa2 0x11a10fc8f90302 0xa5c15280791276 0x3cc08f80c5017a) (w 0x12a4638422b80c6 0x29843bf8731098e 0x4c46b180bd0072 0x44c164822b02d2)) (q (w 0xcc1e48063043e 0x240c188f9088a 0x7c0c283db0152 0x2bc3e8818108c6) (w 0x2bc0c081850aca 0x2be054801f0306 0xdc00684cb0485 0x12940c1809515fe)))) (q (q (q (w 0xf220c0c8f90da6 0x614016818108c6 0x60c2b184a50012 0x2c641a9800e843f) (w 0x43407589690252 0x9e430c8da08463 0x8c41e4818100ce 0x24303850d1a42)) (q (w 0x158c25288f90da6 0xb220c0c21f0306 0x3f4089832b0f82 0x1c0446b86ad0c76) (w 0x24041b180390aaa 0x1b4c004821f0302 0x60c2b184a511f2 0xd145f9863a8303))) (q (q (w 0x44c16487c10656 0x87e00486ad01fa 0x25a42728bd50e11 0x1b4c10f810d01d6) (w 0x352210fc4a511f2 0x25a4272819501c6 0x18ca118c10d01d6 0x139c39a83d3115e)) (q (w 0xc0c167424389ca 0x49408f8637009e 0x15a43bd873b0486 0x15e40318aff0182) (w 0x87c30382310792 0xcc47c86d30012 0x158c3f18181094a 0x7c05480af0306))))) (q (q (q (q (w 0x3d405a8194824b 0x340b88be704ce 0xdc01c82cf0062 0x15e40318aff0182) (w 0x1b4c25281830792 0x358c060403191f2 0x18c027873d059e 0x44c11582c8816b)) (q (w 0x18c05a81e50306 0xb423183c90062 0x7c0048181024a 0xcc3f188f90da6) (w 0x60c0548563094a 0x18c0cb4031815e 0x43425884e4815f 0x496222801f098e))) (q (q (w 0x49206bc0d711bd 0x145401885350fae 0x6064d682c8824b 0x60c5ea81250461) (w 0x23e2092c0eb021a 0x240c1812503ee 0x49608682bd021a 0x6020cbcb2f008d)) (q (w 0x50c2968627164e 0x1f8c1c58515098e 0xc400f87d7030a 0x3d425f41818222) (w 0xe0c07e817109ca 0x50c0c189ad02c6 0xf2403187e30592 0x23e43698009024a)))) (q (q (q (w 0x44400f84c70302 0x13c17d80b482c7 0x139425f80f50252 0x2a400f81830226) (w 0x4441e488f90da6 0x58c0c08009024a 0x58e514816a816b 0x273c0b5c2ad008d)) (q (w 0x65422485cb0ba6 0xc0c17d812902c6 0xe4131800d081e 0xe0c05e80c1006e) (w 0x17402781311ac6 0x1f8c054818302d2 0x1f5c222801f098e 0x4941e480630062))) (q (q (w 0x44447c86d30012 0x2ba027c0b50302 0x7c0548183023e 0x23e400481250792) (w 0x444369804f0302 0x31410e812c80bb 0x373406040af806e 0x2bc00682cf04d6)) (q (w 0x17427383df032a 0x18c01880a90306 0x23e400481250792 0x13c07a80f30302) (w 0x352a018c1110da6 0xe4006819504ce 0x358c05e80c1006e 0x3cc07a80311b0e))))))) (q (q (q (q (q (q (w 0xf240318181009e 0x60c08886d311f2 0x494054801f0012 0xc608e801f8fa2) (w 0xe6079839b02cd 0x190408984bf09c9 0x8fc0b380f5173e 0xe746da83c90296)) (q (w 0x240c181d500de 0x23e436984a5003e 0x368c5cf404f8062 0x1760c1801f0072) (w 0xdc6f582b11841 0x23e4027800d094a 0x14b2054c1830da6 0x60c3fe812f0a2a))) (q (q (w 0x2d647c84a5006e 0xf7c057822b0065 0x3d40ca82c907f6 0xe0c0548da3016a) (w 0x2c027800d00ba 0x52c01c88f90062 0x60c00f84a50da6 0xcc01d8dea8067)) (q (w 0x2a405a80f5032a 0xc447c805d0706 0x52c01c800d0016 0x60c00f84a50da6) (w 0xac46f54031809e 0x3401b8031130a 0x7c0c1814b0072 0x13c47c86d3094a)))) (q (q (q (w 0x3c01b81268063 0x51c08680eb0072 0x240c180310792 0x23e436984a5003e) (w 0xb440774031809e 0x2f5401b8195001e 0x1c040a3810d01d6 0xc403180710792)) (q (w 0x129436988f9009e 0x2600f80090306 0x59200fcc030185 0x240c187d10a9a) (w 0x1c143988d848063 0x1d9425e8bcb0efe 0x157c23785150a8e 0x240c187d10ac6))) (q (q (w 0x60c2b1801f0062 0x1540b740098012 0x2c01f80f9017e 0x2a8c47f401f800a) (w 0x118427040318d8a 0x5c00c88d28067 0x12402586d6802f 0xe61538046806f)) (q (w 0x11a01dc23b008d 0xe2c6aa404985aa 0x13e30e80468097 0x11a02ac03702f9) (w 0x34dc023405d969a 0x2be11b869e8153 0x19e205ac8bb10d5 0x101c6d840bd86a6))))) (q (q (q (q (w 0x30e0a8870c8183 0x1d02062c2a7039d 0x276c35240eb8786 0x2d1a07ac655008e) (w 0x6d4140410d846e 0x8c3a74111836e 0x49648c89f8823f 0x47a093c5ad0a69)) (q (w 0x140a08fc1fb0492 0x1162096c673089e 0x47a097c0790db6 0x1b140be80fd00f2) (w 0x56a0b1c77f0cde 0x212c28d8c7f0226 0x58c05a81fb0286 0x2c9414b822682b7))) (q (q (w 0x1b8c0ad883d0ed6 0x29141ac415b8caa 0x29e4420884b1046 0xcf20b2c77f0e5e) (w 0x2c1c5228167872e 0x212c43a860b1232 0x50c6a387e9120a 0x1b8c3bf872f016a)) (q (w 0x5c638987630caa 0x19bc0be851b0259 0x3634415412d8efe 0x20fc0dac8830303) (w 0x25242c08171025a 0x56c32a86e30e7e 0x136423c821282e3 0x20f443b8829057e)))) (q (q (q (w 0x5c43f9886d10d6 0x1dfc382866f02b6 0x9c432a86c90dc6 0x13ac1c8415b8012) (w 0x146c51e856f1536 0x29e452286a50536 0x23c405a88411096 0x1dfc397866f08e6)) (q (w 0x56c023808f0222 0x5c600486550d62 0x18341c285d703dd 0xe444fc869d0b3e) (w 0x9841e183f70e8e 0x268c0dbc29b0036 0xd9c09f813b039f 0x29141aa847313e2))) (q (q (w 0x21ac263883d10ee 0x23c088817110da 0x1b8c358815b008e 0x1dfc32a866f0e5e) (w 0x11320adc44b0b02 0x59441f41718686 0x15143f0880482cb 0x146c5fb88411096)) (q (w 0x2d40a1813d14f2 0x4b40da816483cb 0x30dc0f286c502c6 0x1cfc4e8894902b6) (w 0x1954371877f0e5e 0x11c0f2847282cb 0x56c3bf872f02ca 0x152c21a415b8012)))))) (q (q (q (q (q (w 0x291448c832b1052 0x1b8c66588750b1e 0x19543b5838b0e5e 0x131c41e88770efe) (w 0x56c3f9886d10d6 0x596090878e82b7 0x18ac1cb84f51581 0x9a44c98b0712b6)) (q (w 0x1c4c3b187e90f5e 0x2b9a0dac84b0c16 0x24640da85ed0dd6 0x195439f86e3127e) (w 0x7de0ad85811096 0x45448988210e4d 0x24cc09780fd022e 0xe2c4e5411783f6))) (q (q (w 0x17b422f421d906e 0xd0c084421f86fa 0x4644c981b90586 0x27fc10f86eb0e32) (w 0x24b42d9808d0112 0x11c08f821d0e7e 0x11cc07e8079125a 0x50c4ff85b30e7e)) (q (w 0x466004815b03ee 0x7de0fd89f300e9 0x1b14335808d0cc9 0x7dc411845f128e) (w 0x17b41348b07052e 0x252454e89190f9a 0xed432a86e30e7e 0x7de425877f0cde)))) (q (q (q (w 0x23c4068165130d 0x19bc42081f7008e 0x1cfc4e88c370efe 0x2bb20b2c15b0232) (w 0x67c26281f78006 0x2342078b5517be 0xed40b281430b66 0x25244e8866f186e)) (q (w 0x2408c873f0efe 0x23ac2f68d588233 0xafc199866b02cb 0x1954371883d1052) (w 0x17b43a58b24843f 0x1b8c41e81631b3e 0x69c2b142278caa 0x2394115c795093e))) (q (q (w 0x89c023808f101a 0x89e41e886d0fe6 0x12f40c785ed0f69 0x63c113821e831f) (w 0x1d636e8074843f 0x23c406822b130d 0x1dfc337886d0fe6 0xccc0b2810a844f)) (q (w 0x89c02380751052 0x63c10f86550dc6 0x56c08c883d10ee 0x4666bb861480eb) (w 0x8840b18477008d 0x209a0adc7d700ea 0x59641d88691b1a 0x63e425890512b5))))) (q (q (q (q (w 0x195437187d702c9 0x199203ac07502b6 0x19ac03d807f05ca 0x1fe4c989470d8a) (w 0x11a03ac00900e9 0x87e239815b82c6 0x4b2113c6570cc1 0x4b60a1877f0e62)) (q (w 0x862115c1211711 0x1d44328b5b043e 0x27c43040758fae 0x1d600480748463) (w 0x4660fd8119023d 0x47e23885270aad 0x19a411dc6bf0f49 0x1b7a11fc11f0672))) (q (q (w 0xcfc19c81ef168e 0x29e05387a48487 0x2c94370872f023e 0xfdc11b869d0486) (w 0x90e1c58101076e 0x92615d823f1281 0x1f3437585290edd 0xab436e877484b7)) (q (w 0x196c092876a84cf 0x23c045885f0fde 0x9f632b8854824b 0x1dfc34687050425) (w 0x59a145c4790caa 0x264c3b184ef072a 0x24143f48713031e 0x19220b3c84b0c16)))) (q (q (q (w 0xb04333429187a6 0x212c12d883e854b 0x11c3b78d6a84b7 0x19c414b832b0eea) (w 0xa9e32a87231326 0xaf628a82b18dd6 0x341409a876f0439 0x1bac32a89930ce2)) (q (w 0xaf615e851504b6 0xf7c43f8af51349 0xdbc10c87130e52 0x145403a82bd07a2) (w 0xaf406b87e2857b 0x1f540db40d78a2a 0x4ec4d183550222 0x23c5228135027e))) (q (q (w 0x1ca42c08d7d043e 0xaf632a86b10e26 0xaf43e981351b95 0x1dd40238d6b13d2) (w 0x264c33882970656 0x1bac32a82a70e46 0x33d43f5425b84b6 0x37143c783831636)) (q (w 0x4c441f8d830ede 0x269a153c84b043e 0x1fac254804118b2 0x19fc6e284e51636) (w 0x13e408982a70bd6 0x87c41f884102ba 0x6d4425877b0eb2 0x1b8c3978919148a)))))))) (q (q (q (q (q (q (w 0x212c41f86551816 0x4220dac5811076 0x137c34a42a78036 0x5fc07e8118857b) (w 0x1c1c371868d04ce 0xaf4289840908b6 0x7ec09883d3025e 0x2c9208bc1171aae)) (q (w 0x4be36c8729047e 0x2e3c4d18243054d 0x4ec08b8047011e 0x220c10f838b027e) (w 0x1604448880710d2 0x195435883090a6e 0x255c02f894c822f 0xab41e583ba80bf))) (q (q (w 0x17c02c80a30842 0x4c415e8513106a 0x2b8c0b18d5706ba 0x2bc0f742678a6e) (w 0x23dc08882090036 0x2e3c4d1813f0276 0xc242c0821f011e 0x251a057c6550d62)) (q (w 0x196c42782a78036 0x14ac4fc82c3024a 0xe2c3b5891912f2 0x2bc42f87ef0466) (w 0x17a057c7130db2 0x217428984091b5e 0x99c09883d3057a 0x11c0b18d5703f6)))) (q (q (q (w 0x35c29b8117015e 0x6d43bf870500ea 0x2be03a80d704b6 0xcb4117828b0d69) (w 0x2c944c68979041e 0x220c15f82b70716 0x2244403884b106e 0x2bc38986d902ca)) (q (w 0x208c0b388d881af 0xd0435a4117907e 0x2464368882d0fca 0x58e3058d8d164a) (w 0x15dc2b883c115f1 0x4ec00181b70e22 0x4441aa801b027e 0x23c5c789a308e6))) (q (q (w 0x1b64522828b02c6 0x1d64389876d0e52 0x1dac32a86b10ef6 0x59406b81170302) (w 0x1b6403a84f90b02 0x73a057c0af0e26 0xd5409f813b1112 0x2e3c522887b0222)) (q (w 0x1ac42c0808f043e 0x219438987290caa 0x11c44e884710fe 0x35e05785370182) (w 0x1a6c32d847303d9 0xe1408382090cc2 0x21d408589b7070e 0x20cc6c482b311b2))))) (q (q (q (q (w 0x1b6443287ff1112 0x211c3bd89210e26 0x160405780d7113a 0x57c07e895e815f) (w 0xe2c09a85291266 0x2be00480ae81af 0x29141c884eb0f49 0x1a7c0f7410b823e)) (q (w 0x45e04586290b06 0x94481880f0379 0x45c391416386e6 0x354c427411790f6) (w 0x8cc1a0833b022e 0x1d429b8162822f 0x10e43eb80ae82cf 0x363c51d40af80ea))) (q (q (w 0x58e01284b902c6 0x4d41c482471011 0x5fa0c0c7130db2 0x4045c741b5820e) (w 0x1dd421a8047046e 0x1dac59282970656 0x1f7c2f687c3168a 0x87c09a813f0276)) (q (w 0x2244403884b10d2 0xac20dbc7130db2 0x1d405785150a62 0x13942598206839f) (w 0x11a0f6c1130aba 0x5fc5fc85df04be 0x104425984e501fa 0x2c1c14b855d1b8a)))) (q (q (q (w 0x2b8c0f680b10686 0x7b63bf866f0a6e 0x1e45fc8771008d 0x6dc0e781ec843f) (w 0x27a20dbc075015e 0x1dfc337817f0456 0x7b632d89f8839f 0x1b640bf81250d89)) (q (w 0x4963bf866f0e26 0x2c9408b801b1345 0x5f4088813b1112 0x227442381251b36) (w 0x1ac40db80c1008e 0x1dfc32a86d90cde 0x14dc18485810e26 0x30600480750872))) (q (q (w 0x1d4060816302ce 0x1d940c084508183 0x24140b08d05154a 0x1d43bf89930cde) (w 0x45e37580c1015e 0x1b143f482a51075 0x5743e0866b128e 0xda42f6816108be)) (q (w 0x2bc03a84f9022e 0x10e406082190182 0x32c37c407580ea 0x257c41687e505c6) (w 0x83c09a81811b6e 0x1bac4c987231a0a 0x1954338877f0cde 0x243eb8074815f)))))) (q (q (q (q (q (w 0x3061c4889280eb 0x198208bc40d01b1 0x4960a1865b10da 0x21dc684814307dd) (w 0x1734174847e82bb 0x42c0cd8c850ce6 0x1af435b86e90a96 0x19ca0b1c6b90d76)) (q (w 0x216427585230852 0x1cb40c7862b072e 0xb14184833310ea 0xfc42fa80d302c6) (w 0x1cec3ac89d11232 0x1cfc371872f0ec6 0x1dfc38187130ef6 0x21145d786550c16))) (q (q (w 0x58e42087e91096 0x224436882490be9 0x173c2e24167900e 0x18444a04181845e) (w 0x201c4488167047e 0x17d415a8c5082cf 0x40442a418f8656 0x198435a86f90cb6)) (q (w 0x31c0c786111282 0x22441388cb90e4e 0xa5c3bd8759100e 0x213a0c7c309041e) (w 0x4fc09d82bb03c2 0x11c4d78dcb131a 0x63a0dbc8071122 0xc240b38869004a)))) (q (q (q (w 0x264c107877b0eb2 0x1ad20b3c76b0716 0xcb409f866104fa 0x9c40b38837043a) (w 0x27441078181036e 0x19bc397876d0ce2 0x1cfc3b5815d1326 0x1dfc38985690caa)) (q (w 0xe2c44888071132 0x33ca0aec07502c6 0x9420b3c35d16ee 0x263409f813b0372) (w 0x95c0b380471b96 0xd0432785cb0aea 0x264c3b682970676 0x36400987130ed6))) (q (q (w 0xfc40c441678716 0x2f04418882d0fca 0xccc19d83410da2 0x1db439d85270a4a) (w 0x1dec2c789930ec6 0x59c305838b0e26 0x1d40b1815d0c16 0x233c2b483f082bb)) (q (w 0x149c2928257112a 0x182c48c858f0c9e 0x1dac592820f113a 0x1d8c3b6873b0716) (w 0x574389877b0db2 0x6220aec07502c6 0x1b441078b05098a 0x264c3b7891907e2))))) (q (w 0x1d8c3b6873b13a2 0xe2c3b587030db2 0x182c389877b0e7e 0x1fdc43c888310fa) (w 0x1d40ae8d25107e 0x2bb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,33),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(11,63228830932999),(15,20098011675439123163007810833927713608538002653323),(16,1121528813869998255),(17,833264898855452814),(18,14698537099),(19,8486322025807343861928),(21,8486322022506594091054),(22,136901345615986),(23,9150517408498885935224),(24,50583642046490),(25,115462748364943),(26,515043508537341656271311437958),(27,6576889867),(28,132503030833198),(29,102815948431406),(35,1425454),(36,8892172917275247042606),(37,32439284269081),(39,9150666051479267237934),(40,11437499269896189689875),(41,1695945),(42,1288083371645321227),(43,1941675),(45,72845123255674645127725195),(46,1085462629361762350),(47,69822956298608908667502734),(48,61057284826165919385501835),(50,9150620989089882620001),(51,936862535705043083),(52,1121499123834839191),(54,72845898136035275971076235),(58,16644890810),(62,72845455409661261185933454),(63,34456525933561299637288977),(64,157240296472590),(72,193132550029904561722414415878),(75,1116995523670302840),(76,29319808766374983864942618),(80,13893157015),(83,4549831154690189338890342634581728147886129158),(84,1121528812326428718),(85,132506251952285),(86,6789090952341408063631),(87,9150422830156656107552),(88,15100739608),(89,6789226074074258546785),(90,1008926175781453851),(92,131953877966891),(93,63225878470682),(94,9187293788211378331798),(96,3959767069),(97,131956093304966),(98,8892366574258851537069),(107,4685689757392108710948798160175133),(108,1035928528602734689),(111,1466515),(112,1121522765348094066),(114,950359589014364275),(116,123709018407069),(117,1625818158386462726),(119,7859114700806605160595),(122,72541969292388725611036686),(123,9150666050926557913120),(125,1292577078822617135),(132,16321753051493542756696070),(133,123323420653510604347793440),(134,247603725700723652258024210438),(135,9187564043223831101620),(136,166029410197518),(139,1035941726030602337),(140,571990564692568890774989701235),(142,1532018),(143,1585320400450592800),(144,15100780689),(146,539759690702924679678257225734),(147,9187564044325758935197),(150,436899196936085536),(151,68457270264067778704803601660042805273),(156,7342474940275581871033313390575622),(164,123709890879645),(167,13355960679953819361322),(168,16107921555),(170,119857237680263),(171,66497783078335928956305556),(172,123709286916303),(173,1040432122323795994),(174,1117015865373384736),(175,5821299173575732080023232848306202),(176,136351656902713),(178,96723216082074683948253216),(181,132503030603822),(184,83571004670009),(185,1013424279260496029),(186,792727004046802990),(188,11437526324480443850790),(189,157232310468630),(190,157232310468622),(191,157232310435854),(192,199018181779501),(194,121510666289266),(195,131956093870227),(197,8782565638935489725668479102959648),(198,16107970707),(200,981898531508928527),(201,113809185431598),(202,14228750536),(203,1085460978416574510),(204,63228898762790),(205,14315218391732326776864),(206,19109680920556404512522981911174578202),(207,50032745381907),(208,9187320822454533054599),(214,554660008236408864685138469000),(215,131953946189999),(217,131953878859823),(218,1288059732145324039),(219,5030498147992929316385826208702508),(221,24294293539),(222,91819019944070),(223,1013423729303707798),(224,98416089710726),(225,124804368777350),(227,14905419600110310195234),(228,74962256293718157952106630),(229,95117554827398),(230,99515601338502),(231,8301962676950272311318),(233,824191721117319194),(235,837770147750010995),(236,4243188036148857888794),(237,66524480462880),(240,255045873156951779398740230154),(242,58491062406781034941754265826037596187),(246,247605841431597456648491458566),(247,10847144912192706764806),(250,127007821758663),(251,34457485285838776661262342),(256,1414163272303001611),(257,1035923583082487942),(258,1035927981128999046),(259,132506252378321),(261,1612345298024603689),(262,891425031574011810672575840326),(265,12323713114717175414801),(266,1040455770481967273),(267,14093123598),(271,614091105974057025376055853071),(272,981897980947316763),(273,30225064163442219831934982),(274,9150666051479267647654),(275,247604632505755320172889169930),(280,1080977721767641231),(283,1823976541990764550),(284,10994520702001000833034),(285,1010265461218782099026634604569),(287,58488060295680909584238072413102014489),(289,76334596974896073304342084061908899651942005824667658),(290,106694455764894935777804314),(291,2213875032562933694490),(296,247603725516224686323537100806),(298,15975668589030485000214),(300,981898531509198990),(302,13287817230),(304,1841990940500246534),(306,91816939282502),(308,1116994972370288697),(311,932347389729431687),(316,1121528812595175628),(317,299613227610234533879826776098),(325,53331615809553),(327,1121528813870358643),(328,109406776320047),(339,21442624339975),(347,30226060341671993282936864),(350,7785422317698141175923),(354,11289668611578937106450),(355,1080957378722119729),(356,12214255649),(358,101167352160403),(359,103916332548273),(363,1787984033285242952),(365,819754100241612915),(366,12415533088),(367,136905372786869),(371,1837526379173314600),(372,299611716231585561064742584337),(373,486439341250707488),(375,1085493969134780530),(376,131955624083656),(397,115461137555635),(410,11437526317883373985814),(411,50033080901658),(418,9187460449436949430387),(419,118479157797546218477649944),(420,1805998431794724936),(422,393245),(426,436892599731879950),(427,1121523862779265176),(429,136351858475160),(437,71952335094390630085134960507564015639),(446,123707273224246),(454,11585073224685896048666),(456,1837523629186318408),(457,74962293214230107460862152),(464,1085494517749325969),(465,53330005327897),(470,123709823361177),(474,1288079526508888075),(475,1841990940970115082),(476,123709823811729),(477,1085497266796888209),(478,9150670554529072283848),(479,14020966784795389943840),(481,1751918947952836614),(482,102266795655222),(486,74962293196215708481609896),(488,121510733349021),(492,1468216364308684806),(494,470998318052152864412217456978727369179162),(497,9150620991290315456632),(499,1445699466152902673),(500,127008761045127),(502,15089887040847741313058),(504,113652235457531251960594505),(512,8855486617253091852491),(513,7707612789455434058513330266013768),(514,14094114963),(517,2028466290842674116885172300431366),(518,13893034119),(520,132506252443860),(522,12175256455500821782538),(526,1441182670641324064),(527,1013431426018943090),(532,199018181959757),(534,9187564043225106022514),(535,1121528813870227632),(536,1085468127255666827),(539,132505379938511),(540,1794162),(542,132505983885488),(545,8486434621845811880075),(547,8486484175187420495987),(550,10201333784),(552,927841588460568591),(553,136903225057395),(554,544988887333175328),(555,14942015835837506338822),(556,1117005966950203407),(558,1121528813870080169),(559,123705259122711),(562,117279012911864392695742502),(563,121510196502728),(566,1504258905692782599),(569,43433863675930),(574,1085497268072366281),(576,616566985167008414058402684986),(579,1085495068646342832),(580,132505044328590),(581,810744701695393960),(585,9187564043226314096814),(586,842273747646120104),(588,14631256179),(589,123708548259985),(590,126456119541907),(592,1085491219147604110),(593,75264192569182096679108723),(595,12323506025000618999822),(599,8892150395976695799840),(602,14295916658),(604,14698569842),(607,981901281160478835),(612,5800994475609989576861643159306258),(618,71333560143779537324466315),(619,544998784078979163),(625,126458133069938),(628,3689565013364829323278),(632,136905640812658),(633,1040455772629549103),(635,1824007879146037254),(637,1842004685469474822),(638,9187564032779745616045),(639,98967590625448),(640,1013424829016227954),(642,1558295504352788506),(645,121510196109427),(646,9187559539076595515507),(651,17531121683048928624328710),(652,136355885252723),(654,8043708236829399711766),(657,299613227610234533879222730786),(661,32989308600346),(663,75264524642109967161540760),(666,123709890822301),(667,1859699),(668,1472695771055865862),(670,123160135155868),(671,1121498023584948377),(672,16443531378),(673,63778184716348),(677,1824012831176761416),(678,123708950945945),(680,136905641074802),(681,136904768651379),(682,119860996128883),(683,1585320401323032608),(684,131953543487632),(685,932341891634405515),(688,1396207697397170198),(691,487304289940056460222226387314046782455842),(693,1121528813870293106),(694,132505379938449),(701,1855619941848801312),(702,810744151738220686),(709,1035951624186085576),(712,119860794826867),(713,6973711529761297465501),(714,2066283061724913516558),(717,116004987035722),(718,1121528264047124633),(720,1837534625711849512),(722,463901001343385614),(725,1441283832623267872),(729,50031738748942),(730,1080992019110232232),(732,9150666051479267508390),(733,1117024664419754081),(746,16108069036),(751,927821796849270799),(752,1013429776886120562),(757,1837523630058872904),(758,132506251927705),(759,12282126450),(763,63779392602162),(765,136901480063090),(766,436899746691629073),(767,1121528813869990002),(768,136901681406105),(769,3394610782212651966506),(770,136905372393641),(771,119860660609139),(777,123708481183889),(778,6863013045421294633075),(779,9187559539075991535731),(783,136901480038553),(785,126457931768014),(786,819687569922146321),(787,136904768725107),(788,1823983689890152463),(792,1121530463741853896),(796,6863013053119621095596),(798,131949516464243),(799,134702255104115),(801,1117024661197971544),(802,9150666051479267827827),(803,114855996346433979003273276),(804,43985767284783),(806,13651707639209487392818),(809,98967590600871),(810,432),(811,1751930493898776586),(812,6863017558368448749683),(813,1751932692922064902),(814,36271464338120168576712728),(815,222846737750257574251306500102),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,34456525915544701768908806),(819,222853085496281288740656267279),(820,15089887040847405711394),(821,30790016974870),(822,3481903),(823,3514655),(824,3547451),(825,53332488618016),(826,837768498281513018),(827,1121528264047370354),(829,72844680538322124993282214),(830,3318043),(833,3383583),(834,136905372541043),(835,175925618802717),(837,1117015865104793657),(838,3547423),(839,14499591230488700059682),(840,12212194965348715659298),(841,14794739135668052885538),(843,2957639),(845,3186983),(848,247605539200129040543652315146),(849,1035951623313670344),(850,130869909538296972991266830),(851,3350827),(852,2213825487468602064910),(853,954879131560116373),(854,69521278336081311319507059),(855,26391433527310),(856,3547439),(858,247603725700719154157431570448),(859,3186995),(863,15052993577442018426905),(864,522476934429868064),(865,981898531508961418),(866,2147696662),(867,10403102867),(868,3547447),(870,3383611),(871,5276039053497388621850),(874,13208332681418425950255),(875,6577274922),(881,3547457),(883,1117005965138223182),(885,12483526717),(886,1121528813870276723),(887,1035908187906162790),(888,124836680667673518697365536),(889,136904768413877),(892,2028389531003455768889838083981330),(893,13288923274),(895,3383631),(897,63779392733266),(898,3514703),(900,69521278363136448215449715),(902,131951194357894),(903,9150670554527931392200),(905,413),(906,123709756670152),(907,134704335847539),(909,1085466478256726191),(910,1720343),(911,5534437603311664840718),(912,11807033199947459985440),(913,4026925088),(914,1666430276203339874),(915,1116972981198831736),(917,75264524642039040540368928),(918,13208413748962376736809),(919,3514721),(920,3514715),(922,1103501769634365555),(923,1085493969134690418),(924,1171591),(925,3449191),(927,416),(932,10133700622),(934,3481963),(936,75264155675692297979297873),(937,2951834874649145196561),(939,788210208669253766),(940,3449203),(941,9187564043223227007144),(942,14295416946),(943,8486322008206566809616),(944,68010231737543660301041803),(946,123709756219537),(948,123709823811791),(949,3959816224),(951,66528171753532),(955,53332421500945),(956,1288072926284955665),(957,420),(958,136905372598441),(959,428),(964,61964384938171274156474513),(965,132506654736553),(973,132506251821089),(976,594279228978066643760893263987),(978,123323420558933362301591584),(979,113647919167146770964578360),(980,106393737249296278226206736),(981,3394610780561505206286),(984,1585381974309830688),(989,132506252435616),(995,8892168412026620747834),(996,247724370401951767),(1003,1892559),(1006,130872971697813208642543630),(1011,132505043869831),(1013,837749804301860922),(1014,13872496542763148877873),(1016,2213875024315052933142),(1018,981864992377716826),(1020,4543725271080200331882919317602444),(1024,3357577669831192477718),(1025,63229167198250),(1026,50583642456143),(1029,8486484175187219120243),(1030,450385803542265873),(1032,114905475407904),(1033,1441218403963764753),(1035,127007485812883),(1036,13892763783),(1038,1504252308622983182),(1042,15975330753636013965329),(1047,819698566112337952),(1052,963141228878316783730038145047),(1060,66497856869814173953056908),(1062,8486326530504804843567),(1063,247605841431588446700726140946),(1064,53171148218447224378777976373453725702),(1065,143617366974359995321851920390),(1066,117578587760863920963895313),(1067,9187564043226314039467),(1075,1117015867520909405),(1079,69822329095781459772366963),(1082,1441218405239021600),(1085,265738769448304654),(1088,136355885195379),(1091,16174415905),(1109,7600900817820719300686),(1110,842269349062525062),(1112,270241818313179153),(1116,252227969559478286),(1118,3383599),(1121,1080990366620311591),(1123,53332421509152),(1127,72538648572195291275821096),(1128,3481959),(1129,63228831383590),(1131,1049465170840576134),(1132,66524144861216),(1136,11142297321521979711530),(1139,1734183115005916004366),(1148,15033565217),(1150,1396182408629731366),(1154,1116994974383554617),(1155,1288082823433101326),(1156,265743167159246874),(1157,436881603206463530),(1159,1044962122311065775),(1160,136905372786872),(1161,270242368068960270),(1164,175929981050912),(1165,3481935),(1168,3449143),(1169,1711543786435682336),(1171,707150362641645626),(1173,6752310067930112245898),(1175,1292566082363932698),(1176,1008886590141939808),(1180,14698111123),(1181,463901001410535438),(1182,1040432131183337622),(1184,614054529363309102598229131288),(1186,824241204979908742),(1187,2147663886),(1192,1121528813467541680),(1195,1040432130981970062),(1196,3221487645),(1197,66528171720760),(1198,136904768422005),(1200,424),(1201,132506722107595),(1208,932347939015483531),(1209,12322888955985366491143),(1210,8892371099300633428145),(1211,14295687315),(1212,3959832618),(1213,1035930179346415643),(1216,123159933321309),(1217,7785513052),(1219,10552519497145680920590),(1220,114363101986951),(1221,32989308665882),(1222,32989308665903),(1225,4026990624),(1232,30789479874577),(1233,1360119526213337102),(1235,1666398390298755122),(1237,50031738871840),(1238,517946946456313882),(1244,708167596529302821601418797088),(1248,936862535705018507),(1249,29922832695026112912244742),(1250,10552519497145680920598),(1251,103915594293390),(1252,96218677321870),(1256,3416427),(1260,132506252443855),(1261,131951059410991),(1263,13893181590),(1267,1035923583082487958),(1272,86446239810705904330080278),(1274,886437913989574825051809439842),(1275,15385107038258634383442),(1276,14315123789751940145186),(1278,16710967353),(1279,50031738748950),(1281,59379735453738),(1282,1288072927291637782),(1285,131953677492362),(1286,50029926785038),(1287,100617260679225),(1288,6107553821),(1289,16712106153),(1290,819734300642893839),(1294,96768432914478),(1297,53332421525578),(1298,569514684466392652439331405958),(1301,515043206896254627164032450700),(1303,1121528813870252208),(1305,8597218666330316988586),(1306,132506722214096),(1308,842273747645841542),(1310,53332421574688),(1311,114363102093451),(1313,1085494518957400233),(1314,12987052816778052313120),(1316,108816532386240517144068136),(1317,1288072926284922897),(1318,2914918868503589240846),(1327,409860005442093070),(1328,126457931743432),(1332,1040432681274703918),(1334,136901480063142),(1335,15906644173),(1338,136905574195431),(1340,12986944727088460570656),(1343,208923651702844),(1347,4462635249165255837419295248351370),(1351,15101173963),(1357,1842027227269890082),(1358,190221619159069),(1361,679959),(1362,1288061931168702478),(1367,3579064711049474424846),(1370,2028471242300489109506482273075206),(1371,100617260753031),(1374,792729753094414482),(1377,114363102224523),(1378,1035948325114331336),(1379,16711614581),(1380,16711065657),(1383,1121528813870252205),(1384,130872972157180921396854798),(1385,1612416773058781282),(1387,9187564032779745624237),(1392,132506655146185),(1403,1378133375638200343),(1406,321),(1408,1228871),(1410,199018182058061),(1411,3758489632),(1412,2213875027614258954266),(1416,11878760480),(1418,265738769112760346),(1420,1121528812594897041),(1424,175934277034016),(1426,175925820325920),(1428,175925820260384),(1430,136904701305001),(1431,1085463728873414795),(1435,132506990280785),(1436,9187564044322335940742),(1439,136903493353653),(1442,1441184319908610073),(1443,14905419600110645796898),(1444,9187527987488173162550),(1445,1085463728873414798),(1449,7637758287067730985106),(1453,131956026589211),(1454,10067501191),(1455,1040428282691272873),(1457,11208310919),(1458,1035941177415876742),(1462,131951059656719),(1464,127008760782983),(1465,1693419988063158328),(1466,31738066224962816346284066),(1468,1441184319505956881),(1469,113808983597131),(1470,1121528813870399654),(1474,136904030462136),(1475,1666395641519857714),(1476,113259361722383),(1477,2951834876848168452110),(1479,43433863675926),(1480,927843788289327131),(1481,131953878859803),(1487,56826413423925238221193362),(1488,132506721845420),(1489,136351858450599),(1491,127008760971335),(1493,1080987069696835665),(1494,1121530463808798926),(1495,1035930176594927674),(1496,8301444704168245936142),(1499,1504252308690165830),(1500,1288055334098911249),(1503,56826413423925238221193367),(1504,1035927977571672118),(1510,96768768532615),(1515,1121528814205984944),(1519,1558296054712623130),(1522,1121523315976298665),(1526,9150670554526656102568),(1527,1085497266461343889),(1530,96768768655499),(1532,1085491219280551951),(1535,981898531710288010),(1536,136905372336297),(1539,927841582420713487),(1542,1269907),(1543,1612351895497400358),(1548,9150670554525783654568),(1549,132502963716201),(1554,1121530463808970936),(1556,1085494515534741673),(1559,981870491076845706),(1560,7600851288121161212048),(1561,128103306305670),(1562,101167352135833),(1563,199017712181283),(1569,247606446115881703097323814922),(1570,1116992770998689846),(1571,2312442301262406305528384630046738),(1575,6899906541816393212058),(1582,102816686727315),(1584,1040432681274720431),(1585,8080516174183870578843),(1588,409871001766641678),(1590,927840490828922958),(1594,1008926177123631179),(1596,53331682918429),(1597,837769589873303595),(1600,1008905284121591904),(1602,66528171884636),(1604,810742502202146832),(1605,1035926881885814886),(1606,1085495067438088337),(1610,94018513068170),(1612,1008919572671488015),(1618,16107405345),(1620,136901882740917),(1623,6863017558368784269427),(1625,842269899086766219),(1630,11878727712),(1632,1522279352187379730),(1636,1085497267669303441),(1643,3579078221850168524822),(1647,108816532174561988472799270),(1649,130304208887976),(1650,1711431636585504828),(1651,132506251952273),(1653,1085495068646301872),(1654,1504245711217672239),(1655,981886983817895994),(1656,1414163272303001647),(1659,123323642009937538569273382),(1660,59485386955573298366970991795922845730),(1661,10551947481162623344672),(1666,1116992773615460380),(1668,1117012562409168989),(1669,136904768413849),(1671,1441182120080048145),(1672,1085468127255675049),(1674,113260167282749),(1677,1121528813870096557),(1680,1121528812259319953),(1682,1035951067315855456),(1686,828762948696621190),(1687,131956026343451),(1689,1121499123901980838),(1691,1121528812326477993),(1692,123708950913169),(1699,981886985562406939),(1703,136905372401833),(1704,136905372278937),(1707,1040455772025577647),(1708,981884784526180375),(1710,1121523314164433063),(1712,1117005969499996217),(1714,539769061058762446553242501160),(1715,132506721951920),(1716,13208386727914703872047),(1718,927843781712404495),(1720,837755302261776400),(1721,981883686357368922),(1723,113259563843727),(1724,100953349646079257618071566),(1727,131951865110621),(1729,53332488609809),(1732,136355549462585),(1733,1085481873164558512),(1739,96723216136065094663987232),(1740,12415631392),(1741,131955220144143),(1742,7748434236364347834515),(1743,119859250954267),(1746,8486331036854822174870),(1749,66498484090639526938230929),(1750,1040455771018895529),(1752,74962256293718160435437736),(1758,9187302805306506182800),(1759,828762947891314822),(1761,1121528813870391504),(1762,14698340499),(1765,32989308641306),(1768,1950190589710819342),(1780,126454307012669),(1782,1859771),(1786,8486484114704213336096),(1789,1085481321462112365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58e11782570b89 0x1ef20b3c1210fbd 0x5f20c4c7d90bda 0x3fc428823700f6) (w 0x198435a88550202 0x9cc401418f838e 0x2fbc2cc85cb0332 0x1b0210cc29719d6)) (q (w 0xce40c7421d8b96 0xe344a0418f841e 0x2bc3ef8309026a 0x9c40c787c30bda) (w 0x19c44e88163036e 0x264c107866f0db2 0x1c4c2b486550e7e 0x212c1c5876b0efe))) (q (q (w 0x1d444888071132 0x173c349416382ba 0xb1437586b90c9e 0x9a419983410bda) (w 0x32120dbc7e91082 0x130c29185cd160a 0x264c4ad862b072e 0x24642fa80d3036e)) (q (w 0x1d8c3b6875913a2 0x1dec39f87030db2 0x1fa44228baf0e26 0x25cc08441b78c16) (w 0x1f143e78785027e 0x2a940be80c90312 0x1d4057821f128e 0x11bc3bf87050cde)))) (q (q (q (w 0x15741d6849f091a 0x145432785cb0162 0x1db414b83330686 0x1c4c3b589930ede) (w 0x58c0db838b0c16 0x233a057c07502ba 0x15a438183f1098a 0x193c2198257112a)) (q (w 0x1db439d820f0676 0x1dac4c9876f0ec6 0xe2c30587130ef6 0x1d4057889d108e) (w 0x2c60808456815f 0x262c06582bb0df1 0x78c47e415d8d8a 0x626137804682c7))) (q (q (w 0x2d6a0dbc38b03a5 0x7940c2821f85de 0x20f438987290896 0x2d40a4821e83cb) (w 0x367c0f28221022e 0x147c0fb41499096 0x103c5ef819f0a0a 0x5f400a87310112)) (q (w 0x796362877f0cde 0x211c0fbc70f0941 0x45c41f89df0a02 0x3f403c81e51076) (w 0x19bc0a486c502fa 0x1fa4425883d0efe 0x2d6a08bc0af00ea 0x11a0a4cd9f0bda))))) (q (q (q (q (w 0x3640598013021a 0x1ed40898149016a 0x264c195833b0686 0x21dc3f9886d0ed6) (w 0xe2c0a1813f0276 0x1d408b838b03a6 0x123424481f68167 0xcd46238312821b)) (q (w 0x19940b18660822f 0x4f408b81070cae 0x146c01841178282 0x69428081728293) (w 0x5943d78149107e 0x1b140f280fd0206 0x21d43758397022e 0x20f441189051232))) (q (q (w 0x21043f4884b108a 0x1c4c36c877b1242 0x1d605780b300ea 0x58e6a381431b2d) (w 0x5404884c91051 0x91c0dc80cb008a 0x262c295817d1b96 0x46c0b186250d8a)) (q (w 0x1d41c58b2502c2 0x1c4c36c877f0cde 0x5605784390166 0x18a41e18b470335) (w 0x1c4c36c8919010e 0x15dc2ba864e808b 0x251c067866680eb 0xab45f740918cd6)))) (q (q (q (w 0x2ce0af817c815f 0x5208dc51514fd 0x168c25140158012 0x58e195863a82bf) (w 0x57c5178297160e 0x1d6a0afc0150b46 0x59656783a105be 0x4c40ab80b702dd)) (q (w 0x136c36289c5021e 0x244453a80fd05fe 0x1dfc33786ed09ca 0x59400a828f0ada) (w 0x10b205bc01502be 0x1ea2087c0150efa 0x1bfc39789b90426 0x11c36c86e10d06))) (q (q (w 0x17fc14b80210766 0x43c23789110656 0x18d2087c015016e 0xa5c3ad84f105ba) (w 0x168c5678a2f0742 0x57e0878015016e 0x43c0af856b0ad9 0x1a9205bc015016e)) (q (w 0x20ca087c6b10222 0x2ee5ad88470176 0x21920afc8c71079 0x4b64398847025a) (w 0x4b20b2c08d0369 0x2de05b887f016e 0x113c0b7c59b14c1 0x102a0b9c8c7128e)))))) (q (q (q (q (q (w 0x1c241f584c10026 0x5dc53084e70e3e 0x1a1409e817301fa 0x19bc398847507ba) (w 0x20ec28d877f118e 0xb32009c8410fd2 0xe2c0ec41738696 0x66e00a80130286)) (q (w 0x69630285fb0ce9 0x6d669b8b190915 0x17ec2e587c70bc9 0x11c423a84030f1e) (w 0x28f46c1876d08de 0x20ec28d8713118e 0x32220ecc6211082 0x6d20fbcd3709fa))) (q (q (w 0x6d62fd81f7055a 0x6d4023808f0f55 0x7de28d81430bfa 0x87e69b84fd18d9) (w 0x8cc3018aa31001 0xe2c0fb821f008e 0x9120fbc5fb0a36 0x11bc66b855701fa)) (q (w 0xe2c28d84e303ee 0x2dc0cd81d90286 0x4ec0f041d9802a 0x11e40da41f7827e) (w 0x15b40da421f88de 0xf9c59441b58f2a 0x4c40ab8d9e8443 0x1b645a28d6482af)))) (q (q (q (w 0x1a0c1ea84ed0856 0x1d4c5578b8b0bfa 0xa8407c815702fa 0x2140d88221053e) (w 0x1ed410f81b5014a 0x542fd883d0c02 0x44c6a78da481f3 0x1fcc195823f0f6a)) (q (w 0x13ec053415790da 0x32c09f81e90212 0x22f44f8817d1346 0x2c9448586d90d06) (w 0x62c399811f02ae 0x8cc354829b0532 0x17bc07c8047011e 0x21c4184818509c6))) (q (q (w 0xe2c42d886d0fe6 0x5405b8499107a 0x50c0a440a783b2 0x21cc053884701f3) (w 0x6dc41f40a7814e 0x1792053c0a7016a 0x4c41e410980ae 0x12a45d64013802a)) (q (w 0x15a45c385f90c12 0x66c4388829057e 0x543bd87590026 0x211c07c88728027) (w 0x4e05380b70026 0x1c4451e8cc11445 0x67c1da81650006 0x208c3bf840f0cde))))) (q (q (q (q (w 0x3e405bc7e91076 0x4941258d7281f3 0xcbc196802d1a9e 0x2c943da832b048e) (w 0x1b643f9838b0096 0x1dfc33781650e26 0x3e441e882910b6 0x54009812d0097)) (q (w 0xdac5924013814e 0x16cc36c80890cae 0x20ac389865513fe 0x21e442e886b016a) (w 0x29c009883f0fee 0x29d438b84e48027 0x1bcc31d831d0113 0x29e2d1853716fa))) (q (q (w 0x211c21c80b5802a 0xcac48840f98026 0x1f6a096cb25024b 0x55e5c9813f8166) (w 0x244c289807900bd 0x1f6c14b814d07a2 0xe2c06b8bf501fa 0x1ffc444870d0c2a)) (q (w 0xaf40fd85a902a2 0x14dc0fd81d71aae 0xf440ab405f802a 0x35e44487ff0a2a) (w 0x1ffc5c98d7f027d 0x282c437413f9112 0x7a0a8c1510186 0x11242ea826b03aa)))) (q (q (q (w 0x16428984b305e2 0xfc031814d017e 0xaf42cb401f800a 0x55e07f824280b3) (w 0x144c02c81dd11ce 0x18043df801f0802 0x4fc0a88041029a 0x1aa414b89db01ae)) (q (w 0x1ffc44480b90716 0x14dc59685810612 0x11c04780150b52 0x4c07c80b500be) (w 0x2814341812e803f 0x1aa40ab829b0532 0x5443df838b0082 0xc243ff88890172))) (q (q (w 0x11c685808f0b02 0x5400f8537121e 0x219405a80f90026 0x7e0098439016a) (w 0x2e8402cc5990331 0x2cbc5fa823d03ba 0x17e0eb82ad0fd6 0x1ebc0ee83b719ed)) (q (w 0x2ebc01b86010c2a 0x2e3c35280fd0536 0x17c0238d6d08e6 0x18846e2828b0f1e) (w 0x1cec32a87e91082 0x17e00a88450ef6 0x1fec3ec897b0165 0x15c1dd40b3910a))))))) (q (q (q (q (q (q (w 0x1e743778b2f055a 0x14243428a608173 0x5a418086aa81af 0x534035851302da) (w 0x14a43ec406b8836 0x6c403540b38166 0x2b1405c8195014a 0x214059406b8dde)) (q (w 0x1ae562806b0172 0x2962b682ad0359 0x2c940c0820f047d 0x1e1c3c185690ed6) (w 0x10c401f80a50f32 0x274412e80790bbe 0x1b64394873f0516 0x35c1f5806b0e26))) (q (q (w 0x371402f81d70c02 0x4c00f8685158a 0x24bc0be403f802a 0x18540ee89a280d7) (w 0x19545c786b101fa 0x371401f8047011e 0xfe009801f00be 0x234a02fc34f0cb1)) (q (w 0x3f430a81dd1602 0x1aca052cdc5128e 0x74c10782a30cb6 0xe2c3b58b250302) (w 0x1c4c36c87ff0ad2 0x294046828b0167 0x225439f89d104e2 0x4c00f803f108e)))) (q (q (q (w 0x1efc0808850814b 0x21ec14d82991112 0x23c2398b8f0222 0x1ac405280470b3a) (w 0x5438986550db2 0xfe00f803f108e 0x2c942b48181031d 0x9c430087b30ed6)) (q (w 0x1c4c36c87ef10be 0x2963bf866f1076 0x2e64d182bb03ed 0x5f414c838b131a) (w 0x1dfc337883b10f6 0x29402386550d62 0x217c431873f13a2 0xaec0f640d7802a))) (q (q (w 0x1dac13a89790a56 0x11c06b808b0716 0x20ec42f8863014a 0x5439f89d10fde) (w 0xd946cc8322814b 0x139425485f9056a 0x19bc4a3817d01fa 0x35e3bd87590efe)) (q (w 0x10e400f803f0149 0x2d443f401f8026 0x18043db403f803e 0x1fdc41f8271031e) (w 0x2e467840b590f2 0x60405a80471932 0x2c941078d2502ba 0x21e43fb838b0ed6))))) (q (q (q (q (w 0x19bc41f87130db2 0x195433886b10efe 0xfc39f89d110fa 0x4c21c8015003e) (w 0x31e404886c4803f 0x224237832b01fa 0x12bc517891105be 0x20ec3f4828b0f1e)) (q (w 0xfe00a84f91046 0xcac304821d17ad 0x244453a80210716 0x1c4c36c812c8123) (w 0xfe01f8015016b 0x1c8a05cc75f1345 0x78c62186a1049a 0x200c2e181990826))) (q (q (w 0x19d42e5859905c2 0x34dc1dd8b190bce 0x15b44208271055a 0xa6c41c846481f3) (w 0x79c2d2882f171e 0x2ebc07c80471ada 0x20ec411828b0f1e 0x1cec31087e9108a)) (q (w 0x1ad207ccac50ef6 0x82c58c8b4905c2 0x2f042a9876b0302 0x20b43f283c50f1a) (w 0x9c43bd873b1062 0x4be19686b4825b 0x2c942b48181041e 0x1e743cc87870ed6)))) (q (q (q (w 0x4ba09fc7130db2 0x25e403a820f049a 0x6ec1c5876b164a 0x4fc15683bb0b96) (w 0x1db436c812d057e 0x28aa096c2710e26 0x1c42d788d70052 0xa63e5855309ce)) (q (w 0x1c615f823312f1 0x3f405c856d0052 0x2e3c0478297026a 0x4b4023882f08e6) (w 0x3e432a86b10516 0xa63428ac5032a 0xafc5928ac90be9 0xa443188270ad2))) (q (q (w 0x1c4c36c868501f2 0x1cfc4e8877b0eb2 0x7c0098015007e 0x1a3c35f83468053) (w 0x2e644482b6807f 0x3e600f80291065 0x942096c029108d 0xcbc196824d0276)) (q (w 0x2c944bc89ad0402 0x1ffc44480b90716 0x195433887130db2 0xafc3bf866f02ca) (w 0xa407c812d0173 0x211a07cc02910ca 0x2e643288330172 0x7d2009c4390025)))))) (q (q (q (q (q (w 0x4b627284e70966 0x1912097c5510c6d 0x524438413b8a6e 0x53621c8d46827f) (w 0x1f6248809b00f9 0x26e15d838f1319 0xf620a8c3f307b1 0x55e08381050a72)) (q (w 0x20f20aec2e30cc9 0xc5205bc439016e 0x79c045831702ba 0x1b240bd817f0086) (w 0x1cdc2f040438d1a 0x1f2c09a847282bb 0x292c6b84169904e 0x1dfc33786c51722))) (q (q (w 0x62e25d840482f7 0x1c542ae85ad1469 0x70c0e4418f891a 0x6b60f880468337) (w 0x11a0d8c1f9008d 0x7f4023409f813e 0x6de1468046836b 0x11a0ddc293008d)) (q (w 0xa5402341c38556 0x76612080468393 0x11a0f1c1fb008d 0xa1c02341ed8512) (w 0x27604e804683e3 0x11a0fac285008d 0x7cc02340938126 0x7de154804683e7)))) (q (q (q (w 0x11a0fcc283008d 0x9c410141fb92e2 0x8064e3804683fb 0x11a101c9c9008d) (w 0x2d7c023421d8eae 0x88655e8046843f 0x11a115cab7008d 0x9c459c422f8916)) (q (w 0x9065a58046847b 0x11a121cbcd008d 0x243c023424592ae 0x95e63180468493) (w 0x11a12dcdb1008d 0x10c4023425d9a22 0x99e138849284bf 0x11a134cbe5008d))) (q (q (w 0x24ac023426f87d2 0x9f6519804684e7 0x1272141ca25008d 0x15f4023428584e2) (w 0xa262c98046850f 0x11a146c93d008d 0x9c02341af835e 0xa4e6148046804f)) (q (w 0x11a14ac639008d 0x19ec023429f98c2 0xa8e65980468543 0x11a152cb53008d) (w 0x85402342a98e36 0xaae13889e6842b 0x11a156c443008d 0x25c02342b187c6))))) (q (q (q (q (w 0xbe0178046812f 0x11a159c8ad008d 0x31402340218042 0xade2ad8046818b) (w 0x11a15ec857008d 0x16c023425584aa 0x186030804680b7 0x11a07ac27101e9)) (q (w 0x1f402340238046 0x46608c804680fb 0x11a118c231008d 0x30c4023405f80be) (w 0x75e0eb804684e3 0x11a048c091008d 0x16b40ca4047815e 0x15dc2b885f4815f))) (q (q (w 0x17dc2cc895c8587 0x13941e984a90b0e 0x1b2418b80fd09ce 0xb363bd873b0caa) (w 0x158c2af84530a19 0x18c4269861685ab 0x26ac43942d989ca 0xbb6366857a85bb)) (q (w 0x2be09780af0c75 0xd5a03ec16b00f9 0x20fa093c1ab024e 0x2b140ca40298052) (w 0x84c3c742f18d0a 0x1a14351846f093e 0x8451742f59076 0x1caa0afc15f08de)))) (q (q (q (w 0xf9405042ff8a36 0x61c38640a19032 0x2e2050c0250142 0x2ea050c0a10612) (w 0x28600480a10612 0x2d6a05cc5691129 0xe2c59282470872 0x1c4c36c88470142)) (q (w 0xa6447040a18012 0xa5c2ff40bb845a 0x1ec02a4187960e 0x19aa02ac6550d1a) (w 0x7ac11b86570582 0x71c330874719be 0xebc1ca83971536 0x1dec39d87130db2))) (q (q (w 0x7ae56385f480f7 0x3aa123c77b0eb2 0xc2c0bf8cdf002e 0xcac12382c1061a) (w 0x1e3c687805500f6 0x1b64184802900fa 0x1cec32a868d0e26 0x28400a86210ef6)) (q (w 0x21145d788410fd2 0x192c3d885e48053 0x9c11488030b96 0xebc58382971802) (w 0x3ae38987290db2 0xa5c1148c01004d 0xafc180c76b12f2 0x5405083090052)))))))) (q (q (q (q (q (q (q (w 0x2c1c1ca85668053 0x1cec38986d9075e 0xcbc67c43038ef6 0x2ec181832d064b) (w 0x21045d7884503ce 0x1cec32a86b10fd2 0x188401480710ef6 0x2b1c3274029802a)) (q (w 0xa60048028866b 0x1e3c687805500f5 0xebc37580ab034e 0x1fa438986d90142) (w 0xcee00a86211082 0xc66cf8cef0061 0x1ebc2f6818f107a 0x2ebc422833b0662))) (q (q (w 0xcf60508029002a 0x1d940bd830d048d 0xcf441d8a9d107a 0xcc43d785ed0f9a) (w 0xa400a833b0656 0x2ebc3bf87310142 0xc0400a4029908a 0xa415f80a10612)) (q (w 0x1c4014417b8012 0x522014c00902f6 0x10e40e3883d09ee 0x19ac18881070412) (w 0x21043f486550d92 0xe5c1ca8b070052 0x1c638986d9075e 0x343c03f81050cc5)))) (q (q (q (w 0x2da0bdc7130db2 0x1c40bd878f00fa 0xc241d78395072e 0x1fa438986d90052) (w 0x2b5a038c0a11082 0x13c431b417b8072 0x10dc054817b0cea 0x20fc038832b025e)) (q (w 0x1c600a80a10052 0x5403884390095 0x20fc01480a10612 0x2a408480268097) (w 0x117c03f878e80e3 0x1bac05585ed034e 0x1b6401480a1075e 0x46c208407f8e26))) (q (q (w 0x17b431b812f0dd6 0x1fc19583310f5e 0x1c4c3b68029002a 0x12e025807f8142) (w 0x1ebc3ae802d0901 0x3f405b81031a42 0x5441280430f1e 0x195401480a10612)) (q (w 0x12c42288410fd2 0xcd2016c07f107e 0x2bc24185e50b96 0x4c19587130eda) (w 0x1dac14b80290142 0x1c4c36c8b250716 0x1042021c015005a 0xcac057812f087a))))) (q (q (q (q (w 0x543b58b25052e 0x1c4c36c80290086 0xa600480a1005a 0x370a016ca9b05cd) (w 0x4b2021c56b040e 0xc5414b80fd085e 0x77432a86c9160e 0xa4050853716fa)) (q (w 0x20fc0af8125002a 0x12e01480150142 0x12a03fc41708d1 0x5401480a1016a) (w 0x61c050404b8012 0x58c055c0150052 0x28401480150b46 0x3092025c0090096))) (q (q (w 0x14dc055832b0a82 0xa4050804b04ce 0x12e00480150612 0xb7c29781230111) (w 0x842d18911090e 0x14dc14782670abe 0xa402580150612 0xa400a80430142)) (q (w 0x21ca014c04b0142 0x20ca025c0790b66 0x371410e40a18052 0x28420680ab804a) (w 0x371402540af8932 0x2744a380fd128a 0x211c20680af00f2 0xadc14a404b8142)))) (q (q (q (w 0x2c542df82ea815f 0x21cc5ad851b0132 0x2bc14b884710fe 0x10e42fd85ef043a) (w 0x28400a804b081a 0x2642f782308133 0x12e004804b0142 0x26630389770c2d)) (q (w 0x2ae0c480ab0931 0x2ac04e80c30931 0x1d82055c0a10312 0x1da40ac81951586) (w 0x17bc33b8053043a 0x5405080ab0312 0x283c52f404b8096 0x1fd43f581c1037a))) (q (q (w 0x1e421c81890bde 0x2ac02580b5813a 0x12e3eb80090142 0x173420a82bb0d21) (w 0x60440185c906da 0x2ac11480268157 0x83c14b81431802 0x2744594838b0c4a)) (q (w 0x15436c83c50ce2 0x2f0438986550e7e 0x20c441687e51046 0x1892013c0150052) (w 0x1f43c68027029a 0xa4411804b0896 0x2cfc0ca40278fae 0x25dc0ca40ab8d0a)))))) (q (q (q (q (q (w 0x9410e80b78d0a 0x62402580150932 0x120c03f411b804e 0x1fe02584990236) (w 0x6240de87490c29 0x1e40138499004a 0x5ec0b9800e8237 0x46c05b83cb0906)) (q (w 0x12c00a805f00fe 0xe4057405f804e 0x12e025825f001a 0x12c05a85ef0439) (w 0x17c00a840d0bf6 0x2fba013c009004e 0x20343c6876b052e 0x20b43f288030b96))) (q (q (w 0xdc2025c8310592 0x20a46a3851b05da 0x208c02584390716 0x9c63d80150592) (w 0x14dc133404b8052 0x10e417f882880bf 0x208c013804b00be 0x12e00a80290592)) (q (w 0x21c07f833904a1 0x242414c829b0116 0x31ec584806b0fe2 0x22c43c68d390f5a) (w 0xdf43e58389026a 0xb24050804b1056 0xa441187e5105a 0x37143f5404b804e)))) (q (q (q (w 0x12c20680c280bf 0xb74423407f804a 0x1fe004807f004e 0x94025840d00bd) (w 0x2be24180b680bf 0x2bc008cb790021 0x37ea057c40d0922 0x443b58803052e)) (q (w 0x8cc38986d90dde 0x179414b887a8023 0x200c4fa85cb00f2 0x8cc3bd873b0ad2) (w 0x18a4153865a816b 0x2d1c42789f91b96 0x221404d876b0716 0x4406380b50ff6))) (q (q (w 0x1b6402f8233015e 0x1fc025840d0e26 0x460128027002a 0xb5c261860f13ed) (w 0xfd4214847f0e16 0x20344638a3d0a36 0x210441f8baf107a 0x2744013844b0fd2)) (q (w 0xa5c6fd8794804b 0x1dac4d58b791006 0x1b6401282331bea 0x4403f873f0e26) (w 0x1e40874011804e 0x32344b1829708d2 0x1954406878f0922 0x9601387e91082))))) (q (q (q (q (w 0xc6a008c7d70021 0x154431b80e1096a 0x18043fc405f84f2 0x2b5c03682cf0a7a) (w 0x28fc234804d034a 0xf2c24180670832 0x10342f787eb00be 0x5400884390bf6)) (q (w 0x1aa2026c04b00fe 0x2b5c3ca82970106 0x1fd46b9823300ce 0x11a2033c4830796) (w 0x2c5403c82971b16 0xe2c241823300d6 0x50c302806680d7 0x17bc02f838b00d6))) (q (q (w 0x103421c85fb009a 0x1fc01380150096 0x258c23440118022 0x463eb8010809b) (w 0x19e24686850e29 0x184c10c89590f99 0x9440685ad0f1e 0x443f48841108a)) (q (w 0x1ae013801500fe 0x1dac5bc82190f29 0x1c4c36c8df51356 0x5403f801100ce) (w 0x1ae3eb806b004e 0x16b43c786130061 0x21043f48025101a 0x4400a818f107a)))) (q (q (q (w 0x1b3a012c07f004e 0x1bac6cf84a1052e 0x14c0748a8f087a 0x63c012855d00be) (w 0x123400a80270096 0x1f5c035807f0022 0x3e441540118012 0x4a012c0110052)) (q (w 0x7c01240138022 0xc9a009c0130022 0x214059401f8556 0x219442380d7011a) (w 0x444b0874d112a 0x9601488330172 0x6141dc40278872 0x2db45d840318cee))) (q (q (w 0x2d6c43988650062 0x940088013002a 0x21ec4234025804e 0x4c09089db1712) (w 0x940d98011004a 0x2c1c1958cae804b 0x46413882970ab2 0x9405081e30022)) (q (w 0x2d6c5c984390242 0x284009802502b6 0x9e4fe8b06804b 0x366c0d981211ba1) (w 0x4c01280110caa 0x152c5a340258012 0xb8c3bc86b48063 0x262c346824d041e))))))) (q (q (q (q (q (q (w 0x195406089930e46 0x209c3e581350712 0xa441187e5105a 0x17b4300804b8022) (w 0x14e00a8013004a 0x17e1a88d4f003d 0xd443028113003d 0xa40b48822803f)) (q (w 0x7c01285ed0022 0x9400a80530026 0xa41be804a803f 0x294177404b8026) (w 0x4441d83bf0a2a 0x1c4c3b686d9004a 0x1ae2d6862680a7 0x442ae86a3083e))) (q (q (w 0x3f4356406d804a 0x25dc0eb878f0a3a 0x1cdc31182130966 0x484036846f040e) (w 0x195434680250022 0xbd203fc9611236 0x4c00a80250022 0x5ac5378cc8810b)) (q (w 0x443dd81ab05e2 0x74a04dc015004a 0x21404d8d9f0dd6 0x258448d86550d1a) (w 0x12c00f805300fe 0x572025c0150026 0x94008804b0872 0x1ac351404b8026)))) (q (q (q (w 0x4425982070822 0x33ec6ac406b804a 0x440148823104e 0x261c237806c80ff) (w 0x1fc029808f0c92 0xf4c3bf866f003e 0x440e780fd09ce 0x7e00a80130096)) (q (w 0x139400f806b0971 0x12c00a81cf01fa 0x92200fc0130022 0x244411404b8a6e) (w 0x168c02580250052 0x3ec3c94029804a 0x3f41e989a102fe 0x2fe419584e509c2))) (q (q (w 0x2444376846f093e 0xa4008828f0aba 0x9400a801f0026 0x7c00a80130086) (w 0x24c2008c009004a 0xd84008401381b2 0x7e08e8010802b 0x42012c6410021)) (q (w 0xb4400840298596 0x12e1cd80108087 0x42029c1530021 0x52c008406b86f2) (w 0x1fe1bf801080db 0x42042c1470021 0x5416240918702 0x28600a82388137))))) (q (q (q (q (w 0x42052c0150289 0xec00840af86ee 0x2ce0ec80108077 0x4205ac37b0021) (w 0xdd400840c185a6 0x35e1ce80108187 0x42070c015124d 0x5428b40f983f6)) (q (w 0x3fe5df801081f7 0x2bda08ccb9f0021 0x1254008411b802a 0x48e6278010823b) (w 0x42092c0150d41 0x95c008412f9bda 0x50e00a865e826b 0x420a2cc5d0021))) (q (q (w 0x117400841479156 0x53614480108297 0x420a9c1af0021 0x1a4008415b9a66) (w 0x576150801080d3 0x420afc2a30021 0x544294163855a 0x126024801082d3)) (q (w 0x420c0c2b10021 0xbc0084097812e 0x6161598010805f 0x42062c0c50021) (w 0x68400841879472 0x4e600a81388023 0xa1a00ac015022d 0x2f042fc41178406)))) (q (q (q (w 0x62608280cb019a 0x56a0c7c07902f9 0x13fa0d0c34f035a 0x264a0d2c18502e6) (w 0x31142f941af8d16 0x15a444c41b39782 0x4e00987268383 0x73e39c8b630375)) (q (w 0x9ea0e9c8751065 0xae431584eb0852 0x193432180b9118e 0x21cc419863d1b12) (w 0x1c4c3b187ff112a 0x1dec3ac89610e9a 0x227432a86e303a6 0x75e004887f004a))) (q (q (w 0x7a0ecc3e50d85 0x53c41341d783ae 0x21920fdc8311052 0x80e44a8873029e) (w 0x55c104c7410419 0xf4c104420d8cae 0x1e400b86c30786 0x28f41fa820d128e)) (q (w 0x225441980b9118e 0x4f40a087ff1112 0x23440b1844b0c42 0x21cc0a4887312c2) (w 0x5e00f81d7004a 0x4e20ebc19f0271 0x50405c886502ca 0x19543468149027a)))))) (q (q (q (q (q (w 0x20cc43989610e9a 0x240128017003e 0x4c40a4401790fe 0xfc42f586728413) (w 0x182c40982e91536 0x1e5446c88750ad2 0x21dc3f9886d10e2 0x1c4c3b186550dc6)) (q (w 0x2dca106c96111a2 0xa5c107cba10b32 0x492109c33311b2 0x1d8c10941258b9e) (w 0x1b5a109c0c50e26 0x70411488c716f6 0x8341098097005e 0x9f45d0420d80fa))) (q (q (w 0x83400b4219818a 0x204c334420d804a 0x13ac1c886e31232 0x11ec32a85cf09de) (w 0x1e3426b8a3d118e 0x1f9441688371052 0x9400b807d041a 0xf4c0c8420d803e)) (q (w 0xc2c18688d3128e 0x15a4075832b048e 0x260a0c8c16310e2 0x1972118c5770aea) (w 0x108c51184270956 0x270c0f542338812 0x624083830d0282 0x11a403c894702fa)))) (q (q (q (w 0xcac19782310466 0x1c8c58383a3072e 0x11bc1fa8071052e 0x28f428d88c71246) (w 0x1a34371862102c6 0x1d64389876d0caa 0x83401281910ef6 0x2a6c01f4141802e)) (q (w 0x1c414b8723072e 0x11ec105892308de 0x3ac51e851b118e 0x20c44148bc10f1a) (w 0x23440a087e5105a 0x1c4c4b086e30eda 0x1884012807d0caa 0xfe00f8017041a))) (q (q (w 0x236414b820f003d 0x20ac06288830d16 0x13da0a0c7130ec6 0x1b144a387450032) (w 0xc2c1868cdf0b12 0x15403d832b048e 0x504310801f1a4a 0x258437188d11a1e)) (q (w 0x1fdc43587970caa 0xfc415887d10f2 0x23e400b807d004a 0x2a6a00cc01700fa) (w 0x21d42b4810b0e5a 0x21dc3f9886d10e2 0x1954371882910b6 0x258446887130e52))))) (q (q (q (q (w 0xed42568138807f 0x21a40e0880502ca 0x195434682131a12 0x15601f89610e9a) (w 0x150c12786a70141 0x31140fd83b50216 0x1544168837104e 0x1ca432a868d007e)) (q (w 0x5c4b0874d0e26 0xfe00f8019004a 0x53c1ca801503c9 0x5941da825301f6) (w 0x1a34364874d11b2 0x19544b0868b033e 0x217444181af18ea 0x21f443c87f710d6))) (q (q (w 0x64012803f1056 0x202c30c8d72802b 0xcac3428d4f0c6e 0x31400f887101d6) (w 0x1a14260880a807f 0x217c00f86210cba 0x3ac1fa84290662 0x218c2b48a3d118e)) (q (w 0x7c01f89610e9a 0xe44255880480ab 0x11d40ce813d04c2 0x59428d88c70462) (w 0x15461b83b514f2 0x1c4c39486550d1a 0xfc00f89610e9a 0x170c491812480ab)))) (q (q (q (w 0x103c1da851b0416 0x2f0441381fb01d6 0xfc02a882d1062 0x1db432a868d0dc6) (w 0x25843a688d10e26 0x31d40eb403f803e 0x217469283b502ca 0x1d3401f882b10d6)) (q (w 0x7c32a89610d1a 0x6400b8025002a 0x36401740158012 0xf4c1324017881a) (w 0x226403586c304e6 0x36403280b3012e 0x321200bc40d002e 0x1ae41a485210b9a))) (q (q (w 0xfc425584ad0136 0x182c48c87030bea 0x1d8c32a86e30612 0x1d644b088d10e26) (w 0x21ac43c887d0ef6 0x5c44180091a4a 0x47200bc015004a 0x1411581cf0386)) (q (w 0x6606c80058092 0x21a40a782290301 0x25843a6889910ee 0x5401285bb0032) (w 0xf5c6344019802e 0x67c1da8139011a 0x349463a885d0012 0x1d3400c887d10d6))))))))) (q (q (q (q (q (q (q (q (w 0x5c32a89610d1a 0x287200bc01f004a 0x5ac0c9804700ae 0x25dc0bd800e8033) (w 0x5ea01fc1a102e6 0x2702023c3cb0906 0x194c1a580ab0906 0x2740d081c900ba)) (q (w 0x13fa02ac1850093 0x68401d81ed14da 0x134569846a80bb 0x103402a87f480f7) (w 0x2dc0238d72811b 0x2360d0808d02e6 0x251c07e803f1289 0x286206809d00f2))) (q (q (w 0x1bba075c56900f5 0x3ac01f81850092 0x258446888110142 0x2360a9808d081a) (w 0x7740f880591acd 0x3f409883290122 0x1954346894702fa 0x24046405980f2)) (q (w 0x2360128015002e 0x15620680551261 0x5cc05b80471901 0x2340a981a100aa) (w 0x612023c015002e 0x52008c03b0022 0x10f4224405582a6 0x3c24b85d100e6)))) (q (q (q (w 0x10943fa8173016e 0xa2c3ca816b02be 0x1ce00281a110b6 0x48c02c831d0045) (w 0x29840088069068a 0x4dc3e7803f09ce 0x231c0a4846f0262 0x1434283eb10c6)) (q (w 0x11b409c403f80e6 0x5ba02cc40f0ad2 0x1a14039803f081e 0x5400b802500aa) (w 0xed402c4015808e 0x258433787050e9a 0x31d442e877f033e 0x2400a887d10d6))) (q (q (w 0x5600f8025008e 0x5e04f83e504b1 0x19bc0bf8a0d1ab1 0x119c234403f8efe) (w 0x11e25b81590ed2 0x1560c2818d0029 0x42200bc025002e 0x5c246810d03ea)) (q (w 0x117c3e54017802a 0x306410d81ba80b3 0x3bc28c40699742 0xcac1c18043060e) (w 0x1c8c27f8c9501da 0xa5c0e187210766 0x1c4c36c80b30076 0x127c1c98cc880e7))))) (q (q (q (q (w 0x306403485b11aee 0x15403980151742 0x15600b803b030a 0x25843a682290405) (w 0x5fc01f8058811b 0x341201fc77f0cde 0x1c841d985ed12b2 0x2d7202cc7130db2)) (q (w 0x16414b80690486 0xec00b8055011a 0x193200bc015004a 0xe0c0488055856a) (w 0x1c4c36c818103a6 0x16600b877b0eb2 0x1a61e68a3513b1 0x1144506408d891a))) (q (q (w 0x2364414837d0f96 0xa5c0b581c3011a 0x5c0c080590432 0xec200bc025002a) (w 0x1661be87cb0732 0x2360b0845f0cd5 0x209a00bc017003d 0x20a41be87cb153a)) (q (w 0x2de03f80168143 0x1cd204fc09f1311 0x5545b240e381c6 0xaa077c1210936) (w 0x63c015c16303b2 0x5c098877f0cde 0x236207dc025016e 0x1e40778459058e)))) (q (q (q (w 0x1b140be80fd08be 0x5c09880150142 0x1dfc398866f016e 0x552077c02501f6) (w 0x70c22f82050bda 0x9040e48a1d08a2 0x54362817d00f2 0x3bc3bf866f0262)) (q (w 0x5c05b802501f6 0x16657e8058802f 0x2de0c18ce70f35 0x5d200bc009002d) (w 0x251c03c84510ac2 0x6aa077c6550d92 0x6146ce848f150e 0x18fc1e584d30aba))) (q (q (w 0x185c286861909b6 0x2bc30382d50c62 0x940b1803b016a 0xb6207dc015002e) (w 0x1e44a3860701fa 0x9400b80fb0056 0x111c269863081f7 0x1552084c5910c46)) (q (w 0x15741e3862707fa 0x3ec084c1090d46 0x3ee0128017002a 0x38c2ae80330055) (w 0x181c318850d00fe 0x5c00a80fb0212 0x11c6ce4033804a 0x13fc0c280b501da)))))) (q (q (q (q (q (w 0xbec09540e383ea 0x37c00780db0122 0x1d2427284d1097e 0x54071802b00f2) (w 0x142c61784e48057 0x3a401e80710056 0x15742b1809f024e 0x58c06280250c0e)) (q (w 0x5424680a900fa 0x73a015c033002e 0x177413e82830166 0x127c26986331426) (w 0x1a143518a611016 0x5401280330056 0x5e004801f002e 0x8bc07c81ad1b7d))) (q (q (w 0x264c391832b052e 0x10341c1804b01ae 0x11c07880e68057 0x181c0d681ed06be) (w 0x7c1398145022a 0x61405980150a9a 0x9405a8017081a 0xa5c0b883b28067)) (q (w 0xbc048818701f2 0x153c015854d0066 0x1954371840d002a 0xbf427f402b802e) (w 0x51402381ad01ce 0x1b145ff80fd04e6 0x21cc506813700f2 0xec05980b5030a)))) (q (q (q (w 0x1f6c012840d002a 0x1132015c0170056 0x264c1958343186a 0x6fa019c0910706) (w 0xc7c08b80610832 0x61c15280f9013a 0x153c01980290182 0xbc00b840d002a)) (q (w 0x1184011402b8056 0x186427284e1063a 0x185c39a855d0c76 0x181c318850d0b6a) (w 0x540d0801f0132 0x2400b802b004a 0x9cc0f6810c8057 0x10340598187002a))) (q (q (w 0x974034402f802e 0x123400b8025005e 0xec0d2402f802a 0xce00b81a1081a) (w 0x158c07481871b79 0x123420686070092 0x5403380330032 0xac0178017003e)) (q (w 0xae0a980168033 0xca419580fd04a9 0xc7c356402f8642 0x7e460c40338362) (w 0x195201ec03b035a 0x140c3402f805e 0x2dc059803d005e 0x1600b80150056))))) (q (q (q (q (w 0xe0c391829717d9 0x304019815c805f 0x974012802f0122 0x7c05b8019000a) (w 0x1600b80150056 0x17941838619040d 0x56c19181f901aa 0x15c05a80af0696)) (q (w 0x5401d801109fe 0x532008c0170342 0x134c0d586330bba 0x2984405855f093e) (w 0x1a1430f858b0d46 0x940d0801f0032 0x440488017002a 0x157200cc02b000a))) (q (q (w 0x17442ec8195170a 0x287431d81cb09aa 0x30c0d8831912a2 0x3040ae82a9023a) (w 0x68400880190052 0x5c00a802b000a 0x461158d2c800b 0x440c2831d0d8d)) (q (w 0x2cc00b822b04e6 0x2872008c00500d6 0x3f403c83231642 0x1dfc33786c502fa) (w 0x1409886550dc6 0x5c008802b016e 0xaa41104015802a 0xac00a80290182)))) (q (q (q (w 0x1600280170022 0x4649c80530ddd 0x5629b86450009 0x9bc0c24017803e) (w 0xa629b80050033 0xed40b282610215 0x1ffc444887310ca 0x943bf872f0cde)) (q (w 0x5c43f8833113a 0xa40c68029018e 0x287200bc01f0012 0x1c8c1998297012e) (w 0x12c32940299326 0xa4652802b81ae 0xe0c10a88330b72 0x1400b8091025e))) (q (q (w 0xeca014c0b5002f 0xbe32a86e31b12 0x25c5d588fd1af1 0xa5c50e815f00f2) (w 0x1b243bf8705005e 0x142dc81dd0caa 0x6a4094402f8a6e 0xc4418b816101fa)) (q (w 0xce0af829700b2 0x156407787a10e39 0xb6c17b802f0066 0x195436482b50336) (w 0x16e45d181dd009e 0x5c06f8537000a 0xbe00a8029004a 0xb6c0e481f71aed))))))) (q (q (q (q (q (q (w 0xbc0e881f3043e 0xa400b8005002a 0x1200ac01f0012 0x70c3c540178fae) (w 0xc1c44080768053 0x17b429a835b1092 0x20aa017c0f10242 0xce0ed882908aa)) (q (w 0x1c4c03987630f4d 0x1413781850076 0x54199860b0a6e 0x1cc59b88c6807b) (w 0x614414882b008f 0x12629b800504de 0xf4441804710ed 0x13fc059802f0092))) (q (q (w 0x2bc012803b0052 0x61400a805708fa 0xbe29b800504de 0x209c4148a110f95) (w 0x21dc50887de808f 0x11c01e804990d2 0xbe0128017005e 0xa427f80430031)) (q (w 0xec00a8005005e 0x72200cc0090a6e 0x12c090800d0146 0x11a006c0d70056) (w 0xe0c019800d03b6 0x3629b800504de 0x3404b8b111439 0x141498383002e)))) (q (q (q (w 0x6400a8091004a 0x39407f84e4801b 0x139c07e85948053 0x32f450e805b00f2) (w 0x1ddc3c6402b8666 0xac41388291056 0x2341be402b832e 0x1ddc441402f8bda)) (q (w 0xac43b88690f46 0x10c0e68197005e 0x30c15a802903aa 0x64012801704de) (w 0x5429b800d000a 0xc440ee81b6802b 0x195446c86c9052e 0x5402380490666))) (q (q (w 0x3401282b5002e 0x3600f80090032 0x1b40cd401580fe 0x1f6a00cc005010a) (w 0x287414b8019069a 0x140be807904de 0x14dc00a800d0262 0x87200cc77f0cde)) (q (w 0x205c110402b8146 0x25d40068015000a 0xbe29b80050032 0x5ac015c26f0055) (w 0x3449c8053026a 0x14dc00280150032 0x30341104033805e 0x1f7a00ac015001a))))) (q (q (q (q (w 0x236443b8869066e 0x1b4015403d808e 0xa5c0b5803d010a 0x14dc0178033002a) (w 0x3409880050032 0x29a2006c01f0012 0x78c12d82251b5a 0x56002800d025e)) (q (w 0x14dc521811d04e5 0x540f1803b0166 0x22e200cc005001a 0xa7c44380fd0656) (w 0x1e414b816b051a 0x6412281b702ba 0x14006801503c6 0x3574273400d803e))) (q (q (w 0x155200ac005001a 0x9a427f8619004a 0x3401d80050a6e 0x5406a83071aba) (w 0x9a427f80af0086 0x3401d80050a6e 0x1bec2c68356802b 0x9a405980150a7e)) (q (w 0x3401d80050a6e 0x356440e87b2802b 0x19bc3828833120e 0x663bf887f128e) (w 0xfc00c402b8242 0xc1405680198056 0x14dc13484ff0c6e 0x1400680250076)))) (q (q (q (w 0x325400c402b80f2 0x1e401280b30056 0xac29f80188057 0x6ec1e980790146) (w 0x9400b80150b2e 0x3429b81850166 0xc4a00ac03b000a 0x17c40e38177065e)) (q (w 0x67428d84f7100a 0x2edc2e78165094e 0x21cc20786d71406 0x20cc3ff888910ca) (w 0x21fc33787050d92 0x634114877f0caa 0x165c1e98017004a 0xb840c2801503f2))) (q (q (w 0x3429b826909fe 0x1200ac03b000a 0x5200cc53704de 0x32a200ac0190012) (w 0x2c440a6401985f6 0x242015c1190706 0x3c06b80298052 0x1429b82150056)) (q (w 0x19cc43f402b802a 0x98c10080930ea2 0x344c083a50396 0x34bc0be402f800a) (w 0xbc007820100f2 0xac014877f0cde 0x540028537042a 0x85a017c025002e)))))) (q (q (q (q (q (w 0x80404980790f42 0x3572019c3a50396 0x6dc1d786fb0656 0xcc005800f04c6) (w 0x1429b82150706 0xa400686550dc6 0x5c0128015005e 0xbcc31b400f8056)) (q (w 0x3c00c809105f2 0x2932007c015001a 0x6f42ef840f174e 0x21403680e1028e) (w 0x16aa00cc131000a 0x5f403c8a1d052e 0x1954371877f0cde 0x5c09885370032))) (q (q (w 0x2dc2007c015001e 0x5e0da81c9025e 0x5400b8009001d 0x882007c01f000a) (w 0xe404480ff01ba 0xaf40a5875b1a36 0x56002801f0a6e 0x540ea80211741)) (q (w 0x14006800f0b46 0x1d6a00ac153001f 0x1740db80150072 0x6840ad834b0046) (w 0x14006800f03c6 0x3600480f7000b 0x3e15c832d0621 0x2e405d83250605)))) (q (q (q (w 0x2344490800f002b 0x230c4b0877b0cda 0x1ffc4448833112a 0x240068621000a) (w 0x5e248846a801b 0xc5200ccd510f79 0x3c46c89f90cae 0x24846b0885f0fde)) (q (w 0x3e043808f0ef6 0x18ac31683f90059 0xccc36c876310ea 0x1cb42b981c68043) (w 0x8b42b48d69046e 0x16940c48107046a 0x234433689470222 0x79c0bc875912c2))) (q (q (w 0x33da011c77b1242 0x41c108823504c2 0x251c49d85a50312 0x79c2c2877b0eb2) (w 0x18aa014c96111a2 0xccc022802b8ae6 0x1d6438987630312 0x8c045860b0ef6)) (q (w 0xccc18a83110372 0x8e0f3877b1242 0x1e4047801710d1 0x1b5401487a307a6) (w 0x224440381c1101a 0x5e4b088d10046 0x182c46c829b0041 0x5c3fd88851132))))) (q (q (q (q (w 0x2ad2011c0050e26 0xb943b7864f0866 0x234a016c0d302d2 0xdc01681e9003a) (w 0x1dfc337894702fa 0x1dec3ac85f50eda 0x1d8c4b088d107e2 0x17ac3b7402d8e26)) (q (w 0x5a4130882b05ca 0x22c0438c07021a 0xfc4069802d00f2 0x2f0441b8c450bea) (w 0x1f9441688310366 0x1d8c46887590046 0x1438989610ef6 0xcac166402f801a))) (q (q (w 0x1dec49081e70622 0x5442c24033800a 0x1ea201cc1e70daa 0xee2378bf90922) (w 0x664a381030031 0x20c4318d210f39 0x15a4014403d811e 0xa64b0866d0222)) (q (w 0x98437b85690071 0x234401981b90582 0x21c047808b12c2 0x143108029000a) (w 0x5b41e888708067 0x2d1c0d1806f09ee 0x1e741c183951bd2 0xcac4068993160e)))) (q (q (q (w 0x1a1427287170c6e 0x3f408381030f7a 0x644a3817d1916 0x1fec002877f0cde) (w 0x108a00cc033110a 0x1c0058c330316 0x338c1368119017e 0x1342f283cb04d6)) (q (w 0x12441578b1908d2 0xf4431879d1916 0x6403c808f0106 0x3401780050066) (w 0x17d408d841c800f 0x20b412581e10c22 0x1dec3ac87130db2 0x1f940f480030d72))) (q (q (w 0x84413085a08007 0x66413f801d07e6 0xe544c9400b91a6 0x18ec195810f168e) (w 0x7a400182371692 0x5f40c480370016 0x20b43f28621128e 0x19b43bf866f0caa)) (q (w 0x20c43bd875912c2 0x124407540039782 0x6603c8c07142a 0x20c44b088d10006) (w 0x34002802f000e 0xfcc0ab40038012 0x1ffc4448014800f 0xb840f380f70c42)))))))) (q (q (q (q (q (w 0x22544b088d10cda 0x3600180051066 0x89a00ac10500a1 0x251c116823503be) (w 0x258433686af04fe 0x3cc3c480aa805f 0xcc43ec83830f7a 0x2c1c4ac87230656)) (q (w 0x1401780830f3a 0xbe44287fb05c2 0x4cc3ec81a30179 0x3f408186570f7a) (w 0x1dfc337894702fa 0x5431440398ff6 0x27e43ce803904ee 0x8c017880d168e))) (q (q (w 0x2484006800305c2 0x22143fd80050ef6 0x23440138d68805f 0x8c002802f12c2) (w 0x306c2c24027801a 0x21c14d82991386 0x75400a80290116 0x24844b088d105c2)) (q (w 0x9c14b81e70ef6 0x3400180230c42 0x78200ac005005e 0x251c11a822d0312) (w 0x258433686af04fe 0x62011c77b0eb2 0x78200cc96111a2 0xb84310800b0532)))) (q (q (q (w 0xb2013c82d0fca 0x9c41b81b3188a 0x5f40118189006e 0x19bc1708019128e) (w 0x1d644b0866d0efe 0x20c441687e50ef6 0x1400680151782 0x82001c0090006)) (q (w 0x1c2c2400d8c16 0x23443ff80b90daa 0x21f2003c1e712c2 0x1f9c69c8011027e) (w 0x218c44a879d0f7a 0x19bc0028bb908e6 0x4c436281030efe 0x4401980168023))) (q (q (w 0x440038003000a 0x11cc362817d010e 0x1dfc33780030262 0x124403d4007800a) (w 0x1e3441380791066 0x20c45dc847302fa 0x1a3439d80071782 0xc09886550ef6)) (q (w 0x9dc46c4003800a 0x1e0478869001e 0x32007c7c904fd 0x36199860b0056) (w 0x50c4fc832d0d0d 0x33b4209840f0cae 0x3c44484e707a6 0x41c08280fd0222))))) (q (q (q (q (w 0x19bc0be86e30e0a 0x195435889470efe 0x146cd8865000a 0x68c1e88daa8023) (w 0x264c34383830fbe 0xa0200ac6550dc6 0xcb418780178446 0x21dc00a812c8033)) (q (w 0x264c1ca8b4709ee 0x22443e187a30032 0x40c08280fd0222 0x19bc0be8131020e) (w 0x3c14d829d0efe 0x1432a86b1128e 0x1604007829b001a 0x4444a387130ec6))) (q (q (w 0x3632a86b1000a 0x21dc433840f0e3d 0x14133800c801f 0x99c003853715c2) (w 0x1429b80030022 0x1429b84f2800f 0xfb2003c003000e 0x1954371882f1232)) (q (w 0x20dc41687e50216 0x14dc133877f0e5e 0x94050400d904e 0x1dfc398800d1056) (w 0x1c00180051066 0x2e3a001c0030fae 0x1e04786550fba 0x42a006ca9b0475)))) (q (q (w 0x56a008c91907da 0x139c1a88d0b0b1a 0x22243d286bf0f7e 0x44c3df401590fe) (w 0x22243d286bf002a 0x21ca00ac87f023e 0x19a4012861119ca 0x1ccc3b980151536)) (w 0xa6443f87ff1112 0xcc0050536 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12214755360),(2,46),(3,824202165739708448),(4,33),(5,411081039993162571876165456130570973200394),(6,58488060295680910285290908407730274329),(7,74961665939319220903469070),(8,58492522485221183173879727639106961440),(9,74961887327287846869483654),(10,8276094703342026189304725724848160),(11,6125535304028431373185034706075654),(12,71783362686657808990771987888036257824),(15,114),(18,219),(22,1349352994639095790724929358418317121048281102),(24,247617327739620395211049787426),(26,515043508537341656271311437958),(27,6576889867),(29,7140004933478492382812997981175823),(34,299611714386699475164378292230),(38,1085495067505451150),(42,13651707639209487917171),(47,75264524637582724007378991),(50,9150620989089882620001),(58,25502195772),(64,157240296472590),(77,1378131176279400466),(82,10404368996933625331722),(83,1121528813870047347),(88,1823976542460633098),(92,131956831314019),(108,1035928528602734689),(122,72540862289556782375501838),(135,15975330754186642194446),(136,166029410197518),(141,168229104672791),(143,1585320400450592800),(144,15100780689),(157,1117024664487059571),(162,12349530259),(173,136901547188390),(179,1117016412377776156),(180,16322417255883433553510406),(190,157232310468622),(191,157232310435854),(195,100617327558790),(224,1117019159479083107),(240,255045873156951779398740230154),(247,10847144912192706764806),(254,1035920284480225327),(260,85218661457952),(261,1612345298024603689),(283,1823976541990764550),(285,1010265461218782099026634604569),(286,9187564044321865908271),(287,58488060295680909584238072413102014489),(322,126456119320623),(328,109406776320047),(353,203417369485362),(385,19940509272580542821514415495455195168),(426,436892599731879950),(475,1841990940970115082),(478,9150670554529072283848),(492,1468216364308684806),(518,13893034119),(569,43433863675930),(595,12323506025000618999822),(628,3689565013364829323278),(635,1824007879146037254),(718,1121528264047124633),(733,1117024664419754081),(763,63779392602162),(771,119860660609139),(788,1823983689890152463),(803,114855996346433979003273276),(810,432),(823,3514655),(830,3318043),(834,136905372541043),(838,3547423),(839,14499591230488700059682),(843,2957639),(845,3186983),(849,1035951623313670344),(850,130869909538296972991266830),(856,3547439),(859,3186995),(866,2147696662),(881,3547457),(883,1117005965138223182),(888,124836680667673518697365536),(895,3383631),(897,63779392733266),(898,3514703),(902,131951194357894),(905,413),(913,4026925088),(914,1666430276203339874),(919,3514721),(925,3449191),(927,416),(940,3449203),(951,66528171753532),(957,420),(959,428),(1003,1892559),(1014,13872496542763148877873),(1030,450385803542265873),(1062,8486326530504804843567),(1129,63228831383590),(1164,175929981050912),(1187,2147663886),(1225,4026990624),(1235,1666398390298755122),(1256,3416427),(1276,14315123789751940145186),(1286,50029926785038),(1314,12987052816778052313120),(1316,108816532386240517144068136),(1357,1842027227269890082),(1384,130872972157180921396854798),(1411,3758489632),(1443,14905419600110645796898),(1466,31738066224962816346284066),(1479,43433863675926),(1536,136905372336297),(1543,1612351895497400358),(1602,66528171884636),(1636,1085497267669303441),(1647,108816532174561988472799270),(1654,1504245711217672239),(1669,136904768413849),(1674,113260167282749),(1682,1035951067315855456),(1687,131956026343451),(1692,123708950913169),(1741,131955220144143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x21cc253801d09ed 0x5439486ff004a 0x5f41ca8a9b168e 0x1b8c34683af02fe) (w 0x21943ff88890032 0x139a00cc0050536 0x8668581130b1a 0x1ccc34680b102fd)) (q (w 0x1efc19c823f168e 0x7fc38680410042 0x64195815b028a 0x222400282990536) (w 0x6643f88650ffe 0xcfc0ad80210f7d 0xec41d98a9b0656 0x1ccc00a86f10db2))) (q (q (w 0x22240028019021e 0x8ea00ac8650ffe 0x1efc3978037076e 0x1dfc1aa894708e6) (w 0x1400a80b90b3a 0x21fc43287ff1112 0x1b8c3978010802b 0x227432a877f09d2)) (q (w 0x366c432887f002a 0x1400188890ffe 0x1a340408ad08023 0x4840128d2e802b) (w 0x8601687028033 0x219407a801908e5 0x4444487ff1b36 0x29c0014011800a)))) (q (q (q (w 0x344c940198022 0x1dfc397811f047e 0x3402f87bc801b 0x2e3c07e888510fa) (w 0x444003829b0532 0x3604786550d62 0xe54181803703c1 0x44414c80c90ad2)) (q (w 0x8e4c986550d62 0x1ee401b810102d1 0x1d642b881c50586 0x2a013c0c90ef6) (w 0xcac01b815b03ba 0xc2401380230ad2 0x11cc5c780c90c42 0x19543588111000e))) (q (q (w 0x3f4006805f011e 0x7bc00b400d971e 0x5e14d89f90d36 0x337c1f9869707b1) (w 0x22c13b88d3181e 0x184439240238ad2 0x2c0ee81e10652 0x5f407e80c9006e)) (q (w 0xa6414d8023128e 0x1ac43bf866f0ad2 0x1dec3ac873b0caa 0x56c3a18a488047) (w 0xe54195820b0d1e 0x18843918b07072e 0x9e011877b0e76 0x218c42f87ef0ad2))))) (q (q (q (q (w 0x36310800d0053 0x1a8c273846f0521 0x145c780fd0d0a 0x188400c800d0052) (w 0x360088003000a 0xc2007c025001d 0x18ac1d3876f00ea 0x1dfc3978a4516ea)) (q (w 0x2464389876d0ec6 0x6630586550dc6 0x33b414085c10be9 0x1adc00e801b0136) (w 0x21e400ec9f9002e 0x3c48c860b0032 0x1dfc38285810612 0x3f43bd87590dc6))) (q (q (w 0x4445c784730192 0x1c04786550d62 0x3e001800d000a 0x6628d85290149) (w 0x21dc3d18a0d02cd 0x1c1400e4029801a 0x4443bd87590efe 0x7604786550d62)) (q (w 0x742b987ed00e9 0xa7401489190c16 0x1b8c3b1876d0192 0x1c4c5c78473000e) (w 0x23c2c083090caa 0xc0078025000a 0x34406789a6800f 0x1b144a3808b008a)))) (q (q (q (w 0x3212007c77b0eb2 0x17d400c82810b7a 0x5c04d80010036 0x1dec3ac81770192) (w 0x27e435b8b470cfa 0x32c06685f68003 0x4314817c802f 0x60078017168e)) (q (w 0x13a400cc08b0089 0x3c00b80010037 0x1b8c358868d1232 0x160418480050caa) (w 0x21a430587ef10be 0x60018007001a 0x172c0d38d150c8d 0xa624f8cc90ac6))) (q (q (w 0x5c01482970035 0x1c4c00787930eda 0x442e8025101a 0x217c3f788690c16) (w 0x340088005000e 0x17d408d89928003 0x8dc30883950d76 0xa6400581e903c2)) (q (w 0x22640e086a5006e 0x4443bd87591122 0x32432a86b1011e 0x1a92003cb8f08e6) (w 0x23c0888885003a 0x11cc06486550d62 0x15a4010400b971e 0x182c32a86b10222)))))) (q (q (q (q (w 0xdc0f481688023 0x15cc2b882c3181e 0x182c48c800b0022 0x11cc08880c9000e) (w 0x1ac4371808f171e 0x1dec3ac873b0caa 0x3c00b8018800f 0x1fbc43486e70022)) (q (w 0x4003886310be 0xc1848005001a 0x9a003c7d70003 0x1ffc44488950172) (w 0x2e310844b000a 0x8dc08080230f79 0xd444c98395168e 0xb0c020815b0656))) (q (q (w 0x300415a818703fa 0x3f40648297109a 0x251c0be8111002a 0x1dfc3378621000a) (w 0x1dec3ac86550d62 0x17942e585c6801b 0xcac583829704ea 0x11a411e840902b6)) (q (w 0x1e4041803b009a 0x1c0058025001a 0x1dfc39f872f13a2 0x4206844b000a) (w 0x4ec000400b8006 0x34e401a400d8016 0x5624781a700c6 0x1b1407e80551099)))) (q (q (q (w 0x1c3404a80151a5e 0x203443f86070f3e 0x1dec3ac82851112 0x942dd80050ffe) (w 0xc000800b001a 0x360018001081a 0x220c43b820900c9 0x5c0b485f4802b)) (q (w 0x2464305800f0116 0x349443e88790022 0x10400a80d90fee 0x195437183090026) (w 0x3e142877b0eb2 0x3c24686070779 0x340028025081a 0xc000800b000e))) (q (w 0x1f0012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h32 h53 h55 h56 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h117 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4010 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,(R u98 Z1837 98),Z2948⟩,⟨⟨Z307,Z4138,Z307,Z307⟩,(R (R Z1155 u31 31) u55 55),Z2039,Z3452⟩,⟨(R u15 Z517 15),(R u82 Z1331 82),(R Z2299 u61 61),Z3682⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1494 u95 95),Z2594,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R (R Z1901 u97 97) u117 117),Z3071⟩,⟨(R Z347 u79 79),(R u32 Z1199 32),Z2058,Z3517⟩,⟨Z594,(R (R Z1389 u95 95) u123 123),(R u62 Z2337 62),Z3739⟩,⟨(R u32 Z797 32),(R (R Z1549 u96 96) u126 126),(R Z2673 u56 56),Z3915⟩⟩,⟨⟨⟨Z194,Z4057,Z194,Z194⟩,Z1063,(R u98 Z1944 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z403,Z1251,Z2117,Z3572⟩,⟨(R u15 Z633 15),(R u32 Z1412 32),(R Z2380 u126 126),Z3793⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1726 34),(R u53 Z2719 53),Z3937⟩⟩,⟨⟨⟨Z244,Z4107,Z244,Z244⟩,(R u82 Z1109 82),Z1991,Z3323⟩,⟨(R u65 Z447 65),Z1288,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3618⟩,⟨Z695,Z1447,(R (R Z2485 u111 111) u128 128),Z3854⟩,⟨Z924,(R u107 Z1781 107),(R (R Z2907 u119 119) u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z971 18),Z1852,Z2965⟩,⟨⟨(R u15 Z315 15),(R Z4145 u56 56),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1167,Z2043,Z3464⟩,⟨(R Z536 u43 43),Z1341,(R u125 Z2308 125),Z3689⟩,⟨(R u32 (R u15 Z780 15) 32),(R u32 Z1503 32),(R (R Z2620 u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z379,Z1214,Z2064,Z3536⟩,⟨(R Z614 u108 108),(R (R Z1393 u95 95) u123 123),(R u62 Z2345 62),Z3758⟩,⟨Z821,(R u32 Z1618 32),Z2681,Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1075 u117 117),Z1955,(R u62 Z3196 62)⟩,⟨(R u1 Z417 1),Z1260,(R u34 Z2128 34),Z3579⟩,⟨Z651,Z1423,(R u63 Z2396 63),Z3803⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),(R (R (R u53 Z2726 53) u55 55) u61 61),Z3943⟩⟩,⟨⟨⟨Z281,Z4112,Z281,Z281⟩,(R u82 Z1119 82),(R (R Z2008 u111 111) u119 119),Z3328⟩,⟨Z471,(R u18 Z1299 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3633⟩,⟨Z719,Z1464,(R u53 Z2499 53),Z3866⟩,⟨Z936,(R u107 Z1792 107),(R Z2911 u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4022,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),Z1867,(R u62 Z2972 62)⟩,⟨⟨Z323,Z4149,Z323,Z323⟩,(R (R Z1179 u95 95) u119 119),Z2047,Z3489⟩,⟨(R u107 Z547 107),(R (R Z1363 u31 31) u59 59),(R u125 Z2321 125),Z3703⟩,⟨(R u15 Z784 15),(R u62 Z1510 62),(R (R Z2641 u119 119) u123 123),Z3904⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,Z1037,(R u34 Z1918 34),Z3112⟩,⟨Z387,Z1227,(R Z2088 u43 43),Z3543⟩,⟨Z618,(R u32 Z1400 32),Z2359,Z3763⟩,⟨(R (R Z828 u79 79) u96 96),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2692,Z3926⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4085,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),Z1965,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u1 Z424 1),Z1267,(R u98 Z2148 98),Z3594⟩,⟨Z663,Z1430,Z2446,Z3823⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2795,Z3951⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,Z1129,Z2013,Z3339⟩,⟨Z491,Z1311,Z2241,Z3641⟩,⟨Z723,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z948,(R u34 Z1801 34),Z2932,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),Z1882,Z3007⟩,⟨⟨Z333,Z4156,Z333,Z333⟩,(R u32 Z1184 32),Z2054,Z3496⟩,⟨(R Z559 u79 79),Z1369,Z2331,Z3726⟩,⟨(R u32 Z791 32),(R u62 (R u32 Z1516 32) 62),Z2647,Z3910⟩⟩,⟨⟨⟨Z185,Z4051,Z185,Z185⟩,Z1044,(R u98 Z1936 98),(R (R Z3121 u108 108) u123 123)⟩,⟨Z398,Z1239,(R u107 Z2102 107),Z3559⟩,⟨Z628,(R u32 Z1406 32),Z2370,Z3786⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),Z2699,Z3932⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),(R Z1983 u55 55),Z3318⟩,⟨(R u65 Z440 65),Z1282,(R u98 Z2161 98),Z3614⟩,⟨(R Z668 u79 79),(R Z1442 u96 96),(R Z2460 u64 64),Z3837⟩,⟨(R u82 Z914 82),(R Z1768 u43 43),Z2897,Z3955⟩⟩,⟨⟨⟨Z300,Z4133,Z300,Z300⟩,Z1141,Z2020,Z3424⟩,⟨(R Z509 u66 66),(R u82 Z1323 82),Z2276,Z3661⟩,⟨(R (R u15 Z745 15) u31 31),Z1490,(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨Z960,(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,(R u98 Z1838 98),(R u125 Z2955 125)⟩,⟨⟨(R u15 Z308 15),Z4139,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1156,Z2040,Z3460⟩,⟨(R u15 Z518 15),(R u82 Z1332 82),(R Z2300 u61 61),Z3684⟩,⟨Z777,Z1500,(R (R Z2615 u55 55) u59 59),Z3895⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1010 82),(R (R Z1903 u97 97) u117 117),Z3085⟩,⟨(R Z348 u79 79),(R Z1205 u56 56),Z2059,Z3521⟩,⟨Z597,(R (R Z1390 u95 95) u123 123),(R u62 Z2339 62),Z3741⟩,⟨Z814,(R (R Z1550 u96 96) u126 126),Z2678,Z3916⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1071 u117 117),(R u98 Z1948 98),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨Z404,Z1254,(R u34 Z2119 34),Z3574⟩,⟨(R u15 Z634 15),(R u32 Z1413 32),(R u63 Z2385 63),Z3794⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R (R u53 Z2721 53) u55 55) u61 61),Z3938⟩⟩,⟨⟨⟨Z275,Z4108,Z275,Z275⟩,(R u82 Z1113 82),Z1997,Z3324⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3619⟩,⟨Z715,Z1452,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3858⟩,⟨Z926,(R u107 Z1789 107),(R Z2908 u119 119),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4017,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z1854,(R u62 Z2966 62)⟩,⟨⟨(R u15 Z317 15),(R Z4146 u56 56),(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1176 u95 95),Z2044,Z3465⟩,⟨Z541,Z1343,Z2309,Z3691⟩,⟨(R u15 Z781 15),(R u62 (R u32 Z1504 32) 62),Z2623,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1025,(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z380,Z1215,Z2070,Z3538⟩,⟨(R Z615 u108 108),Z1394,Z2351,Z3759⟩,⟨(R (R Z824 u79 79) u96 96),(R u32 Z1623 32),Z2682,Z3922⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1076,Z1958,(R u62 Z3197 62)⟩,⟨(R u1 Z420 1),Z1262,(R u34 Z2131 34),Z3582⟩,⟨Z652,Z1424,(R u63 (R u15 Z2398 15) 63),Z3805⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2753,Z3944⟩⟩,⟨⟨⟨Z282,Z4124,Z282,Z282⟩,(R u82 Z1120 82),(R (R Z2009 u111 111) u119 119),Z3333⟩,⟨Z486,(R u18 Z1302 18),Z2235,Z3635⟩,⟨Z720,(R Z1468 u31 31),Z2512,Z3868⟩,⟨Z937,(R Z1795 u97 97),Z2912,Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u18 Z985 18),(R u53 Z1868 53),Z2989⟩,⟨⟨Z329,Z4150,Z329,Z329⟩,(R (R Z1180 u95 95) u119 119),Z2051,Z3491⟩,⟨(R u107 Z548 107),(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3704⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1512 32),(R (R Z2642 u119 119) u123 123),Z3906⟩⟩,⟨⟨⟨Z174,(R Z4046 u56 56),Z174,Z174⟩,(R u53 Z1038 53),(R u34 Z1922 34),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z388,(R Z1234 u96 96),(R u107 Z2091 107),Z3545⟩,⟨(R u15 Z620 15),(R u32 Z1401 32),Z2362,Z3764⟩,⟨Z830,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2693,Z3928⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4091,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),Z1971,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u1 Z426 1),Z1273,(R u98 Z2151 98),Z3595⟩,⟨Z664,Z1436,(R Z2456 u64 64),Z3830⟩,⟨(R u82 Z909 82),Z1746,(R (R Z2800 u117 117) u126 126),Z3952⟩⟩,⟨⟨⟨Z289,(R Z4129 u56 56),Z289,Z289⟩,Z1130,Z2015,Z3341⟩,⟨Z497,(R u82 Z1316 82),Z2242,Z3642⟩,⟨(R u15 Z725 15),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨Z950,(R u34 Z1802 34),(R (R Z2933 u59 59) u61 61),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z1887,(R Z3012 u126 126)⟩,⟨⟨Z336,(R Z4162 u56 56),Z336,Z336⟩,(R u32 Z1187 32),Z2055,Z3498⟩,⟨Z565,Z1370,(R u62 Z2332 62),Z3733⟩,⟨(R u32 Z793 32),Z1532,Z2655,Z3911⟩⟩,⟨⟨⟨Z186,Z4053,Z186,Z186⟩,Z1051,(R u98 Z1937 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z400,Z1242,(R u107 Z2103 107),Z3560⟩,⟨(R u15 Z630 15),(R u32 Z1407 32),(R Z2376 u126 126),Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),(R u53 Z2706 53),Z3933⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4104,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),(R Z1984 u55 55),Z3319⟩,⟨(R u65 Z441 65),Z1285,(R u98 Z2163 98),Z3615⟩,⟨(R Z670 u79 79),(R Z1443 u96 96),Z2476,Z3841⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1770 u43 43),Z2898,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4134,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1151 u31 31) u55 55),Z2026,Z3445⟩,⟨(R Z510 u66 66),(R u82 Z1325 82),Z2285,Z3665⟩,⟨(R (R u15 Z747 15) u31 31),(R u125 Z1491 125),(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨Z961,(R u98 Z1826 98),(R u125 Z2943 125),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,(R u98 Z1841 98),(R u125 Z2957 125)⟩,⟨⟨(R u15 Z309 15),Z4141,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1158,Z2041,Z3462⟩,⟨(R u15 Z524 15),(R u82 Z1334 82),(R Z2302 u61 61),Z3686⟩,⟨(R u15 Z778 15),(R u32 Z1501 32),(R (R Z2616 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4036,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),(R (R Z1904 u97 97) u117 117),Z3087⟩,⟨Z353,Z1211,Z2060,Z3524⟩,⟨Z599,(R Z1391 u123 123),(R u62 Z2341 62),Z3749⟩,⟨Z816,(R (R Z1552 u96 96) u126 126),Z2679,Z3918⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4059,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1072 u117 117),(R u98 Z1949 98),(R u62 Z3194 62)⟩,⟨Z405,Z1256,(R u34 Z2122 34),Z3575⟩,⟨Z643,Z1414,(R u63 Z2390 63),Z3799⟩,⟨(R u18 Z898 18),(R u98 Z1735 98),(R (R (R u53 Z2722 53) u55 55) u61 61),Z3941⟩⟩,⟨⟨⟨Z276,(R Z4110 u56 56),Z276,Z276⟩,(R u82 Z1114 82),(R (R Z2005 u111 111) u119 119),Z3325⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3620⟩,⟨Z716,Z1453,(R (R Z2487 u108 108) u128 128),Z3860⟩,⟨Z934,(R u107 Z1790 107),(R (R Z2909 u119 119) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),(R u53 Z1860 53),Z2968⟩,⟨⟨(R u15 Z318 15),Z4147,(R u15 Z318 15),(R u15 Z318 15)⟩,(R (R Z1177 u95 95) u119 119),Z2045,Z3467⟩,⟨(R u107 Z542 107),Z1344,(R u125 Z2310 125),Z3692⟩,⟨(R u15 Z782 15),Z1506,Z2630,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u53 Z1027 53),(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64)⟩,⟨Z384,Z1218,Z2083,Z3539⟩,⟨(R Z616 u108 108),(R u32 Z1395 32),Z2356,Z3760⟩,⟨(R (R Z826 u79 79) u96 96),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2690,Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4079,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1077 18),Z1959,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u1 Z421 1),Z1264,(R u34 Z2132 34),Z3589⟩,⟨Z653,Z1428,(R u63 (R u15 Z2402 15) 63),Z3806⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),(R u62 (R u53 Z2761 53) 62),Z3945⟩⟩,⟨⟨⟨Z283,Z4125,Z283,Z283⟩,(R u82 Z1121 82),(R (R Z2010 u111 111) u119 119),Z3335⟩,⟨Z488,(R u18 Z1303 18),Z2236,Z3637⟩,⟨Z721,(R (R Z1469 u31 31) u61 61),(R (R Z2537 u97 97) u117 117),Z3873⟩,⟨Z940,Z1799,Z2921,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4025,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),Z1874,Z2994⟩,⟨⟨Z330,(R Z4154 u56 56),Z330,Z330⟩,(R (R Z1181 u95 95) u119 119),Z2052,Z3493⟩,⟨(R u107 Z554 107),(R (R Z1366 u31 31) u59 59),Z2329,Z3706⟩,⟨(R u15 Z786 15),(R u62 (R u32 Z1513 32) 62),(R (R Z2645 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨Z176,Z4047,Z176,Z176⟩,(R u53 Z1039 53),(R u34 Z1923 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z391,Z1235,(R u107 Z2093 107),Z3546⟩,⟨(R u15 Z621 15),Z1403,Z2364,Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),Z2696,Z3930⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4095 u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),(R Z1979 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z434 65),Z1274,(R u98 Z2152 98),Z3596⟩,⟨(R Z666 u79 79),Z1440,(R Z2458 u64 64),Z3833⟩,⟨(R u82 Z910 82),Z1752,(R (R Z2801 u117 117) u126 126),Z3953⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,Z1132,Z2016,Z3385⟩,⟨Z498,(R u82 Z1319 82),Z2243,Z3644⟩,⟨(R u15 Z726 15),(R u125 Z1480 125),(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨Z951,(R u34 Z1810 34),(R (R Z2934 u59 59) u61 61),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4030 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z1893,(R Z3016 u126 126)⟩,⟨⟨Z342,(R Z4163 u56 56),Z342,Z342⟩,(R u32 Z1190 32),Z2056,Z3500⟩,⟨Z585,Z1375,Z2333,Z3735⟩,⟨(R u32 Z794 32),Z1534,Z2656,Z3912⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4055,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,(R u98 Z1942 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z401,Z1247,(R u107 Z2106 107),Z3561⟩,⟨(R u15 Z631 15),Z1410,(R Z2378 u126 126),Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1719 34),(R u53 Z2707 53),Z3934⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4105,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),Z1985,Z3320⟩,⟨(R u65 Z443 65),Z1286,(R Z2166 u108 108),Z3616⟩,⟨Z671,(R Z1445 u96 96),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3848⟩,⟨Z917,(R u107 Z1777 107),Z2904,Z3958⟩⟩,⟨⟨⟨Z304,Z4135,Z304,Z304⟩,(R (R Z1153 u31 31) u55 55),Z2029,Z3447⟩,⟨Z512,(R u82 Z1328 82),Z2294,Z3670⟩,⟨(R (R u15 Z748 15) u31 31),(R u125 Z1492 125),(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨Z962,(R u98 Z1828 98),(R u125 Z2944 125),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R Z1850 u108 108),(R Z2962 u123 123)⟩,⟨⟨(R u15 Z314 15),Z4142,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1161,Z2042,Z3463⟩,⟨(R u15 Z529 15),Z1337,Z2307,Z3688⟩,⟨(R u15 Z779 15),(R u32 Z1502 32),(R (R Z2619 u55 55) u59 59),Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),Z1905,Z3091⟩,⟨Z362,Z1212,Z2063,Z3525⟩,⟨(R Z613 u108 108),(R (R Z1392 u95 95) u123 123),(R u62 Z2343 62),Z3756⟩,⟨Z818,(R u32 Z1617 32),Z2680,Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4061 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1074 u117 117),(R u98 Z1950 98),(R u62 Z3195 62)⟩,⟨Z406,Z1259,(R u34 Z2125 34),Z3577⟩,⟨Z650,Z1418,(R u63 (R u15 Z2392 15) 63),Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),(R (R (R u53 Z2724 53) u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨Z277,Z4111,Z277,Z277⟩,(R u82 Z1115 82),(R Z2006 u111 111),Z3327⟩,⟨Z455,(R u18 Z1297 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3632⟩,⟨Z718,Z1455,Z2488,Z3861⟩,⟨Z935,Z1791,(R (R Z2910 u119 119) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),(R u53 Z1866 53),(R u62 Z2971 62)⟩,⟨⟨(R u15 Z320 15),Z4148,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1178 u119 119),Z2046,Z3488⟩,⟨Z546,Z1349,(R u125 Z2319 125),Z3697⟩,⟨(R u32 (R u15 Z783 15) 32),(R u62 Z1507 62),Z2636,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u53 Z1032 53),(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z385,Z1224,(R Z2086 u43 43),Z3540⟩,⟨(R Z617 u108 108),(R u32 Z1399 32),Z2357,Z3762⟩,⟨(R (R Z827 u79 79) u96 96),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2691,Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4083,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),Z1962,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u1 Z423 1),Z1265,(R u34 Z2134 34),Z3591⟩,⟨Z654,Z1429,Z2435,Z3809⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),(R u62 (R u53 Z2762 53) 62),Z3949⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,Z1126,Z2011,Z3337⟩,⟨Z489,(R u18 Z1306 18),Z2240,Z3639⟩,⟨Z722,(R (R Z1470 u31 31) u61 61),(R (R Z2539 u97 97) u117 117),Z3874⟩,⟨Z941,(R u34 Z1800 34),Z2922,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),Z1880,Z2995⟩,⟨⟨Z332,Z4155,Z332,Z332⟩,Z1182,Z2053,Z3495⟩,⟨(R u107 Z558 107),(R (R Z1367 u31 31) u59 59),Z2330,Z3725⟩,⟨(R u32 (R u15 Z787 15) 32),(R u62 (R u32 Z1515 32) 62),(R (R Z2646 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,(R u53 Z1043 53),(R u98 Z1932 98),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z394,Z1236,(R u107 Z2094 107),Z3553⟩,⟨(R u15 Z622 15),Z1404,Z2368,Z3784⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),Z2697,Z3931⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4097,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),(R Z1982 u55 55),Z3317⟩,⟨(R u65 Z437 65),Z1277,(R u98 Z2160 98),Z3613⟩,⟨(R Z667 u79 79),(R Z1441 u96 96),(R Z2459 u64 64),Z3835⟩,⟨(R u82 Z912 82),Z1765,(R (R Z2804 u117 117) u126 126),Z3954⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4131,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1135,Z2018,Z3397⟩,⟨(R Z506 u66 66),(R u82 Z1322 82),(R Z2247 u43 43),Z3651⟩,⟨(R u15 Z735 15),(R u125 Z1482 125),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z952,(R u34 Z1811 34),(R (R Z2935 u59 59) u61 61),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),(R (R Z1899 u97 97) u117 117),(R Z3017 u126 126)⟩,⟨⟨Z345,Z4165,Z345,Z345⟩,(R u32 Z1196 32),Z2057,Z3505⟩,⟨Z593,Z1381,(R u62 Z2335 62),Z3738⟩,⟨(R u32 Z796 32),(R (R Z1548 u96 96) u126 126),(R Z2670 u56 56),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4056,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1057,(R u98 Z1943 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z402,Z1248,(R Z2115 u97 97),Z3563⟩,⟨(R u15 Z632 15),(R u32 Z1411 32),(R Z2379 u126 126),Z3792⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1723 34),(R u53 Z2710 53),(R Z3936 u56 56)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4106,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),Z1988,Z3321⟩,⟨(R u65 Z446 65),Z1287,(R u107 Z2211 107),Z3617⟩,⟨Z694,(R Z1446 u96 96),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3849⟩,⟨Z922,(R u107 Z1780 107),(R (R Z2906 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4137 u56 56),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1154 u31 31) u55 55),(R Z2034 u56 56),Z3449⟩,⟨(R u15 Z513 15),(R u82 Z1329 82),(R Z2297 u61 61),Z3680⟩,⟨(R (R u15 Z749 15) u31 31),(R u125 Z1493 125),(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨Z963,(R u98 Z1829 98),Z2946,(R Z4009 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
