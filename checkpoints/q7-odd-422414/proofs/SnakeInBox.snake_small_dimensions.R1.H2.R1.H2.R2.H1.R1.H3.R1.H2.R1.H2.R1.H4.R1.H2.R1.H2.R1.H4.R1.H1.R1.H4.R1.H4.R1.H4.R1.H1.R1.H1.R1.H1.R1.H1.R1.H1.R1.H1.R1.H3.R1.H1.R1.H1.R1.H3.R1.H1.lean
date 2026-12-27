import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2575694 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 5436432455) (lf 139104664576181)) (node (lf 1171471) (lf 4362477609) (lf 122610110881943) (lf 3326269)) (node (lf 47832446984199) (lf 35737953558581) (lf 53332488683600) (lf 95667980976156)) (node (lf 105563922071704) (lf 1679555) (lf 131407546245291) (lf 136351656640566))) (node (node (lf 2617434119) (lf 129204361715851) (lf 5436448785) (lf 16712106216)) (node (lf 95667109314694) (lf 63225878454323) (lf 66526426882121) (lf 3309923)) (node (lf 7969714099905612644488) (lf 33539064487979) (lf 958565) (lf 11678277678)) (node (lf 1417385) (lf 118210990497927) (lf 139104127639757) (lf 117660629778496))) (node (node (lf 110511187370119) (lf 15906250925) (lf 133605092925651) (lf 1958111)) (node (lf 5570224147) (lf 133602945163411) (lf 136903761928345) (lf 100065222246416)) (node (lf 3959644179) (lf 35738222026781) (lf 131407143526599) (lf 15704342563)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 7248609328) (lf 15436636262))) (node (node (lf 11476787339) (lf 131403384971431) (lf 14832836821) (lf 3260709)) (node (lf 99516339626131) (lf 134152566751380) (lf 8389369941) (lf 100065759117336)) (node (lf 720662262378037388) (lf 4362567728) (lf 136904835915977) (lf 126455514972206)) (node (lf 1384489) (lf 1679437) (lf 133605831098546) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 136354877866086) (lf 1597575) (lf 1597575)) (lf 58827831861259) (lf 5369315342) (lf 9298262528114529304756)) (node (lf 139279) (lf 106114751783081) (lf 122609976533143) (lf 3227973)) (node (lf 100615582834823) (lf 66524816023607) (lf 1859683) (lf 10469531676)) (node (lf 352291) (lf 1745101) (lf 1071986469458690218) (lf 13087752250))) (node (node (lf 11208302727) (lf 8633913990596238000266) (lf 14027423944) (lf 68727329366077)) (node (lf 88520417992841) (lf 63225878437907) (lf 66526426865689) (lf 3285391)) (node (lf 972865490711117960) (lf 32989308665882) (lf 2007269) (lf 12483584058)) (node (lf 1876141) (lf 1646665) (lf 1135037413930598572) (lf 126456722931776))) (node (node (lf 900812294652502150) (lf 26941189316623) (lf 963886882651390098) (lf 3195139)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 6241804363) (lf 117657408552976)) (node (lf 102265051635858) (lf 68723570860061) (lf 1044962122311188646) (lf 16643981347)) (node (lf 127005338443943) (lf 15638012041) (lf 64329148424243) (lf 16241942642))) (node (node (lf 13624500363) (lf 1071953480082833550) (lf 16443416725) (lf 3211559)) (node (lf 954862087519248530) (lf 31339772698647) (lf 68725987057741) (lf 13087473688)) (node (lf 990878240020267148) (lf 12953452704) (lf 1117020816129425608) (lf 138550143057966)) (node (lf 7046832169) (lf 7315529805) (lf 66528306159669) (lf 15704342624)))) (node (node (node (node (lf 1335443) (lf 138554169589866) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 6510223437) (lf 66528305946681)) (node (lf 3154239495) (lf 106114751733905) (lf 999917878962077846) (lf 3162439)) (node (lf 118209782145159) (lf 35737953542169) (lf 106994141370980030466244642) (lf 10469810204)) (node (lf 1400995) (lf 1630279) (lf 1941613) (lf 15369453626))) (node (node (lf 13355835527) (lf 7315234859) (lf 5839167571) (lf 68727262117948)) (node (lf 7674566190327676371080) (lf 102816619602099) (lf 66526426767385) (lf 3342709)) (node (lf 3959660571) (lf 102816283967642) (lf 57181517660198) (lf 1597603)) (node (lf 30239724216359) (lf 7047094345) (lf 16040943791) (lf 138551351017536))) (node (node (lf 5033287691) (lf 26391433494542) (lf 7852433491) (lf 3326211)) (node (lf 12013723795) (lf 7852171315) (lf 6174687258) (lf 128652524994576)) (node (lf 51131384569883) (lf 68723839311901) (lf 8121032807) (lf 102266258800686)) (node (lf 100617059360903) (lf 7181279307) (lf 63228495937586) (lf 16913031292))) (node (node (lf 112711552835723) (lf 26941189365777) (lf 48384350765126) (lf 3326251)) (node (lf 3691192343) (lf 30790016876566) (lf 139103053717661) (lf 15369175064)) (node (lf 213006) (lf 680003) (lf 1925227) (lf 13087719478)) (node (lf 15637749927) (lf 15906480331) (lf 66528305913909) (lf 15435874405)))) (node (node (node (lf 4764803079) (lf 129205167038635) (lf 794705) (lf 66528238829624)) (node (lf 96216999387271) (lf 1466419) (lf 66526426882133) (lf 3342675)) (node (lf 1253401) (lf 66524816023577) (lf 8929278099347788546210) (lf 133051376877596)) (node (lf 434221) (lf 5839052807) (lf 68726792478765) (lf 136351925076026))) (node (node (lf 7305658333200028598407) (lf 11879686315) (lf 5839151123) (lf 16980541676)) (node (lf 7674638256168252833928) (lf 133603213615283) (lf 136903762043081) (lf 83572547584016)) (node (lf 221203) (lf 102816283967642) (lf 128108608643271) (lf 1335392)) (node (lf 56628540203047) (lf 14564270279) (lf 7315726385) (lf 1597536))) (node (node (lf 10403029131) (lf 131403519221931) (lf 14564368595) (lf 3211543)) (node (lf 14161436819) (lf 4279914871868140961812) (lf 6510321749) (lf 85772107743256)) (node (lf 86322065875085) (lf 1581121) (lf 66527500754985) (lf 117659421818926)) (node (lf 6715398561535624495238) (lf 7181262859) (lf 133605898215603) (lf 126458199326806))) (node (node (lf 112711552966797) (lf 35737416622097) (lf 122610110882003) (lf 3326265)) (node (lf 47832446984211) (lf 12282380454) (lf 138553297895580) (lf 136349643374616)) (node (lf 106113677893785) (lf 1728707) (lf 59380809351210) (lf 15369420854)) (node (lf 1044931881915957384) (lf 14027432077) (lf 139104933028083) (lf 16241279077))))) (node (node (node (node (node (lf 1138823) (lf 16913309820) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 5436432399) (lf 139104933028053)) (node (lf 1140973579) (lf 4362477585) (lf 119311441649815) (lf 3350935)) (node (lf 84023517546404981246148614) (lf 66524279136309) (lf 6510313560) (lf 100066027552796)) (node (lf 105563922071696) (lf 1745091) (lf 130307900334251) (lf 138550679928886))) (node (node (lf 4764917767) (lf 129205167022219) (lf 6510223433) (lf 16712106200)) (node (lf 1187857) (lf 32439284424723) (lf 66526426882073) (lf 3342691)) (node (lf 972865490711134356) (lf 33539064487963) (lf 1876195) (lf 12214255651)) (node (lf 1482921) (lf 127008023044231) (lf 139104127639725) (lf 12885688384))) (node (node (lf 110512261111943) (lf 15906218125) (lf 118211795902611) (lf 1949918)) (node (lf 3422773267) (lf 133603213598867) (lf 1117012018962530504) (lf 102264245534736)) (node (lf 102814874558611) (lf 68723839311931) (lf 127008828350631) (lf 15704809578)) (node (lf 88859811120682653817520134) (lf 14027399305) (lf 7248412720) (lf 15704342595))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 16443449557) (lf 3309861)) (node (lf 99516339658901) (lf 1499191) (lf 8389369885) (lf 102264782405656)) (node (lf 8117288054694580748428) (lf 4362534960) (lf 136904835915945) (lf 128654538260526)) (node (lf 3288670247) (lf 5436448843) (lf 2007157) (lf 827488)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 5369282574) (lf 9298276040562678857908)) (node (lf 3154255887) (lf 97318524493969) (lf 999917878962176198) (lf 3260741)) (node (lf 118207768879239) (lf 31339772715033) (lf 63229100089443) (lf 13087506460)) (node (lf 417827) (lf 1876173) (lf 1071986469458493610) (lf 117660227125306))) (node (node (lf 13355786375) (lf 1417261) (lf 14027423888) (lf 68726792364093)) (node (lf 114909770817679) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3178869)) (node (lf 1269787) (lf 32989308600346) (lf 1892455) (lf 12885426211)) (node (lf 1876149) (lf 5973286983) (lf 1067481769849749676) (lf 128655746220096))) (node (node (lf 1138699) (lf 216198623455920142) (lf 1089987672217763986) (lf 3227907)) (node (lf 12013707411) (lf 1482805) (lf 6241804315) (lf 9664462864)) (node (lf 102265051635850) (lf 35738221977629) (lf 1071984270166769830) (lf 16644333688)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 63779392733266) (lf 16643981379))) (node (node (lf 7453250302387237781643) (lf 1071952929991475342) (lf 1761367) (lf 3162411)) (node (lf 1237015) (lf 30239992635415) (lf 53332555702301) (lf 117657945423896)) (node (lf 990879889489035404) (lf 12953452704) (lf 1117020816129425576) (lf 102266795671606)) (node (lf 7046897705) (lf 7315628109) (lf 68727329415221) (lf 16241279072)))) (node (node (node (node (lf 1597587) (lf 136355683172466) (lf 1597587) (lf 1597587)) (lf 96218878664843) (lf 663629) (lf 66527500640313)) (node (lf 122887) (lf 864788446912544936) (lf 999917328870719638) (lf 3211591)) (node (lf 819738705199775878) (lf 66524816023605) (lf 133606435250403) (lf 15369207836)) (node (lf 1466531) (lf 5839069255) (lf 8389501035) (lf 126456320278586))) (node (node (lf 11208417415) (lf 4094042157) (lf 63227757764691) (lf 68726725247036)) (node (lf 7674638247921714299016) (lf 100617462112403) (lf 103972048106303450790821912) (lf 3252619)) (node (lf 237595) (lf 12550815914) (lf 57181517430822) (lf 14362001443)) (node (lf 56628003282983) (lf 7047159881) (lf 16040911023) (lf 14362001475))) (node (node (lf 2885902347) (lf 25841342136334) (lf 6241853525) (lf 3350935)) (node (lf 14161207443) (lf 4094107701) (lf 6174621722) (lf 133050571571216)) (node (lf 414364153013288980) (lf 95507501207548606221221916) (lf 7047274569) (lf 105564793733166)) (node (lf 127005875364007) (lf 876619) (lf 134706483716307) (lf 14362083414))) (node (node (lf 95118293082253) (lf 3288719405) (lf 48384350765078) (lf 3277107)) (node (lf 5838675991) (lf 30239925518358) (lf 139103053652125) (lf 126454038577176)) (node (lf 180238) (lf 811075) (lf 59930565173323) (lf 117659958689846)) (node (lf 11879653513) (lf 13758980237) (lf 112434528969722038816768052) (lf 15436914790)))) (node (node (node (lf 1543626759) (lf 129204227498123) (lf 6510223377) (lf 66527433523256)) (node (lf 79174434898054) (lf 32439284441139) (lf 53332287348809) (lf 3211609)) (node (lf 48932092846103) (lf 66524279021593) (lf 827491) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 6912794631) (lf 8389501005) (lf 138550948364346))) (node (node (lf 9740205152083657170950) (lf 11611234445) (lf 63227757748243) (lf 16980541660)) (node (lf 1204243) (lf 133602810945683) (lf 119311441666201) (lf 85771570872336)) (node (lf 3959644171) (lf 102816283967642) (lf 128108608643239) (lf 1876131)) (node (lf 56628003266567) (lf 15638012103) (lf 7315529777) (lf 1597541))) (node (node (lf 11476770955) (lf 97318524477583) (lf 14832804051) (lf 3178789)) (node (lf 1220629) (lf 12148170901) (lf 6510321741) (lf 10200834072)) (node (lf 121506572230805) (lf 35738222010417) (lf 8121032777) (lf 11677728814)) (node (lf 8486322024707362447522) (lf 129206375243915) (lf 134156727894226) (lf 128657222615126))) (node (node (lf 774704907479523466) (lf 4362477615) (lf 119311441748167) (lf 3178813)) (node (lf 3691175943) (lf 12282380438) (lf 138553297830044) (lf 138548666662936)) (node (lf 106113677893777) (lf 1859779) (lf 59380809154602) (lf 126456051843126)) (node (lf 1400875) (lf 15906611405) (lf 136905641320661) (lf 16242221170))))) (node (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 5033746447) (lf 139104933028021)) (node (lf 1140973575) (lf 106114751783085) (lf 122609976631495) (lf 3178821)) (node (lf 100615582834835) (lf 35737953558569) (lf 6510313552) (lf 102265050841116)) (node (lf 105563922038928) (lf 1679561) (lf 131407411962027) (lf 105565599039546))) (node (node (lf 4765048839) (lf 6862972516324592599178) (lf 5436416017) (lf 16712007896)) (node (lf 360314359609671688) (lf 63225878470707) (lf 66526963769429) (lf 3342697)) (node (lf 972861642219094152) (lf 33539064422427) (lf 1908965) (lf 12215148598)) (node (lf 1876137) (lf 963880284776317062) (lf 130307900154029) (lf 12885729344))) (node (node (lf 92919001391241) (lf 1062946280693907596) (lf 133605092909203) (lf 3162371)) (node (lf 5570256915) (lf 6863008549520194945170) (lf 977398781112287384) (lf 105562780467216)) (node (lf 102814874558603) (lf 68723570860085) (lf 1071984270166999238) (lf 16241279011)) (node (lf 100617059377319) (lf 15638143177) (lf 6979977264) (lf 15705071722))) (node (node (lf 11476885643) (lf 1071953480082866342) (lf 14564368533) (lf 3326245)) (node (lf 117108525703317) (lf 31339772796967) (lf 68725987057749) (lf 105563317338136)) (node (lf 990879889489084564) (lf 1581232) (lf 128108608430249) (lf 133052584837166)) (node (lf 3825541159) (lf 6241755211) (lf 68727597867123) (lf 1876064)))) (node (node (node (node (lf 1335435) (lf 133056611369066) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 4966629390) (lf 2039929)) (node (lf 3154239499) (lf 106114751783057) (lf 999917878962176150) (lf 3293509)) (node (lf 118209782161559) (lf 66524279136297) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 811043) (lf 1876181) (lf 1062978719843958954) (lf 12483035194))) (node (node (lf 10134610055) (lf 3288703019) (lf 14027391120) (lf 68727262249052)) (node (lf 97317584773257) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3277173)) (node (lf 1946378259) (lf 32438948806682) (lf 57731273482311) (lf 12886237248)) (node (lf 1026919682631073954) (lf 7047028807) (lf 1135037413527748780) (lf 133053792796736))) (node (node (lf 1812062219) (lf 26391433527334) (lf 5973385299) (lf 3285391)) (node (lf 14161191059) (lf 3825639475) (lf 6241738779) (lf 15369109520)) (node (lf 102264984453258) (lf 68723839311925) (lf 1071983720075411622) (lf 16912449571)) (node (lf 127005875314855) (lf 1663051) (lf 63779392733234) (lf 16644595832))) (node (node (lf 86321394720907) (lf 1450033) (lf 48934106587159) (lf 3244331)) (node (lf 1677910035) (lf 30790016974886) (lf 68725987057693) (lf 10201333784)) (node (lf 1812127759) (lf 581699) (lf 1049465172316979368) (lf 105565330604086)) (node (lf 11879653543) (lf 14027432139) (lf 68727597867093) (lf 16643981408)))) (node (node (node (node (lf 873787397950750854) (lf 138554706460786) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361732267) (lf 6510223433) (lf 66528238960728)) (node (lf 385039) (lf 797232803100295312) (lf 1777753) (lf 3342663)) (node (lf 963853893275631750) (lf 35737953443865) (lf 8634112179769926238370) (lf 126454307012636)) (node (lf 1859747) (lf 6912811079) (lf 7315742797) (lf 128655343566906))) (node (node (lf 13355901063) (lf 7315267629) (lf 7718215763) (lf 139104664527069)) (node (lf 7674638256168252850316) (lf 133602945179827) (lf 136903762043093) (lf 3187075)) (node (lf 3959660571) (lf 12550815898) (lf 56631426072614) (lf 14362632278)) (node (lf 56628540153895) (lf 5973286921) (lf 131407344877742) (lf 14362894422))) (node (node (lf 5033385995) (lf 97318524510375) (lf 7852466261) (lf 3326217)) (node (lf 12013756563) (lf 7852204085) (lf 5503533082) (lf 136349106503696)) (node (lf 88521223397525) (lf 95509714816837451367415836) (lf 7047274537) (lf 11677491246)) (node (lf 127005338427527) (lf 614411) (lf 134706483716275) (lf 14362124374))) (node (node (lf 112710479126669) (lf 35737416622121) (lf 48384350666774) (lf 3309875)) (node (lf 3691175955) (lf 100617327796375) (lf 138553297895628) (lf 128653061865496)) (node (lf 1745010702) (lf 1630403) (lf 59930564976683) (lf 12214599734)) (node (lf 15637815465) (lf 14832771277) (lf 112434676543674628493180980) (lf 15704342629)))) (node (node (node (lf 2617368583) (lf 102816082649227) (lf 663569) (lf 136905641238745)) (node (lf 95667176464522) (lf 63225610018867) (lf 66526963769431) (lf 3318163)) (node (lf 84122774184073) (lf 94298575369917379513745432) (lf 860261) (lf 138548935098396)) (node (lf 1384611) (lf 98531217821732469624815622) (lf 8389500973) (lf 12885450816))) (node (node (lf 84122371432583) (lf 15906218155) (lf 7718199315) (lf 16980476124)) (node (lf 1812127763) (lf 102816619585683) (lf 136903762043033) (lf 10939924496)) (node (lf 221195) (lf 35738222026805) (lf 131407277777095) (lf 15435874339)) (node (lf 56628540137479) (lf 13490512009) (lf 7047094321) (lf 1876163))) (node (node (lf 13624254603) (lf 131403519221927) (lf 16443416787) (lf 3195173)) (node (lf 46732801122323) (lf 16443154611) (lf 8389402717) (lf 10939990040)) (node (lf 88521223348365) (lf 35738154893360) (lf 8121032745) (lf 11677769774)) (node (lf 8486285992611741450374) (lf 112163810721930) (lf 134156727894194) (lf 133055269191766))) (node (node (lf 918828891648401546) (lf 3288719377) (lf 119311441748119) (lf 3277117)) (node (lf 5838659591) (lf 12282282134) (lf 1827030) (lf 10469269532)) (node (lf 106113677861009) (lf 11953940565911115726914) (lf 58830449360938) (lf 128655075131446)) (node (lf 32438747504683) (lf 15906480269) (lf 136905641320629) (lf 16643981413))))) (node (node (node (node (node (lf 1335431) (lf 133056342933606) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 5369315398) (lf 9150688575524852891828)) (node (lf 3154255887) (lf 97318524526737) (lf 122609976631447) (lf 3195205)) (node (lf 118207768879251) (lf 35737953558553) (lf 6510280784) (lf 105563585773596)) (node (lf 319523) (lf 1745097) (lf 1071986469458690250) (lf 12482797626))) (node (node (lf 9597689991) (lf 8633859947400709554314) (lf 6510223377) (lf 2072701)) (node (lf 79724190736521) (lf 63225610002451) (lf 53332287332377) (lf 3244397)) (node (lf 972865490711134344) (lf 32989308665898) (lf 1941733) (lf 12482723875)) (node (lf 1482925) (lf 1035937878814244998) (lf 139104127393965) (lf 15369502784))) (node (node (lf 900812294115631238) (lf 1433647) (lf 1089988771796639938) (lf 3187075)) (node (lf 5570453523) (lf 8929043885775664726162) (lf 1117012018828214424) (lf 13087408144)) (node (lf 85772310036618) (lf 68723570860077) (lf 1071984270166999206) (lf 16241680498)) (node (lf 96218610196615) (lf 14564270217) (lf 1990771) (lf 16241279043))) (node (node (lf 13624369291) (lf 1071953480082866318) (lf 16443482325) (lf 3162407)) (node (lf 954862087250813074) (lf 31339772796951) (lf 53332555767837) (lf 10201096216)) (node (lf 990879889489084556) (lf 1581216) (lf 136904835670185) (lf 136351119769646)) (node (lf 3825606697) (lf 6241787981) (lf 66528306159701) (lf 15435874400)))) (node (node (node (node (lf 1597579) (lf 136355146301546) (lf 1597579) (lf 1597579)) (lf 90068884532266470469812234) (lf 1712209) (lf 66528306077785)) (node (lf 122891) (lf 106114751766673) (lf 972895731106496662) (lf 3342661)) (node (lf 118209782145171) (lf 66524279136281) (lf 106994141352965631956762658) (lf 10469769244)) (node (lf 1368227) (lf 1026937276964864194) (lf 1071985919098699946) (lf 12483076154))) (node (node (lf 11208351879) (lf 4094009387) (lf 1728595) (lf 68727262249020)) (node (lf 6493974569610265067656) (lf 92487031319405306755432466) (lf 66526963769369) (lf 3309941)) (node (lf 1946378251) (lf 102816351084699) (lf 57181517660230) (lf 1597475)) (node (lf 1368103) (lf 5973352521) (lf 16040943847) (lf 136352327729216))) (node (node (lf 2885804043) (lf 26391433527310) (lf 6241820755) (lf 3293443)) (node (lf 10403111059) (lf 4094074931) (lf 6174687306) (lf 126453501706256)) (node (lf 1286173) (lf 68723839311917) (lf 1908841) (lf 16912769148)) (node (lf 127004935774343) (lf 630859) (lf 63779392602162) (lf 16912449603))) (node (node (lf 95118293049483) (lf 35737416622125) (lf 48934106488855) (lf 3309867)) (node (lf 1677910023) (lf 30790016974870) (lf 68725718556701) (lf 10201374744)) (node (lf 213014) (lf 614467) (lf 1117020815994978472) (lf 12214362166)) (node (lf 11342766217) (lf 14832738507) (lf 68727597867061) (lf 16912449632)))) (node (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 102815948431499) (lf 663625) (lf 66528238960696)) (node (lf 96216999387275) (lf 864788446778294416) (lf 53332287348821) (lf 3162451)) (node (lf 963870385950048390) (lf 66524816023593) (lf 8929260084949279064226) (lf 128653330300956)) (node (lf 434211) (lf 6912925767) (lf 7315742765) (lf 133053390143546))) (node (node (lf 13356032135) (lf 7315365933) (lf 7718232147) (lf 139104597410012)) (node (lf 7674638256168252850312) (lf 102816485367955) (lf 119311441764505) (lf 3219847)) (node (lf 3959644179) (lf 12550750362) (lf 131407277777123) (lf 786467)) (node (lf 30239724199943) (lf 14027399367) (lf 7315726417) (lf 786499))) (node (node (lf 5033517067) (lf 97318524510351) (lf 7852499029) (lf 3162391)) (node (lf 14161240211) (lf 7852236853) (lf 1810525) (lf 138548129792016)) (node (lf 121506840682651) (lf 95509714830349899516968988) (lf 66527500755017) (lf 13087653934)) (node (lf 127005875298439) (lf 7181262859) (lf 134706483585203) (lf 15369683030))) (node (node (lf 112711552868493) (lf 3288719401) (lf 47834259308566) (lf 3326259)) (node (lf 5838659603) (lf 100617260679318) (lf 121510263619740) (lf 133051108442136)) (node (lf 88521223381137) (lf 1663171) (lf 59380809351242) (lf 12214640694)) (node (lf 15637749897) (lf 15906513101) (lf 112434676557187076642734132) (lf 15705350250)))) (node (node (node (lf 4764852231) (lf 129205167055019) (lf 6510223437) (lf 136905574121688)) (node (lf 95667176464518) (lf 32439150206995) (lf 53332287348761) (lf 3162467)) (node (lf 720660063086346376) (lf 1531963) (lf 893029) (lf 11677319203)) (node (lf 1417379) (lf 127008023060679) (lf 110016824868412175078228012) (lf 13087801408))) (node (node (lf 92919001325703) (lf 11879686285) (lf 102158438002440724053245970) (lf 139104597410012)) (node (lf 3422740499) (lf 133603213631667) (lf 136903762026649) (lf 95667175669776)) (node (lf 483355) (lf 35738222026797) (lf 128108608413863) (lf 15436374118)) (node (lf 88858040197222780681601030) (lf 14564335817) (lf 7248609360) (lf 15435874371))) (node (node (lf 10403045515) (lf 96218744414351) (lf 14295916693) (lf 3227941)) (node (lf 86321931657363) (lf 16443154581) (lf 6510321693) (lf 95667712540696)) (node (lf 121506840682645) (lf 4362567736) (lf 108807751456828358694338600) (lf 15369355310)) (node (lf 8486322021408760414342) (lf 128656485138570) (lf 134156727763122) (lf 136353804124246))) (node (node (lf 918828892453707914) (lf 4362477613) (lf 122610110881991) (lf 3309885)) (node (lf 5838921751) (lf 100617260679318) (lf 53332555800657) (lf 10940022812)) (node (lf 88521156264080) (lf 1646787) (lf 131407546245347) (lf 133053121708086)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 139104664576213) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2066365827d0eb5 0x1d4a40dc51f0b3d 0x1b1240ec27d0506 0x207640e86bf04f6) (w 0x1fb440fc419080d 0xdb41b9852e9043 0x61c0c685309047 0x209e1df838e904b)) (q (w 0x20a63f385510fd9 0x1544415c4af0de5 0x20be09f816e905b 0x20ac3f348318f32) (w 0x4ac19a482b9012 0x20d614183629067 0x151241bc13f0f19 0x12ec1c748398a26))) (q (q (w 0x20f62a886149077 0xcca41fc4270d9d 0x7c42b74841843e 0x21161ff838e9087) (w 0x197c423c6b30d4d 0x211c34448498b3e 0x9aa2cfc37d0b3e 0x6e41264847843e)) (q (w 0x21360fd83369097 0x213e0b8824f0256 0x424428c1d105f9 0x215615f833290a7) (w 0x161a42bc27b06c5 0x124242cc37706f6 0x4fc0b8485b8216 0x217e102824e90bb)))) (q (q (q (w 0x1712430c49d0a0d 0xd8c28388638c26 0x64c161801490cb 0x21a618482ec90cf) (w 0x18ba435c34306b9 0x17022f7c5ef068a 0x1242436c2770aba 0x772437c3b7077e)) (q (w 0x186a438c037073e 0x18c2c548738aa2 0x20cc0b8487584ce 0x21e6078817290ef) (w 0xd7a43dc23d0c71 0x5e43d1487d8686 0x22060e9854690ff 0x52441c4bd0c49))) (q (q (w 0x52442c7b50e6a 0x52443c74f0fa2 0x52396c79f0e5a 0x5239cc7390f72) (w 0x1a3a394c7890e52 0x2226332837d0ca6 0x18e241dc4b71075 0x522445c5270a52)) (q (w 0x520a4c14b0016 0xa64194414b8e76 0x149c29486368e77 0x223e0678116911b) (w 0x1c963b887250029 0xda2448c21304cd 0xc243ef4893850a 0xbfa44ac7a10ee6))))) (q (q (q (q (w 0x12743c0489783a6 0x188a44cc7750ee6 0x7c40d6489b897a 0x1e8c18487ec913b) (w 0xa140d6489f8eea 0x2286401874f0ed2 0x1984157864d0ce5 0x228414487688c9b)) (q (w 0x1f5c39a81ac8ce7 0x2286342837c8e6b 0x1d3e401874f0359 0x194e0cd86530cc9) (w 0x188a332c05f04d5 0x8e419948a38bf2 0x17f444e48a586ca 0x63c31186250a52))) (q (q (w 0xcd40328332913b 0x1d6c10e8738914f 0x63c0c982fe9153 0x22b610f82649157) (w 0x22be1ba83790925 0x66a458c21f0b15 0x17e42ee48499092 0x22d628985889167)) (q (w 0x187a45bc1d304d1 0x16cc2a548b98bf2 0x74c13548bb83a6 0xd0c1a0871c917b) (w 0x23061a88360917f 0x1532461c5510f5d 0x14ca462c37506f6 0x199419b48c78aa2)))) (q (q (q (w 0x52332c641043a 0x52464c7210eae 0x1fa2455c8af1156 0xb6c07448cb8a16) (w 0x233e099870e919b 0x234629185290bb5 0x1232469c21d04cd 0x77246ac4b70886)) (q (w 0xac419941dd831e 0x1494294862091af 0x41415e82fa91b3 0x1d6424e876691b7) (w 0x1c3c27187ee91bb 0x149c1fb85ac91bf 0x238e102832a91c3 0x2ba472c27906c5))) (q (q (w 0x191202dc05b00c2 0x432d88e78d6a 0x7fc10388e98336 0x23ae257861883ff) (w 0x1eaa232c46501d1 0xbda476c80f0612 0x191400042f78532 0x178c31746458c8e)) (q (w 0x23be11c82288c8f 0x23c618383090df1 0x94a0edc18f03b5 0xc3c47548f38372) (w 0x654291851691eb 0x194033858e8a2f 0x184031858e91ef 0x23ee184836291f3)))))) (q (q (q (q (q (w 0x18ea47ec5e30c6d 0x109c2e248ff8bc6 0x1f32481c5511203 0xbba482c79f0612) (w 0x2426187890781e2 0x99a485c4d711fd 0xa94194490d83da 0x24461458268921f)) (q (w 0xbb2489c5910c79 0x1ad434b49158372 0x153c29746978d0a 0x2466301863a922f) (w 0x18ca48dc26d0b85 0xc3c3d7491d8b26 0x24862c985c2923f 0x124a491c5510c2d))) (q (q (w 0xe3a492c033006e 0x142c3d5492788c2 0x153c31249298f52 0x24b60fa86249257) (w 0x1b7637486dd0029 0xdf400088e70d09 0x16cc2d885148d0b 0xa6c15188e891cf)) (q (w 0x6760ce8014925f 0x1772498c3c1071d 0xafc17f49338a12 0x24de15f833a926b) (w 0x1452444c8890335 0xee41d245158a46 0x13e41c484fa9273 0x13ee213850689f3)))) (q (q (q (w 0x216a49dc2bf0669 0x119c2ed485b9076 0x159c25c861e927b 0x24fe31d87688acf) (w 0x22d2326c64d0335 0x4ac0b748b58b5e 0x250e15f85e09283 0x18624a2c3430651)) (q (w 0x137426749478bca 0xf3c1ea86849293 0x253628985da9297 0x181a4a7c35106bd) (w 0x18524a8c2dd0bae 0x164c2bb49538bc6 0xac1de804892ab 0x25660bc836692af))) (q (q (w 0x1a124adc13f09a5 0x134a4aec4390862 0x15f24afc3d30266 0x84c0d6496187a6) (w 0x258e0ea81c9002a 0x5c24b2c2dd0665 0x4c40b749678112 0x1544257861a92d3)) (q (w 0x2d4013804892d7 0x1374269496d8172 0x2436486826a92df 0x17724b8c09502e1) (w 0x108c2df4973857e 0x10642e149758aa6 0x25e620c850492ef 0x18b24bdc4190b7d))))) (q (q (q (q (w 0x17fc3b4897d89ba 0xa64177497f8bc6 0x260e099816e9303 0x11d24c2c08902e5) (w 0x3fc0b7498781fe 0x24de11189369313 0x140a4c5c4150a0d 0x1064283498d895e)) (q (w 0x264626b8502931f 0x140a23ac39708e9 0x137449f499389da 0x1d6c4bf897909ae) (w 0x160c199493f8b22 0x1a3e347837c92ff 0x14ba4cac5e31079 0x14242c749978aa2))) (q (q (w 0x266e04081729333 0x8924cec22310cd 0x5ca4cfc2c50016 0xe9c24549a181fe) (w 0x26961a483289347 0x18ca4d3c30f05dd 0xd424649a98692 0x125431249ab8916)) (q (w 0x268a4d7c54f135b 0x178c31649a39356 0x26ce3b485db1363 0x26d631184950a01) (w 0x26de3b385510b7d 0x26cc2ea8419136a 0x16443b484dd0ec2 0x1d5c49f838f0b42)))) (q (q (q (w 0x26c42ef49b38ebe 0x1da42c884dd1366 0x1d5c49f838f0b42 0xcc0ee49b38ebe) (w 0x26ee17c82fb1373 0x26e24dec13f0659 0x26e617c82fb0346 0x16fa4d9c9b30eb5)) (q (w 0x267a4dfc6250a9e 0x151c01b81cd133a 0x6b430585630a8a 0x176c2f0858f05ba) (w 0x16944d985130b5e 0x24fc1c783f10b42 0x24fe3ab875f0e42 0x15fc2ee85d71369))) (q (q (w 0x164420c89b10c86 0x4fc268499f927e 0x1da426e899e9363 0x1174311499f8b42) (w 0x1d7c4cf838f08b2 0x25ea4cfc93f0eae 0x1d9c2a889b38b22 0x267e3b0875b133e)) (q (w 0x26da4dac39708e1 0x137431685e30c46 0xe3c20c85a10ed2 0x1d5c3af844108f2) (w 0x267c3b0893f0b22 0x12544df88dc933f 0x164420c839708e2 0x1d643b0893f085e))))))) (q (q (q (q (q (q (w 0xbea4cfc75b133e 0x158c31249b781a6 0x15142a7897a9383 0x7342a349c3890a) (w 0x116c31d49c58ac6 0x271e2d085f9071e 0x8f42c783cd099d 0x190a4e4c3890b5a)) (q (w 0x27364cf89cb8b5e 0x25f2344c68906f9 0x271c3b485910bc6 0x25f63af8757127e) (w 0x3644e189c90891 0x10bc2c8897d0bba 0x27344cf85af0a26 0x24fc4e3876909ba))) (q (q (w 0xbba4bec75f0eae 0x25f43ad49c381fe 0x151c01b83a492fb 0x210c2a649c78a8a) (w 0x4fc19548438a8a 0x1d6446e84709393 0x24fc21789cd090a 0x16bc4be88430722)) (q (w 0x1d6c3af899f0a26 0x25f62fc8636927f 0x14124cfc391091d 0x120444e49cd89ba) (w 0x274624a8502939f 0x25f431189d389ae 0x10644e687690bf2 0x25e24eac93f0eb6)))) (q (q (q (w 0x106428049d789ae 0x276e0f8856c93b3 0x178c31849dd8c4a 0x17f415a85de93bf) (w 0x124c08684c693c3 0x1a341be49e38916 0x279626e89d88d1b 0x182a4f3c5090bb5)) (q (w 0x27a62ed85e105ba 0x23f24f5c4d70c6d 0x140441e88fd89ae 0x27be18c835e93db) (w 0x167a4f8c4191399 0x12ac25289f3846a 0x1d544f685bf0b8a 0x10643b485510eba))) (q (q (w 0x27c42b8876107c2 0xe3c4ea87670eb6 0x275649f875f0eae 0x10224f6c5f90c71) (w 0x27de20d89f58112 0xdf24fcc0890815 0x18e43b446978d2e 0x27f641e876093f7)) (q (w 0xf724ffc59b0b7d 0x28062c4858700d2 0x123a4ffc41913fd 0x28161c88a0381d6) (w 0x14124fdc9f113f5 0x27c43b44a0789ae 0x1d6c4fd85ff1413 0x13424eac93f13aa))))) (q (q (q (q (w 0xe5c20349fb826a 0x28361cb881e9417 0x271c46e854f0c29 0x207a507c7670eae) (w 0x1d7c4218391079a 0x161c2ed875b0bf6 0x27542d7893f0a26 0x1d4c1a186309423)) (q (w 0x8e410c83650ea2 0x1d7c3908563035a 0x7623a8c2dd0bc6 0x11fc00a89c10582) (w 0x15142a389c7006e 0x1da44f484dd0ea2 0x178403485db0c7a 0xfbc3ad8721116a))) (q (q (w 0x1d7c3ab8a11071e 0x16bc49f85130b0e 0x27542d7864313aa 0x1d46075882e8e43) (w 0x102a4eac3910922 0x3ac2488a118722 0xc1c1b14a1382e6 0x284e0448a12942b)) (q (w 0x285e17d803305f1 0x233228bc37b0a2d 0x65428a48cd8196 0xb260c982c88a2b) (w 0x11220ecc18f03b1 0x14a4303444986f2 0x182629486088c0f 0xe9228cc1950a31)))) (q (q (q (w 0x64c16343a586ea 0x112e1bc844a858f 0x8a2112c1910449 0x64411342298322) (w 0xf761bb83dc844f 0x77a223c379088d 0xdd41d341df831e 0xb160c982c4874f)) (q (w 0x16aa305c5290c15 0xddc1ef45ab8a4e 0x15ae292856a87bf 0x15b22b4c5250ad1) (w 0x14942b7456d8a4a 0x16b629385ac8adf 0x20722d4c5270b51 0x6444774a1986b2))) (q (q (w 0x239e0ca88e691df 0x254249cc3751271 0x62410649518a52 0x21c60c78870841b) (w 0xe722fac5210be9 0x624107439d86da 0x157e28e855e841f 0x17ca2fbc5210bed)) (q (w 0x62c15745f38a42 0xab60c582ac855f 0x6fa155c18b0555 0xdc421f41bf830e) (w 0x82e0c4820a887f 0x7020e1c1870385 0x63428741c1830e 0x14360c6850c8a1f)))))) (q (q (q (q (q (w 0x2352288c18d0a21 0x6444b148d5820e 0x7fe0c481fe92c7 0x25724a5c36f1295) (w 0x193c000495d86e2 0x194632880008c9f 0x2324c6490001 0x196c0cd40018c96)) (q (w 0x196e32e819a8c97 0x66a32ec65f0335 0x198c0cd465f8cc2 0x1986343837c8337) (w 0x1a7a1bec68b06f9 0x1ad434846638d6a 0x195e35a86568d0f 0x19aa333c6b50ccd))) (q (q (w 0x1adc324466b8d6a 0x196e35b865a8c93 0x2330c6b70cc1 0x1acc32e40018d66) (w 0x1a2635986888cbb 0xdf232fc6a90cbd 0x1a74327437d8d52 0x1a2e34e868c8c9f)) (q (w 0x19c232ac6830ca9 0x1a0c33b46718d06 0x19e634186788cef 0x1942340c6830d01) (w 0x63c00a46518d06 0x6560ca8014831f 0x520c8c1910029 0x67c00a41938326)))) (q (q (q (w 0x1a0e39f8014833f 0x52346c7470029 0x1d2c00a46918dfe 0x1a7e3a180148d3b) (w 0x6b200ac6bd0029 0x340d64007800e 0x4600881ac801b 0x143a0d6c7310359)) (q (w 0xdcc286450f86e6 0x14461b985108a1b 0x1432287c51b0a1d 0x146c288450d8a36) (w 0x52e3de814a8a23 0x146228ac37b0a29 0x148c47345198a46 0x1ace22e89508d53))) (q (q (w 0x6b20cac37b0329 0x1f0434141ad8f7a 0x1a363e4868c8d07 0x1a72348c70b0d21) (w 0x1f1434f469d8f9a 0x5636380148d3f 0x135423b816d0819 0x1ade1e98a0a8d6b)) (q (w 0x185a35ec1351349 0x170431786c786b6 0x3400381928dff 0x1cc61e984d48e17) (w 0xd041af473f827e 0x1d1e1e984ce8e87 0x17723a5c3d312b5 0x22223dec44901b2))))) (q (q (q (q (w 0xc641b148e7875e 0x155c2ac888892a3 0x282e2c9862c934b 0x134250dc065044d) (w 0x193c33a4a1d9066 0x24f622d893c943f 0x28862ee845d0bc1 0x82a511c3d312a9)) (q (w 0x228433786450282 0xe4c11883eb0d16 0x133c26a804f0732 0x102420385770afa) (w 0xf4c38f87550eba 0x289e1a78652944b 0x210a514c13509a5 0xe4c3424a2b8722))) (q (q (w 0x138c4af4a2d8732 0x279e21789e6945f 0x177a518c0d30891 0x10bc2ef4a338c16) (w 0x28de1e989f4946b 0x186251cc5f90c75 0x10742044a3b861e 0xa644994a3d8112)) (q (w 0x28fe1e987629267 0x2322520c29905f5 0x2322521c10f0222 0x7b417c4a458746) (w 0x292621e894a948f 0x16fa525c0f102dd 0x17243184a4d8b26 0x246e2c8891a8b93)))) (q (q (q (w 0x16b2527c5910b0d 0x63a528c58f047a 0x13426a4a53805e 0xe4c4a54a558812) (w 0x3dc4a54a578732 0x296e099817094b3 0x259a52ec5930c5d 0x4c44b34a5f8256)) (q (w 0x16742cd888894c3 0x29961cb840a94c7 0x26da533c42f0919 0x135c31d49b781b2) (w 0x1d7c1c785ff14d3 0x10643b285010eae 0xe64027895c94d7 0x28942be881f0812))) (q (q (w 0x106438f875d07a6 0x144c2d78a0e944b 0x1a842878a250ec6 0x14042ad84d90d16) (w 0x1d543ae87590c2a 0x14ac20c87650ece 0x1984349839c941f 0x207c204855b003e)) (q (w 0x1d7426c84190c2a 0x27f429583e10eaa 0x14041e9846b0ece 0x2912536ca6b0832) (w 0x11142c3884307b6 0x24fc39085130b5e 0x27f45078a6d0ec6 0xf843b287670ebe)))))))) (q (q (q (q (q (q (q (w 0x29a4280472194d6 0x1c842f189fd8832 0x283e26b863c8e43 0x1da234bc697087d) (w 0x2f432847218e42 0x15ec26a8053148b 0x29543284a6b87a6 0x14342e880bf1296)) (q (w 0x1a8431e859114d6 0x136c26c868b0d1e 0xe5c1c9839909ae 0x106423884730a02) (w 0x10dc38f87550eba 0xe7252ac75b0eb2 0x102440f8a6b803e 0x13242e54a6d8832))) (q (q (w 0x29b41e9850d1216 0x198434586930d42 0x1d742df85510ab6 0x106426c84db0eaa) (w 0x11ac3b389131217 0x140c52a875b09ae 0x1d6c39087690eb6 0x283c2c8890a8e43)) (q (w 0x242e3b3849d0ece 0x295627884f3071d 0x16fa537c90b12f1 0x15dc536881f0a5a) (w 0x24fc3b183d30a5b 0x29c624e84ab0b22 0x13fc26b87650c7a 0x1d7426d86610d26)))) (q (q (q (w 0x25e425584a50eaa 0x1d9c3ad872114de 0x73417e47218ed2 0x101c3498a6a94df) (w 0x12ac27f86610812 0x29d62f2862c94e7 0x15742e281e70c2d 0x185c2a8850c94ef)) (q (w 0x66c16782d30b9a 0x166c34586a114ee 0x129431686310b3a 0x10642f289d90956) (w 0x29e626e85e51416 0x186421b84c914e5 0x14342f483130b96 0x9fc34586a10336))) (q (q (w 0x170c2a8855d0ab6 0x136426d84190b7e 0x1d9c53c872094f7 0x29f63ae87550e3e) (w 0x5dc3a9881d10c9 0x12bc38086df02f2 0x1b7e282850709be 0x1c7c53c890b0ed1)) (q (w 0x25e43b3875d0eaa 0x9b41b487528e03 0x18f42c885c314f6 0x25e426b84190dbe) (w 0x1c7c3b38a790ed2 0x66a36fc75d0eaa 0x14c42e285e903c6 0x165c2a8850b107a))))) (q (q (q (q (w 0x14b620c852d14da 0x11cc26a804d1489 0x102400f852d086e 0x1c0436f83d3103e) (w 0x1984345868f0d26 0xea44bc84db09b2 0x1d543ae841914fa 0x112a296c7670e3e)) (q (w 0x34e248848b01a6 0x16bc36fc39f0a89 0x29ac20347018a26 0x16bc41c471f8812) (w 0xf4c485c7631073 0x15443b08a73073e 0x127453885bf0a9e 0x12ac330869309fe))) (q (q (w 0x136426d87550eba 0x144c2c34a458b22 0xd82536c5af14d7 0x291431e4a7184da) (w 0x237426e876909ae 0x25e43b3852d0eca 0x1d8c380893e8ed3 0x1984349871f07a6)) (q (w 0x16442df854f0ab6 0x1d8423587550eba 0xe14515881e8e03 0x144c2c38a01079a) (w 0x1c0438f8a3f0b5e 0x1d9c3af87570ec2 0x1984349841908d6 0x17d2349c7550eba)))) (q (q (q (w 0x20f4380c61b05aa 0xdf435686930aa2 0x1d543ae87210752 0x137426c84db0ece) (w 0x1da4296876512f2 0x17fc22085da8d27 0x1c0638086148e43 0x207a3abc8ff0c31)) (q (w 0x242a49fc4710992 0x1d943b0850f144a 0x1d543ae868b0d42 0x1ab4380854f072e) (w 0x24fc1c8839306fa 0x137426d87550eba 0x1d9c349875909b2 0xdf63b4852d12f2))) (q (q (w 0x1772296c10d0921 0xf9420346938c02 0x6c32846ad87ce 0x1d56205840700a2) (w 0x5ba3aec17b06d1 0xfac4f9476181d6 0x1da62a885bf0b8a 0x242e29783910921)) (q (w 0x24fe1f583e50aed 0x282a4f9c6530d49 0x23340924a258bca 0x15341dd85469457) (w 0x18ec2eb8334947f 0x26e64dc860a948b 0x144c53583ef1401 0x29ce2ea86389403)))))) (q (q (q (q (q (w 0xe3a53cc3a30921 0x51419b4a7b8742 0xd8253fc22314fb 0x10bc2384a818686) (w 0x2a1630886309507 0x16b2543c27f0335 0x2a262c785870432 0x2a2e1c3839f01a5)) (q (w 0x173a546c0eb14cd 0x2a4614c8a8f885e 0x1d6a549c0eb02e5 0xafc17c437d86fa) (w 0x5bc54684d0952b 0x2a5e32986b0951b 0x83254cc5e30c41 0x173a54dc65d0cda))) (q (q (w 0xdc0ec4a9d8552 0x124254fc5470a8a 0x188a550c39f0972 0xe3a551c503092a) (w 0x141a552c4b9096a 0x158436f4aa7892a 0x15141dc89c68dbf 0x130425f838e938f)) (q (w 0x2aa62748504897f 0xfd623083f5104d 0xe3a555c5a30c79 0x12544c74aad8b42) (w 0x124429f82fc955f 0x18f2558c10d0c4a 0x18143104ab38b4e 0x2ade227868e956b)))) (q (q (q (w 0x18f255cc6050c75 0x3541634abb8b42 0x2afe1998abd866e 0x82a560c5af0a2d) (w 0x293a561c64b0cd6 0x28243ad4a4f879a 0x117429f848e9413 0x434312862305fa)) (q (w 0x2b1e217848e958b 0x26fa564c2b10669 0x135c20c863d0b22 0x25e4504837d0eb6) (w 0x1064526437d8eb6 0x28262c88a0e937f 0xdf2524c4351491 0x11fc2a2437d955e))) (q (q (w 0xdf61be875a9597 0x18e2566c5fd0c45 0x2a0c2ed4acf8b22 0x17f415c85de9507) (w 0x2b4e1a6835e95a3 0x16323dec7bd0bb5 0x7d42b64ad58a12 0x2b6611e822495af)) (q (w 0x17da56dc6030c45 0x2b762e585d105a2 0xe3a56fc5a30c71 0x17943184ae19232) (w 0x2b961c384f695c7 0x2b9e13f82810ca5 0x6d62ac81b50a61 0x1702574c12b02e1))))) (q (q (q (q (w 0x2bae1b2854f04da 0x5ec1b34aed8c42 0x1a2c35785f295df 0x2bce1f7892695e3) (w 0x2bc257ac54f0a95 0x123257bc2d708aa 0x176a57cc445021e 0x18b257dc4410bf6)) (q (w 0x130a57bc63315ee 0x20ba261c3850712 0xb0c19d4afd81fe 0xaee15d85de95ff) (w 0x14ba580c68b0d5d 0x11642254b038762 0x15141e28842960b 0x2c261fb838e960f))) (q (q (w 0xd8a585c3890b55 0x16f6283861b0b7a 0x11c2586c43708e5 0x15442e24471886e) (w 0x2c464338334961f 0x188a589c29905f1 0x180431d4b158c0a 0x28f61e98a3c962f)) (q (w 0xd9258cc2410c71 0x118c3044b1b84da 0x10642e24b1d8c42 0x2c8644f8616963f) (w 0x2c8e325866b041d 0x93a592c21d066d 0xc643c04b2783f6 0x2cae289858e9653)))) (q (q (q (w 0x99a596c28d04d1 0xf4c2694b2f83f6 0x2cce25787809663 0x298a59ac41b0a09) (w 0x19422adc55b0aba 0x2b4a59bc1370276 0xb543184ad38626 0x192a59cc34d06be)) (q (w 0x193a59dc26f04ea 0x66a59ec139027a 0x1c9259fc26f04ea 0x2d063bc8011001a) (w 0x2d025a1c3170ca5 0x11642ed4b41800e 0x2641344b4588c6 0x2d2609f8966968f))) (q (q (w 0x9aa5a5c21f066d 0x151a477c26911de 0x11645184b4d8392 0x2d3e15c83329463) (w 0x163c2c483f107b9 0x1c06580870096a3 0xdaa3bcc7791681 0xa3c1b44b018522)) (q (w 0x2d4e16183349683 0x2d560b380c902d5 0x2e40fb83c912d9 0x2d66120863c96af) (w 0x2946535851314a1 0x29ae15c85fd0bb9 0x25525adc60f0c59 0x72413249e793ce))))))) (q (q (q (q (q (q (w 0xcdc06a833296bb 0x2d8613e824e96bf 0xc1c44f84bd0dd9 0x2d960d7825096c7) (w 0xb1a5b3c2a50b99 0x3440c94b6985ba 0x176c16e82c496d7 0x16643174b6d8bc2)) (q (w 0x12341dc83a68b33 0x8bc4744b6f8926 0x2dce1418a8096e3 0x9aa5bac1d305f9) (w 0x7625bbc191031e 0x7662a2854d03e2 0x1dd25bcc34106c1 0xe7c0ec4b6396c6))) (q (q (w 0x163c56c858696f7 0x2df621386c895b3 0xbea5bfc02b024d 0xbf40ee81a30592) (w 0x6ec0d988e89703 0x18e41fd84f68367 0x153c2e04b838c76 0x23643ff4b858c4a)) (q (w 0x178c24a861e970f 0x2e2e15282ec9713 0x23a25c6c27b1429 0x9421b9c3730a36) (w 0x1acc31c4b8f8116 0x2e4619b83350b02 0x2e4e01780310a99 0x93a5cac5e50c2d)))) (q (q (q (w 0x9042d54b9784f6 0xc9c0d78b129733 0x6bc1264b13849a 0xa6c1a283269737) (w 0x2e7e0d782f6973b 0x17325d0c53f03b9 0x168431c4ba38a16 0xde455287bc974b)) (q (w 0x2d142fc85db174a 0x2e942938638974b 0x2e962fc86230bf2 0xfc62c483f10b1d) (w 0x1e8a5d3c4790f79 0x2e5e24a8b97131e 0x2ea63ba88790dd9 0x17125cbc095172d))) (q (q (w 0x2e5c1be4bab883a 0x7d40fd821f06ca 0xf142b681a3058a 0x2e5e2ee85db01b2) (w 0x3c45d6c09502e5 0x2ec63ba86ed175f 0x6e41284bb392f6 0x2ede20e86ca976b)) (q (w 0x15b40d183370589 0x176c1e285dd01b2 0x2044c78ba89773 0x29fc0c04bbb892a) (w 0x11ec5dd8039033a 0xde43de84bd08fa 0x3640d182c5168a 0xd8223dc5dd0bb6))))) (q (q (q (q (w 0x3fc2394bbb84f6 0x2efe0408170977b 0x51a5e0cb450f79 0xfbc1f983db02d6) (w 0xdf45d985910b1a 0x12f407383f10b62 0x276c2a7847b1782 0x68c5dc836503ee)) (q (w 0x15b40fa85dd01b2 0x2d141e2838f172e 0x11ee29285db06f2 0x10225cbc0951341) (w 0x24541be4bb3812a 0x2f064c787749773 0x272a23dc47b0c41 0x11ec5a285db174e))) (q (q (w 0x25c41be447b8c46 0xcdc5e1c12b174f 0x2f1e20c8408978b 0xc9a5e4c3970819) (w 0x193c3374bcb8686 0xa343d64bcd8416 0x1c3464bcf8da6 0x1a5e8c7fb001a)) (q (w 0x1c2a5e9c289050a 0x1ca25eac289050a 0x2f5e3c8800d000e 0x1c0c8818f04c9) (w 0x294a5ecc1ad001a 0x294e133826500be 0x294a5ebc01117ad 0x445ec4bdb96be)))) (q (q (q (w 0x2f6e5ed833697b3 0x116c2254bdd8422 0x2f8620e892097bf 0x2f8e31c84670c0d) (w 0x443964be58c7a 0x2f9e3d38007001a 0x1e825f4ca3f0749 0x151a5f5c7a9072e)) (q (w 0x35c2ef4bed8a26 0x168c5f18aaa97df 0x2fc622d844897c7 0x18e45f9c3fb0b55) (w 0x2fde43d8bf58c76 0x2fe6135821511dd 0x8545fdc5a30b11 0x84419b4bfd8b62))) (q (q (w 0x30062d8864297ff 0x300e26e84df0e39 0x1b62602c6a90bb9 0x1c12603c71b095e) (w 0x143a604c78d09be 0x101a605c6530d46 0xf4c2044c0d87a6 0x30462228b6e981f)) (q (w 0xbfa609c3910819 0x16c45a84c1583a2 0x30662d7854a982f 0x1b4a60dc5e51019) (w 0x1dea60ec6d70bca 0xfe403f4c1f8a16 0xcda1fcc0af016e 0x119408f4c218472)))))) (q (q (q (q (q (w 0xae44204465824e 0x18e410f8bf29083 0xa240d64bf38c76 0x305e10f8c169847) (w 0x163a423c5b1108d 0x178c51a4c25843e 0x237e60188de946b 0x44a5f7cbef16a5)) (q (w 0x9a2613c48d1356 0x2d1a614cb9303aa 0xf042144c2b838e 0xcc13443f787ee) (w 0x30be3208c2d805a 0x30c617e82f916d6 0x188431183c513b5 0x118c1c389dc9867))) (q (q (w 0x239a4eecc330c12 0x8cc0f382d307ce 0x1704317862d0b7e 0x10ac1c2842c87cf) (w 0x8f412082648857 0x184114442d8c82 0x15442e048e784d2 0x30de2ea8516986b)) (q (w 0x102c1da80190075 0x6620d80a50a0e 0x15e201dc48105f9 0x141d340a5840a) (w 0x20e21dac44b01a6 0x151a61cc3c50772 0x1ac42fa4c3b8ac6 0x30fe2b0838e987b)))) (q (q (q (w 0x1d6a620c0670299 0x128c37648dd91ba 0x127c3f64c43893a 0x1baa622cc430df2) (w 0xb22623c7d3095e 0x312616e85d701b2 0x1782625c3970a65 0x311c3ef4c4d885e)) (q (w 0xf4c4084c4f988a 0x314e16e82f898a3 0x2ca455c8ab1109 0x16cc45e4c558792) (w 0x122c1dd89a2917b 0x3166142836498af 0xb22030c06104c9 0x316e17e82f901a2))) (q (q (w 0x31760fd808104c5 0x123a62fc3a70921 0x42c0934c61874e 0x88443a4c63807e) (w 0x186030826890eb 0x18f402c83fd00f9 0x9a2632c16502d6 0x170a633c1f503e2)) (q (w 0x18946274c698506 0x7245ec4c6b892a 0x2daa636c5230a2a 0x31be19a8337043a) (w 0x170a638c5b30c85 0x1fa639c4d71226 0x38c0944c7580ba 0xa642f182e098ef))))) (q (q (q (q (w 0x54c194863101b6 0x23432840db8692 0xdec28c41538d1e 0x1aa61bd86a88a33) (w 0x2f7a23ec47d1461 0x14944ed4a3181ae 0x22c62d888b093b7 0x311a580c17d1601)) (q (w 0xddc5794bdf9886 0x1c2e008870a95e7 0x30525aec5b316b9 0xd645b14c158222) (w 0xdce0c6837296c7 0x21d25f1c1a717c5 0x2442d48758b62 0x27a646889e890b7))) (q (q (w 0x2bc234bc3710d2d 0x6245e64af18a42 0x30ce46c8c32979b 0x298a562c4b51589) (w 0x14742ad4a638a3e 0x6ce0c381b28ab7 0x27a4d2c51d1349 0xf7204ec09d0006)) (q (w 0x27e2c3858900d2 0x2fba385c1ad0e15 0x16bc5284bef8586 0x28062d78a0094a3) (w 0x17725ebc79117ad 0x2222621ca210c16 0x142c2984c47846e 0x31ee01281be98f3)))) (q (q (q (w 0x1aea63ec41b0dad 0x8f41144c7f8836 0x1cb2640c26500c2 0x27a641c00f0026) (w 0x321e1c58c858a4e 0x10bc5b74c898a46 0xb2400281dc9917 0x323e1cb880a991b)) (q (w 0x30ca648c02d05f9 0x35c2f04c9383a6 0x2f9c109819e992b 0x320e64182b50582) (w 0x294a64bcc9305f9 0x28fc2b74c9980ca 0xf345e3456f8a8e 0x327620c840a9937))) (q (q (w 0x327e4058551102d 0x16242c380690449 0x27ce4f9855e80d3 0xad42fe8c9305f1) (w 0x16241f885ac9927 0x201c2a888129943 0x20142a8880e9947 0x2dde0088b76994b)) (q (w 0xa240d68bd3001a 0x443414ca7850a 0xa241428bd3001a 0x34008869c9953) (w 0x1532655c7ff000e 0x10bc3984be997d2 0x1f742f287e0995b 0x32c61e48048995f))))))))) (q (q (q (q (q (q (q (q (w 0xcd2659c0cf0669 0x69c46b8a1b9436 0x32de08682fa996b 0xcca65cc4370b95) (w 0x15445d54cbb847a 0xa3404d8ca6997b 0x340088194997f 0x1c2a660c523000e)) (q (w 0x440c74cc38562 0x331e22e8608998b 0x1c6a664c41d0da5 0x9541b24ccb89c6) (w 0x8bc5614ccd91ae 0x197e32f867c999f 0xd9233ec5e50f01 0x19c0a34cd18512))) (q (q (w 0x2f6a669cb5f066e 0x2a2266ac21f0b62 0x2a261bd83770702 0x335e097812d0ca1) (w 0x1a3c66cc0ef0ca1 0x162c560858c99b7 0xa3c1488cc29583 0x2a5401982fa99bb)) (q (w 0x330c17d4cdf857e 0x338e01981cb19c3 0x249a672cae70d1d 0x123424988af0772) (w 0x2f945858606915f 0xe8c2a5460797ea 0x188a493c5150d52 0x3242585c60308c2)))) (q (q (q (w 0xefc3124c91805e 0xac43044ce78782 0x7441354609857e 0x33ae2d8858e99d3) (w 0x33b642385b111f1 0x33be303824117c9 0x33c665082410b11 0x1732679c1f50add)) (q (w 0x43c17d4cf59532 0x33e60e982f899ef 0xbec17e81cd1985 0x33f6240811499f7) (w 0x28d62688a350c61 0x185258ecb1d0c49 0x33fe531855b0942 0x1bc400680110db9))) (q (q (w 0x1a7a378c6f1000e 0x1fdc008800d000e 0x34060e282fc8fef 0x642681c21116bd) (w 0x310a682c011000e 0xacc17c4d079982 0x342e2fc86209a13 0x343607f80f10dd5)) (q (w 0x343e3b582050ef9 0x26363f5898d0ded 0x3400880070e71 0xbc11482669a23) (w 0x4cc3824d138006 0x1b8407987729a2b 0x3c43794d0d9a1a 0x303c3be4d178372))))) (q (q (q (q (w 0x346e00680149a33 0x1a0a688c7e51a21 0x1fcc0068011000e 0x2f460088bd09a3b) (w 0x1b0c3c980871769 0x348604a885e9a3f 0x348e3c081b91011 0xe5c692c0950819)) (q (w 0x34a607f82f09a4f 0x944126804f16e1 0x34b60f6826a9a57 0x21a429885e31265) (w 0xae434949338c2e 0x2fee10c8bfa9a5f 0x942698c3910071 0xc1c1af4d33812a))) (q (q (w 0x34de15182f29a6b 0xc9c19480530419 0x34ee1fe85ac9a73 0x34f6083810b0321) (w 0x2eb269fc26d1a65 0x2343274d4181d6 0x35164a7870e9a87 0x187a6a3c1310651)) (q (w 0x20126a4c5290a4a 0x102c204839707a6 0x35362c980a49a97 0xa4a6a7c00b0589) (w 0xa4e05a80b103e6 0x27a26a8c28d06d1 0x354e1bd83790706 0x12326aac2bf0bbd)))) (q (q (q (w 0x71c1344d5781a2 0x356e04381709ab3 0x289a6aec4e50d15 0x107c6234a27869a) (w 0x1412623c5c50b82 0x1a3c20f8d5f8ed2 0x1a2a6b0c4a50956 0x219a6b1c4a50956)) (q (w 0x359603082690132 0x17d46b3cae70d61 0x186c30b84a505ae 0x16546b14d6986be) (w 0x10646b1c5bf0a0e 0xa2c39a4d6b8336 0x10644904d6d850e 0x139416a8af09adf))) (q (q (w 0x2474317835f09d2 0x13943474d718b26 0x359c2f94d7389d2 0x12ac4c54d7585aa) (w 0x35762748d5c9aef 0x18526bcc5c718b5 0x74c6794d7b8762 0x740e148819102)) (q (w 0xcd200ec24d049e 0x106443241c3856e 0xcfc19e8b4299e7 0x2d0e13d836110ae) (w 0x194a5adcb5b0a01 0x326a181c30d0606 0xd45f4430d8102 0x8741994d7d8a9a)))))) (q (q (q (q (q (w 0x36060a188849aff 0x25da6c1c06d02c1 0x28fc1c74d858b22 0x7422b883c9b0f) (w 0x192c25286670a06 0x8145a1833f0d1e 0x215c18b831306c2 0x362618b8a62803b)) (q (w 0x14126c5c4190fa5 0x14c2315c5c30c56 0x31ee2a8899718f6 0x70632586670381) (w 0x99a2cfc3eb0b3d 0x25c4694d8d8442 0x12942558a6291a7 0x2a1654285029b1f))) (q (q (w 0xd7c6bb86531ae6 0x2a141af4d9195a6 0x4ee09d86449b27 0x1e841a1889506bd) (w 0x30ee0e48c3a9b2b 0x27226cbc5b10a26 0x27260fd87a10686 0x15e26cccd970e69)) (q (w 0x27243c54d9b8b26 0x36764c787d29393 0xb9469c4d9f892a 0x1974284866d0a62) (w 0x18bc2c8859d0b12 0x153c18083050686 0x367c31186250bc6 0x1ccc3ea87d910fa)))) (q (q (q (w 0x36863ed85b1048e 0x144c2c8864708f5 0x1dcc6ca8da1116a 0x191e3ed87a10686) (w 0x34e26cac87d0f41 0x2a04116865d0cda 0xd0c39987d51796 0x1e846ca83050602)) (q (w 0x191c3b987dd054a 0x10bc39f4647848e 0x36562f18a5c9a73 0x18bc2a78b890a0d) (w 0xd0c2c989bf0832 0x1e8443e88950fa6 0x4fc19446478c8e 0x191a6d0c3431713))) (q (q (w 0x5ba323c78b1392 0x2eaa4e4c32905ce 0x28842244da38506 0x13b459a4da58bc2) (w 0x77a6d4c70d1b4f 0x15d42694dab83da 0x137451a45758c66 0x36543ed4dad827e)) (q (w 0x36563da85b1180a 0x2cba481c9030d91 0x2cbe0b8832b0102 0x9a26d7c17906d1) (w 0x36543214db18102 0x36ce68681729b2b 0xa34364808912b2 0x2243ae86c89b6b))))) (q (q (q (q (w 0x36e64738b5c9b6f 0x36bc6868db702e5 0x1e2c098870d1b6a 0x259c3644daf8c8e) (w 0x19046d78b2f051a 0x36563c586471b2a 0x25d42aa8d5d0335 0x5c26ddc593137e)) (q (w 0x36bc6dbcdb51b6e 0x1e2c1a4870d0c8e 0x36dc3864d959b2a 0xa9409f8b890692) (w 0x6bc1314daf8ee6 0x1e2c6d787dc9b6f 0x1f4a6cac6471b2a 0x109c4e64da79b4e))) (q (q (w 0x1dcc69a86ea9b5f 0x36fe07d86449b7b 0x7ec0d78db504c5 0x5cc040832705e6) (w 0x1c344ac8d0d0ee6 0x365414c86470d7a 0xa343ae4db58f16 0x21409b88e89b83)) (q (w 0x5cc0b7830b009a 0x36d41a3834505de 0x1bac3b98dc10d92 0x1af438689591a1a) (w 0x1ccc3c58d950532 0xc2e32387b30faa 0x27b431d83fb097d 0xd8c44a85f90c46)))) (q (q (q (w 0x1ed43eb826d0c8f 0x36563d0830b0fc2 0x5dc36482830c8d 0x1f843d087b50fae) (w 0x22541b146478616 0x7c42d08c809b6b 0x370e3118d0b097e 0x37162d989230fb1)) (q (w 0x90c0b38b5514a6 0x28fa6e3c7b5047a 0x37263ec81c90a26 0x1f5c2d0838f1246) (w 0x223c0934dcb8f6a 0x130c68981ef02ce 0x372c2d58c8107fa 0x1f7c6e387350bfe))) (q (q (w 0x180431e85e30bf2 0x371418587e10c76 0x178c2fc87df112a 0x130e18587e10c76) (w 0xcf4447c41f19c9 0x23ec1af8505094a 0x1f7c44a85e30c32 0x1f543d989ed0c72)) (q (w 0x344e3d087730e66 0x2172170c0e305c1 0x1cd443d82670102 0x35a26e2c7b5180a) (w 0x22546e488fb0aa2 0x6846e185ab0fbe 0x18d460282e11b8a 0x13cc1d487d31a26))))))) (q (q (q (q (q (q (w 0x365426184d714aa 0x1ccc3eb87d50c8e 0x1f843b9878b0f6a 0xb862e387a10616) (w 0x29c2261c0890d91 0xb8438687a10682 0x168c39a46478f16 0x344e0988b2e94e3)) (q (w 0x178c3ef88951245 0x16cc60288b30fb2 0xd043238d130d52 0x1e2c3da82e10e1a) (w 0xb863d0830b0fc2 0x5bc323c32305dd 0x34343b983071b7a 0x1e2c3d082e10dd6))) (q (q (w 0x344e26f89fa85c3 0x192a2fbc4510bed 0x125427d46678cce 0xa2c3128d958d92) (w 0x19126dec7d303ea 0xcb407a80fb009e 0x370e09f882f10ba 0x1f626e2c6050e69)) (q (w 0x371e28586430b66 0x26b62a789ad0a0d 0xa6415282e10fb9 0x2a3a170c7730f16) (w 0x370c3254a8f8bc6 0x1ccc3ea87b3060a 0x192a6e4c7a10ee6 0x1ecc6e18dcb8502)))) (q (q (q (w 0x37241b187330faa 0x1dcc5c4833f067a 0xb863c582e10f42 0x2e2613381fb0655) (w 0x13ea6e1c4270b85 0xa343648959189e 0x137c2824dc98fa6 0x1c343e984271b9b)) (q (w 0xb8414686c91b92 0x373e26f89789b93 0x37266e4836505c1 0x1b2426b8b350fa5) (w 0x2ae439a4dd1851a 0x37241b28289050a 0xc2e170830b0fc2 0xc2c1708dd106c9))) (q (q (w 0xc2e07d817285c3 0x5ca6e4c27b1501 0x5b41794dd185d2 0x4dc09d4dd384a6) (w 0x6c46eac64b0277 0x2e746e98347036e 0x25c25cec32d064e 0x3d46df4dd7827e)) (q (w 0xb846eb87589b7f 0x6c449742e18f16 0x37660fe8203036e 0x18c26edc4ab0a01) (w 0x6c44744ddd89ba 0x17342fb85d09bbf 0x3786358850d0bef 0x378e32586530cc6))))) (q (q (q (q (w 0x17d26f2c5131749 0x2943ed4de788ae 0x13c43de85090a26 0x17e44f68a390b22) (w 0x17a42e640a58fb2 0x13c6350819b0a1a 0x1d626f4c26d04a1 0x24f45704deb812a)) (q (w 0x350a570c3870712 0x3641624d438122 0x143c6a186a09bdb 0x37863518de08d43) (w 0x361a2afc3b10abd 0x361e2d785130bfe 0x30f632984551879 0xbba6f7c09504a5))) (q (q (w 0x14642a44df19a1a 0x21f43c54c199832 0x9fc6dd4df38fc2 0x190c3ec85b10fb6) (w 0x1ecc5408a8518e2 0xd0c3e987330faa 0x2a163ef878b0626 0x35cc09b86770559)) (q (w 0x8b46bb8b2f1796 0x364c5408d9104da 0x1ecc54286410686 0x1e2c17187330faa) (w 0x171c3ef8313062e 0x364209bc7d305c2 0x1d641a18a8104de 0x1ccc3ea87b3026e)))) (q (q (q (w 0xc5c3c587e10fa6 0x141a09bc7df1be6 0x194c6b984ab1af6 0x2b8c540862f046a) (w 0x1ccc3ea87b30686 0x1f743ef878b0fa6 0xc5c1898137195e 0x4de3f087df1be6)) (q (w 0x9be09f873b1b59 0x164c2df85531ae1 0x16c43ec87db0832 0xd0c3d9864318e2) (w 0x4dc306878b0fc2 0x162a542c7d30b8e 0x30c2186c267061a 0x21d41868215113a))) (q (q (w 0x12ca186c6410f6a 0xc32259c6610d36 0x18942a785bf0b22 0x9b41708507092a) (w 0x1f8409b8a851502 0xc363e984190f16 0x1a6e2c989ad0b7d 0x1f8420c830d0fb6)) (q (w 0x162a186c7d3026e 0x1d6243ac2390482 0x1f841a1830d1776 0x37243ac430d8f16) (w 0x277e4ef8aa2935b 0x2a163c58a810fc1 0x1d641a1813f165d 0x1e2c3f08a8504da)))))) (q (q (q (q (q (w 0x1846168b6a950b 0x2a8e0e98b7505f2 0x1f82597c50b1b35 0x1e84542878b1b92) (w 0x32be1a189de950b 0x9fc6dd85eb0c5d 0x1f6c2c98caf1502 0x1ecc2d985b10fb2)) (q (w 0xd0c3e987330faa 0x1e2c54289ad0fba 0x1e8418681370fc2 0x30cc16e89dc826f) (w 0x17ae0308c30861b 0x35824d6cd6906c5 0xa0413f833d0ca6 0x263a542c35f0c36))) (q (q (w 0x4144424caf989e 0xcf43338c7a820b 0xd7c285828104fe 0x1f642a889ad06c6) (w 0xb8417187330faa 0x2122333c78b0fbe 0xd8c61a841f062e 0xd84432833f067a)) (q (w 0x1e2c39987d51093 0x154454249ad8ae2 0x2b9c6b0898e950b 0x1f543d98a850626) (w 0x1f643ef85710e66 0x1f7c3c587d9135a 0x9b467987d2935b 0x1f4c3da89ad1546)))) (q (q (q (w 0x189c3ef82e10eb2 0x18e42528994935b 0x30d42118591188e 0x2a162a8836110ca) (w 0x1f543d9827f1ad5 0xc4c18b85510e66 0xc5c1898a850fa6 0x1f543d987d90cce)) (q (w 0x1f7c31387d30e66 0x18e42798b98950b 0x9b45bc870d0c76 0xbe444085190baa) (w 0x74c3c587b51546 0x26b43ed8a8505c2 0x22063ac81370f42 0x14124d6c5a313d9))) (q (q (w 0x9b4542c41918e6 0x342c1e28ad69733 0xf1452a4ad79146 0x311e4518d0b1472) (w 0x71461982151b89 0x162263dc26904ce 0x30cc12f860514e2 0x1ed447c8c31038a)) (q (w 0x17aa12fcc7b0c86 0x145c2fc8a719866 0x190c3da8b9904be 0x26b46cc425f85c2) (w 0x295427b4b999926 0x18e431d85a11616 0x316c55a86050ac2 0x1f5c12f81d31732))))) (q (q (q (q (w 0x97e17087d30f6a 0x188a503ca070c79 0x2ad4302856d078a 0x13ec4d785309617) (w 0x35b462d86c9035e 0x1f742858dbd1616 0x1f6417087d315ae 0x17e45388642935f)) (q (w 0x140c20f8ab694e3 0xa8424a86530a0e 0x8ac2e685cb0c4a 0x178c2a785530aaa) (w 0x71461985310e6a 0x1f543d98c5b035e 0x1f643ee82e10e66 0x68c5854ab78f16))) (q (q (w 0x1f742858ab71733 0x1ed43ec89af14e2 0x36524d7c7d305c2 0x29c664988a31ada) (w 0x2a8c53885191af9 0x1f6c4d781d316ea 0x1ed43ac888104be 0x97e09b87d305c2)) (q (w 0x144c349c2b50d25 0x29545bc870c9103 0x1f624d7c7b50fae 0x1e2c39987d51092) (w 0x15c43ef86270fa6 0x97c3d0827b026e 0x29c62d08d869093 0x1c3452a863d0c76)))) (q (q (q (w 0x73451f83610682 0x1e2c3da87d70e6a 0xb84440851304f6 0x6bc0fd824c9863) (w 0x6842d1856f116a 0x30c613d85131862 0x12942e5844f0a05 0x1a8c347850d0bce)) (q (w 0x21945a1841f0846 0x21242958c310fba 0x1f543d9857104f6 0x1e843e9878b0e66) (w 0x21263ef825f026e 0x185c30d84550be9 0x2d0e04586c88beb 0x219420f84230039))) (q (q (w 0x1f7c42487db04f6 0x1e2c39987d50f66 0x1f4c3d082e105c6 0x3614034401d84be) (w 0xd043868c470a2e 0x1e2c3da87d706c2 0x315431240698fa6 0x125412786c90102)) (q (w 0x8e411d840f084e 0x1624282850303f6 0x18f428b84d7135e 0x1e2c03485a313da) (w 0x1a613d82470fa6 0x2704424c3b90a95 0x26bc39a8561039a 0xb8431c863d0c0a)))))))) (q (q (q (q (q (q (q (w 0x21242624c318f16 0x1cd430184bf039a 0x1f5c55a86210c4a 0x295448c48498f6a) (w 0x16844248561071e 0xd841a0870d1862 0xb843c587b50fae 0x15844e886249093)) (q (w 0x168c31e84d7135e 0x1f4c3c580691092 0x1e8409b801d04f6 0x1ac42fb406984be) (w 0x1440d986530552 0x15f442f824d03ca 0x1ecc3ee850b06c6 0x6ce10287330faa))) (q (q (w 0x6cc2fc8ae10f79 0x14541b0833f067a 0x189c3da87d70fb2 0x6ce3ed827b0c1a) (w 0x158452a89b30c7d 0x1cd455a86050a9e 0x1c340528519138a 0x1ed43eb8bbb0682)) (q (w 0x1f4c17081b30a56 0x2e6c62d42a98f16 0x69c13d82e10c7f 0x1c343c5852b014a) (w 0x6cc1548bbb0682 0x7403487db040a 0x4dc3d0878b04be 0x15842608624803b)))) (q (q (q (w 0x296285857c80d3 0x1d640d9c27b1509 0x358c543425f8b62 0x15441b083170626) (w 0x16cc3ec86670832 0x1ccc3ea87b30eb2 0x2192154cbbb0fbe 0x16cc333841906b6)) (q (w 0x130615487df0eb2 0x4ea2b0cd210f15 0x94c0b881730042 0x1ecc2b08b3b012a) (w 0x81419e87330faa 0x189c15484c10f16 0xaa63e9825f0fb6 0x1f746e38605156d))) (q (q (w 0x141426b8a390c76 0x1f6c32085b30832 0x7415487d304be 0x18fa260c7a1026e) (w 0x275c13d863b0c0a 0xd841a0870d188e 0x13043ac820504f6 0x1f5c12f87db0552)) (q (w 0x1f4c170878b0f6a 0x7600e81370f42 0x93a09bc3950a5d 0x1b1c61a425f812a) (w 0x71462d42a98aa2 0x158603188748983 0x205a157ca1f055d 0xa4092463f89ba))))) (q (q (q (q (w 0x1b1e23584fc8ccf 0xbf40fd81af0495 0x5cc09580eb066e 0x7442f5424b82e2) (w 0x87453e478b8012 0x212666183348f7b 0x4ac19b823b02d1 0x25c24d7c1711233)) (q (w 0x9a41be49c58256 0x9b404081af0492 0x62c06182ae8493 0x31a250fc0930187) (w 0xdf2542c4270b26 0x197c1aa4a87975a 0xfc255ac2cf0cbf 0x8445d34ab78a26))) (q (q (w 0xc043254ae18666 0xd4427689de9677 0x30c663e850493bf 0x25024c5c49b1315) (w 0x127436a4c5581d6 0x2182634cb350a06 0x218263dc71b18fe 0x31ec276881718fa)) (q (w 0x12742814c6998d2 0x31fe213892098f7 0x102a649c3c9008d 0x141c0b98d2188de) (w 0xf340fd89989ac3 0xe5c69382530a6a 0x7b41b249998372 0x358e2b1854a9a4f)))) (q (q (q (w 0x1b2a6b4c1570669 0xf142624d6b930a 0x1316311862108c2 0x35c6108828704cd) (w 0xdf46bdcd0d1759 0x3616136825e9afb 0x1b826c3c09704cd 0x1b92594c8f11652)) (q (w 0x9a2478c8f1123e 0x341248fc28b038a 0xb1a682c1ad001a 0x50c0ab8ab91472) (w 0x5a42d0807c9b23 0x8f400580df044e 0x1f651c863d058e 0xb1c46680d10249))) (q (q (w 0x11431188a30c06 0x352458a870b162a 0x366602281249b2b 0x51a6d6c46d09a1) (w 0x22826ddc011001a 0x11341f1808d1b7e 0xebc26884d314b6 0x137c0b785050a06)) (q (w 0x2440a94dbd8266 0x296c21e844d07c6 0x140c1d784d109a6 0x54e09984df0a0a) (w 0x371608186490cb1 0x173a6e3c2790495 0x36b40b74df391fe 0x132c2394dad8a06)))))) (q (q (q (q (q (w 0xcd2239c50302de 0x8f455e407d80fa 0x286c19944cb834e 0x2af63fd8bd09437) (w 0x19046608d050b11 0x1b5418486c097a3 0x37de184835e9beb 0x25e2679c27b19e5)) (q (w 0x9ec4bb4a0f941e 0x37ee0c782f89bf3 0x35826fec007001a 0x13dc4464d618832) (w 0x1d1a446c38b071a 0x27343d84dff89ba 0x380e04a840a9c03 0xdf4702c81d049d))) (q (q (w 0x382626e86d69c0f 0xdf40fd80951c0d 0x296a703cbc3066e 0x11a44664e0b812a) (w 0x383e705870e9c1b 0x5dc1be88df12f2 0x384e27689789c23 0x381a70ac7e10e1a)) (q (w 0x36f43b64e079c22 0x1e94395879d0e0e 0x35166a287a29b7b 0x38463858d050675) (w 0xcca70bcae9066d 0x94270cc70b1a0a 0x386e13c88e51ba2 0x2cfa6ddcdbb1c21)))) (q (q (q (w 0x25470d4e118d16 0x387e117865e9c3b 0x381203ec07d066d 0x1f46c8833303f6) (w 0x60c04a897909ae 0xdf427e84bd162a 0xc2442b407d9c0e 0x381670d86d51b23)) (q (w 0x93c18b83131c3d 0x1e0413c88e506c2 0x38143bb87230d82 0x133420448e58c4e) (w 0x1b1420d81711c0b 0x2540a7897911ca 0x1f41be831f0306 0x3874365407d9c0e))) (q (q (w 0x1f43ba87a306fa 0x23960a8817080fb 0x9ec04a836112f2 0x387e3d0870d1c3b) (w 0x3662265c4cb1975 0x51c68281070192 0x36544538333066a 0x18f2064c4bd162a)) (q (w 0x228c4bc84d70996 0x137c4af44cb897a 0x366638387ab1b2b 0x387c44684cb0191) (w 0x233c0b840c982ee 0x5dc0648e0e8997 0x13ac273868e8193 0xc2470e871a911b))))) (q (q (q (q (w 0x296c3814e1d90ae 0x1f0a70ec0951c3a 0x94a70fc3710e8e 0xdf2710c189030e) (w 0x383c1be8dbd1c3a 0x381c03e81770192 0x77203ec6c706fa 0x12f456280e50cce)) (q (w 0x220c08682fd03e2 0x1b240458dc68193 0x14fc2b646678f42 0x324225848f10e2) (w 0x60c15f82fd03e2 0x32dc25e810d1106 0x21c603e88db09fa 0x1c343d089df0fc1))) (q (q (w 0x1f4c3d081b302ee 0x6ce43886c706fa 0x2b1429f844b091d 0x3834092803d03ba) (w 0xafc31182fd03e2 0x32dc25e810d1106 0x236c43881770366 0x2d9417e41b380fa)) (q (w 0xdf4333807c90e3 0x25412546678d8e 0x12ac208868a8497 0x2cfc2818505094a) (w 0x1ccc3ea87b30696 0xc4c70849df86fa 0xd7c25284ab0822 0x1f543d985030a0a)))) (q (q (q (w 0x92c4ef837d0e66 0x277e1be81770e1a 0x23961b0809511c9 0x239259fcd410249) (w 0x5dc38689df04f6 0x1f4c3d087df0cce 0x6cc363837d00fa 0x1b1e15f82fa8ccf)) (q (w 0x1f41be8a190495 0x1acc508848e8497 0x135c24a863b05f6 0x27343d885050a0e) (w 0x92c3d186c50836 0x4340d9837d012a 0x1c6a03ec07d0cce 0xdf4125c09514b6))) (q (q (w 0x7ec01082528ccf 0x2f409e83370ca2 0x10440b8868f0256 0x14140b984a50956) (w 0x1c2438886fd0a06 0x239604a8a5b012a 0x1a3c32880230819 0x35dc05e813d099a)) (q (w 0x1c4437e817302e2 0x137c26d84d90e12 0x199c265809511ca 0x5dc0d9837d012a) (w 0x4fc6d6402380fa 0x6ce098817080fb 0x2540b980eb10e1 0x23960e68c5a8ccf))))))) (q (q (q (q (q (q (w 0x277e290851d0c29 0x21c2508c9670d95 0x9e470d876b021a 0xdf213cc0950d86) (w 0x6bc17e48719bae 0xdf46eb82789b7b 0x1faa13cc4fd0046 0xca46f2833d1bc6)) (q (w 0x6e40d88dd90fce 0x1edc39b87e30eea 0x18343f781fd0fd2 0x7f408682fc83fb) (w 0x375c3c641fd835e 0x375c70587049b8f 0x9e40bb802306fa 0x37666eb878484f3))) (q (q (w 0x8e011837d04f2 0x9e61bd83750a89 0x136c28283e309a5 0x383e10b83369c0f) (w 0x51a6c0c1451b01 0x219a708c003000a 0x35ca70dc33514fe 0x4468d4e1d944e)) (q (w 0xb743854d1b800e 0xc002814c9c47 0x389e09f876a9c4b 0x2aca714c07502c5) (w 0x7c462d4e2b89e6 0x37f2716c6251146 0x64c6fd4dfd8e16 0x38be711863a9bf7)))) (q (q (q (w 0x1412718c095109d 0x23cc1ce4e059c0a 0x19443378695041e 0xdb409c813d167a) (w 0x196632c8102967b 0x7c40148ba1091d 0x188c17e81271892 0x38125d0c883196e)) (q (w 0xdf404a81710832 0x43425e8ba09c0b 0x38ce15a8cb69743 0xccc4538a170321) (w 0x38de16a862e9c6b 0xdf413d8e310f19 0x18243114e319c0a 0x188c3048cb69c73))) (q (q (w 0x162a064c4bd0192 0x38ac10c85a307ba 0x37243f746098c82 0x38141be8e311b93) (w 0x379442f87e89c77 0xcf41018dde9c7b 0x94407a80fb067e 0x227c0ba835d049e)) (q (w 0x1dd43db87370fc6 0x8140fe82508407 0x38f43f582a5065a 0x2545da87e70406) (w 0x199c3ba8627027e 0x381427e8e3106fa 0x7f61be827b1c76 0x2d42101c045023d))))) (q (q (q (q (w 0x10546ed435d8c82 0x134c52484d096a3 0x48c7068cb69493 0x43425e80c90c46) (w 0x312e0dc8c4a8193 0x18926edc2b90669 0x443484917922e 0x30ca6efc00d000e)) (q (w 0x13744084e05986e 0x176c6f685dc9c63 0x38f612080ae9c77 0x27c2c383ef0c79) (w 0x29ce53983329c7f 0x2f1a71fc6411c7d 0x390e04a8e4187a6 0x2662722c7ab0ea6))) (q (q (w 0x2fea4ccc641012a 0x26643b64e478c82 0x326c2c749998f52 0x12f445c4c9b8c82) (w 0x145c298854f1186 0x22e63d48c9b0a12 0x256c20a839b1679 0x13744b78409081a)) (q (w 0x14045ad8af69187 0x14d42e383ad0802 0x142428b85910a62 0xf341e7858f0b16) (w 0x22e43d884dd1186 0x2ed412981fb045a 0x19044cc87a1012a 0x1e8c3ce872b0f4a)))) (q (q (q (w 0x15c43b687a90372 0x7f43a987a31c8a 0x6bc6f480b68803 0x7642a68b930052) (w 0x103c20d86c50c82 0x1d4c20684090722 0x25472087a2881f 0x230e0fe87530f56)) (q (w 0x25ea4ccc5fd0c41 0x19042078a4f949e 0x12f43128b5b8a9e 0x10043d1802309fa) (w 0x7f43a980951186 0x178c5b387849bd3 0xf342c5887b0432 0x2c545f385a3178e))) (q (q (w 0x27043b687a30c82 0x292409f8b3c90f7 0x162c0fd8253036e 0xf341d585910b3a) (w 0x2f1c4ec897b0816 0x1374441854f0832 0x11ac25e887b0f62 0x1cac3d2864109fa)) (q (w 0x1d4c04a85710f46 0x37a428987ad0a12 0x7f43b688c30802 0x6bc5ad8546836f) (w 0xf342c781fb04a6 0x103e3a98641081e 0x2d441d6895314d1 0x194434a839d0956)))))) (q (q (q (q (q (w 0x11ac54380f501f6 0x1e7439583d509fa 0x10645e3840b0f46 0x1d4c04a852b0f46) (w 0x3ec524439d8f5e 0x2d4419a812b02ea 0xa64152878509ba 0xe743d885e50b9a)) (q (w 0x103c28485130f5a 0x1db43d1872b0f4a 0xe763d78753012a 0xe721d6c99d07e1) (w 0x10040fe8023036e 0x106453241b79186 0x1a121f8c7a9073b 0xe743d144018866))) (q (q (w 0x1d4c04a839c881f 0x36f4129439d8f52 0x43404a8c9b03f6 0x1e8c28b839d0f42) (w 0x7f44618753036e 0x10ce2ea8620873b 0x12f45d088a30191 0x8c04a840f0f42)) (q (w 0x103e0db81fd0ea6 0x1d4c04a83f10f45 0x17b431643f183fa 0x3042c586970b22) (w 0x2d4426883cd079e 0x22e43d884dd12de 0x94c09f81fb02ea 0xbf415f81af0f0a)))) (q (q (q (w 0x171c3d28641196e 0xfc43a987a1021a 0xe7420787af012a 0x1ea40db87530f46) (w 0x26f21cec8c303fa 0x38ac07443f1840a 0x2c540918cfb11b6 0x12f40868ba1071e)) (q (w 0x1c1a034c069158a 0x1a4064440f89be 0x35843d040699742 0x1e8c3a980950193) (w 0x7f43d3879f00d2 0x8e0db839d0046 0x1e8c034c41910c1 0x21ee0758a868bdb))) (q (q (w 0x8c3d785ed0f41 0x125456345ed83fa 0x4f41ec84d49173 0x18f4579858a87b3) (w 0x1ec441d84bb0b42 0x173421785e5091e 0x326c28485430ba2 0xa640d7825303f6)) (q (w 0x1e9c3208cb705fa 0x1eb43d7810d0f3e 0x1d4c3d185ed012a 0x230c011839d036e) (w 0x168c71f402383fa 0x2206289888117ce 0x190459583cd12dd 0x26f60fd832c92a7))))) (q (q (q (q (w 0x1e1414c813f12a6 0x22043d886c705f6 0x8c2f6810d14de 0x230c1ce81b70f46) (w 0x8e4682402383fa 0xfc20fec1f5036f 0x3654382439d854a 0x22066eb85ed8f2a)) (q (w 0x2ed2461c1b918f1 0x29261368953812a 0x1c52534c50b12c1 0x17944914ac592b2) (w 0x2d6e1b38022967b 0x2d9e3648da90fc1 0x2e864028923101d 0x326e3c989230f31))) (q (q (w 0x8c1be89591101 0x34ce0d78d329103 0x36a60fa81ed0a8d 0x2cfa6f4c1a717e9) (w 0x38340f98507092a 0x5e450d8bf5052a 0x5f41b2841906fa 0x2206011888106ce)) (q (w 0x10644408241140d 0x48a440c02306ca 0x1e6a503c48708f2 0x1c2c6834b3f90ba) (w 0x38fe46f89789a0f 0x2206011888112b2 0x1fa2722c495091d 0x220451ec6cb147a)))) (q (q (q (w 0x22060118b5b02fa 0x2d6e0d680111bf9 0x28ae0868a2b196d 0xa560d181a70529) (w 0x38526fec17d06cd 0x16442e14e15821a 0x93c1e681fb0b16 0x106404a86410812)) (q (w 0x141442e8c089c93 0x393620c8bb29c97 0x1e343878a610d95 0x106404a8e4a94c3) (w 0x39341be4a6194c2 0x19046438dba9c97 0x321c6824e4f9982 0x321e660864106ba))) (q (q (w 0x2544ac8e490995 0x1b22265c36504da 0x392638687e11b4e 0x8c44084cb06f9) (w 0x132e69982fc8047 0x1e34440cb490d95 0x69c3008bf49a67 0xcd445381469ca3)) (q (w 0x39566eb86e29ca7 0x2b2e3208acb1381 0x395e24f80f308e5 0x375c72cc4af0f31) (w 0x12bc35c4e559caa 0x140c282841b0daa 0xd9413686669cb7 0x397e257898e9cbb)))))))))) (q (q (q (q (q (w 0x2174129884d0f09 0x3ac09582fd035e 0x397404a817302e2 0x1b363668d1a909b) (w 0x29b6595823d14d9 0x2cae37d84af102d 0x1b8a68dc8df0a05 0x13b438d4e599cb2)) (q (w 0x140c26e8c7c9cc3 0x137472d4e638a0e 0x1f82731ce631656 0x205a732c6fb093e) (w 0xa443ae4e619cc2 0x399e5a4879a8ebb 0x1ec206dc13101b5 0x115c3804e6993e2))) (q (q (w 0x39b601689349cd7 0x1d3a737cb4513d1 0xa3c1b24e7193e2 0x39d64178e589ce7) (w 0xd9c73bc17b1cc5 0x4fc3cd4e799c7e 0x43c08881949cf7 0x39fe20d86d29cfb)) (q (w 0x1e6440b86bd0e35 0x108c253868e9d03 0x68c4724e83883e 0x32d61588cb491cb) (w 0x20f2742c5250a89 0x307636a883f183a 0x340d680071989 0x150439084c6998b)))) (q (q (q (w 0x150624684930772 0x131a58ccb1917e9 0x124e24684930772 0x330a743c2dd0591) (w 0xd9417d82fd03da 0x108c7354e899116 0x141c281883d083e 0x120c49c4e6b8aa2)) (q (w 0x2e6c17c4483806a 0x2e6e59a86d49273 0x316a745c1f506c9 0x17124eec8d913ba) (w 0x3a362a8842704fa 0xbf422081ef1455 0x316a747c10d091a 0x30d2646c9bb191a))) (q (q (w 0x1b5c3688e918b26 0x306e2c98c1a9d27 0x201474ac5e514b9 0x151a74bc80b100e) (w 0x3a6e0e68e9983ea 0x377a5b3cc6916cd 0x109c60e47138e26 0x12747244c1d8a0e)) (q (w 0x37ea60ec60d183a 0x370c36a4c698446 0x22e0458b609b87 0x127e36c849f0e19) (w 0x1226efc5e51079 0x2d605780b50786 0x34ea1e1c1f71961 0x91c40e4cb18486))))) (q (q (q (q (w 0x34ee0a28e0e903b 0x32a2536c5af14d9 0x19043c54ca98fe6 0x2b2e2b18aca8f17) (w 0x2a8a659c0d11965 0x19042f54aa38b66 0x182669d86088bd7 0x2b0a4f9c51d13e5)) (q (w 0x6246674ac38312 0x31b63548c6c999f 0x29c22cfc51f0b3d 0x62c4974a718a52) (w 0xc3646c830c925f 0x38b2380c9df0e01 0x106c2044e2d8346 0xccc293870a9c93))) (q (q (w 0x31a274ec8d70b12 0x164c3684c699512 0x3a7e2e285c1084e 0x341235dc4df0d75) (w 0x8e41134ea1847a 0x3a962c987e89d47 0x3a9e5db88290b89 0x4c4376887f0e1d)) (q (w 0x3aa60b9817101e6 0x176a079c0f312d1 0x251c64f4eab86f2 0x146c6054ead8c36) (w 0x164c6a6886d0bde 0x2f7c414861a90db 0xd94144837c9817 0x16cc1be4eaf9cba)))) (q (q (q (w 0x16c44564eb18c86 0x2e6c3f64eb3838a 0x1fa474887e69737 0x313c4c78eb58fde) (w 0x307475a4eb784da 0xa341368eb712b2 0x307672e837d06ca 0x398427d81791889)) (q (w 0x1fb43ef86d51736 0xdf41b2828d183a 0x16cc2b74b9b9cba 0x14645cd8c1d83a6) (w 0x2e6e72e837d1d5e 0x31162d8821f1d39 0x2d9c283817917bd 0x2a245ed4b678832))) (q (w 0x2e6a5efc5b1043e 0x2e6e72e837d1802 0x3a7630d8ead1945 0x3a5e40583491d2d) (w 0x1be43cc80f30e35 0x30041be4ead8fbe 0x1d5f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,79792682979110599140712462),(14,117660630597718),(17,14966702233),(29,1004422028345139366),(45,6494024117452704669832),(48,1071953480082833547),(52,8120967255),(62,53332488675387),(69,3154460689),(78,11678122127),(79,1071986469458690252),(82,517972787932512298),(90,435805674616520401644369838214),(97,282270278373146871828672757766),(100,963875879883636750),(105,8929224049554385174726),(109,815220258205294621),(121,47832715468825),(130,64684283546847403920375894),(155,57181517660233),(157,14351864159359312551942),(164,12483526811),(165,125903880405126),(169,34760307099620781576175645),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(214,107214464712872),(217,3959660558),(218,544992186337779753),(219,1026919682966642856),(223,10846928735012546469894),(224,2069053383298060412922936460328966),(225,102816485163155),(236,71939609680754869359984774),(237,1035927981531660455),(238,1035923583082487942),(239,1035927981128999046),(254,1049464069583937707),(255,2170465435547780508135207559380998),(257,6235720156976914792593),(261,10994520702001000833034),(262,10994736874783114616842),(263,10994736881380184383498),(274,837765199746654346),(275,1053937981860438154),(276,1053944578930204810),(292,130845172359183),(293,136349911810095),(303,3221610538),(311,1094443435437817915),(316,130857454854339),(329,515041091202301341315915432076),(330,99517682008208),(340,4464634542775027114045),(341,11289668611578937106450),(342,11289920813158069854226),(343,2312358120432819174024336059219974),(349,1099011913835520147),(354,837769598330101906),(355,1089971177462849682),(356,1089973376486105234),(368,117660227911766),(379,100616455241779),(385,123617129618052973334986786),(389,3691102215),(390,9298280542513172734119),(430,1058470172212674698),(441,29922832695026112912244742),(446,1425454),(462,517972784979566639),(466,117661167575174),(467,126457260597382),(470,4929214864178786508055403566620806),(474,599232500440079158687003467976),(481,128103306305670),(492,7181320203),(494,13691871370),(495,15705137290),(499,20771540461079818354592964227447070754),(504,58827831918639),(506,1026942225639678146),(507,15906709713),(508,435806883542358030672054009992),(512,156546505898354161178027518096747805097990),(519,864776896872423488),(533,1712272),(534,1067475718978773158),(537,1121529913449144499),(543,12470512451469814947858),(547,133055269994707),(548,117661972979858),(549,133055135768722),(562,54407565543407564495143048),(568,63227824889926),(569,53332220239894),(570,56630755123222),(573,9187577560622870315190),(574,14564352151),(577,14564253847),(585,74961592138866218084008086),(591,7895909108658951888924),(601,2434136767347830231678982132613144),(607,9187505488733100589209),(608,8929061901823508865193),(609,117657408552975),(610,1121530462466654360),(613,100615380664367),(632,67128468243458542767206983551720685602),(636,16913244316),(637,6510280721),(646,194620672491619),(647,194621209362531),(648,194621209395299),(650,15705358563),(651,16242229475),(652,16242262243),(662,8191327264457341984921),(672,42041866005990771028660504276531085462),(685,309521583849251543470790049826),(687,13282196222757367849000),(688,8781708622316568699019),(691,1121530462063894697),(692,136355080093896),(693,136355080093864),(694,128108541313192),(695,9150657044280012767398),(698,4612167954169078308890),(716,563013732276863021),(719,307042076882487431396084695084),(724,138554371817644),(725,130307833036972),(726,138554371571884),(734,544988887131889720),(740,4612203982967640916019),(757,8228121655819296432294),(758,1053944577855856698),(759,563016481123033141),(761,13724918087124272185396),(762,112434676561689027270869044),(763,112434676557185976996626482),(771,9335169527061232910508),(772,9335110969817562456221),(773,1135043461982617780),(789,563003285104468016),(799,1135043453593067613),(802,14351864145614343323654),(803,2250768520160596942870),(804,14499438098204019736582),(805,14315123789751604543522),(806,2312442300355490579888528234397714),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,3350793),(811,3186967),(812,118477903405421912725274630),(813,14499591230488700059682),(814,14647165183078376472610),(815,2515266397298923014271456770277404),(816,14499591248083033849922),(817,3187043),(818,1004405532986228875),(819,12281315375),(821,3186987),(824,3350827),(825,9298028306845622304814),(827,3350835),(828,3350841),(830,9150404784419448447030),(832,3350845),(833,1035908187906162790),(834,2028448957264014187361744988487686),(835,3187015),(836,14647165200672710262850),(837,14942313105852063088706),(838,1089951383434608754),(839,15052993570294320398402),(840,702641815480746012),(841,1139544311555612853),(843,282280555275775397087943393298),(845,1121465033873432656),(846,1116972981198831736),(847,1053922586415644778),(848,282281160218219465731658104847),(852,16040878255),(854,6241755206),(857,136355885244595),(858,47834259341382),(859,58830785011792),(861,702640713217318928),(862,68723436568605),(867,133603213631638),(870,810742502202146832),(878,684627416971264024),(879,9187550532427432255689),(888,810742502202212376),(895,4612231017761222754369),(896,2515318406800537372743199611224130),(901,1026919683100868776),(905,810742502202245148),(911,12027736550504988753992),(912,1139544311555875029),(914,819735405792378934),(916,837749804301860922),(918,864771402066083904),(920,7181320218),(922,963869287847886934),(924,80273610948704),(925,98410317701146),(927,7181320251),(929,35738087784477),(931,7181402194),(933,7181402171),(935,1135006073687965820),(936,1237051),(938,123615616849935886723506194),(939,1139531660124684344),(942,106114214764689),(944,1237018),(948,20605488368702659740253697723727413314),(956,819754099772031030),(965,1004403334030155911),(990,102816082534539),(1019,1053941280395296874),(1036,95667176079409),(1037,13429788191944845393964),(1038,105562780344367),(1039,6510166086),(1040,136347495514182),(1041,6980165699),(1042,6980165667),(1043,8412692695292954902722),(1044,136354877743200),(1045,1117019161626460249),(1046,8486186887577254764633),(1047,483350),(1048,136351925075990),(1049,12550815771),(1050,4362534929),(1051,12483035163),(1052,1094503917638443206),(1053,8412692696941886718105),(1054,66528238952536),(1055,1035907085978312785),(1056,1094503914618134703),(1057,74962182506742967994745030),(1058,4787213233618450788608549353701516),(1059,1058448728514674830),(1060,8412557571358731862170),(1061,463901001410535466),(1062,12281446447),(1063,102807558807566),(1064,100617059221639),(1065,100617059246215),(1066,133603213631658),(1067,4362534959),(1068,130857723322563),(1069,68916963040788673358667911),(1070,483342),(1071,481917598943272974),(1072,66526963753040),(1073,544984488548442160),(1074,544988886595018800),(1075,8965991420966902775942),(1076,544971292731129894),(1077,562985691509096496),(1078,2535600816404299786668238061273122),(1079,999917328803635350),(1080,1425467),(1081,66527366414392),(1082,1071985917487882413),(1083,12550815758),(1084,3691192334),(1085,1425559),(1086,68723839295544),(1087,725165861937872960),(1088,9664462907),(1089,136904768675993),(1090,963850593868234838),(1091,1134987379708313724),(1092,2028448957264014187371642338213922),(1093,2072805),(1094,123314123386407213708361757),(1095,16617317549041412627748213487919570978),(1096,8781442908839042203787),(1097,106114617548960),(1098,9150548936445525671993),(1099,1040432131183337622),(1100,1117010367546597430),(1101,136905573982361),(1102,1121529912374952103),(1103,1116998272918749241),(1104,14315123807345938333762),(1105,139104933011672),(1106,106115422896301),(1107,12550815883),(1108,6899852479376994861102),(1109,67102135172563114608607318),(1110,8781708627814328426662),(1111,68916963067816319242567830),(1112,1062978718233223343),(1113,1139547611231699122),(1114,1094504467595583658),(1115,8781690611216795689102),(1116,968382781602865235),(1117,1044962120432017583),(1118,1040432130981970062),(1119,1134992872366907451),(1120,68723839205405),(1121,4243233079294842822703),(1122,130857387450534),(1123,66527366266918),(1124,783706608773414958),(1125,1053905541636317280),(1126,116560246309013),(1127,10469769243),(1128,16309330130),(1129,8781492448984833335435),(1130,999917329071677587),(1131,102816619602090),(1132,2040037),(1133,102816619372691),(1134,1117010367009726510),(1135,16912711773),(1136,138554371612844),(1137,481918149437284378),(1138,1089998115900416169),(1139,589330187723269991831885406374),(1140,2028404384168011861222355525255174),(1141,544999333096259609),(1142,9150639008432972570679),(1143,71939720181062681064751242),(1144,1116998270905163831),(1145,463901001343385614),(1146,544999333096251417),(1147,1071985919098314891),(1148,1071985919098216587),(1149,66524816007216),(1150,139104059564125),(1151,16980344949),(1152,57181114597393),(1153,64682844556668075468570672),(1154,1116999922856960055),(1155,30790016974873),(1156,66524144877593),(1157,67103352950408151959396450),(1158,1071952929991499918),(1159,517946946456313882),(1160,8781438401940410212494),(1161,16980344941),(1162,463901551636135983),(1163,1121515061384069190),(1164,8117409660680814100507),(1165,15906250832),(1166,68726658138172),(1167,8781474434036165386382),(1168,68726658039856),(1169,66528238952504),(1170,999917328870465671),(1171,70730720759141332610760839),(1172,8634112159971199967296),(1173,16711876713),(1174,136903694622889),(1175,2028404386284037923462673126735878),(1176,8597209675625951494338),(1177,601675432936124829964601581606),(1178,1094477526070509718),(1179,8966176068551893532811),(1180,824256591565283370),(1181,133603213631642),(1182,133605831188693),(1183,58830449516621),(1184,1269782),(1185,1094498968359362743),(1186,562985691509047322),(1187,563016481593032760),(1188,68725986967626),(1189,30226244881179669325561862),(1190,1099011915513651410),(1191,68723839270941),(1192,66524815949849),(1193,56628540211247),(1194,68726658187338),(1195,109412682498185),(1196,12953297049),(1197,6174621755),(1198,247614305056154502556540813318),(1199,7181402141),(1200,7181451306),(1201,571997214079711165617330774162),(1202,134702725243050),(1203,213009),(1204,3959660566),(1205,544992186270679065),(1206,515043509127709532471063355532),(1207,68725986902042),(1208,385050),(1209,1099011914909311159),(1210,59380540907593),(1211,7248551984),(1212,794716),(1213,7248609377),(1214,1139547611231781084),(1215,1067482319538315442),(1216,98410049232918),(1217,237590),(1218,180241),(1219,48384350666807),(1220,5838921754),(1221,6510272585),(1222,1089954680828477532),(1223,794712),(1224,14831853656),(1225,68725987016733),(1226,134698295418968),(1227,66527366496326),(1228,136905507012789),(1229,1171478),(1230,73450914385104509913620614),(1231,972895731106103367),(1232,5838921742),(1233,69521425955105635693035714),(1234,2454431560583041301546289728946210),(1235,544965794837241878),(1236,563009333223710749),(1237,999917878962176135),(1238,1139547611231772845),(1239,8117409660680814100494),(1240,6174687291),(1241,15905652833),(1242,56630755123282),(1243,14161469587),(1244,623996742240588306150480822446),(1245,1035928531555958952),(1246,94012204007450),(1247,68726658236513),(1248,136904701575337),(1249,47832514355250),(1250,1269807),(1251,71939646596776410427867330),(1252,270248417060904986),(1253,15772475614),(1254,8389402704),(1255,75264598393051414915244183),(1256,14563418204),(1257,14832836705),(1258,999917878961037371),(1259,1810529),(1260,6510313560),(1261,128108541313191),(1262,76171514204267911507796148),(1263,8121000024),(1264,1121529911972389045),(1265,614085362801592058547415859383),(1266,8389402712),(1267,9003105551406370283594),(1268,9298276039463033012434),(1269,139104597409885),(1270,139104933011692),(1271,66524816048153),(1272,1024097),(1273,297137347494716228791800496162),(1274,5369315345),(1275,6510166033),(1276,5369282577),(1277,50583038287901),(1278,139104596271192),(1279,68726456852557),(1280,8966180598543021744322),(1281,972895731106496535),(1282,972895731105456151),(1283,8228216246803560079508),(1284,16979435613),(1285,68727262240860),(1286,56631359103050),(1287,16980476001),(1288,9664462874),(1289,999917878961111057),(1290,35737819283481),(1291,12282380423),(1292,95667175825457),(1293,1053945129088696492),(1294,102816283328594),(1295,282270278373146871828672798730),(1296,133605831123122),(1297,8389484642),(1298,563016481593188444),(1299,123617277192009961460531234),(1300,50582501416989),(1301,65289927314005407328051336),(1302,2028456387322249135360833805762570),(1303,8389484573),(1304,133055739748507),(1305,76171477315273469722001586),(1306,8965919329282165276698),(1307,7181303825),(1308,139104933011676),(1309,544999332492271641),(1310,15704653920),(1311,1071983720075436198),(1312,12282150963),(1313,7932924206094562181166),(1314,9335146996966924705946),(1315,100617260769449),(1316,97313691721775),(1317,3691200537),(1318,68726658236496),(1319,8781708649249972691019),(1320,9298253517067185127626),(1321,71938244396500788295458962),(1322,9335079443521531822237),(1323,30226355602178159979806738),(1324,247614305093043487104332652550),(1325,237582),(1326,68727262240828),(1327,1269777),(1328,102265051545647),(1329,309517956149306867213540851746),(1330,56630687957006),(1331,999917878961684563),(1332,63229100089386),(1333,1121529913046163637),(1334,1094503917571096749),(1335,127005875314838),(1336,626471715551038917278556504230),(1337,9335147005764091469994),(1338,563016481593196636),(1339,66528238764073),(1340,8523395679932774531207),(1341,68916704772860842610278535),(1342,102815746990219),(1343,129205166907531),(1344,68723839295536),(1345,9003105606930432450630),(1346,563008783803490321),(1347,1425430),(1348,1135037963753251003),(1349,8929264585249633525961),(1350,999917878961209370),(1351,134704335314994),(1352,116010490167411),(1353,1237006),(1354,133603213631654),(1355,13761721467540317995042),(1356,16712007797),(1357,2150183021712667094620374800023562),(1358,522480784196984851),(1359,71939646596776408078729384),(1360,9187519002281500024982),(1361,1040438178832842927),(1362,9187505488733838868674),(1363,14563418192),(1364,68725986951245),(1365,139103993299117),(1366,76473302905787504613982402),(1367,1777761),(1368,75264155666690598900261017),(1369,139102986543277),(1370,2515266397298923009767857142906908),(1371,8966189605742276354218),(1372,139104932823221),(1373,139103993299149),(1374,1089970077414260850),(1375,1089973926376145066),(1376,1090000867967975594),(1377,247605539200129040543652315146),(1378,1035934027435786268),(1379,972895730300797011),(1380,102816619602074),(1381,9187519004481060266153),(1382,136905506881717),(1383,16980541549),(1384,1121529911972421813),(1385,68727597441077),(1386,1062978718233084003),(1387,1139547611231731889),(1388,71939757254709658328088714),(1389,139104932790485),(1390,112434676557185976996888658),(1391,139104597401773),(1392,102816283992090),(1393,563016481593065532),(1394,121509726724252),(1395,15089887047994768236578),(1396,1269774),(1397,15637946476),(1398,136905573802092),(1399,12953297041),(1400,297140974714950986839901093940),(1401,1026942225639629000),(1402,1071983718196101225),(1403,20771621605574722358532351492748804162),(1404,8966117537701804040339),(1405,1121529913046393045),(1406,5838954551),(1407,1094477525197996179),(1408,106114214731921),(1409,463924643125338182),(1410,133055471313042),(1411,74962182506742967994884294),(1412,8744783628215627874498),(1413,1139547610358915240),(1414,63227824889878),(1415,66527366348848),(1416,8965991420965225054342),(1417,6751778579394152751146),(1418,139104932790453),(1419,139104530170037),(1420,139104597393585),(1421,1581105),(1422,1135044011537268916),(1423,6980116528),(1424,74960485185552973719994464),(1425,2150183023526277184971203076702218),(1426,102816082509963),(1427,94011465785358),(1428,1116992773347090489),(1429,9298275989428407902297),(1430,8781519470032237764750),(1431,563013182521401386),(1432,7181402138),(1433,9150404769024406110233),(1434,6510313489),(1435,15089733922307694616582),(1436,68725651284021),(1437,960671696029278924051612762146),(1438,563016481593155640),(1439,138550948364302),(1440,106114483224721),(1441,963849490866233359),(1442,133605831155925),(1443,8781442908838572466311),(1444,483345),(1445,129205167055002),(1446,8781695141208057569449),(1447,133603213615274),(1448,66526963793993),(1449,133603213394067),(1450,990879889489027212),(1451,70427603630808318149271692),(1452,139102986313901),(1453,1026921332435419304),(1454,1040428282691272873),(1455,12550750355),(1456,25841341964302),(1457,8006855301971831169081),(1458,91812442529806),(1459,623996741096723512354111692897),(1460,1103514961828012178),(1461,873796744135131270),(1462,8966135548799832473746),(1463,8486502191235264069766),(1464,16616688737389691836617105506075492358),(1465,68723839295505),(1466,127005875363990),(1467,39549157744366023161490262293113553030),(1468,35738087718941),(1469,589329282504820461436558229638),(1470,963849491604750417),(1471,7969889744139572134023),(1472,599232499111764944048062873734),(1473,139104597213340),(1474,136903694057520),(1475,1876088),(1476,71937580309192385799610394),(1477,517946396499173414),(1478,35737819275289),(1479,26391433494545),(1480,76473708752175372957081754),(1481,1071983720074961031),(1482,563016481593163832),(1483,5838921775),(1484,139104932905141),(1485,623996742129871814011387306145),(1486,2535548808413768866215935795871778),(1487,100615380688935),(1488,9150639029324364988472),(1489,522480785875066930),(1490,1139547611231772898),(1491,1425434),(1492,100065759461390),(1493,6979715089),(1494,385046),(1495,3691372569),(1496,100065759461423),(1497,5369315375),(1498,463901001410535438),(1499,9664462929),(1500,783682963769843762),(1501,4362567727),(1502,48384350765111),(1503,1171482),(1504,12214534198),(1505,1425563),(1506,12550783146),(1507,6510166030),(1508,56630687907854),(1509,562985691509047338),(1510,163425616307353245215308726278),(1511,8929021365024385925136),(1512,71335294353921087464898728),(1513,8412584591307564245127),(1514,564559297937638673671957897362),(1515,837768498281513018),(1516,71939498793112749145948328),(1517,8781523980229606236330),(1518,8781523980229606236333),(1519,1135036311264428207),(1520,68726657777681),(1521,1139547061408850093),(1522,1139547061408858292),(1523,864790096045736000),(1524,8781690634858845749382),(1525,1035945574924869696),(1526,8966189605742343676070),(1527,134156727574675),(1528,121510397894802),(1529,9335151482422194176171),(1530,139104597393580),(1531,139104597393579),(1532,71937949244090909535092874),(1533,9335124487216131694765),(1534,1139539913509036205),(1535,102816082665626),(1536,15772401839),(1537,138548934877277),(1538,9003105614084372316335),(1539,9150287705671201398812),(1540,102265051127866),(1541,74961887282234806487482424),(1542,7181303878),(1543,7181303822),(1544,73450730043779953600913542),(1545,13355270158),(1546,968374537145409671),(1547,1058470169796796554),(1548,1089998668676251814),(1549,8929278042715825545325),(1550,9150625516330956480680),(1551,8486321992267675230262),(1552,102816216883354),(1553,7195099482442733838508),(1554,8781708649256550097071),(1555,67103352950441142543122578),(1556,8781690634856295686279),(1557,8781442908838773792903),(1558,1071953480082710663),(1559,1004399485672153223),(1560,1134986279256858716),(1561,136905574105255),(1562,66527702081584),(1563,134705611301043),(1564,1094503917571219657),(1565,9187550532427431927977),(1566,2515308503280075520234416035397666),(1567,75264229494205887253414082),(1568,111612913737874),(1569,9298276039463032750258),(1570,71032730672954528109002920),(1571,9335174031210213556381),(1572,134704335896755),(1573,468430991934283823),(1574,133605830836307),(1575,136353804386393),(1576,138554169589835),(1577,134702456807590),(1578,1269911),(1579,70428415494743934782554306),(1580,12953444525),(1581,1089973376687440038),(1582,792729752825061391),(1583,69521425955105635021537414),(1584,69521204589670402100478086),(1585,7969961806681882173575),(1586,76472675432724834878128272),(1587,1071984816164249742),(1588,623993719556910717375651922054),(1589,127557711364185),(1590,70730536080009972552138919),(1591,7158178969947227742342),(1592,15503966383),(1593,139094462693424),(1594,918845935957803149),(1595,7969808679346547925128),(1596,517972787999858726),(1597,66526963794007),(1598,1134986279256858705),(1599,563008783803351057),(1600,71939831077705953421156518),(1601,4929100957977402469016370397888576),(1602,1071985919300223180),(1603,8670974116327983480970),(1604,15973834981),(1605,8486502191231237406803),(1606,73148498426729119549341864),(1607,1135033558256771143),(1608,12282093703),(1609,1049431081818857606),(1610,1094498966211616915),(1611,1121530459916198038),(1612,71938244396500787288752267),(1613,9150620990736599302200),(1614,6510133262),(1615,1135043460975263849),(1616,9298230999068712468650),(1617,1117025763930816617),(1618,1117021365884239977),(1619,71939498851661743459262606),(1620,8486371567602402451558),(1621,1116991675178483832),(1622,14160846874),(1623,136353804386401),(1624,16913375373),(1625,12550594707),(1626,1053945129424298158),(1627,118209782366361),(1628,63779392733271),(1629,130304678707373),(1630,66527366086673),(1631,589328374592813002418279235718),(1632,124806650757288),(1633,8412557571359201657000),(1634,1026919682631073959),(1635,1135041812513841332),(1636,133050571571281),(1637,1116978477884440669),(1638,7121285486199667286183),(1639,247606446115881703097323814922),(1640,12953444521),(1641,111612980969628),(1642,1058452577610760367),(1643,15089733908563463725062),(1644,123615100178949695544115210),(1645,16617053857906804222867418794854334474),(1646,68915893003520062491336849),(1647,133603213631623),(1648,8412557571358731862166),(1649,8412557571358731853959),(1650,2028448957264014187378789700739106),(1651,16711819465),(1652,8781474434036232470663),(1653,1058470170803429546),(1654,8670987630975357599883),(1655,9335169527061232910513),(1656,9298230999068712509610),(1657,66526963572783),(1658,1121523858282397746),(1659,118209782366355),(1660,127005875388591),(1661,8523422685585472848022),(1662,8228225221566617763974),(1663,20771641892936387919147812837428363298),(1664,100617059377302),(1665,102816082665619),(1666,1026919682631098536),(1667,76171477315282263801692328),(1668,100617462005907),(1669,139104933011688),(1670,117659959230487),(1671,8633913996085943459883),(1672,98967590600800),(1673,53331817357341),(1674,102265050841115),(1675,8486186851289478258711),(1676,1053942373731975182),(1677,138548934877272),(1678,1035926881885814886),(1679,69520097465186833368743983),(1680,400868200960679950),(1681,9150620988537844391975),(1682,4966629423),(1683,12953395367),(1684,47832514355238),(1685,136123914136696357036982884273683326713862),(1686,8781447412438468468878),(1687,1139544311555645621),(1688,6124994650490130194503),(1689,12483428448),(1690,35738154885145),(1691,265742617134940179),(1692,14160846907),(1693,102815948316811),(1694,7932973744041330139274),(1695,11878653990),(1696,1237039),(1697,14942159963120948363279),(1698,864776898751496248),(1699,32989308665885),(1700,16711983320),(1701,1053968762481016846),(1702,563008783870550063),(1703,837769598330101899),(1704,106114617442449),(1705,138555110088899),(1706,1099011913835569335),(1707,8191327264458147258515),(1708,8781442908838773768327),(1709,3154329617),(1710,122408351372412926619615298),(1711,20605488368702659740271712122236895298),(1712,6510272526),(1713,9187550532425552830630),(1714,4929214851785857893864218459160721),(1715,13761721474687680520226),(1716,995398333932773533),(1717,9664462870),(1718,7896017208799139078230),(1719,68726658179120),(1720,8781492448434943303822),(1721,123315045737123898500644930),(1722,2434178864865468816027776591470626),(1723,8120967241),(1724,837770148085809267),(1725,117659959230511),(1726,117659959410840),(1727,102816284008587),(1728,7896048723000072126550),(1729,5903665253400882323595),(1730,11878653994),(1731,8781442908838840901771),(1732,20771641875597671029296510002499321890),(1733,14362001489),(1734,8781708621766947094667),(1735,2535600814892773518725530872250402),(1736,66524816007215),(1737,4612231007314788229180),(1738,7181443101),(1739,9187573052624927580329),(1740,1053947876390740032),(1741,68726658187306),(1742,14362017878),(1743,14564376662),(1744,68723839295538),(1745,6979854353),(1746,1094498968627724434),(1747,963839045505622033),(1748,1071983720075239593),(1749,1035927981732978822),(1750,53332488675354),(1751,8389402641),(1752,1071953480082833423),(1753,117659959230478),(1754,74961296887361746305032240),(1755,792729753094307879),(1756,4827792911429812183138106617438374),(1757,8412557569709464420508),(1758,12282150951),(1759,14351864157160289263626),(1760,106114617417873),(1761,9150233644884225171504),(1762,1744450650320982378149293051691014),(1763,12483035183),(1764,1134959887018057775),(1765,117269494144196338226921506),(1766,6510215197),(1767,794653),(1768,31339772698638),(1769,2029367053930761338907),(1770,2028404386283927211470834052063238),(1771,483375),(1772,105565599039535),(1773,133603213615258),(1774,68727262158908),(1775,563016481593155672),(1776,1010196553185014907750503055410),(1777,168799994745461830155495944966730982686754),(1778,1139547611231772903),(1779,13724936101522781741108),(1780,139104597393589),(1781,117659421818895),(1782,950361788171845811),(1783,3154460710),(1784,7896026202246511779890),(1785,1139531659721982002),(1786,9150404794861318774800),(1787,66524816048183),(1788,59380137992239),(1789,873798942822842502),(1790,12953264273),(1791,68726658179154),(1792,1135012665723846720),(1793,5369282607),(1794,1121522766287626407),(1795,6510190618),(1796,1134986277444886544),(1797,385053),(1798,134702188167317),(1799,102815948292235),(1800,10470252679),(1801,8389402653),(1802,76169078846698280345935958),(1803,12550750222),(1804,1026923531458674856),(1805,73450914385104508437086342),(1806,20771215915288153484462613428554760226),(1807,15704227907),(1808,3154403342),(1809,1103507265045233832),(1810,12483518599),(1811,102266795638811),(1812,66498483964537087903039633),(1813,139101979648157),(1814,9335174016363987919017),(1815,9335079442970366541992),(1816,1135035756072149085),(1817,1094492919233421465),(1818,873801144329453714),(1819,563009331076210741),(1820,76171514087164425658622131),(1821,9003105606937009897652),(1822,71635238106271946609098888),(1823,16912711777),(1824,7181443086),(1825,7181443119),(1826,968389381894357081),(1827,9335110971469245931693),(1828,53331280142350),(1829,11677737034),(1830,6510166063),(1831,71032619992488436382892188),(1832,139104530284725),(1833,102816283852946),(1834,9150422813660022513711),(1835,6510272537),(1836,9150422813660022513722),(1837,1116976280136065116),(1838,12953509935),(1839,8120967193),(1840,9298275991627162722397),(1841,1135043455740936289),(1842,9298122867041077305433),(1843,138550948364305),(1844,138551350796352),(1845,307045703955139225257006268482),(1846,8965959893569615552647),(1847,9298276039463033053394),(1848,1135006073687965793),(1849,12953428113),(1850,9150422813660022513686),(1851,76171477090065447249969249),(1852,1135043458492465249),(1853,138550948364315),(1854,1022435325195247754),(1855,1089950282312065105),(1856,9298276008122253246514),(1857,123314123386405015289085977),(1858,1071983720276967622),(1859,1103514962096447634),(1860,9334921798841735151766),(1861,15637946537),(1862,544992186270605329),(1863,601705962445645239899238138009),(1864,563016481056284720),(1865,76170960360533007784083472),(1866,563016481593188412),(1867,623994928446030464551892770845),(1868,8781690634856362746022),(1869,8781690634856765464745),(1870,76171477310779759725838392),(1871,8633724813568868360240),(1872,1067478468093370536),(1873,1053939631262097546),(1874,128651249950816),(1875,1117019161089540144),(1876,5940283985131754446862),(1877,134156727894211),(1878,9150548933145246498936),(1879,15772401710),(1880,15503966254),(1881,8670811988390934077609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575694,get4 s2575694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344275ac3e70c2d 0x2d9c6884eb7931e 0x16cc4628aa296cf 0x16c42c44eb983a6) (w 0x3af672e837c9d77 0x2a525cdcb9b06cd 0xdf43548c43199a 0x190a75fc643057e)) (q (w 0xad417c8ec184ba 0xa141448b669d87 0x2e6c1be8ec3051a 0x13ec36a4b679cba) (w 0x313c5b38ec38fda 0x3b1672e837d051a 0x32ac73080db0e35 0x2d9c3f688170f32))) (q (q (w 0xa141448ec502f2 0x39745cd8ebf06fa 0x20fc0bd871481b7 0x1c5241fc5071326) (w 0x1f643c986f301e6 0x36e06d836481e7 0x1a2a5b3c9930e19 0x13ec3614425884a)) (q (w 0x20fc3f34b9b8f1a 0x12743f0483f9016 0x263c3f64e618fde 0x36e06d83669d7f) (w 0x1b5a762ce910fd1 0x278a763cc9f1756 0x1b4a764c3750706 0x3a443fb4ecb8112)))) (q (q (q (w 0x3a46144826d1952 0x3ac12a89410661 0xac4766c2fb05f2 0x98a767cc591d22) (w 0x3b3c1b24ed19336 0x64c10e8ed09d9f 0xac45ea80eb0222 0x6bc17c82fd057a)) (q (w 0x202c64f850b0a62 0x205440187d11022 0xbec62a83308fa3 0xd943ff82891986) (w 0x142c2c9857903f6 0x3b3c4098809101e 0x3af406d8c590fa2 0x200e1428e908fa3))) (q (q (w 0x2a5413088d71885 0x14543e88643057e 0x31e23e8cebd1802 0x300475e4e918aa2) (w 0x91c40186729d9f 0x200e415883e8ce7 0x154461a8e9f1d49 0x3a5c38a48039006)) (q (w 0x200c763483f8f26 0x20fc65e8e929007 0xa341368802907f 0x1b52401c3671d7a) (w 0x200c40b880f17c2 0x200e75e826d051a 0x154e2aa85531111 0xa341368959107d))))) (q (q (q (q (w 0x1f441b28ebd1006 0x20fc4ac8e80907f 0xd944018cb70532 0x2b0a06dc7d101b6) (w 0x2c6c61a405780ae 0x1d4417d48038b26 0x19ce339883f856a 0x1e5265ec3650f36)) (q (w 0x32f440183650ce6 0x36c3e88e5d06fa 0x21b41a38b128ce7 0x20fc6544803840a) (w 0x171c136880306fa 0x1e4c40283650e7a 0x36c3e886731016 0x19ce75287ee81b7))) (q (q (w 0x10960cd84210849 0x1fba401cc070e1d 0x15d4195483f9656 0x15d61a484e3026a) (w 0x21b638d8ccb1351 0x5ec3f68b1b1b85 0x1e64436859306ce 0x21b640b880f0b26)) (q (w 0x21b24d4c1351661 0x36e76787d101b6 0x1af23e8c21504cd 0x138c09a8a350532) (w 0x68c26046bd8692 0x21b653183e68983 0x36c589cc711d79 0x301e0308e7c81b7)))) (q (q (q (w 0x235a533c49514cd 0x3aca46bccef04b2 0x2f8e5f18c450512 0x2f8c32188d706c9) (w 0x235e06d8ebd0a2e 0xafc42a826105f1 0x235e75e88d70c86 0x1f9c3f4882918f1)) (q (w 0x291c4dd4be38fd6 0x291e2f186169377 0x9b4567cacf1869 0x239e4738264988b) (w 0x179c212c5970849 0x20f461a831b0b8a 0x1bb460586cb1052 0x1f8c3db87370fd2))) (q (q (w 0x263c3f587e70fda 0xb2c1b2826d189e 0x31642608c4f1d6e 0xd92605c8d71d7a) (w 0x3af46058cbd851a 0x108c33c888c9817 0x208c29881e5063a 0x21cc28385030bd2)) (q (w 0x142c4ef883d0aa2 0x1fdc6558d1d1a22 0x109218ec713157a 0x30d42e285e703ca) (w 0x1f9c414883d10e6 0x1cdc3db87e30fda 0x1fac3f48be30d96 0xb2c1b2826d131e)))))) (q (q (q (q (q (w 0x13041ac82e3063a 0xc7646b8ebd18b2 0x1cd4655849d1a21 0x127448187d8884b) (w 0x223404186508bcf 0x2cd40b880fd01ee 0x1b5424d813112d2 0x1f2c3fe87990e36)) (q (w 0x179c33cc7df0e92 0x25a4237852e8bcf 0x1fa438788290a16 0x1e343e987eb0fce) (w 0xc741b2826d0bce 0x302c08c817d02f2 0x178c622431d91ae 0x263c3f387ed107a))) (q (q (w 0x179e06d8365189e 0x20f42f18c4506c9 0x36c4c787ed0fce 0x1b242138d5e8e27) (w 0x12743d987d50fb2 0x19e633c84a50956 0x228412484210b89 0x11bc07b8645118e)) (q (w 0x12644b4801b0106 0x1b2c4148ea90942 0x1f8c3db87370e1e 0x1e343e987e70fda) (w 0x5f40bc87130cf2 0x235c31383590bce 0xc742d880db0ae2 0x178c54140839d7a)))) (q (q (q (w 0x3ab4079883d072e 0x2fd44ca8ca881e7 0x5ec7618c5906ca 0x3aa2079c51501e6) (w 0x2e6c4c786cb0112 0x3ce1ac80f302fa 0x1f7c3ec8e6b0fa5 0x189c07987b30faa)) (q (w 0x3ce28a86930b8e 0x3cc62c8cd10849 0x20c60085150d26 0xd9c75e88d701b6) (w 0x9b44c78ea68107 0x3ce75e8365051a 0x123414c842f0ba1 0xc76285810d196e))) (q (q (w 0x1e5c3c987950dc6 0x142c075890a8843 0x200c37b86f512d2 0x6bc4634425892a) (w 0x179e24882fd0722 0x3ac4c24679821a 0x1ae41c884910e27 0x1094285817b0a5e)) (q (w 0x154433c86f70dea 0x2fd2212c4af092a 0x32dc2468c590d66 0x1084212882b021a) (w 0x30040798495095e 0x235c06d8ebd0106 0x142c4ea852e8843 0x1f9c3f488290fd6))))) (q (q (q (q (w 0x3cc24a84210f1a 0x235c75e80831802 0x17445cf85348843 0x1234248842f0722) (w 0x1e642858751084b 0x10844048813101e 0x3af40418c0111ae 0x25ea210c0f3092a)) (q (w 0x154406d89791412 0xf4c20984068a6b 0x124432283911142 0x3ac07680ef011e) (w 0x1f8c098896902e2 0x2202359c7370f6e 0x1acc387875182f6 0x19e437684a90962))) (q (q (w 0x300429a878d0fd2 0x316438544a9892a 0x20ac0bc8cb71d1e 0x1b52258c4950fe6) (w 0x1c6c204817b0112 0x1fb420c83d31b9a 0x12c460084a9101e 0x145446b84210d26)) (q (w 0x36c75e80831802 0x31e2041c36701e6 0x2c4c04140db835e 0x3ce15e8cf68107) (w 0x3b22210c391132d 0x3b32254c37f06f2 0x240474944b19986 0xb0467b45358aa2)))) (q (q (q (w 0x1a4e04b8d8c8cf3 0x20ac5958b3d0ded 0x124a359ce9d095e 0xb0408785df08c6) (w 0x2d2401c44515f2 0x215a05ac2670476 0x235e39686dd0632 0x2dc059806d0301)) (q (w 0x1ec46ef87ac9203 0x377c37b49038f52 0x240c18c86fb0de6 0x2a5413089649207) (w 0xafc3548c051886 0x2b2462142619aa6 0x1aa615f89370a2a 0x1aca485c34313dd))) (q (q (w 0xb4c6c449039206 0x17945dd86b30dfe 0x1b6c37386f70dca 0x12942558b2b105a) (w 0x20c1be8903095e 0x1bd42c983e6926f 0x2cac41188250dde 0x184425784a51056)) (q (w 0xf9e35989030c26 0x20c1f38c01126d 0x235c4a086a887cf 0x200c17d80eb06fa) (w 0xf9c32182bf04c2 0x2b9a130ccaf0106 0x27fc3478a8115a6 0x1bbc36d86e70dca))))))) (q (q (q (q (q (q (w 0x12ac72c8b2b105a 0x9844c784af094a 0x1f3c44442618106 0x123454882fa87cf) (w 0x1eb43d085e5021a 0x1d341f346b38f62 0x125467986b287cf 0x22aa359c37d093a)) (q (w 0x20c3594889821a 0x3ad2359c98f04c2 0x1eac2a885e50b26 0x1cac3d487b10f5a) (w 0x30d246bc79d0f4a 0x1d143e3880719ca 0x183c2f28c1b13fe 0x240e25584a50a42))) (q (q (w 0x154449bc5930dfd 0x20324b4c7d90fb6 0x32da49bcca3126e 0x10bc49b85cf0532) (w 0x240c4b4810d091a 0x240e24e849515a6 0x2054730831d1021 0x300446b89031016)) (q (w 0x1acc25284950106 0x37ea18ec261131e 0x51468d46b39aa6 0x385424e86b30d52) (w 0x236c35986a9028a 0x1aa6130831d0d8e 0xd0c3c3872714c5 0x107c28f823707ce)))) (q (q (q (w 0xc5c18988650b82 0x129442b8bbb0c26 0x19121f3c27b0956 0x134445081bb0282) (w 0x12c26e89ff118e 0x1ec43c2872d0aa2 0x1e743d2872b0f52 0x12ac252837d07ce)) (q (w 0x12441c8842f15f2 0x127400e810d091a 0x1aa418e898f092a 0x1eaa0a0c08304c2) (w 0x231a0ddc7b11bfe 0x137448e431d9b7a 0x1e4c402834307cf 0x12542488391063a))) (q (q (w 0x20c24e801d021a 0x1e1e20c8c0c8d67 0x30040dd86b31022 0x12441c8842f0282) (w 0x127400e810d091a 0x984354898f092a 0x397c37241418106 0x5140a987068377)) (q (w 0x98639587a50f3a 0x1aa61be8e8d0d89 0x117c38381771b05 0x1e943ce844b02a6) (w 0x54e3d682610e56 0x85e19b82171091 0x1cb436381530d51 0x1e8446d810d091a))))) (q (q (q (q (w 0xdf44c78495093a 0x54e04181bb0f52 0x12441c884191c05 0x1aa6679837c84c3) (w 0xaf40c8415382a6 0x412359c337066a 0x4c3594105821a 0x235e41787929093)) (q (w 0xdf40418cf30375 0x434034801c8377 0x6ee0a980830376 0x72481c27b10c9) (w 0x263c24a849d04c2 0x54c1be80830376 0x37c0bb811e82a7 0x16fc2b987688377))) (q (q (w 0x154426a84d109fe 0x72130c4ab094a 0x15ce24a849d091a 0x41606781050db9) (w 0x108249bcdcf0e19 0x74217849104c2 0x263c24a849d0ae6 0x1e74417813f01d6)) (q (w 0x10863d487850f4a 0x8dc61a49698c4e 0x1a3c573865306c2 0x20f418b831308ae) (w 0x1544411882510e6 0x43473a482593be 0x359c2fa499581d6 0x2b9c19e832893ab)))) (q (q (q (w 0x13fc3228865017e 0x381c26888a10d1e 0x235c42e813f0036 0x1cf43df87f10f26) (w 0x12442178391063a 0x12ac00e89950ae6 0x263c24a849d094a 0x25a418ec04b0106)) (q (w 0x46424948658106 0x50459288648927 0x373c383415382a6 0x108c4124865828a) (w 0x20962838503083e 0xe444cb851b04c1 0x24dc2468491085e 0x209424a849d0ec2))) (q (q (w 0x1c52130c5511046 0x51443282611b9e 0x98609586270106 0x984041831d0841) (w 0x5060a981410c4e 0xcd20a9c4410bbd 0x1aca130c72d057a 0x12a4359431d8f6a)) (q (w 0x984412849d063a 0x212434142618106 0x43c2f3426184c2 0x125424e801d063b) (w 0x1b72210c72d131e 0x12bc00e831d1112 0x10844128495093a 0x108618c8618863b)))))) (q (q (q (q (q (w 0x4342b980d919ed 0x263c24e882b003a 0x98418ec31d0d06 0x37ea130c1410106) (w 0x41445544a98952 0x1a0c412849d095e 0x103c28141058e5a 0x195c0814573904a)) (q (w 0x296c0b788a10036 0x12343ea870d1c0e 0x127425784a50956 0x15444118573092a) (w 0x31ec3ec410385c6 0x40c38a84df16de 0x33c05d812b0286 0x20c0a0810501ae))) (q (q (w 0x20c0a0831d04c2 0x41639887aa8207 0x203a0a0c0811525 0x230438d8a7f1ade) (w 0x2a5a130c27b102e 0x142c2bc85f70b2e 0x7ec1118813101e 0xcdc1698299057e)) (q (w 0x1d245dd8857066a 0x189c10b81e10ffa 0x1d9c40487ff04c2 0xcc40fd8938842f) (w 0x9ec10b869d057a 0x375c3b342178ece 0x20c3d782170f32 0x98659282178206)))) (q (q (q (w 0x40c13087cd0d65 0x11341668ce484c3 0x140c70383290846 0x4d46e68d1306be) (w 0x4d61a084df16f2 0x171426d84d90aa5 0xcfc19e841912f2 0x1ff43e5874906c2)) (q (w 0x1e6440480830f5e 0x283218ec10304c2 0x25e426c898b14b2 0x21bc1de80b28663) (w 0xcc400e8491074e 0x3ac00d898f092a 0x25c036883110ba 0xc7413682830daa))) (q (q (w 0x1f2c3a481350e36 0x85c04187af0ffa 0x40c40482610f32 0x85e71b835e826b) (w 0x11da130c0c10d2d 0x125c264894b0036 0xe5c5328a0d12f2 0x1d2420c898f1316)) (q (w 0x4d434e80bb0ffa 0xc7608188090fbe 0xcc62818a6709a1 0xea42a9c0931295) (w 0xe441d3840b1042 0x110c24a845301a6 0x2dbc20c898f12f2 0x2ec18e810f0cf2))))) (q (q (q (q (w 0x1ff43a481350d3a 0x16c434941358206 0x5bc0758330863b 0x5146e7871a8663) (w 0x1a12221c1350206 0x1f407e80f709b2 0x1f2c3a48e071062 0x262c025812b0ffa)) (q (w 0xcc22b9c7df0f32 0x4d422185730256 0x2abc21245e78206 0x3ac409880f0a16) (w 0x2e02212c799105e 0x20bc075842519d6 0x19c00588090a2e 0x110c2b9879900ca))) (q (q (w 0x2dba212c103026a 0x4ac41780eb195a 0x4d422185730f32 0x1e6232bc103101e) (w 0x3b466d46939bae 0x106437c8507095a 0x71466088311c66 0x33ac133826b10ea)) (q (w 0x195c34987670b62 0x179c26c84db084a 0x12c3fe87cb0e92 0x15cc032805f00ce) (w 0x12e08181350886 0x5bc19480eb1481 0x110e6d687de884b 0x50c38d84df0662)))) (q (q (q (w 0x40c025869d0256 0xcf41564331826a 0x1354195832d086e 0x19d43288051009e) (w 0x3f426c868b0d1e 0x262c418844310ba 0x1f2c3a487df1c0e 0x1e6405d812b0ffa)) (q (w 0x20c3d782e316de 0x12c34e80d7019e 0x12e0818331026a 0x112c1c3845918bd) (w 0x62c0c685d0819f 0x4d60c181208207 0x2dba198c82f0f09 0xf4c69240cf819e))) (q (q (w 0x11661f783dc8887 0x4922b9cb250d65 0x21521dcc3b9077a 0x35464a43bd80ca) (w 0x179e23089a281ab 0x100232bc93d09e9 0xa6462644018876 0x1a4e1a1826e8877)) (q (w 0x54a359c3510e09 0x224400641538bfe 0x11142f04767994e 0x122a424c2c1104b) (w 0xe9a245c37906ea 0x9ec12843bb8776 0x21be7428b0690cb 0x22261bf83751085)))))))) (q (q (q (q (q (q (q (w 0x2472448cb1b0b81 0x164c2bd48ab86a2 0x1f6c45587e09183 0x4c5b648ab8e1a) (w 0x64246bc37b06f2 0x23c43b649378446 0x25a659888109273 0x1e1438389a90f55)) (q (w 0x1eac2ba87b09317 0x2cb41be49958e0e 0x26124d4c081012a 0x1d2c3f449df81e2) (w 0x283621789b09413 0x15ec59883251239 0x3c441743258b26 0xc961e9832494b3))) (q (q (w 0x321239dc73b1469 0xe1c27a4a358a46 0x4fc39d4a65870a 0x264160819094cf) (w 0x144c1fd86568583 0x100c4ad46579402 0x2a464e68a8390ba 0x318254bcb310fd1)) (q (w 0x188a583c00501a2 0xd0c3d54b1388ce 0x1eaa39dc73b1662 0x4fc39d4325864a) (w 0x254106473b89ae 0x304338832d02ea 0xd1c34b868f018e 0x9bc25283d5079e)))) (q (q (q (w 0x2d4409f895b1362 0x1fa43fa880f13b2 0x171c2358e1f0e96 0x19c659a86d084df) (w 0x29da137c4d704dd 0x25ec2528a630c52 0x154420c89d916a2 0x1cac3ce87a90f46)) (q (w 0xd165338343068a 0xd143f686930f5d 0x9be13784d70cae 0x28421a2ca0d1345) (w 0xd9c0bd81791cc6 0x9be137813f09f2 0x4da531c6570e75 0x135c5064a678766))) (q (q (w 0x31c533869694ef 0x26c44ec832d089a 0x1e8c28481fb027e 0xfbc2c3858b0f52) (w 0x164428f834307c2 0x119c316863109ea 0x268c32086230bc6 0x298c39d8a6514ee)) (q (w 0x9bc2e384d708d6 0x1cee6eb8eb08c5b 0x195c531c9791411 0x24b41b54a6789ae) (w 0x29de43a8368925b 0x5ec09f8a911421 0x29dc5e84a1189ae 0x19045318a11125a))))) (q (q (q (q (w 0x17f41fd83ef068a 0x29943118b13071e 0x352426b8a6709f2 0xdf21a2c26f0c5a) (w 0x2d2436b462d8b62 0x28464bc87ee925b 0x28221a2c34509ae 0x299e24a84d70a06)) (q (w 0xd0c31985031d49 0xd14192849509ae 0x9ec757432589ae 0xc9428187a31502) (w 0xc961a2849509ae 0xdf2533ca670689 0x29643ba4a77851a 0x13e43a883669523))) (q (q (w 0xc961a289d3064a 0x1d4617e8e0505f5 0x1d442818a910dd9 0x12f453386570b0e) (w 0x13d457983fb04de 0x11e424088d114ca 0x125426b83250c82 0x1fba137c34508c2)) (q (w 0x9be1a2826f13a6 0x1782192c3a110b5 0x298a1a2cb6d01a2 0x100c42e475189ae) (w 0x151242dc4d30a0a 0x148c29288d1090a 0x41c09045258c82 0x20a44ea4a6381be)))) (q (q (q (w 0x189c1af8363067a 0x27563f687370fc6 0x144c1fd872109ed 0x28344a64a679402) (w 0x9bc26b8a010c6a 0xc2418c8dc4929b 0x275406083d50126 0x5bc4d8895b10ba)) (q (w 0x1fb43d1813f129a 0x135c23587b70e6e 0x25363a8826f0b8e 0x216a4eac38515c9) (w 0x26c2500c4d7027e 0x283641780eb158e 0x1c3a4a6ca011299 0x228c4a64a9193f6))) (q (q (w 0x30044384ac784de 0x292c3764ae58ea2 0x26a2596c77515e7 0xe9c3658a5b006e) (w 0x4fc3878a0d12ce 0x275432084d71402 0x9bc563875114ce 0x3704440475195ca)) (q (w 0x1d4443884d712f2 0x135c5044751958e 0x280659483629353 0x282637280f10661) (w 0x176c3808509026d 0x10bc41e85e308a2 0x2a443f3882907c2 0x171c26b8a6709ee)))))) (q (q (q (q (q (w 0x1fb423084950c4e 0x9bc3a889a90f6e 0x18e42c88890826f 0x1f9c414883d0bc6) (w 0x1fb409b8a551872 0x1d4424a89a90fca 0x1d4209bc26f129a 0x2e0a09bc13713a6)) (q (w 0x9bc2fc870188c2 0x2952448c751026e 0x12e413788911116 0x13d209bc751026e) (w 0x1f12137c3810706 0x278c32085871662 0x4fc13786350bf2 0xe0c1bb88d70bb6))) (q (q (w 0xdec1bf837906ea 0x4de26b831f026e 0x12e64b982bf1371 0x282c3a385e313cd) (w 0x4cc525475187a6 0x25361de81469123 0x1b024d4c09511e5 0x1db24f1c6cf0372)) (q (w 0x279e04a87a911e6 0x283615c82110e15 0x309a548c3d313ed 0x1ef45884ac79aae) (w 0xcdc506833495cb 0x2cf60ea8b46941b 0x5140a1819114a5 0x267a5a3cb3d15ca)))) (q (q (q (w 0x129434b499f885e 0x1b4039822696a3 0x75c0888934844f 0x1940a1819096f3) (w 0x1e525c0c8551276 0x254c3ba4b838e8e 0x11f417d49538fce 0x1bb44ef86ca88fb)) (q (w 0x50c0ca4b9b8eea 0x1fbc3a887e8973f 0x121c49a475192f2 0x16cc0e48d6297a3) (w 0xe8c0ea854c97c7 0x6441994c058b66 0x2b940a1c8670286 0x16cc61d4c0b8f7a))) (q (q (w 0x1fbc51187e89837 0x2e7e0a28b9e984f 0x37e261cc81d04bd 0x5140a14c3b8b26) (w 0x51669d800c8287 0x250a622c5031761 0x642626c2bf08fa 0x175c3114c5f843a)) (q (w 0x1d42642c9a318f7 0x25e43c6475189ae 0x328e09b84d7192b 0x2f6a654c8790dc5) (w 0x32be47d8cad84da 0x22c61fd83ef1161 0x227c4cb8a0505dd 0x28164bc87e70eea))))) (q (q (q (q (w 0x2814665c9790fd9 0x28145ea8bda940b 0x142414c82b90586 0x24f42308d550bbe) (w 0x13d451a845b08ce 0x87c2d886571162 0x1186651875109ae 0x24ca432c09510c9)) (q (w 0x116c2f349338612 0xbbc68b82ec8bcf 0x1b845998502927b 0x24f6594893d0eea) (w 0x1ea43b689391229 0x16144f4493d927a 0x4ac2688333085e 0x492502c4d7066a))) (q (q (w 0x34f401f8c6302be 0x88c10c899d1a0a 0xae44d185d90b1a 0x348c2de87e682bf) (w 0x12541be82ed1772 0x28d44ec8b62946b 0xa6449e815f092a 0x1dd20afc4d706fa)) (q (w 0x57c5024a3592f2 0x135c2f38a350c86 0x7ec56a853082bf 0x1db44f385510372) (w 0xdf40af87a90f5e 0x179c27a83fb07de 0x195c5328ca309f2 0xaba0afc4610ea2)))) (q (q (q (w 0x5c1b880c707aa 0x4ac0a184d109a6 0x62c2e3834d066a 0xabe594835f0532) (w 0xabc1eac9790f45 0x57c011893d1422 0x13e409b84d706fa 0x1d4432b84611946)) (q (w 0x25e440c895282bf 0x135c1be836702f6 0x13e40af87510cae 0x35a41b3415f88c2) (w 0xe2c1c684f4855f 0x88c73e86c68717 0x161442a44f98b16 0xfec1f784f912a7))) (q (q (w 0x29942f384f50972 0x355225cc7510cae 0x30e222dc45b08ce 0x121c36342938526) (w 0x116c4dc8d550972 0x57c15f87510cae 0x57e65184610716 0x268c642842f1439)) (q (w 0x125425e8c4488c3 0x11861be84d708c2 0x119e4d185d30c45 0x328c458846102bd) (w 0x299432b85e709ea 0x25e45d844618ea2 0x179e15c88328973 0xe2c27a8aa51625))))))) (q (q (q (q (q (q (w 0x8c25c837c8717 0x135c64a838b1162 0x11843a8815f026e 0x118613d825e8717) (w 0x2be408889370b19 0x3132233c6c708ce 0x2994321846712a6 0x116c27a83ef07f6)) (q (w 0x1d440af86570716 0x337c0798c6882bf 0xfbc0af86410b16 0x328c22d84f507f6) (w 0x24ca0afc38b0ea2 0x2d421c5c1b90aa2 0x31428285030822 0x17b43c644679662))) (q (q (w 0x13d638086228973 0x26022f6cc71150d 0x10bc45785e101d6 0x194232bc4d70e8e) (w 0x1a3c047809301ea 0x1d4603088668e03 0x142465781fb12c1 0x20ce3a3842f0bb6)) (q (w 0x25e4387895f0fd1 0x299c0af493389ae 0x28d46c8824a926f 0x24cc26b8c0106fa) (w 0x254e65683628497 0x393a4c0c21f195d 0x1b546b882670516 0x1fb452d8b350102)))) (q (q (q (w 0x54c15c89810e36 0x135c10f88b109ee 0x332a458c64102be 0x28161be89819b22) (w 0x92c51a84d71162 0x92e4998ca309ae 0x92c458c9d70f45 0xdf426b89808497)) (q (w 0x33cc3ba498198e2 0x31c41be89810f02 0x25e432b87e89303 0x195e28a84d711e2) (w 0x195c1928c0b1409 0x222c52a84f309ae 0x26040af824b1946 0x1df42338746864b))) (q (q (w 0xc943c087770eea 0xea42e384d708d6 0x57c125888b14aa 0x332c6c88a34864b) (w 0xc94600846786fa 0xe2c3f3432589ae 0xc9619288b08717 0x1c108842d14e5)) (q (w 0x301449385651ca2 0x119c4458c0b03aa 0x20a4523883288cf 0x25e43f487ed113e) (w 0x19044458a5508ce 0x328c125815f064a 0x42c370465789ae 0x10bc24a84af091e))))) (q (q (q (q (w 0x1dd43be87470a06 0x302c1d086570f02 0x328c125888b14aa 0x1bd232bc4d702be) (w 0x10ec49e4833975e 0x1454419843b8e8e 0x20cc21d877c9067 0x145432b837d0046)) (q (w 0x222c52a84d708ce 0x57c1258ca3064a 0xf2c25d8a008877 0xa2c0fa81f30856) (w 0xe8413682b90e16 0x87c6058bdb0666 0x34bc2b28c8688cf 0x15961cf85131072))) (q (q (w 0x28d466589790715 0x1824233837d0aca 0x190426b843b14fe 0x328c192888b14aa) (w 0x135c1ea815f0496 0xc9658c83648497 0xe2e2c2857f14e5 0xf560fd8d8506c9)) (q (w 0x13dc1fd83ef0b1a 0x30041be838b0e42 0x92c65186431266 0x24942a4438b82be) (w 0x15045638113078a 0x2d4c19a85d50bae 0x190c192836702ae 0x222c52a8959073e)))) (q (q (q (w 0x16d412c83648877 0x190c1b38157066e 0x57c125838b0876 0x3504457443b9946) (w 0xdf41b381571722 0xe2c279843b1802 0x328c125888b0c86 0xa246dd438b82be)) (q (w 0x396c5cd443b850a 0x24cc26b836702f6 0x92c49989590496 0x2f6c15c843a88cf) (w 0x1904445821f0666 0x11146598c608877 0xcd472984c71c22 0xa3c6dd415382a6))) (q (q (w 0x160c31c45418522 0xfec2c345498baa 0x159639084f707de 0xd9c0bf854106c9) (w 0x275444581530572 0x92c49b843b0046 0x119c1c5815f1946 0xae4144870a82a7)) (q (w 0x222c10f833317b6 0xf2c0f880388877 0x18d42ed8479090e 0x10ac04e8549013e) (w 0x10c0ab817b066e 0x219c38583670742 0x295427982af0572 0x182421d8a7f1116)))))) (q (q (q (q (q (w 0xe2c320846702a6 0x10e0af8ca30496 0x57c02185f909e9 0x55e55288a282a7) (w 0x10c0a9888b188d 0x257c3ca404382be 0x4dc26b81538e0a 0x21244a6893a8497)) (q (w 0xe2e1de893a855f 0x2c44363810f028d 0xaba1decb790716 0x10c65183bd0a2a) (w 0xef666f8b80855f 0xabe0218ca3055e 0x1b1c088838b0951 0x328c15f8cb71006))) (q (q (w 0xfbc27c44678086 0x116c2b284f707f6 0xef4320815f0086 0x10c1578ca308ce) (w 0xef6263848e855f 0xabc12584f302ad 0x55e09b879102be 0x2a942b38acd17ad)) (q (w 0x17e427989ad14aa 0x4dc0ab84f50f22 0x55e0af82af0bf2 0xafc6aa847d1145) (w 0x10c15781570bf2 0x3ac722404382be 0x24140abc2ef0c32 0x4c4a1872506ea)))) (q (q (q (w 0x178414c8009001e 0xdec1bc85db0bc6 0x2564263415f8f9a 0xe0c1bf848b09ee) (w 0x2bbc00a424b8702 0x1f12157c3d313ee 0x1ee427b82af0b0e 0x17e40af824b0c82)) (q (w 0x1e2413785db0c6a 0x3c00983770702 0xdec00483790706 0x642009c1370086) (w 0x10e17f8c15021e 0x9aa09bcd0119c1 0xaf417a8193005a 0x92e0168ce882bf))) (q (q (w 0x3aaa137c26706f9 0x347c3b542af86f6 0xfbe2718a288703 0x77a22dc5fb0c45) (w 0x352c3ed4467805e 0x20bc68a447d87a6 0x2ed43ec44a982de 0x69c55f44e38ee6)) (q (w 0x13de4c286d289eb 0x33aa27cc2110e69 0x1a3a2a0c21f19a6 0x167a2a4c4a7095a) (w 0x2a8c1be456589b2 0x15fe1b08bbb04da 0x15322c2cc530c45 0x1cc0c0458d8a32))))) (q (q (q (q (w 0xfac2e146098166 0x141231ac41f0a0a 0x10a232bc41109b6 0x3b432846c787da) (w 0xc00581148f13 0x113c06286848f23 0x840f28b70818b 0x94412780bd00a6)) (q (w 0x1f36169817302e2 0x35cc3298a27042d 0x182630480b6842f 0x20520f5c1eb13e5) (w 0x1f341b048038c7a 0x80c55e47cd86c6 0x20ce0058c988407 0x20e62d8821f1219))) (q (q (w 0x289a457c2050659 0x22c61b1835f03c6 0x71417c815f05f9 0x2b020afc5b1043e) (w 0x25c6b848f199a6 0x9942b0826a921b 0x16c410e82f51986 0x2496088872c8ac3)) (q (w 0xbec0e882bd031d 0x74c2a6493385fa 0x50e0a18e1a926f 0x203a49ec43709a9) (w 0x1c5bb494d8a16 0x23ec36a4007801a 0x8dc118832a92bf 0x24e659489389303)))) (q (q (q (w 0x1ed24d6c0951d5d 0xed422349f38916 0x111e21b8476876b 0x1e8c3c687430e1d) (w 0x161c1f6809e93ef 0x28460e285ea940b 0xd8a2b5c1f50ad5 0x329c1344a1d90c6)) (q (w 0x190455b4a298c82 0x291e06a8da4946b 0x102252ac3d31279 0x12c41b2447d88fa) (w 0x6ac258cc5919a2 0x5d4202847694cb 0xe4460c447789aa 0x22146c081c294cf))) (q (q (w 0x2a8e4ac801c94e7 0x1f4a55bc8951069 0x36fa56ac49513ca 0x2b540934af9811e) (w 0x2a8c62a8d81007e 0x125427d87d29623 0x2ca60958bbe9627 0x31540938b130d91)) (q (w 0x2c4e5518d81007e 0x2c4c05883bf1611 0x5640ad863d1652 0x1f8408f812701ca) (w 0x1ed401f8c551622 0xefe5518d810fae 0x38c0ac8e3d0e69 0x169c41380b89613))))))))) (q (q (q (q (q (q (q (q (w 0x38c0ac87350482 0x47a0acc7d70f6a 0x4ac23181590ec2 0x1f4c6c0803d13fa) (w 0x2b543f04159892a 0x2a8c1df815908c7 0x3ac584812082b3 0x4ac0b8816f0102)) (q (w 0x360401e83bf02b2 0x1d8409341599546 0xefe6c0803d0256 0x47c0ad863d08c5) (w 0x360401e83bf18aa 0x5dc0acc1591546 0x204549812082b7 0x37c08b8126877f))) (q (q (w 0xefe0bb8045077e 0x5dc1df802d024d 0x1f543e643bf808a 0x1e84231c7b30e66) (w 0x22542de476192b2 0x1ed403a84bf0fbe 0x25643d087d30fae 0x59a413c3bf092a)) (q (w 0x1ed441380b907ea 0x56c02281770fae 0x1d843ac40b9877e 0x20405c826d0516) (w 0x56e04a87cc8173 0x1e8442b86251129 0x1140bb8128877f 0x24c21facd9d092a)))) (q (q (q (w 0x2be05781f900ea 0xa2c0fa83bf0eb1 0x49c08b8033015e 0x25640bb87d70f6a) (w 0x367424a80b9008a 0x2be1fa80df01ca 0x6741c780350795 0x7d40368075024e)) (q (w 0x37c05780b70162 0x367424a83f501ca 0x5dc3eb87b50172 0x274c63b40af808a) (w 0x283416380e302ca 0x5dc3e987d7066a 0xf400282e1015e 0x13e2058c17702b2))) (q (q (w 0x2c43de833714e6 0xb84057817702b2 0x37c70788848163 0x564170807302c2) (w 0x1b453940b782ee 0x56439a80e302c2 0x2dc17080af02ee 0x3ac5d68758816f)) (q (w 0x275c0b340b18162 0x5dc071873500e6 0x5944e981208173 0x2dc01e80b10172) (w 0x5dc0ac80af0fa6 0x164c4f687e0815f 0xa145ed40b18b22 0xc41d240b78422))))) (q (q (q (q (w 0x1ed44e389c08173 0x15e2072c6410ac6 0x142415c833303f6 0x29ac28987db0162) (w 0x7ec5ae411785c2 0x164c1b0826d0af2 0x5862fc8bf482b3 0x3944e543a58fc2)) (q (w 0xd3c10b40e58a26 0x141c28184230b26 0x18943e987e1092a 0x3943ed8bbb1a16) (w 0x7843d987330faa 0x15c2bc43bf8ac6 0x5641a6834f12aa 0xe941be81e10b26))) (q (q (w 0x365c60d87db0a12 0xc7c3ea83bf06fa 0x15e17087a10342 0xa443ed8be10d91) (w 0xd9407287e104da 0x15e2b180571a16 0x2c6c072cd8b1241 0x1f842fc832482b3)) (q (w 0xd920acc7db02b2 0x16bc6f2821919e2 0x1cd417081590a26 0x30fa0acc11700ae) (w 0x11ec54f8a350bf6 0x144c4e585af0432 0x1704352855e8523 0xd8c1a683050ca6)))) (q (q (q (w 0xc9613d89211776 0xe9645184bf0989 0xfec2fc87d70f6a 0xc943f08a3913da) (w 0x1e8414887db0162 0x1f54170875902b2 0x1f5c3b987b50e66 0x1cd4115860d0a56)) (q (w 0x1f82058c11700ae 0x27b43ed815997c2 0x90436488b50523 0x844529826d050e) (w 0x2c42d98a0d1a06 0x1ed408b80570e6a 0x1f6a02bc2e10fae 0x16cc5a340b181ca))) (q (q (w 0x253c1be86c90e1a 0x1e8444a827b0506 0x9b402b82e10f6a 0x1c344ac8c4e81cb) (w 0x45e3e98da709f6 0x5f40bd8c4f16cd 0x3941b481170d92 0x2c43e9826d00ae)) (q (w 0x334439a40b18fc2 0x1ed42d980b71ca2 0x9f442740e585c2 0x2546d9817d0d92) (w 0x2c4072875905c2 0x92417840b186ce 0xdf427e8c7081cb 0x1e843ef87731b22)))))) (q (q (q (q (q (w 0xd92058c0570162 0x391c69787351b52 0x1baa08bc5af0a26 0xa6448383258046) (w 0x45e08b85131886 0xefe15c8a470669 0x45e28989cb022e 0x1dcc08b8d910f41)) (q (w 0xb8405880570fbe 0xc3c19241178eb2 0x15c3ef8773022e 0x2f7a02bc0b11396) (w 0x2d7208bce470482 0x45c39a81c91d32 0xefc02b821f116a 0x2c428989cb0b5e))) (q (q (w 0x22544a9405785c2 0x2e9421d87a10163 0xb843da821f1942 0x36d43d043258c82) (w 0xfd456b815887eb 0x9b46b682890d92 0x15ec0fd8bda82b3 0x190417087b507a6)) (q (w 0x1f6c0ac87e10b26 0xb841df81a1064a 0x6840b043f580ae 0xfee55b87a082c3) (w 0x154430b85e317e9 0xd940b087df112a 0xc943ed815907ea 0xefc02b87d90342)))) (q (q (q (w 0x844058415985c2 0x56439a80b70f42 0xb843da8641077e 0x99c23382648163) (w 0x1b242c4829082c3 0x5841368d6d0482 0x56439a82110162 0x190402b82e1077e)) (q (w 0x1f846d787d28163 0xccc3648c3715be 0xb8428a821f050e 0xa4642082e082b3) (w 0xcca0acc1590e69 0x7d41fd86210baa 0x35b436481590512 0x2c428a821f0522))) (q (q (w 0x2f6a0acc2e100ae 0x14543da821f0c82 0x15c17080b102b2 0x56674185048163) (w 0x1dcc3d0827b1769 0x2c6c27142918eb2 0x37ac3ac852b0522 0xa545938abe8523)) (q (w 0x1b245a1827d06ca 0x1f6417080570eb2 0x5f46bd42918522 0xa463ac829106ce) (w 0x118a192c0d9058d 0x1d6414887a104f6 0x1932148c759012a 0xbc41a683bf817e))))) (q (q (q (q (w 0xa0413f835f05da 0xb3c1df43f586c6 0x9fc1af82ed05e2 0x1f541dfc3630502) (w 0x1f4a1fdc31f0e66 0x18943f0854f137e 0x16c43ed8d9f1146 0x2c41fd88950c86)) (q (w 0xb8414887730fba 0x259439a40b18f42 0x328428b89c10c46 0xa4410f85b109ea) (w 0x2e121fdc89505c2 0x188c2f1862f06b6 0x22541fd87db0b26 0x2c42e387e10f42))) (q (q (w 0x244c4bd40b19b3e 0x106428384b30766 0x1f5426b84e709d6 0xc1c05883090f66) (w 0x1f4c4bc87a10ee6 0x24ac6d140b18e1a 0x367c05880af0d92 0x1dcc44a83070dd6)) (q (w 0xb3c17640b18f42 0xd8c11982810cbe 0x1ccc3ea814f06be 0x5c21fdc627063e) (w 0x4ac3d9873315f2 0xbb41788299066a 0x8cc1a582810c96 0x1ccc3ea835f06c6)))) (q (q (q (w 0x1e8405883fb0e1a 0x34321fdc2e10ee6 0x1c3436482f1015e 0x1f841b1894f0506) (w 0x1dcc3d080b107f6 0xfee4ac8d0c8163 0x1b2421dc17d1aa1 0x31cc59a44639b4e)) (q (w 0xa343648467884e 0x118c3f0836504da 0xfec3868d0d0fa6 0x2c4148877305e2) (w 0x13ec43187de87f7 0x1cd43648605084e 0x2fd41368289051a 0x2482231cc5906ca))) (q (q (w 0xd94136828d16fa 0x1f4c3ed84630fc2 0xfee058829107f6 0xa343648a5f1695) (w 0x16c410f8bdb08c7 0xb8414883fb0f6a 0x118c13240b18162 0xb84148821f0b62)) (q (w 0x130a1fdc0b1035e 0x34340b8836702fa 0x2832231c12b02de 0xa4423187d719a2) (w 0x334468244bf85c2 0x130e1088bf505ba 0x1f642d98aeb0a8d 0x1f842c985790a16))))))) (q (q (q (q (q (q (w 0x12fc3ee85190986 0x118c19a833703f6 0x6bc17082910fae 0xfee1fd87db0162) (w 0x1c343f084ed1155 0x1f642f18ba288c7 0x15c40d089c117ea 0x35b405c8268897f)) (q (w 0x2c542d98a3f0a9a 0x14643ee850b0fb2 0x16ec28240b98ae2 0x18f417284d706c6) (w 0x15e439a8591097e 0x1dcc55f81fb0422 0xb843d080b10522 0xb963ee83fb1b3e))) (q (q (w 0x12fe0d3860517e9 0x6bc14880b905c9 0x15c425f8d9f0162 0x2b6c5f784488173) (w 0x15c2fc85150bb6 0xb842b88d9f0172 0x223420f850480af 0xd2c0cd86530d16)) (q (w 0xa0413f84a50956 0x225447d85bd06be 0x1ecc39987d50fbe 0x2e61fd87a10ee6) (w 0x141a0acc1590a05 0x2e2172c423095a 0xb3c6f8405780ae 0xd7c140827f0cbe)))) (q (q (q (w 0x2bc3758307142a 0x1ccc3ea80570e1a 0x1e84170831f0ee6 0x119a02bc62707f6) (w 0x15c36480b98506 0x85a02bc3fb0f42 0xa0413f815905ca 0x1bac1838a151162)) (q (w 0x164c54286c9015e 0x1f5402b87e108c6 0x2c43b987b30e66 0x1f4c2b883fb0f42) (w 0x178c2c882a880af 0x9b46e88362815f 0x2042d8821f04ca 0x15c3ed81af108e))) (q (q (w 0xa4405883fb0f42 0x1c7a02bc77305c2 0xf4c2bd40b18d0e 0x5cc07d8cd682b3) (w 0x29543be421782e2 0x113402886848523 0x381c4fd895b0182 0x4c40b781710036)) (q (w 0xaa62828503075e 0x23a2170c9970f51 0xcac027801b0402 0x1a3a100c16f02e2) (w 0x1a3a172c4970936 0x18ca1a5c4170826 0x144c1ae43fb8686 0x19042d9804a8893))))) (q (q (q (q (w 0x2dac02f8262889b 0x22f2231c10905ea 0xa5a233c5b31726 0x130e030826b012e) (w 0x142c23a8495122d 0xc243c244c5872e 0xa9419644e38f32 0x13ae13d824c89cf)) (q (w 0x299462c8cd10d99 0x1843c5801489db 0x71433244f98c82 0x173454c86d489f7) (w 0x1b3c28583630632 0x57c35c88bb0da2 0x540048853006a 0x13e413681f509f6))) (q (q (w 0xbf414c82bd0da6 0x71436282f9152a 0xf142b6401589da 0x13b64bc87ea82bf) (w 0x193c194833d0335 0x3d407d808f125e 0x5c227cc16f02e2 0xc04182833f1baa)) (q (w 0x5cc1b1836101f6 0xca419e864a89f7 0x2cea2afc16d1b7e 0x157c0b782ef0276) (w 0x23c049855f925e 0xd8c27d833f060a 0x8cc10044fb86c2 0x3d427d84f90332)))) (q (q (q (w 0xc841af419982de 0xc860f181e705da 0x263a020c0410249 0x2a409144f99cb2) (w 0x2f1c3f745fb824a 0xe1c1e28e388c0b 0xac415f8b1d0ada 0x1a1e2d88c248c9b)) (q (w 0xaf40758bad1191 0x142c0fa8cf48d4b 0x9ac134869f036e 0x231434186a50d0e) (w 0xbd415882990c82 0x52c15f868d032a 0x50415e819306ee 0x12544c787388297))) (q (q (w 0x1a0c07584c513e6 0x211c34f86430b66 0xafc34682f50d4a 0x52c0a082bd0326) (w 0x247c4c280148297 0xac43c5824b036e 0x19040a58c9101d6 0x281200ac87b11b2)) (q (w 0x1f9a341c64111c2 0x395c37946a59196 0x1fa2364c7d90fce 0x13163f587d3098a) (w 0x18f47328a4d1c61 0x31ac2a785bf0b22 0x10644bc898f09ae 0x190c2d986c9098a)))))) (q (q (q (q (q (w 0x3ac6a0837d108e 0x4440848c9105ea 0x5615f80150296 0x111a084cbd506c9) (w 0xfcc63a414b872e 0x1c645d18716888f 0x4cc38a44c58266 0x28f2262c16f098a)) (q (w 0xa2c3128495131e 0x274451e46c983ea 0x135c51889d51346 0x193412082870c7a) (w 0x31bc3de86c90e16 0x22f413582630c82 0x3c00182f50562 0xafc00a821d11b2))) (q (q (w 0x145a364c0eb1336 0x1584676848917c6 0x5417a82bf1802 0xc08a86c911b2) (w 0x112a08ac2bd002a 0x4541be445d88ba 0x2c642f184c4822b 0x15cc32184630b66)) (q (w 0xc07582bf0532 0x300410e8115001e 0xdf400a82f50cca 0x98c0fa864c822b) (w 0xafc58e8141117a 0x5410e82f50562 0x5043de81148283 0x39a00ac01506fa)))) (q (q (q (w 0x5208ac1690046 0x88c47840159a82 0x2fa4244854c8283 0x9ec3d844638c82) (w 0x2c1422e8622898b 0x15ce20c8bb68ac3 0xcda326c3c10d8d 0x190411186c791ee)) (q (w 0xbf467d830c8447 0x3af2364c015057e 0x237458646eb98b2 0x39743b28a430eb2) (w 0x540bf860714fe 0xd947448cdd01d6 0x1c2c668802306ce 0x1bac15882bf1116))) (q (q (w 0x109c58787f282ff 0x1ffc3f286cd183a 0x12c414682890a46 0x1bac1588e5d06fa) (w 0x3aea213c36504da 0x2e1c36444b1843e 0x1bac0bf84270c1a 0x29940e28b5a82ff)) (q (w 0x32cc72e88c8884f 0x5fc50b82fb114e 0x5fc17c88a5084e 0x1d7c7668364884f) (w 0x5fe0bf84271cba 0x2842213c50b0af1 0x216411446c98512 0x71403082650bd6))))) (q (q (q (q (w 0x25da2f5c6410512 0x283c2c8836504da 0x1bae38982fa8d9b 0x5ec496470d85ba) (w 0x25e426e88df06ce 0x27c43cd47178d9a 0x5fc36687170e67 0x1c5e4b586e28d9b)) (q (w 0x1fa239ac0810365 0xf341f74759981e 0x1baa1f7c6410b0e 0x1c3431c46eb856a) (w 0x328476287ec8e1b 0xbf417d8255061a 0x145c38687ef0e26 0x9b437586410fce))) (q (q (w 0xc343898b74861b 0x34441b2828d0d96 0xc360bf8c590bd6 0x17ae65e80eb1ad5) (w 0xd943f6826d1869 0x2dd416e87e7192e 0x1b2468885eb05f6 0x31643dc830d0b22)) (q (w 0x18345c38b5a861b 0xc36366830c8bd7 0x1b260f68ad718b5 0x1f2366c30d1d79) (w 0x107420546eb89ba 0x1b042d98d708e1b 0x20404a808906fa 0x7ae1d881ea8e27)))) (q (q (q (w 0x239a1d8c0890d81 0x276a3afcbd9038a 0x2b344cc82f9078a 0x272c4dd43c5856a) (w 0xd94158817f196a 0xbe400a82fc8563 0x1dce0178e6c8ec3 0x1eac3d48ba30f59)) (q (w 0x1f4e24e883c8f67 0x1d823ebc4191abd 0x149c75041cb8396 0x1f7e2fc85da8fbb) (w 0x2cf23f0c5af17d9 0x3c41947f38b66 0x209e2d98b4c8fff 0x315a08bc1170961))) (q (q (w 0x12f451544b18916 0x1e0d680069067 0x2c1a0d6c1891535 0xdc406240d981b2) (w 0x10061b88400818b 0x50205ac1a10169 0x16c4133414194fe 0x1834025484f843e)) (q (w 0x2d614380b490b3 0x4a2431c0811221 0x27401c41298306 0x1d441d8120813b) (w 0x16661a38598910b 0xdf2041c6cd0105 0x1f4604080950fa2 0x149c3fd80130c6d)))))))) (q (q (q (q (q (q (w 0x2d9417c45278a52 0x22564458e188c6f 0x19046438c890019 0x68c3648082801b) (w 0x228e0e2837c8d93 0x20c2b18d0b11c9 0x17ae2f58082914b 0x1632364c8a50d91)) (q (w 0x2c2c15a84830b66 0xbf417c81a3162a 0x153c5d5458d8106 0x17ac62c8c8c914b) (w 0x20c56b86c91616 0x30042c685ea9157 0x1b2462c81d3061a 0x163675e83651156))) (q (q (w 0x1d6c35f8a910ec5 0x17ac4e58e731cba 0x5fc321825d0562 0x20c1b2876103da) (w 0x50422c46bf8b1a 0x18f435f85b51582 0x6dc2f588550482 0x7b4321825d0562)) (q (w 0xd942c6876102fe 0x506041860d170e 0xb742c2815f0c41 0x31c40a089dd0982) (w 0x1d8417c8ebd061a 0x2f4c1b2415f8106 0x57c1e2860d170e 0x20c75e830d18e2)))) (q (q (q (w 0xd941428c2282ff 0xf140bf8dfb04bb 0xbe417e80d102be 0x3af41868c710106) (w 0xc34760836482bf 0x325a0afc15f1d7a 0x20c17d8b6f1892 0x11f4549815f0006)) (q (w 0x39741be84191d9e 0x20a0afc0891a66 0x34cc20c86d10d36 0xdf460081410dae) (w 0x506366815f1cba 0x31640e28ccd0bd5 0x20c0a087611d7a 0x31c2041cebd197a))) (q (q (w 0x20e0418ebd061a 0x12e20a0ca370d95 0x36643d1415f90ba 0x305c47c883882ff) (w 0x11246a78c428563 0x307410a811717fa 0x305a186c513001a 0x16b404f43c58446)) (q (w 0x11f6678826688b3 0x2074265458d91f2 0xdf404189570c12 0x88c18682c50046) (w 0x684120800b11f2 0x16b4214848907ba 0xe341c3884314a2 0x27c3908afb1442))))) (q (q (q (q (w 0x123a186c6410712 0x23e41d3826710f6 0x90411e835d0006 0x27c22087210b5a) (w 0xe1c18686410712 0x1b1c1ae430d968a 0x23d43c145ad8c82 0x16d63f788170df6)) (q (w 0x17ae37689090fd9 0x1afe26e869b8eea 0x42c247802b0249 0x19946d58bda8d8f) (w 0x64c364c21d0c82 0x1b3606c80230d8e 0x1a6a2dac6bf0b69 0x2db436685b512f2))) (q (q (w 0x178c57d82990706 0x1c8422085db08d2 0x2d141c38a2101b2 0x1e346d087a28d7f) (w 0x10843d846cd8fde 0x18fc26e86fb1656 0xc477442192f2 0x123c1d38031006e)) (q (w 0x1b342108023021a 0x190435f8083057e 0xa6457d8b45070e 0x11042ed85e31442) (w 0x15ba210c721061a 0x190408681d314de 0x1afe210802315f6 0x1d6e47785fb0135)))) (q (q (q (w 0x20043cd82a90e39 0x1aca3b1c7cf0e9a 0x262c3b18d93117e 0x11c0bb88df1d02) (w 0x1d6c0e481250246 0x1afc5b6800b01a2 0xe1c3208023180a 0x2bec5108299168a)) (q (w 0xc3422085db08d2 0x25e2359c4210e42 0x1afe14c85b58b6a 0x176c2f18afb1442) (w 0x1d6e35987210882 0x5aa41cce7b12d1 0x5260a6814900b2 0xdf4455c09502bd))) (q (q (w 0x74c2318b749163 0x375c3cd4463980a 0x1b8c18c87989193 0xdf472a85029197) (w 0x1acc2108afb08c6 0x137446446b38eb6 0x2364231837c91b3 0x1084390875b0d66)) (q (w 0x178c57d86be88c7 0x118c04187210bb6 0x11a359c4411442 0x1afe092812302fa) (w 0x8c71f81791125 0x341c1148b5c8eb7 0x1acc0118cbf0eb6 0x20c5b680050016)))))) (q (q (q (q (q (w 0x1c841c6864108c6 0x1084186844115f6 0x1c3c0bc8164871b 0x1dd406a85eb0d7a) (w 0x118e3c6808316da 0x4fc23189450f45 0x4c1c687ef0f1a 0x11a457d8a210532)) (q (w 0xe3639084410bb6 0x30145178c0b0e1d 0x1fa43ba85eb0046 0x2bec14c83830fde) (w 0xe3415f8421061a 0x1c72231c7211442 0x27c44088d951816 0x10841868383180a))) (q (q (w 0xc362318721071a 0x118c18680230b69 0xa642f1838d057e 0x1c845108afb0bb6) (w 0x51471f430d8882 0x12142a681d90392 0x19046a989e910ce 0xe0e15f8525061a)) (q (w 0x209c0fa88c50ea1 0x19041d6438d8392 0xe3c1588b7a875b 0x19045fd83ad001a) (w 0xeb615f8525061a 0x175c1cf886f091d 0x4c320863b071e 0x2ebc3c0439f8a4a)))) (q (q (q (w 0x1e1c37a44219cbe 0x137c605871a88c7 0x118c210837d1cbe 0xe7c1c288430722) (w 0xafc08985250c82 0xe0c18683ad0586 0xdd41de438392f2 0xc341c1837f06f2)) (q (w 0xe0e16182bf0226 0xabc1d6c61d091d 0x19041bc837504f2 0xeb61d685da84f3) (w 0x15141d6847918f5 0xb0c15f81130c82 0x12143ef8e3e877b 0x9e44338145077a))) (q (q (w 0x149408983831596 0x4d213cc2c3057e 0x11c0944135808e 0x19040a2890d1c1a) (w 0x4a6385802318b2 0x4a434f89bf110d 0x176c3ef88830a9e 0x12f432086df0586)) (q (w 0x1494565870b022e 0x4d2094c2790046 0x2dc0a2890d119a 0x4a41bc848710ce) (w 0x2b2c36f84bd0e16 0x8c292830d0c82 0x9045ee412984f2 0x60c50389e90c7a))))) (q (q (q (q (w 0x51448680b7119a 0xc340098641001e 0x219a09ac70b0046 0x149432081351112) (w 0x8c1c6812904f2 0x2d72094c64104f2 0x28f209ac82703ea 0x4d43858117121a)) (q (w 0x14943208023043a 0x45e16181290e72 0x14940a288cf02dd 0x1bb407882c30e72) (w 0x4a415f8775022e 0x2b2c4d387ec84f3 0x45c37680f104f2 0xafc14c81290eea))) (q (q (w 0x5c448c8702822f 0x4c5d7871314b6 0x296c36c4129857e 0x4c0948095135e) (w 0x1c2c161830d01ce 0xe8c2a68525039e 0x3014011837d0c82 0x4ac3984117822e)) (q (w 0x38c42684129866a 0x4a619a812b0252 0x4a20e7ccbb0c79 0x4c0e785e1085e) (w 0x23dc10c84488253 0x1cc43f442798c82 0x4ac13c81290707 0x15340f88cc5066a)))) (w 0x178421784850a8a 0x45e2928641022e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,71939498793112199188775054),(6,1058468520059568296),(8,1026919682631073939),(9,16309264599),(10,1121499123834839191),(12,79792682979110599140712462),(14,117660630597718),(17,14966702233),(29,1004422028345139366),(32,7969898747490334834823),(33,532372856547274895651708911754),(37,9150621010532305518689),(43,14362787926),(45,6494024117452704669832),(48,1071953480082833547),(52,8120967255),(62,53332488675387),(65,1581239),(69,3154460689),(78,59848248285541806252294279),(79,1071986469458690252),(82,517972787932512298),(87,9039972015756733325373),(88,14352026303792392257608),(90,589312355587743259894876323974),(91,8781523983528879317165),(92,139094731005969),(97,282270278373146871828672757766),(98,2028471242300489109506482273075206),(100,963875879883636750),(103,73148498588876296307228806),(105,8929224049554385174726),(106,133605830647955),(108,8486475169636828995731),(109,752164366870970471),(114,8780902410904737595407),(121,118210050842771),(129,7718191139),(130,1053947871424413722),(132,68915929924028158407205010),(138,4523522099311318123015731510657164),(139,73450766955286901938413748),(154,1040455770481967273),(155,8412557571358933221526),(157,14351864159359312551942),(160,79172018634832),(161,8966176072400452690054),(162,8412557569709195894923),(164,8117405149934226931858),(165,63228831522838),(169,1053944577855815738),(171,532377692803698938757622718514),(172,7248633898),(173,3689646088054666289186),(175,128655343976462),(176,71939572589096243238879400),(191,128655746629696),(199,873790146729820294),(200,873792345753075846),(201,873796743799586950),(202,124804368777350),(204,2170465435548260177530916606066714),(205,14905419600110310195234),(206,873791246241448070),(207,873793445264703622),(214,262473513392659557448776220682),(217,3959660558),(218,544992186337779753),(219,1026919682966642856),(221,5792966772361025167496),(223,10846928735012546469894),(224,2069053383298060412922936460328966),(225,102816485163155),(229,1121499123834757255),(231,1139531664554606765),(236,71939609680754869359984774),(237,1035927981531660455),(238,1035923583082487942),(239,1035927981128999046),(245,297137347494756763937762803746),(254,1049464069583937707),(255,2170465435547780508135207559380998),(256,17780452848009836217045239751548026898),(257,4908788834487560870160056357888114),(261,10994520702001000833034),(262,10994736874783114616842),(263,10994736881380184383498),(267,15089733920108671377422),(273,1058470172212813963),(274,837765199746654346),(275,8633859946850014077069),(276,1053944578930204810),(292,130845172359183),(293,8781474434036232544391),(302,107215337193647),(303,3221610538),(304,282280555275775397087943393303),(311,1071953479747092526),(328,8633895944856009097242),(329,4219216619129252588058329817145386),(330,99517682008208),(340,30226724573083482582171677),(341,11289668611578937106450),(342,11289920813158069854226),(343,16376553667),(344,8781708649255543365801),(349,1099011913835520147),(352,4929105909737559610537468450955402),(354,837769598330101906),(355,1089971177462849682),(356,1089973376486105234),(368,8486367031561879601216),(370,123314123386405015691821122),(379,100616455241779),(385,123617129618052973334986786),(389,3691102215),(390,8966135555948604465332),(398,1058442681200550027),(400,2398342472200115019817),(402,1089987120515678387),(408,105565599039510),(418,8966135548799832473751),(421,1837523629186359362),(430,1058470172212674698),(441,29922832695026112912244742),(446,1425454),(448,69520097636370898410143791),(449,128649303572506),(453,133603213631627),(462,517972784979566639),(463,2821381868102095566561590508911888125845201046),(466,5132066197616877877689982276698306),(467,126457260597382),(470,616567590404861635698158518422),(472,100065222246415),(474,73148498588876850224324808),(476,905332936777318548),(477,128108541304966),(479,282280554500895037557014052898),(481,128103306305670),(482,1058470172212813999),(490,12953411631),(492,7181320203),(494,13691871370),(495,15705137290),(499,68726658179132),(503,71335294344913884518244381),(504,58827831918639),(506,2535583481010959698030963424804898),(507,15906709713),(508,435806883542358030672054009992),(509,563009333223759931),(512,2332724718724998253256490438705158),(519,864776896872423488),(528,1116992769655955481),(530,100609340956698),(531,517973337956999210),(533,1712272),(534,1067475718978773158),(537,1121529913449144499),(541,106114617385105),(543,12470512451469814947858),(545,7181221935),(547,111611974221965),(548,8966176092743833829514),(549,133055135768722),(550,9150661521487938240609),(556,9298230999068712730796),(557,136905506881749),(558,134706416476306),(560,4362461226),(561,1053925882198540312),(562,54407565543407564495143048),(563,8523413676186657964167),(568,63227824889926),(569,53332220239894),(570,56630755123222),(571,47834258948118),(573,9187577560622870315190),(574,76171108344370892744507534),(577,14564253847),(581,122060287959235),(585,74961592138866218083991577),(591,7895909108658951888924),(596,12483526678),(600,8597218688323234226386),(601,2434136767347830231678982132613144),(604,128655343976506),(607,139104932937909),(608,1089973376687399081),(609,589317493596317651456383828107),(610,1135012667535532079),(613,100615380664367),(625,9150449853946866901047),(627,517946396431958042),(629,35737282363430),(630,16241279068),(632,67128468243458542767206983551720685602),(634,1089973926376087722),(635,133050571571222),(636,1116994972370608186),(637,30225580753349874091950114),(646,194620672491619),(647,194621209362531),(648,194621209395299),(650,15705358563),(651,16242229475),(652,16242262243),(658,1094501718413795543),(659,139103590604914),(662,8191327264457341984921),(666,76170960360533007784484912),(672,1058470169796796572),(676,123314123386405014953541657),(681,30226244881179669325561871),(685,309521583849251543470790049826),(687,136123914217843328727649065152279419633670),(688,136905439731858),(690,307042076882505450742396502060),(691,1121530462063894697),(692,136355080093896),(693,136355080093873),(694,128108541313192),(695,9150657044280012767398),(697,1179729),(698,68726657867805),(703,1040438178831933500),(706,1121515066753458342),(710,76171108344370892744507531),(716,563013732276854829),(719,307042076882487431396084695084),(724,138554371817644),(725,130307833036972),(726,1058470172212813994),(734,544988887131889720),(740,4612203982967640916019),(755,133603213615131),(758,15503966230),(759,563016481123033141),(761,13724918087124272185396),(762,112434676561689027270869044),(763,112434676557185976996626482),(765,7969682573058819367055),(770,138546787205134),(771,9335169527061232910508),(772,515041091276092816812334497928),(773,1135043461982617780),(789,563003285104468016),(790,16040943662),(794,6510190640),(795,824256591565283342),(799,1135043453593067613),(802,14351864145614343323654),(803,2250768520160596942870),(804,14499438098204019736582),(805,14315123789751604543522),(806,15638077643),(807,14942159955973048975366),(808,15089733908562725388294),(809,15089887040847405711394),(810,3350793),(811,794701),(812,118477903405421912725274630),(813,14499591230488700059682),(814,14647165183078376472610),(815,2515266397298923014271456770277404),(816,14499591248083033849922),(817,3187043),(818,1004405532986228875),(819,12281315375),(821,3186987),(824,1053921484756230236),(825,138554169466976),(827,3350835),(828,133605092679827),(830,9150404784419448447030),(832,3350845),(833,9298217483321827008684),(834,2028448957264014187361744988487686),(835,1058470170803527855),(836,14647165200672710262850),(837,14942313105852063088706),(838,1089951383434608754),(839,15052993570294320398402),(840,702641815480746012),(841,1094443435437858875),(843,282280555275775397087943393298),(845,1116992773347344434),(846,1116972981198831736),(847,1053922586415644778),(848,282281160218219465731658104847),(850,1053968764360220768),(852,95665632583745),(854,6241755206),(858,47834259341382),(859,58830785011792),(861,702640713217318928),(862,133599051866141),(863,534850550383464911527149207686),(867,7969961829221400739975),(868,569519822843897415827014639750),(870,1135012671696666674),(878,684627416971264024),(879,9187550532427432255689),(885,68725987008571),(888,810742502202212376),(895,4612231017761222754369),(896,2028448957264014187373290934427663),(901,1026919683100868776),(902,4697759758),(907,56220658967270850598223928),(911,12027736550504988753992),(912,1139544311555875029),(914,819735405792378934),(916,837749804301860922),(918,864771402066083904),(920,7181320218),(921,138550948143162),(922,9597050909),(924,80273610948704),(925,15503966267),(927,7181320251),(929,35738087784477),(931,7181402194),(933,7181402171),(935,1135006073687965820),(938,123615616849935886723506194),(939,1139531660124684344),(940,128649303556110),(942,106114214764689),(943,4827792910523117849955081175556268),(944,136901748514982),(945,9297996768450534187100),(947,589328374592813001318297878667),(948,20605488368702659740253697723727413314),(953,1094477526070321287),(956,819754099772031030),(964,123615100178949695544049670),(965,1004403334030155911),(968,117657945956491),(985,73148646198845036336513074),(990,102816082534539),(998,30225580753343826241011726),(1000,1071985915743019023),(1001,544999333499248727),(1003,2515318404382648894076136733605954),(1006,130304208887976),(1007,1139547611231699154),(1008,1094503917638443174),(1017,1040428282691068039),(1019,1053941280395296874),(1023,1071953480082743435),(1025,1090000866960703602),(1036,95667176079409),(1037,13429788191944845393964),(1038,105562780344367),(1039,6510166086),(1040,136347495514182),(1041,6980165699),(1042,1094498968694833299),(1044,136354877743200),(1045,1117019161626460249),(1046,8486186887577254764633),(1047,483350),(1048,136351925075990),(1049,75263565325826098019377288),(1050,4362534929),(1051,12483035163),(1052,1135035761441079388),(1053,8412692696941886718105),(1054,66528238952536),(1055,1135043455740772441),(1056,1094503914618134703),(1058,4787213233618450788608549353701516),(1059,1058448728514674830),(1060,1094498968694874259),(1061,463901001410535466),(1062,12281446447),(1063,1058448728581857422),(1064,100617059221639),(1065,100617059246215),(1066,133603213631658),(1067,4362534959),(1068,8486502173637977514081),(1069,53332488445978),(1070,483342),(1071,481917598943272974),(1072,66526963753040),(1073,8781438401940410212367),(1074,4362461222),(1075,8965991420966902775942),(1076,544971292731129894),(1077,562985691509096496),(1078,1393954483208407668336018004288269117213179938),(1080,1425467),(1081,66527366414392),(1082,1071985917487882413),(1083,12550815758),(1084,3691192334),(1085,1425559),(1086,68723839295544),(1087,725165861937872960),(1088,9664462907),(1089,136904768675993),(1090,310373245569466249669661114908320040329352),(1091,1134987379708313724),(1092,9150657044280147460291),(1093,2072805),(1094,123314123386407213708361757),(1095,16617317549041412627748213487919570978),(1096,3691225113),(1098,1139513522142937256),(1099,1040432131183337622),(1100,1117010367546597430),(1101,136905573982361),(1102,1121529912374952103),(1103,1116998272918749241),(1104,14315123807345938333762),(1105,100616656707630),(1106,15636758545),(1107,12550815883),(1108,6899852479376994861102),(1109,128655343976495),(1110,8781708627814328426662),(1111,481917599077490714),(1112,128655344124060),(1113,1139547611231699122),(1114,1094504467595583658),(1115,8781690611216795689102),(1116,968382781602865235),(1117,1044962120432017583),(1118,1040432130981970062),(1119,1134992872366907451),(1120,68726657990698),(1121,4243233079294842822703),(1123,66527366266918),(1124,138550948364335),(1125,9150422813657874776121),(1126,116560246309013),(1127,10469769243),(1128,16309330130),(1129,8781492448984833335435),(1130,999917329071677587),(1131,133603750527158),(1133,102816619372691),(1135,16912711773),(1137,481918149437284378),(1138,1089998115900416169),(1141,544999333096259609),(1142,9150639008432972570679),(1143,71939720181062681064751242),(1145,463901001343385614),(1146,544999333096251417),(1147,1071985919098314891),(1148,1071985919098216587),(1149,66524816007216),(1150,139104059564125),(1151,16980344949),(1152,515041091275998237371667669128),(1153,544988886595018799),(1154,1116999922856960055),(1155,30790016974873),(1157,563016478237351961),(1159,517946946456313882),(1162,463901551636135983),(1165,15906250832),(1166,68726658138172),(1167,8781474434036165386382),(1168,68726658039856),(1169,66528238952504),(1170,64986847178252377344000064),(1171,70730720759141332610760839),(1172,8634112159971199967296),(1175,2028404386284037923462673126735878),(1177,7158178974346683531402),(1178,1094477526070509718),(1179,8781690634857772146863),(1180,1116998272919207993),(1181,133603213631642),(1182,63227757674522),(1183,58830449516621),(1184,1269782),(1185,1094498968359362743),(1187,563016481593032760),(1188,68725986967626),(1189,30226244881179669325561862),(1190,9150638968851158327395),(1192,66524815949849),(1194,68726658187338),(1196,12953297049),(1197,6174621755),(1198,247614305056154502556540813318),(1199,9150233614644098236432),(1200,7181451306),(1201,571997214079711165617330774162),(1202,134702725243050),(1203,213009),(1204,1135035757280067610),(1205,544992186270679065),(1206,515043509127709532471063355532),(1207,68725986902042),(1208,385050),(1209,1099011914909311159),(1210,59380540907593),(1211,7248551984),(1212,794716),(1213,7248609377),(1214,1139547611231781084),(1215,1067482319538315442),(1216,59927343505434),(1217,237590),(1218,180241),(1219,48384350666807),(1220,5838921754),(1222,1089954680828477532),(1223,794712),(1224,14831853656),(1225,68725987016733),(1226,9298212961026004484155),(1227,66527366496326),(1229,1171478),(1230,73450914385104509913620614),(1231,972895727079022663),(1232,5838921742),(1234,2454431560583041301546289728946210),(1236,56628540203050),(1237,999917878962176135),(1238,15772401679),(1240,6174687291),(1241,15905652833),(1242,56630755123282),(1243,14161469587),(1244,623996742240588306150480822446),(1246,94012204007450),(1247,68726658236513),(1248,136904701575337),(1249,47832514355250),(1250,1269807),(1252,270248417060904986),(1253,15772475614),(1254,8389402704),(1255,75264598393051414915244183),(1260,6510313560),(1261,128108541313191),(1263,3691192337),(1264,1121529911972389045),(1265,8486322008206566809616),(1266,8389402712),(1267,8486367065094702358570),(1268,9298276039463033012434),(1269,139104597409885),(1270,139104933011692),(1271,66524816048153),(1272,1024097),(1274,5369315345),(1275,864793393506287672),(1276,5369282577),(1279,68726456852557),(1280,1116992773347090480),(1281,972895731106496535),(1282,1071986469458690257),(1284,864793393237590071),(1285,68727262240860),(1288,8228121655819296432297),(1289,999917878961111057),(1290,35737819283481),(1291,12282380423),(1292,95667175825457),(1293,1053945129088696492),(1294,544984488548507696),(1295,282270278373146871828672798730),(1297,8389484642),(1298,563016481593188444),(1299,123617277192009961460531234),(1300,68916999835184433292689550),(1302,2028456387322249135360833805762570),(1305,76171477315273469722001586),(1306,8966176092743834116266),(1308,139104933011676),(1309,544999332492271641),(1310,15704653920),(1311,1071983720075436198),(1312,12282150963),(1314,9335146996966924705946),(1316,97313691721775),(1317,3691200537),(1318,68726658236496),(1319,8781708649249972691019),(1321,71938244396500788295458962),(1322,63229099958298),(1323,30226355602178159979806738),(1324,3959873561),(1325,237582),(1326,68727262240828),(1327,1269777),(1328,102265051545647),(1329,65289927079803932852248712),(1331,1089998668675989575),(1332,63229100089386),(1334,1094503917571096749),(1336,626471715551038917278556504230),(1338,563016481593196636),(1339,106114751537198),(1340,8523395679932774531207),(1341,68916704772860842610278535),(1342,102815746990219),(1344,68723839295536),(1345,6174679099),(1347,1425430),(1348,1135037963753251003),(1349,8929264585249633525961),(1350,999917878961209370),(1351,134704335314994),(1354,133603213631654),(1355,128649303654426),(1358,522480784196984851),(1360,9187519002281500024982),(1362,9187505488733838868674),(1363,14563418192),(1364,68725986951245),(1365,139103993299117),(1366,76473302905787504613982402),(1367,1777761),(1368,75264155666690598900261017),(1369,139102986543277),(1370,2515266397298923009767857142906908),(1372,139104932823221),(1373,139103993299149),(1374,1089970077414260850),(1375,1089973926376145066),(1376,1090000867967975594),(1377,247605539200129040543652315146),(1378,1035934027435786268),(1379,67103352950441142543343768),(1380,102816619602074),(1381,9187519004481060266153),(1382,136905506881717),(1383,1139544854264340528),(1384,1121529911972421813),(1385,68727597441077),(1388,71939757254709658328088714),(1389,139104932790485),(1390,112434676557185976996888658),(1392,102816283992090),(1393,563016481593065532),(1394,73449401720558669792493702),(1395,15089887047994768236578),(1396,1269774),(1398,136905573802092),(1399,12953297041),(1400,297140974714950986839901093940),(1401,83569326612506),(1402,1071983718196101225),(1403,20771621605574722358532351492748804162),(1406,5838954551),(1407,1094477525197996179),(1408,106114214731921),(1409,463924643125338182),(1413,1139547610358915240),(1414,63227824889878),(1418,139104932790453),(1419,139104530170037),(1423,6980116528),(1424,74960485185552973719994464),(1425,2150183023526277184971203076702218),(1426,102816082509963),(1429,9298275989428407902297),(1430,100065759461402),(1431,563013182521401386),(1432,7181402138),(1434,6510313489),(1435,15089733922307694616582),(1436,68725651284021),(1439,138550948364302),(1440,106114483224721),(1444,483345),(1445,129205167055002),(1447,133603213615274),(1449,133603213394067),(1450,990879889489027212),(1451,70427603630808318149271692),(1452,139102986313901),(1453,1026921332435419304),(1454,1040428282691272873),(1455,12550750355),(1456,25841341964302),(1457,8006855301971831169081),(1460,1103514961828012178),(1461,873796744135131270),(1462,8966135548799832473746),(1463,8486502191235264069766),(1465,68723839295505),(1466,127005875363990),(1471,7969889744139572134023),(1472,8965991420967171367046),(1473,1053944573560766522),(1476,71937580309192385799610394),(1477,517946396499173414),(1478,35737819275289),(1479,26391433494545),(1481,1071983720074961031),(1482,563016481593163832),(1483,5838921775),(1484,139104932905141),(1486,2535548808413768866215935795871778),(1487,1022419930287661190),(1488,9150639029324364988472),(1491,1425434),(1492,100065759461390),(1494,385046),(1495,3691372569),(1496,100065759461423),(1497,5369315375),(1498,463901001410535438),(1499,9664462929),(1501,4362567727),(1502,48384350765111),(1503,1171482),(1504,12214534198),(1505,1425563),(1506,12550783146),(1507,6510166030),(1508,56630687907854),(1509,562985691509047338),(1510,163425616307353245215308726278),(1511,8929021365024385925136),(1512,73450471757835527735664806),(1513,8412584591307564245127),(1515,837768498281513018),(1518,8781523980229606236333),(1519,1135036311264428207),(1520,68726657777681),(1521,1121523314097250473),(1522,1139547061408858292),(1523,864790096045736000),(1524,8781690634858845749382),(1525,1035945574924869696),(1528,121510397894802),(1529,9335151482422194176171),(1530,139104597393580),(1531,139104597393579),(1532,71937949244090909535092874),(1534,1139539913509036205),(1535,102816082665626),(1536,15772401839),(1537,138548934877277),(1538,1040455773166362759),(1539,589328073173028348253332357271),(1540,102265051127866),(1541,8965991420966634496134),(1542,7181303878),(1543,7181303822),(1544,73450730043779953600913542),(1545,13355270158),(1546,968374537145409671),(1547,1058470169796796554),(1548,1089998668676251814),(1551,8486321992267675230262),(1552,102816216883354),(1555,138554169376864),(1556,8781690634856295686279),(1557,8781442908838773792903),(1558,1071953480082710663),(1559,1004399485672153223),(1560,1134986279256858716),(1561,136905574105255),(1562,66527702081584),(1564,105562780327978),(1565,563008783803490351),(1566,2515308503280075520234416035397666),(1568,111612913737874),(1569,9298276039463032750258),(1572,134704335896755),(1573,468430991934283823),(1576,138554169589835),(1580,12953444525),(1581,1089973376687440038),(1582,792729752825061391),(1583,7158178969948368552070),(1584,69521204589670402100478086),(1585,7969961806681882173575),(1586,76472675432724834878128272),(1587,1071984816164249742),(1590,70730536080009972552138919),(1591,7158178969947227742342),(1592,15503966383),(1596,517972787999858726),(1597,1121529912375271603),(1598,1134986279256858705),(1599,563008783803351057),(1600,71939831077705953421156518),(1601,4929100957977402469016370397888576),(1604,15973834981),(1605,8486502191231237406803),(1607,1135033558256771143),(1608,12282093703),(1609,1049431081818857606),(1610,12483002426),(1613,9150620990736599302200),(1614,6510133262),(1615,1135043460975263849),(1616,9298230999068712468650),(1618,1117021365884239977),(1619,71939498851661743459262606),(1620,837753097467387918),(1621,1116991675178483832),(1624,16913375373),(1627,118209782366361),(1628,63779392733271),(1632,124806650757288),(1633,8412557571359201657000),(1634,1026919682631073959),(1635,1135041812513841332),(1636,133050571571281),(1639,247606446115881703097323814922),(1640,12953444521),(1642,1058452577610760367),(1644,123615100178949695544115210),(1648,8412557571358731862166),(1649,8412557571358731853959),(1651,16711819465),(1656,9298230999068712509610),(1657,66526963572783),(1660,127005875388591),(1662,8228225221566617763974),(1663,20771641892936387919147812837428363298),(1664,100617059377302),(1665,102816082665619),(1666,1026919682631098536),(1668,100617462005907),(1669,139104933011688),(1670,117659959230487),(1671,8633913996085943459883),(1672,98967590600800),(1673,53331817357341),(1674,102265050841115),(1676,1053942373731975182),(1677,138548934877272),(1678,1035926881885814886),(1680,400868200960679950),(1683,12953395367),(1684,47832514355238),(1685,136123914136696357036982884273683326713862),(1686,8781447412438468468878),(1688,6124994650490130194503),(1689,12483428448),(1690,35738154885145),(1691,265742617134940179),(1692,14160846907),(1693,102815948316811),(1694,7932973744041330139274),(1695,11878653990),(1697,14942159963120948363279),(1698,864776898751496248),(1699,32989308665885),(1700,16711983320),(1702,563008783870550063),(1703,837769598330101899),(1705,138555110088899),(1708,8781442908838773768327),(1709,3154329617),(1710,122408351372412926619615298),(1712,6510272526),(1714,4929214851785857893864218459160721),(1717,9664462870),(1719,68726658179120),(1720,8781492448434943303822),(1721,123315045737123898500644930),(1722,2434178864865468816027776591470626),(1723,8120967241),(1724,837770148085809267),(1726,117659959410840),(1727,102816284008587),(1731,8781442908838840901771),(1735,2535600814892773518725530872250402),(1736,66524816007215),(1737,4612231007314788229180),(1741,68726658187306),(1745,6979854353),(1746,1094498968627724434),(1751,8389402641),(1752,1071953480082833423),(1755,792729753094307879),(1756,4827792911429812183138106617438374),(1759,14351864157160289263626),(1760,106114617417873),(1763,12483035183),(1764,1134959887018057775),(1765,117269494144196338226921506),(1766,6510215197),(1769,2029367053930761338907),(1771,483375),(1772,105565599039535),(1773,133603213615258),(1774,68727262158908),(1776,1010196553185014907750503055410),(1777,168799994745461830155495944966730982686754),(1779,13724936101522781741108),(1780,139104597393589),(1782,950361788171845811),(1783,3154460710),(1785,1139531659721982002),(1786,9150404794861318774800),(1787,66524816048183),(1788,59380137992239),(1789,873798942822842502),(1790,12953264273),(1791,68726658179154),(1792,1135012665723846720),(1793,5369282607),(1795,6510190618),(1796,1134986277444886544),(1797,385053),(1798,134702188167317),(1800,10470252679),(1801,8389402653),(1803,12550750222),(1804,1026923531458674856),(1806,20771215915288153484462613428554760226),(1808,3154403342),(1809,1103507265045233832),(1810,12483518599),(1811,102266795638811),(1812,66498483964537087903039633),(1813,139101979648157),(1814,9335174016363987919017),(1815,9335079442970366541992),(1816,1135035756072149085),(1817,1094492919233421465),(1818,873801144329453714),(1821,9003105606937009897652),(1823,16912711777),(1824,7181443086),(1825,7181443119),(1828,53331280142350),(1829,11677737034),(1830,6510166063),(1833,102816283852946),(1836,9150422813660022513722),(1837,1116976280136065116),(1839,8120967193),(1840,1135024762164027481),(1841,1135043455740936289),(1843,138550948364305),(1844,138551350796352),(1845,307045703955139225257006268482),(1847,9298276039463033053394),(1848,1135006073687965793),(1851,76171477090065447249969249),(1852,1135043458492465249),(1853,138550948364315),(1854,1022435325195247754),(1855,1089950282312065105),(1859,1103514962096447634),(1861,15637946537),(1864,544998784011919398),(1866,563016481593188412),(1869,8781690634856765464745),(1873,1053939631262097546),(1879,15772401710),(1880,15503966254),(1884,127005875372207),(1887,16643981400),(1893,133050571571215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c120842b07fd 0x764109805914a6 0x1667128c41029a 0x1b0c3628a810dad) (w 0xa1c20c89f50253 0x1d9c133826d04f3 0xffa031c3cd00c6 0x1ac04b842b1366)) (q (w 0xc03881d900c6 0x15140f88cc50a9e 0x13745c140638a9a 0x22cc4b88e7b027e) (w 0x258c031819e80d7 0xbec02c88b3180a 0xc3436f838f090e 0x14942a281f1198a))) (q (q (w 0xde422284850a9a 0x190400981170bc2 0x18c035837c80c7 0x18e08b85e1085e) (w 0x37643048a1904bd 0xdf41b28b930052 0x85411c81910046 0x28d41f683db03f6)) (q (w 0x1b7c1c7806314da 0x15140f88cc5061a 0x1114242854d0a4a 0x190408b85e106f2) (w 0x85408a870e80c7 0x28d42d283ef07e6 0x1fbc09f838314da 0xbec02c80630f1a)))) (q (q (q (w 0x4c36f88b3071e 0x10bc1bc8117061a 0x7c46628445090e 0x12142a685250a8a) (w 0x1fa202cc6410bc2 0x25ea031c78d0e7e 0x1cfc3e189b10aca 0x1c7c181869480d7)) (q (w 0x1dac1e986170832 0x1c9c3c787950f32 0x153c29583a900d6 0x1c4559838e80e3) (w 0x18c313822b08d6 0x15342a281f1198a 0xde421784850c82 0x310c555848705f6))) (q (q (w 0x15340f88cc500b2 0x177424285e30a8a 0xc3400986410bc2 0x298202cc1170a4a) (w 0x9041fb81690166 0x23e410d805d116a 0x612031ca6d11ee 0x5a40b5805f0166)) (q (w 0x90412183f71162 0x1c604180230026 0x5a40328d3f0489 0x1bc1be801300e2) (w 0xf0c03181af1162 0x75c6fd830d01ce 0x14940e6870b06f2 0x15340e9802306fa))))) (q (q (q (q (w 0x12142a28445058a 0x1904009811700b2 0xbd4444839e80c7 0x149432085a70ade) (w 0x4c2fc863d0342 0x153424482fc80e3 0x18920cfc641022b 0x15120ebc47f0a7e)) (q (w 0xbd40eb81d9875a 0x4520cfc641033e 0x182c038870b039a 0x14941868641033e) (w 0x1c603185db00b2 0xdf434d842108c5 0x18f208ac229026a 0x7dc092811514e2))) (q (q (w 0x17e446b82990e16 0x2acc2a683910a8e 0x11fc46b8a3f071e 0xc3400986410a9a) (w 0x344065800b0a4a 0x16408b807116da 0x45209ac0630bb6 0x8c11283910892)) (q (w 0x6840f881c90a8a 0x2acc1cf41158c82 0x17e409a81150e16 0xa64292830d0026) (w 0x34400588d70bb6 0x45c031807116da 0x19040ec411580b2 0x1e6c1f38794826b)))) (q (q (q (w 0x5a20cfc3270f1a 0x854224407980f2 0x54c45f817e83b3 0xd9c0b188df033e) (w 0xffc13280ab03f6 0x23bc04d8077050e 0xf7c0098641085a 0xdf403c88aa80ef)) (q (w 0x30e203bc01300ee 0x2841b280490c12 0x7ec11c802306fa 0x29b422481d90c9a) (w 0x4d40eb854700ee 0x2b2c36f870b071e 0x32c068811513d2 0x2db4002800b01aa))) (q (q (w 0xa64031807111ae 0x1904292811700b2 0x21741c04049861a 0x240440e809500b3) (w 0xd941ae822311f2 0xf2404f82410fba 0x6842b6838519ce 0x18e1be80230c82)) (q (w 0x111c03f83fd0b0d 0x60461c8b5700b6 0xd940fa81f703f6 0x3284341837d0046) (w 0x18c00681f50c82 0x26a43ba405b8092 0x1de4bc80718fce 0x1e603a8cb1013d)))))) (q (q (q (q (q (w 0x1312050cb611c11 0x2843ae824f09ba 0x16c038809500ee 0x18c650800d03f6) (w 0x16e024864106fa 0x18e20c8a4f0811 0x1bb4050ca590f19 0x18e03180ab8eea)) (q (w 0x18a08ac9790155 0x8540b040638c82 0xf140314117801a 0x19040fe8cf080c7) (w 0x45e3208116826b 0x5fe706882501d1 0x21fc3c68b730d95 0x399a0cfc1770fde))) (q (q (w 0x25e470481d789ba 0x5fc0bb81d9833e 0x18c69e8125024e 0xf1446b847b061a) (w 0x319c65080610102 0x45c0d081f103ee 0x153c30e805b026a 0x11ec3208c890092)) (q (w 0xff41f9858680b7 0x2abc05540638c82 0x4d61e286251106 0x346a0fecd4f0449) (w 0xb0c19780e702d2 0x125423c85e103fa 0x7ec03180710c4a 0x19040d08ca108b2)))) (q (q (q (w 0x8c024830d0026 0x392a0fec13506fa 0x86c0388ad9079a 0x12432081fb0432) (w 0x2aa114c00d06fa 0x163c11183cd1c9a 0xdf40fe822906ba 0x190402d81350046)) (q (w 0x4d60b48e3e80b7 0x39c038845900c6 0xdf40fd8219065e 0x88c1e2835d0046) (w 0x182c4f48e3b088a 0x4c320805b1886 0x341202dc049061a 0x6444dc82190396))) (q (q (w 0x2a2415f897306ba 0x1c63208c890446 0x23e40b481810525 0x1164112806311ee) (w 0xdf400986410d06 0x1c401180e70106 0xc34024805b1092 0x25b461c406383f6)) (q (w 0x281404f8181070a 0x8ec11e814d02d2 0x18c0d082390436 0xdf4009864103f6) (w 0x1c401180e70106 0xc34024805b1092 0x5c46fc88ce80c7 0x1742c88169012a))))) (q (q (q (q (w 0xd742c7858911ee 0xdf4073884d00c6 0xc3400986410046 0x5c202ec05b1092) (w 0x11f2031c85d1a2a 0x204680800d042a 0x1904254806301d6 0x1c602e83c500b6)) (q (w 0x5a20fec8f70299 0x1c40b2818500f2 0x7f4186801301ce 0x1741e286411092) (w 0xd72038c05b0106 0x340400682150b1a 0x16c02e8071021a 0xb0c2f0405b8c82))) (q (q (w 0x7b417e405d888a 0xbf43af887a80e3 0x6940d08641152a 0x2194426407980b6) (w 0x7f60d781c506fa 0x1e210dcbd11285 0x121c4f4862503ea 0xbf40fe830d0902)) (q (w 0xf2c422407983fa 0x5260a4816483fb 0x1d3c5eb8a8117cd 0x8a602f814c844b) (w 0x194114826b150d 0x1963208169029a 0x1bc0c2814d02c9 0x4c032806f80e6)))) (q (q (q (w 0x39c075821b0106 0x1e4468870b1092 0x43418684870bc2 0x84c135406585fa) (w 0x57c040822b91de 0x178438580651162 0x86c17e848711a2 0x19603c805b0c82)) (q (w 0x86e17a84870bc1 0x396a122c06505f6 0x37fc3a740b5816a 0x22c40e880b50fee) (w 0x11e462486230d9a 0x60446f8641085e 0xa640af80810106 0x265445f8360816b))) (q (q (w 0x54e133815304da 0x221c34f85750e51 0x7440a982130d22 0x234438588b10106) (w 0x57c0408245016a 0x1e4424805b0c82 0x318205ac8df00ca 0x12f444183c90bae)) (q (w 0xc343058833196e 0x8c0e8821b0092 0x1d1c3fb415380ca 0x60c0568d870426) (w 0x10bc23c8123024a 0x54c15785db031e 0x3a405a802303a2 0x16c186864111be))))))) (q (q (q (q (q (q (w 0x86c03c88490106 0x25e436640b580ca 0x2f2c5eb40e98532 0x7ec1098c830e9e) (w 0x3a20a9c2990106 0x894143812903ae 0x1b34320826704da 0x21743ca40e98532)) (q (w 0x20459f8dff02bf 0x10bc366815301d2 0x17742ed818f0532 0x20c424805b055e) (w 0x19401181d100f2 0x175c1dd848e81d3 0x182c65b84bd1106 0xc3401181d101d2))) (q (q (w 0x3a6032821b0092 0x99c0b482130299 0x25c42e8728829b 0xa1c0a641538102) (w 0x11e4468421380de 0x54c10942259a92 0x1bc0e8816b030a 0x38940b442138106)) (q (w 0x1be037821303ba 0x4c3208225198a 0x19403c80830092 0xc3407480e7016a) (w 0x190403742139092 0x242c655406f8106 0x1d3c3788bd717ce 0x3a4073821300de)))) (q (q (q (w 0x1241868013016a 0x19403c80831092 0x7ec6f7837c80df 0x5140c7885503a2) (w 0x35fc0ee40b5835e 0xde405a81471c22 0xafc4a1893b0a52 0x1e4032806f12e6)) (q (w 0x123a032c0491092 0xf2a037caa518f6 0x1bc4f4856b08f2 0xccc21583ff071e) (w 0x8446b8823f0482 0x19040d4801317ba 0x2ac0a68e3e80f3 0x58411d801301ce))) (q (q (w 0xcc03c80050c82 0x2401b800307be 0xbc186805b03b6 0x12403281df0052) (w 0x7640bf40b58342 0x2cc05a8041024e 0xf0432081610476 0x2db423c862513b6)) (q (w 0x1e471d860b000a 0xdc00183df0066 0x77c0048029005e 0x16c03281a103b6) (w 0x141205ac30d0092 0x67c20c812903ae 0x11e4020812702fe 0x19471d800516da))))) (q (q (q (q (w 0x4d40554041861a 0x8fc143804101ce 0x4c4ed80b504da 0x11e43128c591c4a) (w 0x38ec305800516da 0xdc00183df00f2 0x16c00480330052 0x76c0ef802f061a)) (q (w 0xa60d0804900ca 0x14c41d5851b0965 0x1fa2017c8230a66 0x190411540418282) (w 0x153c526815e80f3 0x8c03c8081167e 0x1bd205ac05b0052 0x16c05a86fb149a))) (q (q (w 0x1e41be40b58a9e 0x2cfa074c081012a 0x3a4282813589ba 0x16c05a81190156) (w 0x2aa05ac0650052 0x50624a84bd0a0e 0x1941868e3b0c16 0x35606a8228829b)) (q (w 0xa402d80e900c5 0x75e62c8022831f 0x2aa08ac065022a 0x16c0748115026a) (w 0x3a6014806503ae 0x456002800b0135 0x4d60c2816501ce 0x11140b480cb0bc1)))) (q (q (q (w 0x4c039809902a6 0x106405a41d781aa 0x67e0b3819f1106 0x19471d860b047e) (w 0x1e406a81d7026a 0x63c074805b0052 0x67a0ecc013061a 0x4d40ec82650476)) (q (w 0x190403c80d503ae 0x182c014805b0026 0x63c18680651c76 0x32c412407981d2) (w 0x53431240d581ce 0x8c0558419016a 0xc3471d860b00f2 0x237c03b407980ca))) (q (q (w 0x84411d837d02d2 0x124009833703f6 0xc3406a807900ca 0xdf4108826a80ef) (w 0x5c405ac081012a 0xa3c2b940e98c82 0x4ac074413586ca 0x1de03c802900ee)) (q (w 0x20ec0fe806f0ad5 0xccc215800907fe 0x26c01680270062 0x584135823f050e) (w 0x10b4332821107be 0xa403c80770046 0x4c32081a10352 0x19402d8049061a)))))) (q (q (q (q (q (w 0x4940ae807a8013 0xc0d281fd18c6 0x344429a8caa804f 0xf7c01340299a3a) (w 0x2b92013c1f30006 0x49c466806f82aa 0xa40f98125004e 0x15ac23c8487090a)) (q (w 0x4c62189e91aa6 0x16a40118049061a 0x9b4215800900b6 0x1d3c6b78d10804f) (w 0x9c44181f50fee 0x9e004805b04da 0xa63f4867302b1 0x19c203bcc510c09))) (q (q (w 0xa420c8c0f1c62 0x9a4132808103f6 0x8c02d8641004e 0x99404c88a8804f) (w 0x91c688828b04d2 0x5cc25e8a0280f3 0x6741bc83751aa6 0x9a403080810132)) (q (w 0x1ee01186410516 0x10bc468870b0bc1 0x1fdc3a783d31292 0x8c013807900f6) (w 0x174004805b0c82 0x2044688006804f 0x25240b9837d085e 0x1bc407883d3175a)))) (q (q (q (w 0x1ee3bc87f70e9e 0x26436e88790e49 0xa2c13480610102 0x21e472086f481d3) (w 0xbc416680c2829b 0x2540a6415d85e6 0x534721877c829b 0x174074837d029b)) (q (w 0x194004802700f6 0x1b0203dc64100b6 0x1bea074c7831b5e 0x382407489cd13be) (w 0x19403d84190a0a 0x1e41be407b804e 0x3c44c28bad0d96 0x9c03d87750dda))) (q (q (w 0x17400480650c82 0x227c5b1889c804f 0x6bc2e387a307ea 0xd943ba87370fc6) (w 0xc7c68887ef03da 0xc2418384b280f3 0x303426c83bf072a 0x1ec44c784190cae)) (q (w 0x1f3c3a688010f06 0x25e471884dd1016 0x6bc18f85c71a4e 0x11ac01380791ce2) (w 0x24032805b0092 0x1d3c26e8a0a804f 0x2c043d840798fee 0x66428286fb1c12))))) (q (q (q (q (w 0x314420c8a5913ea 0x1e6c3c188111cf6 0x27c43e7874d1002 0x1e8a03cc07903c2) (w 0x8141a1837d19a2 0x1e34339815914ba 0x1e468887ef0fd2 0x240138e3b0bc6)) (q (w 0x18ea004c05b00ca 0x2132013c0090026 0xd84198405b9776 0x1d7c136807101d6) (w 0x20c320805b06fa 0x434680405b8342 0x375c64d40658046 0xdf442684cb06b6))) (q (q (w 0x68432080710ebe 0x61463284a880f3 0x2eb41be875f0516 0x178c02d807901d6) (w 0x1240098641004e 0x20c2e380090a4e 0xc3403280d50342 0x1f7c23c8e2c80b7)) (q (w 0x1e5202dc00900b6 0x22aa03cc78d1c82 0x77406a8e2502d2 0x1904133802306fa) (w 0x90c3ee8049061a 0x4c5ad863d0482 0x171c004852700b6 0x1e642e807880f7)))) (q (q (q (w 0x1ec17e40d58102 0x3204543407b81aa 0x90403d80eb0436 0x190402d8b5b0c7a) (w 0x171c00485270026 0x1ee243834480b7 0x35630c882d0c2d 0x3543c08a590df1)) (q (w 0x24e4074cc9b0156 0x17e402485e3031f 0x67e02d80091c76 0x75e3f688291641) (w 0x76634b80bb16d9 0xfac2cf873f085e 0x25ec2e2851f046a 0x76e2e389790832))) (q (q (w 0x8d40ed837100d5 0x1ae20c85c512f6 0x102c4048249005d 0xfac03583ab1aee) (w 0x114c20c897b0b8a 0x12ca017c979131e 0xecc035c7cb0cae 0x1daa0eec51d0c26)) (q (w 0x114c0ee41df89c6 0x77c4bc898f005e 0x7f609f819883bb 0x1efc39e877b0f52) (w 0x1ac28e89230aba 0x2e84017851d0766 0x25e44c784531936 0x67c08c81d703ba)))))))) (q (q (q (q (q (q (q (w 0x178c313864108d6 0x16c71d85f90092 0x1c04417402f8012 0x1cf43bd865710ba) (w 0x248c3f6406b8f7e 0x1474035419f8fce 0x185c49184ab094a 0x136c0ec41dd8c32)) (q (w 0x2cc4217844f072a 0x1ff409f873f181a 0x67c20c81dd1012 0x67e5d08c9b0b8e) (w 0x106431e891b06c9 0x38341dc80d883b3 0x17845b6848f12b2 0xc3c21784950dda))) (q (q (w 0x1dd43c6873f107a 0x4c0ec87e70fd2 0x17e4235819f00f6 0x7643f6407b8bc6) (w 0x124017801300f6 0x2402d8e3b0bf2 0x16e26f82a8805f 0x1ee004801303b1)) (q (w 0x248c6bb87f100d5 0x36613f855e80d7 0x1f2c3fe87af06c6 0x23c03587810e92) (w 0x340f0885d0126 0x1414011845317fa 0x106464d80e9131e 0x12ac25281da80d7)))) (q (q (q (w 0x1e743d4898f0aa2 0x12ac25287d681d3 0x1dec3b78777131e 0x77c0748309033f) (w 0x23c06c84fa81d3 0x1ff43d7885d0126 0x3a43c087490f96 0x8c5fe800d03c2)) (q (w 0x189c035893903be 0x1ec71d85e30ae2 0x124017800908d6 0x259c58086ca80d7) (w 0x1bb40118bfd001a 0x4fc49181d7061e 0x1f9c3ba878d0fda 0x124017800900d6))) (q (q (w 0x3402035ce3b0bc6 0x20bc1be807b81d6 0x76e3c680e99bae 0x1e144658e5910e5) (w 0x263a074c08301d2 0xc644b541dd9056 0x76c07481dc8427 0xdf403d883081d3)) (q (w 0x19407487991bae 0x190404f85a3001a 0x124009806b1576 0x4c51c8009005e) (w 0x4c51c400d8012 0x1be2035c009005f 0x1ee3c087af171a 0x27e3b689070dc9))))) (q (q (q (q (w 0x51c02f8d2d14a5 0x2640c1405f8676 0x71c01f80390242 0x5fc02f821d033a) (w 0x3402e830d0c82 0x175c242848706f2 0xe202fc023004e 0x71c01f812b177e)) (q (w 0xde402f8c0b066a 0x340118485090e 0x394a02fc0270bae 0x3402e805f12b2) (w 0x394a02fc0270bae 0x1b92074c00d00ba 0x1e8c3d487af12d6 0x24e40eec8570243))) (q (q (w 0x354398880e8437 0x86c1be82b1165a 0x35619a812b1272 0xa240f681f30139) (w 0x3541b3817b06ca 0x17c07488a7033a 0x3402e80490c82 0x121c217837900d6)) (q (w 0x9c2eb85e3090a 0x121c01385d705f6 0x17e3208d64804f 0xe9c1c282230b55) (w 0x974482409d8006 0x219c34e872502ae 0x344a1806b00ba 0x176c2f185e10532)))) (q (q (q (w 0x3e00786c881ab 0x124011810b01aa 0x122400680271286 0x24e40ee837c81d3) (w 0x1ac320836504d2 0x44c01680330092 0x174013894301d2 0xd8c0904157801a)) (q (w 0x28a4111c93903bb 0xb40ab826d10f6 0x149c07481130066 0x250c02e85c70012) (w 0x124035800d004e 0x356413681dc805b 0x68404e88670062 0x24e431e864106ea))) (q (q (w 0x149c00983750212 0x178402e85c70012 0x124035800d1286 0xce013802d091e) (w 0x3a637989150dc1 0x3a448388eb0f01 0x2672074c69b1272 0xc342d685a114f6)) (q (w 0xdd400685c70a4e 0x44e00980090c7a 0x27404a8ea31c2d 0x18f408980e906ca) (w 0x24009803306fa 0x178c2f082990342 0x1ac00689430bb6 0x9c016848f0092)))))) (q (q (q (q (q (w 0x9b44bb81d68067 0x219c01b803104d2 0x4c31e8591013a 0x1244a185e30342) (w 0xcc01181090c82 0x176c016848f06ea 0x17403580270bc2 0x171c0048527001a)) (q (w 0x51c708800e804f 0x11e423f80d4801f 0x2640c1811e805b 0xb401f81c70072) (w 0x176c0bf847f0902 0x3c19b821d061a 0x17401384791286 0x385a018c00d0092))) (q (q (w 0x15a40fc808104ae 0xb401f81c70072 0x12ec66880310f7a 0x11fc240806b0092) (w 0x16aa016c00d004e 0xac401684c7070a 0x1ac006830d0c82 0x2431e80270342)) (q (w 0x186403d402d8026 0xd941be80231272 0x250c2ed85e3092a 0x1ac0168479001a) (w 0x2041274031804e 0x16b40fd899d0072 0x9b41be81a10b56 0xe141e3803103da)))) (q (q (q (w 0xb401184c706fe 0x120423f85e10c7a 0xc34009802708f2 0x9e035800d0012) (w 0x1c2a016c1b70665 0x3a2016c02d16b2 0xdf41b2863b0bc6 0x1de2018c299057e)) (q (w 0x32ac5ad86f111ea 0x17740e785e31a22 0xb6011802d0062 0xafc31e824102c1) (w 0xb470c81cf0422 0x149c006806b004e 0x19042e380490012 0x6140b540098026))) (q (q (w 0x2edc4fa400d81ce 0x5545bf40278d96 0x263c24a86c7091e 0xe24006810b004e) (w 0x34ec0a183cd07ba 0x3c143823f10ea 0xdec3208bdd016e 0x4c16185d91982)) (q (w 0x9e15f80090a2a 0xf3411181351765 0xb6320826d10ea 0x24e4111827b013d) (w 0x8c1be802d06ca 0xa646608515004e 0x9e19b8009057e 0x5c460581d50169))))) (q (q (q (q (w 0xdec20c850511be 0x2f145ee8287147a 0xdec32080270a26 0x242ea863b1982) (w 0x9e19b812b0026 0xb628289671c11 0xf4c28289f51c11 0x28f420c802c8063)) (q (w 0x32016ccc1050e 0xf741c48623097a 0x144c43a800f00ce 0x2dc143823f005a) (w 0x33041bd864117ba 0x175431d82bf0586 0xcdc09580130012 0xcdc0958ba7004e))) (q (q (w 0xdf40a68bb0801b 0x3410c82110046 0x3600482bf1982 0x3419a812b15c1) (w 0x3302006c0091982 0x28ca007c00918b2 0x1b0a013c479096e 0xb659a86d10e96)) (q (w 0x38241e98c7d13e9 0xb60168e3109ba 0x1daa019c513022d 0x20c01bc85d1952) (w 0x8c01cc37d012a 0x18a007c00d001e 0x10ac1e5811d02d2 0x41c0ca8a53012e)))) (q (q (q (w 0x150c0ea848f0102 0x20ec1c782670a76 0x90c21685d30bfe 0x18f431d85a70fba) (w 0x8c291837b0c82 0x246608515001a 0x33040098b590026 0x24840af40498012)) (q (w 0x19e20c81290112 0x19c018c0311021 0x9b41438a3d0832 0x10644e6803080cf) (w 0x1ffc0ca4031947a 0x5dc0398b5502ce 0x237c4bc8c2680d7 0x142401887f300d6))) (q (q (w 0x4c32080670a2a 0x3400780230092 0x2eda024c0091982 0x4a2035c409178e) (w 0x18f41e6806b0112 0x9b4143824110ea 0x190401180490066 0x340048cc10026)) (q (w 0x2240354049801e 0x19c094858b079a 0x330429181b70482 0xc6019803080d7) (w 0x371a035c64100d6 0x25402c8513005a 0x34004806b06fa 0x25401b402d801e))))))) (q (q (q (q (q (q (w 0x1ae024800d00b3 0x9b4035803106f9 0x2f1a016c009005a 0x288c0af403198a2) (w 0x342848c270062 0xb466082870066 0xd0c69a406b8012 0x1ee1f386f480e7)) (q (w 0x1ec03983e70ef9 0x288c3ca40738686 0x1db452c86e480f7 0x2042039c07b00e6) (w 0x7ec613807312c2 0x1904035808104ce 0x34024800f0a12 0xb466082870066))) (q (q (w 0x1641be402d8012 0x124006802d0067 0x4c5558514805b 0x1ce257875680d7) (w 0x1cc3cc8a590f01 0x664190857c813b 0x1be41e988fb027e 0x1b8436d86e70dc6)) (q (w 0x27437a86ef0dca 0x24e4284806b0a26 0xb40048cc11472 0x4c006800f0092) (w 0xb600680490156 0x90428a8eb9150d 0xbec075863d0b46 0x126009863b0baa)))) (q (q (q (w 0x2241be82870dad 0x9b45408bc7012a 0x1ac54087ee80d7 0x9e41be406b84da) (w 0xf34035884d0f46 0x1f44320826d10ea 0x1e32035c64110ba 0x1454024806b0e66)) (q (w 0x25445b837c80d7 0x2a0442e826d0102 0x36c40b8409d8c82 0xdf409f81d300ce) (w 0x1ec320809d109a 0xc203dc5130a12 0x74c03382690102 0x190403d88c906fa))) (q (q (w 0x30ec0af40318a26 0x19c603407b812a 0x371c1be8b7503a6 0x12403585130062) (w 0x2dd401140318c82 0x3c0184049821a 0x240168cc1001a 0xbfc1608264801b)) (q (w 0x19040e2891f1cfa 0x34145800906f6 0xa2c3208c2a801f 0x9942c1863c805b) (w 0xa2c00480130c82 0x41c0dd4031801a 0x63a035c06300cf 0x160c133409d91fe))))) (q (q (q (q (w 0x27403580810c7a 0xb40ce80130c82 0x7c468581ef06f6 0x3c00485130062) (w 0x3354006828b063a 0x34145800906f6 0x1ae5ef80628063 0x27610f8b9f15fd)) (q (w 0x2d5453180751075 0x27401b804502ee 0x3c291801300d6 0x241bd802d033a) (w 0xc4006828b063a 0x2cac3498e5880d7 0x227449c898f0242 0x68403380ab155e))) (q (q (w 0x1b32033c00d03de 0x177c24a82990a06 0xe241d3860b091e 0x10a203ac8df070a) (w 0x20ec059848f076e 0x41c441807500fe 0x7bc03383f90302 0x204633884f04d2)) (q (w 0x684291864100d6 0x674222800f0a26 0xc74004837b005a 0x3e018800d0516) (w 0x2ab2016c4b508b5 0x17e44be802d0ace 0x24291837b0026 0x2d243c2402d801a)))) (q (q (q (w 0x77c41a40318d8a 0x248a033c0311692 0x19c36a86cf1bea 0x144c2c183330062) (w 0x18ec31e85d50bc6 0x3c0048013005a 0x1ae70087a280cf 0x259c3c6812b1695)) (q (w 0x1d6365808910ba 0x21743cd8ae91695 0x1d44e686d70112 0x2a52033c067001e) (w 0x7d42194075838a 0x7141bd8a1105f2 0x1b3c10986b880ff 0x242898b490daa))) (q (q (w 0x232c38b8792813b 0x1fc018809d0f32 0x19c03280751a66 0x24289800d0ae6) (w 0x2734595400f801e 0x21e437d40678a0e 0x27345d440758f06 0x10645d4407580ea)) (q (w 0x86a03ac09500ea 0x242898075005a 0x1d6007802306fa 0x18dc15f8dd71195) (w 0x213404a827b10ae 0x3c1be80750046 0x30cc01d402d805a 0x273c17c403b8c46)))))) (q (q (q (q (q (w 0x2401d85d505f6 0x21ea01dc00d0342 0x1fe03a82fb001e 0x76c04ec41900cd) (w 0xb401d807f057e 0x144c007802300ea 0x2322007c00d0012 0x213431d8dc700f6)) (q (w 0x17543af837d005b 0x190403882ff126a 0x7340d085230026 0x34004800f0a2a) (w 0xdf42ea802c8077 0x7d403082f9152a 0xec2448e7d0a96 0x340098641039a))) (q (q (w 0xb6004800f0a2a 0x1b9201dc2470066 0x28243b6407190f2 0x2f8c23f862480eb) (w 0xc8c72c407b8ac6 0x141c1af816f05de 0x1bd203fc30701e2 0x1bbc36d86e703fa)) (q (w 0x106403f409f8dc6 0x1b8203fc09f0142 0x27e3c087751cbe 0x1ec0f0807500fe) (w 0x1454006803b06fa 0xee0168009001e 0x9b4145895f0d81 0x1e4040808904d2)))) (q (q (q (w 0x2174431803080eb 0x72403d80750f0a 0x34320803b0046 0xb4004800f0a2a) (w 0x227c3ab87ec8063 0x123c24a8027131e 0x6440fc84450a72 0x4c3f9804500be)) (q (w 0x2d7469e8031005a 0x340e4837b00c2 0x1904004800f0a2a 0xee0c18464804f) (w 0x141c3d18da30d95 0x176419a40458ae6 0x318c247812502aa 0x153c01d8045092a))) (q (q (w 0x4541d18927007e 0x9a469e80270136 0xc4320806116ba 0x3400785150392) (w 0x60a013c00906f6 0x11fc093812500de 0xa2c2a589270912 0x190401381f503e6)) (q (w 0x340e4803106f6 0x9e004800f0a2a 0x24e44bc8363081d 0x7d44938c0b147a) (w 0x724018802d04da 0xdec006800f0a2a 0xa201dc0270012 0x123c2e9863b00ce))))) (q (q (q (q (w 0x7ec04d83a3185e 0xec0308b5d04d2 0x72400986410ae6 0x24006800f0a2a) (w 0x20443b4027804e 0xa2c02f803b84d2 0x14540e480310c82 0x241bd800d001e)) (q (w 0x11fc57a80448063 0x19040188027092a 0x3c28a800d0392 0x1ec28a40278012) (w 0x24013800d001e 0xc6038876c804f 0x21e437786db0f99 0xc420c8d1904f6))) (q (q (w 0x3c64e836d1752 0x9c011837d1752 0x9c1be8095005a 0x9e2ea8a1a801f) (w 0x31b46dc402d8c76 0xc60d086410a2a 0x3c0068cd10045 0x4c0ec80aa807f)) (q (w 0x1160078083007e 0x18ec31e85d512fd 0x1160048013008a 0x17541448c6d0075) (w 0x4c320863b005a 0x114007800d0342 0xa24018402d8012 0x11401680330063)))) (q (q (q (w 0x3c041800d0012 0xfc01c402d807e 0x3c004800d0062 0xce2848c268063) (w 0x158c310807b004d 0x3401885150342 0xfc0198e790012 0x9e0168009001e)) (q (w 0x25aa018ce8b0c49 0x2abc0184033861e 0x1bec4058033102e 0x20c01f89f10f06) (w 0x144c006802d001e 0x35aa004c009004e 0x3c4448870f0eba 0xfc00487750dda))) (q (q (w 0x26006800f0106 0x1e8c47d824902e5 0xbc46b5870f15de 0x1bb418780f11122) (w 0x1e3410f8028801b 0x924135886b03f6 0x5cc0d787ef0102 0x1e32007c7a305e2)) (q (w 0x9e43e81710bce 0x302c0b5803d1109 0x38c01181ab0026 0x2552016c1770012) (w 0x1fa42f083d30a12 0x25c0a98449088a 0xa640b082670fe6 0xcac136832903f6))))))))) (q (q (q (q (q (q (q (q (w 0x1e344358343027e 0x1e8c3dc81a3005a 0x34011800f01d6 0x351432080090eea) (w 0x224013400f8fde 0x1e8c44f800f0d96 0x3e3f787ed0012 0x1af43f488410f19)) (q (w 0x237c38788cf1662 0x34011800f12b2 0x1fb400486410eea 0x744021400d8fde) (w 0x21541c58b8106fa 0x21f4013878d012a 0x1e8c15a87b91a8a 0x1bb418c80090106))) (q (q (w 0x340418e330f46 0x2c5c3f680090fde 0x287a006c0090026 0x5bc1778173027a) (w 0x188a007c0f114b2 0x17f42ef802788f2 0x2aa018c00d0012 0xc415c82b51136)) (q (w 0x36004800d0bfa 0x205a018c63b102d 0x1c72019c5fd0c02 0x259c4c186d702f6) (w 0x1bec1b38e7b01e2 0x1e0c23c84bd15a2 0xbe004802f159a 0xb2c2e3830f001d)))) (q (q (q (w 0x10ec36b400f8f9e 0x8c4ac88df166a 0x18ec3c1800f0df6 0x24009802f0062) (w 0x237c618400f801a 0x28ea017c95902fa 0xd9c01786fb1656 0x17f430080330f06)) (q (w 0x34004800f0bc6 0xbe31f8978801f 0x3e00789f10019 0x18c0b6840312dd) (w 0x189c46f85050952 0x11147294031801a 0xe600482b90bbe 0x18ec46f80310ec5))) (q (q (w 0xc601c800d0026 0x2401886011c7d 0x111415d4031801a 0xd443cd40398012) (w 0x16201dc8bf0e0a 0x2415c82470046 0x1e0c349876a807f 0x2a0a022c8690087)) (q (w 0x1ec43c2806b09ba 0x205c349879880b3 0x1bea022c059008a 0x27943c18e7b1496) (w 0x11444d8623092a 0x4c58b800f001a 0x2415c82dd0532 0xdc1248a00808b))))) (q (q (q (q (w 0x23ec5408798806f 0x34f42fd86c280bf 0x994030826910ba 0xdc02f826d0492) (w 0x279420d84950c46 0xabc16d8641139a 0x6bc01f837d05ba 0x2c5c15c8059008a)) (q (w 0x3400780130012 0x2cfc12484fa806f 0xdc3e788010f36 0x16402281870c82) (w 0x4c0048b170572 0x164021800f001a 0x4c0048b170572 0x134a007c00d001e))) (q (q (w 0x5c401bc5050806 0x3824016809c807f 0xfc0b780eb12ce 0x3c19a812b1aa6) (w 0x4c0048031162e 0x9c568400f801a 0x3e004800f0bfa 0x35dc01980390291)) (q (w 0x36fc07181771142 0x259c04786fb1c12 0x1e6c59f8a5902de 0x1f3c3a688011cf6) (w 0x137426c84db0f06 0x240188b17001e 0x344bc800d0026 0xad424382fa801f)))) (q (q (q (w 0x5a2013c00f0012 0x398c254806d1282 0xbec71a80eb1cfa 0xb7c3008d530cf2) (w 0x9c2ef89e10bc2 0x3400782b51c66 0x2052004c0130012 0xcac1968343054a)) (q (w 0x740418056801b 0x7611084c2801f 0x140c28384151ae5 0x14c11681ac804f) (w 0x1c12016c329064e 0x9ba018c133027e 0xce3208081012a 0x5bc07f89670d81))) (q (q (w 0xfe049895c8073 0xc1c0b980e506c5 0x11623089e68087 0x2f8201cc03900ad) (w 0x304202cc6c5103a 0x1a3a02fc0050012 0x3e469b40638756 0xf8c1f4857680cf)) (q (w 0x1b6004864280d7 0x1be3ca850b0f25 0x1dd2038cc1f0ef9 0x19bc10740759312) (w 0x1ee2fc83a480f3 0x135203fc1f71925 0x202a04dc437027e 0x2762bd80a50b26)))))) (q (q (q (q (q (w 0x146c3fc8cb90fa9 0x37243c640a18a42 0x369406b893a814b 0xfea055c2bf1286) (w 0x2ce54085050b76 0x21b205ace6f1355 0x2de18983170c26 0x35628085b714e9)) (q (w 0x1c1c04183030e05 0x1c44382803b068e 0x300a01dc6270dfa 0x13c2071c70f0c4e) (w 0x248c2ae855b059e 0x3962ce85e50c2e 0xb4c01d831f06a5 0x1a2c34080e5016e))) (q (q (w 0x29d42ce859b0d1e 0x1c2437e871115c6 0x129425585e51416 0xee071870f0e36) (w 0x38c01d80d50c29 0xee38d85e50e1e 0x81442f884b0d41 0x350c479850e81ab)) (q (w 0x9dc325819b0cc6 0x8146a680d504e6 0x1b4414187aa81ab 0x3962d9893681c7) (w 0x20412d8a670815 0x6344b0874081cf 0xd2c52640e98312 0x74408882fc8213)))) (q (q (q (w 0x1b422687ec8217 0x6342bc41118216 0x363c28341138312 0x10c43a341178b76) (w 0x33c45ef411d89c2 0x1c6208fc21f0b62 0x3c437b817914b6 0x21c041877f175a)) (q (w 0x4861b386d30eca 0x4a60be8b410405 0x4d60788bad0ec9 0x4a4041877f0dee) (w 0x34415b80cb0242 0x20c09a877e8243 0x6c4138864a8253 0x36fc0fd8253049e))) (q (q (w 0x2eb40b8812f066e 0x1dfc3fc87c70e8a 0x1b4c04387190106 0x1bdc1b3817d02f2) (w 0xb1c16587650252 0x1d92043c0830242 0x21e19a8087138a 0x1d946ad8dfd0da5)) (q (w 0x48409580868243 0x20c43c877e810f 0x1d9404a80870dee 0x1d946eb8796810f) (w 0x10543474087810e 0x1524281850709b2 0x30426a41218cae 0x9ec0ad412982de))))) (q (q (q (q (w 0x1d943fc87c70e8a 0x4a2043c0870f5a 0x300404341298272 0x2e605c87ea825f) (w 0x4d604388d309ed 0x2e220a1c59302b1 0x4c41a480870b66 0xd245c48086828f)) (q (w 0x1e5c40a87190262 0x19442aa8108829b 0xb4427780930402 0x82452e891d0366) (w 0xcac0b7880d017e 0x201c0a685b10652 0x1fe43e38745028e 0x4c440a8349010e))) (q (q (w 0x2f3a084c7970e32 0x9b40438a8112ce 0x1c6440a81090262 0x1e5c38c87350f2e) (w 0x51e10f89648213 0xcaa0a6cecb02e1 0x5ec0a641538686 0x189c18f83690212)) (q (w 0x424136862a8213 0xd2438c8dc11cfe 0x21c0a987ad0656 0xecc4d941098fd6) (w 0x10e407b8476829b 0x18f40a6868e82a7 0x6c04784d70ca2 0x381c42e850508a6)))) (q (q (q (w 0xcb420c898f017e 0x1e5c084881502de 0x1fac3fc87c70e8a 0x13742c888028213) (w 0x2034598815909ae 0x21c0fd8109043e 0x18ec40a41098fd6 0x25e44b289cd09ae)) (q (w 0xa2c6b88abd0832 0x259c04080330da6 0x1fac320808702e2 0x38bc17d414d8212) (w 0x25e440a877f09ae 0x2f3c1438a8109f6 0xcc369826d0516 0x5bc075885d12ce))) (q (q (w 0x1fec3fc87c70e8a 0x1e5c08487eb010e 0x26440b14109829a 0x6ec2fd80a7092a) (w 0x1fac084812b01d6 0x25c34680df02ee 0x2040b980870132 0x266320808704ce)) (q (w 0xc8c1b0809301b1 0x1fe43e387450f2e 0x1340bb836b0f5a 0xc1414c83350212) (w 0x6bc09582f105e6 0x5cc320808704d2 0x5dc1b587ad1336 0x4fc3cb40a78212))))))) (q (q (q (q (q (q (w 0x247c55e8ac901b3 0x21c4cd80a70efe 0x29e084812b0c82 0x1e5c10f8e411019) (w 0x264053816d10ba 0x1b4c3f58109010e 0x26409987188133 0x6bc0ae40998212)) (q (w 0x204026808504d2 0x21604387c702e6 0x5b472484cd1669 0x1fac0848641010a) (w 0x37ec0758134810b 0x1dfc46d81370f16 0x1f243fd831f010a 0x36404c8641010e))) (q (q (w 0x22400c40858212 0x204c50e855d179e 0xecc34786550c4a 0x1f1c31a85c50a9e) (w 0x9b408c80870ff2 0x14142838453092a 0x1faa00cc0850fd6 0x188a00cc0190832)) (q (w 0xb7c17d8a1719fa 0x59440980e105b6 0x28540c283190efe 0x21637b835906c6) (w 0x1eb404189df0efd 0x332428240998dee 0x1d8426040a78fd6 0x1c640428abd03da)))) (q (q (q (w 0x204c05384d702a2 0xd8c50a83190efe 0x21c051809906c2 0x6437b81090256) (w 0x2b243cb408584da 0x135c55c40999502 0x204c04c881509da 0x285455e83190efe)) (q (w 0x1b4c5e7828b06c6 0x4ac043826d010a 0x21600c86f70212 0x1dfc4098eb91615) (w 0x21c1b18a150632 0x2c5440940998346 0x1fac281898d092a 0x2ae403988128147))) (q (q (w 0x28e26b80a280e7 0x1bdc04c835b00e6 0x1ce3f580850032 0x21403983650f59) (w 0x25e426e87ea80e7 0x1ce3f58073102a 0xebc25383e915e1 0x140c4c686310c66)) (q (w 0x1fac37b87c70a0a 0x6440a87eb09ba 0x1eb204cc0730596 0x2ae4409836513de) (w 0x1bdc03980990146 0x10a039c0850032 0x1eb4508877f01e2 0x190404387c906ca))))) (q (q (q (q (w 0x2af404280190dee 0x2f7406c401980e6 0x1f2404386410032 0x2e440a40438212) (w 0xcdc36987971502 0xa1411c82870f5a 0x4ac00c804304da 0x194200cc0870212)) (q (w 0x303c04780930252 0x10e606806307a6 0x10a00cc019025d 0x114c3fc87c70e8a) (w 0x203428284db0a0e 0x1e242a440198032 0x297416a835e8087 0x62031cae7144e))) (q (q (w 0x74c42c40198832 0x191c1af407383a2 0x643f5408582de 0x25c4c286c48033) (w 0x2dd464880eb1bf6 0x74c423879f057a 0x21e10f83330106 0x192a04cc54f01cd)) (q (w 0x4ec2e08327046e 0x153c30d831b065a 0x92c1368c1903f6 0xb2c00b8c2d006a) (w 0x1cac16482fd0e5a 0x16cc0e987a50f3a 0x21c67c82990f0a 0xacc62d40a38106)))) (q (q (q (w 0x29e67c808703a6 0x29c17e87910145 0x1712051c11903a6 0x1b14136841d0132) (w 0x2fe41328099850e 0x18a42e640b9842a 0x2cdc6f085c1064e 0x7ec2a78509065a)) (q (w 0xd41258c190a9a 0x74136872d002e 0x68c0d382cb1d72 0x28c05382c905fa) (w 0x74c295879d0e56 0xa643c285710b66 0x20c043801919f2 0x2f9c00580b8806b))) (q (q (w 0x1ebc2c289c10592 0x74c01a84950946 0x21c3d08cf90b66 0x26445e400b8106) (w 0x1e9c15981b717ce 0x1d4c04384c119f2 0x69c00e40358106 0x130401a82c90326)) (q (w 0x33e42d981d30f3e 0x21c00586e510a6 0x1d4c75c80830ea6 0x90445a400b8106) (w 0x3ae40fa81b717ce 0x20c3d387e1056a 0x2daa01accf903a6 0x1e7c17e8c91003a)))))) (q (q (q (q (q (w 0x20c67c85b303a6 0x130404188bd0132 0xbf200ec087006a 0x8840db82b3124a) (w 0x20c3d384c1003a 0xd467c808703a6 0x1d4c01a800b1d72 0xf4c206400b8106)) (q (w 0x3941c8800b0f56 0x146404080830ea6 0x120c2c2401d8016 0x2c28c80e503a6) (w 0xbf42b780830ea6 0x239400e8269036e 0x14642d981d30f4e 0x7604187530016))) (q (q (w 0xbf46378e9b1859 0x74108832f1986 0x16cc0e987a70f3e 0x20c3a9800b0a32) (w 0x76041875319f2 0x16cc0e9810f17d1 0x25c38686c4806b 0x3941c880350e5a)) (q (w 0x204005851908ce 0x20c3a9801d117a 0x76041875316ea 0x17546cd86390f61) (w 0x1dcc44b85091902 0x7ec3968c2d1852 0x16cc0e9826500c2 0x7400587ab0ea6)))) (q (q (q (w 0x2294362400b8106 0x22ec1c8870c806b 0x1d4c136803500c3 0x45400580830d8a) (w 0xa5c0fa80608017 0x9a445e82390d8a 0x1d4c2d981d30016 0x224362400b8106)) (q (w 0x33e2005c0830016 0xa1c1458be7056a 0x2c00e80830ea6 0x2e04187531d72) (w 0x7663c85b90499 0xd60dc827d171d 0x2b3a030c3911819 0x142c511408786b6))) (q (q (w 0x136426d88a0812f 0x28e1028b9c8133 0xa9414d82a301a9 0x18045f940a78146) (w 0xa241428895169e 0xddc34340b986ca 0x13f460040d586f6 0x20c01c40d997ea)) (q (w 0xb7419a812b051a 0xd94144889501b2 0xe410884f48073 0x35f201cc0830172) (w 0x2f0a05cc0390106 0x2e5c36040d98072 0x7ec1be80830116 0xd9c0be80d9066e))))) (q (q (q (q (w 0x20c02b80390172 0x22e2948e228073 0x6205cc2471435 0x9f44f140d98bc2) (w 0x2c52070c253049e 0xf5c2be40e5954a 0x104c01f40e78412 0x2c0c606403f882e)) (q (w 0x2f34336839b0d12 0x4261e9857d0416 0x1eaa02fc05f0031 0x134208ac7b11d2a) (w 0x3382097c3290b92 0x1a09ac6411ae2 0x536320828b050e 0x5220aac85d0ed5))) (q (q (w 0x2ac02b414988be 0xf4c04e4157801e 0x56e12485c4813b 0x10220a9c13902a5) (w 0x57604a8e0314ae 0x620afc5c70591 0x171c28c41618bb6 0x5962e382c682c7)) (q (w 0x620b4c5c70895 0x175c00c416b8882 0x60615f801882ff 0x145a0c1c2c30031) (w 0x171c06941858b8e 0x63e390801881a7 0x620c8c5c71515 0x2d4c00c4193948a)))) (q (q (q (w 0x6664598018832b 0x620cec8550031 0x171c5f241a193da 0x6c62e386068347) (w 0x620ddcd0b0031 0x171c56041c596da 0x73651c8018838f 0x62067c5c7019d)) (q (w 0xe2c00c40138026 0x76646b8018839f 0x2afa0edc5c70981 0x171c1da41dd8b8e) (w 0x7b63ef801883c3 0x331a0f7c5c716d1 0x24ec00c41f38b8e 0x7e62e3856083ef))) (q (q (w 0x11720fec5c70f65 0x171c27a42018b8e 0x362e3800c8407 0x62004c0090031) (w 0x1b400c405d80ba 0x1ee03d801880db 0x62105cddb0031 0x171c05041118222)) (q (w 0x84e2e38e868143 0x6210ac5c70649 0x2ac00c40b5816a 0x660ab80188157) (w 0x55e3c283f10f55 0xcda10dca690f51 0x1c6a0cac19518be 0x1702110c7ed1a26)))))))) (q (q (q (q (q (q (w 0x223a0f5c5c303d6 0x230c3b642238846 0x8a64c7878c844b 0x8963d482250f55) (w 0x71a115c2a5115d 0x2abc3ba423983f6 0x7ec1e681c68477 0x5862178160838f)) (q (w 0x8fe44f835f0f45 0x27da120c35f0f09 0xc2430b4243913e 0x1e6338006848b) (w 0x2a124c49b1295 0x18fc3f6424b909a 0x45608a87ae84a7 0x141212bc10b0095))) (q (q (w 0x137405942238446 0x6944458e708167 0x110a0d2c1ab0352 0x6943f241a98722) (w 0x6ae7308816834b 0x14140b784dd1cf5 0x886110879884b7 0x185c30d85e50355)) (q (w 0x97e0d2838e84bb 0x2a92008c1a50021 0x6943854265834a 0x9be0d28bd284d7) (w 0x338a138c1a5194d 0x6946824279834a 0x5160d281448507 0x6da09bc1a5026d)))) (q (q (q (w 0x69403d41b7834a 0x5360d2814c80f7 0x39209ac1a50269 0x69400340e5834a) (w 0x20c4678b2c800f 0xd9c51e817d02f6 0xd8422b8d74834b 0xa1652e891d06be)) (q (w 0x1d82144c4d70399 0xd8a13cc1a704f2 0x8bc591428b85d2 0xdb440f87b6851f) (w 0x4c0e6429386de 0xa8e1a08d46852f 0x72e13c81cb0505 0x9e6047813d02e1))) (q (q (w 0x3b614980ed19b1 0x1742004c00909f9 0x22b2154c52f133e 0x2dcc3c642af8c82) (w 0x88a158c6cb0fde 0xa0432f84df0526 0x16bc036422384fe 0xa2c3bb87cc80db)) (q (w 0x2eb404a8251030e 0x9aa159c27b0526 0xcdc5ff8c5f0386 0xeac30a426b866a) (w 0x1a1215ac5570a5e 0x133c26a804d0d5a 0x128424c894b081a 0x6ca15cc293086e))))) (q (q (q (q (w 0xcac13681fb0066 0x6ce1a0813106c2 0xaee13c8dbf0131 0xa4c2838503082a) (w 0x2641d58c0c857b 0x1d8215fc29309fe 0x28b20f8c62503e2 0x34246bc42c18526)) (q (w 0x35dc14982ba8587 0x7fe14981fe8577 0x193a000c2930001 0xa4c32842c58526) (w 0xb261498768858f 0x2282166c2930d15 0xa4c34742d18526 0xba6149866085ab))) (q (q (w 0x1922178c2930c89 0xa4c3aa42f58526 0xbfe1498af685f3 0x2cda183c29315e1) (w 0xa4c5e6430d8526 0xc6e14989a4861f 0x3572191c29319fd 0xa4c69543258526)) (q (w 0xcae1498d72864f 0x36fa197c2931a85 0xa4c49743318526 0x4ee149813a8677) (w 0x22321a2c2930b3d 0xa4c06143498526 0xd461498e6a8187 0x15221a9c2930f99)))) (q (q (q (w 0xa4c2af435b8526 0x85e149821686bb 0x12ca1b5c29309f5 0xa4c172436d8526) (w 0xd2e149834a85cb 0x9a02dc29300b5 0xa4c05b40278526 0x4861498120816f)) (q (w 0x29a08bc293022d 0xa4c08440a78526 0xdbe1498e1c8213 0x10a04cc2930131) (w 0xa4c05140438526 0x6560ca837c8147 0x36a149c091058d 0x36e31282c30a9e))) (q (q (w 0xc3a161c2f105a1 0xf4c4b085770462 0xbe435682e48463 0xd4a07cc0f908de) (w 0xdf41b8c27b012a 0xbde17b832886ef 0x20f44da85e302c1 0x37414f82d882c3)) (q (w 0x196c19e83130be2 0x6fc33482f505d2 0xa7e198864a81bb 0x217419f804f0359) (w 0xc14152832909ce 0xbc432542d98602 0x7600e842685d3 0x39655c84f301c9)))))) (q (q (q (w 0x13743a688010575 0x10d425582c28577 0x140c28283e300a2 0x137c0b8895b1a26) (w 0x24c09c82c686f7 0x484076817302de 0xdfe13c87230eee 0xe066bc84810b09)) (q (w 0x5bc049813905e1 0x3b613c80ed02e6 0x6340cb89f10bed 0xb4435780ed0316) (w 0x12bc32b8121059a 0x25ea166c4ad094e 0xb341c1c51d0a3e 0xd52166c009131e))) (q (w 0xd6c0218681032e 0x141407784dd09b6 0x46c1b1835f04fe 0x296c13c885d02e6) (w 0xef8832 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,8781699616766715854990),(4,1826930),(5,127005874454574),(6,76166569679625006266794010),(7,14362820694),(8,98967590600851),(9,14832820338),(10,1121499123834839191),(12,124259176169558),(14,4243233078741328805926),(17,14966702233),(19,1837537374155579480),(20,138554169360426),(22,2150183024130998385228195511517224),(23,138555109081185),(24,12483526683),(25,122607359049743),(26,56628540203025),(27,53332488175631),(28,139102583791803),(29,1116978477884399644),(31,30226355597677856404135946),(32,128652524912720),(33,2028481147634191950828891317288966),(34,1035933479625678890),(36,1040454123898986649),(37,9150621010532305518689),(43,14362787926),(44,7084198311377467080751),(45,450413293010698269),(46,1017931725836279922),(47,1035946121862733938),(48,13355540560),(49,1012672735015357649503190843426),(50,1004420926685913241),(51,391845606865551379),(52,8120967255),(53,58830449418317),(54,129208120172658),(55,8634112156672665083962),(56,8634112154473641828406),(57,8191178623677325320289),(58,100062001291290),(59,138554169589774),(60,14905446625006609326090),(61,76473745564587181741719666),(62,53332488675387),(63,128102769434758),(65,1581239),(66,292766415130648598),(67,76473560646725449684590649),(69,134702188298408),(75,68727195132007),(76,1747451637511462984),(77,63227757674555),(78,1135033557652955178),(79,136351656902710),(80,14362239077),(81,309517352276634317415055220770),(82,1135009367121731631),(83,37782879916581337575055394),(85,1017931176080760946),(87,9039972015756733325373),(88,14352026303792392257608),(89,68725986828347),(90,623996741539576004203577925746),(91,20771641892933667909840659516030918690),(92,1053945129088679983),(97,34456525915544701768908806),(98,2028471242300489109506482273075206),(100,963875879883636750),(103,69521425950566297642254451),(105,8191327264458281631859),(106,129205704024239),(108,124258908258418),(109,616559428421391601848783036519),(110,90552084668683745398804627072963817788902360465096710),(112,8486322008206566834190),(113,1053947875585507377),(114,9335174015814768959645),(115,58830449238027),(116,1916963),(118,224876233506841),(119,3689785712838394978318),(121,118210050842771),(124,2028481148843597624510455908417559),(129,7718191139),(130,1053947871424413722),(132,145657968881091015157301323665789889429514),(133,118209782341767),(136,9150553435096881234034),(137,7248633891),(138,76171477274730071583096892),(139,309521583849215497080444092450),(142,68726658097237),(143,1135036313881764015),(144,224307083747353),(148,606227),(151,4612203982966097403930),(154,552177781555643139800456896654),(155,842273747377684630),(157,1751932692922064902),(160,9187455948036479828048),(161,8389484586),(162,842272097640358027),(163,1103511113872875695),(164,66498779342141791573090450),(165,63228831522838),(166,8228058602125911007374),(169,712723),(170,102266795638798),(171,8633941019883402051631),(172,7248633898),(173,1071913891287851023),(174,30226355602180907148263442),(175,837768498751094899),(176,8338473319550704877655),(177,15705333875),(178,819754100241612915),(180,116562393710707),(181,118211795902578),(191,134704335839346),(192,102816619585650),(193,102816350888050),(194,15436898419),(199,1139534964968824946),(200,8523395679932774948979),(201,9335043409226081976434),(202,7158178958401013170222),(204,1139547610090455154),(205,14905419600110310195234),(206,102816619511922),(207,69519949801196889184149558),(208,139104932954226),(209,1139547061005746291),(210,15705055328),(212,13355540527),(213,1135043459901522009),(214,262473513392659557448776220682),(216,9335169522659562455155),(217,122599909056541),(218,544992186337779753),(219,98967926169768),(221,139104932921458),(223,10846928735012546469894),(224,2069053383298060412922936460328966),(225,102816485163155),(226,8338874179505261527154),(227,1062978712393834539),(229,9187320822454533054599),(230,139104932823154),(231,102816619257970),(235,9150620994039563845728),(236,107214867447922),(237,837770147750289523),(238,842273197957398643),(239,9150449853955188408377),(240,69521425955103986492702835),(245,297138254189013385769539436578),(246,1139547610090717298),(247,1103481976277581939),(248,1121515067021910185),(249,1135041810433212531),(251,102816619380850),(252,136903358824563),(254,70730646814484620961644594),(255,264949393471234821048244518918),(256,134704335569011),(257,842273197487636595),(261,102816485163122),(262,10994736874783114616842),(263,10994736881380184383498),(265,1103484175300837491),(266,950359589014364275),(267,1842002486446235662),(269,8486367028263948648490),(272,1116994972639232082),(273,20605062415812318658978565751411449890),(274,579425458704555252495883436079),(275,8633859946850014077069),(276,12482969658),(277,4243233054552609906714),(280,32342381497763845858476038),(284,1062978718232633387),(285,14564114486),(287,1116998272918749244),(288,864793387063525432),(289,9150449853955189211232),(290,544999333566095415),(292,2028481147634598004405982824906758),(293,15503646784),(297,138555109081181),(299,74961887318298242284118113),(301,1135009367188963350),(302,76171477184619046373228600),(303,116561924391106),(304,282280555275775397087943393303),(306,1121515618656944322),(309,7158178969948167291014),(311,869293696008708231),(312,8781519472781755277454),(316,11),(321,98967590625448),(322,309521281802273096545872609314),(324,139104931954781),(325,292764215570391063),(327,2150183024433192946639856491315210),(328,8633895944856009097242),(329,15089648340169805389834),(330,99517682008208),(331,139104932782194),(335,247604632505755320172889169930),(337,35738087735325),(340,534855082268629758326092873778),(341,11289668611578937106450),(342,11289920813158069854226),(343,8670974120176542671014),(344,1135009370343211073),(345,12214345775),(346,544999333499256905),(348,2454456318477317161423346642075654),(349,9297704002037081366551),(350,3689785712287968149527),(351,14315155341340832407641),(352,247614305093047990154204168202),(353,247613398103517339262421909510),(354,1823976541990764550),(355,1841990940500246534),(356,2515318404382648894073937710415944),(358,14966071321),(360,1747451636638908488),(362,1837523629186318408),(364,2332739577933814432211241909207066),(368,8486367031561879601216),(370,15052993577442018517068),(372,247603725516224686323537100806),(376,1751918947952836614),(378,1769933346462318598),(379,6752256010983238492186),(380,15089796978749791723538),(383,2535598340524258100406781188079688),(385,123617129618052973334986786),(387,36272091640008665385730100),(389,3691102215),(390,1842004685469474822),(391,17531121683048928624328710),(397,299613227610234533879222730786),(398,1058442681200550027),(400,2398342472200115019817),(401,2535600817008836415911597307133986),(402,14942425704640249831496),(403,16616587303057544092882480982233595910),(405,15053106169082507141192),(407,1823983689890152463),(408,1751930493898776586),(413,247605841542286926641138581510),(418,37480722275694266527842348),(420,15052993577442286829597),(421,224307083640913),(424,37481165033586331208130648),(425,3689641575109122867214),(429,15052993577442018426905),(430,16616668450029234759063359578326515718),(437,3689641581156973805602),(438,297135835857889432578000748568),(439,2535548817784198423395765091368994),(440,54979943850018),(441,29922832695026112912244742),(443,95664223035426),(445,20106906160968599004839484487670841350),(446,1425454),(447,100062068129817),(448,616561545111500614318507090035),(449,827489),(462,517972784979566639),(467,126457260597382),(472,100065222246415),(476,905332936777318548),(477,128108541304966),(482,1058470172212813999),(490,12953411631),(492,7181320203),(504,58827831918639),(512,2332724718724998253256490438705158),(530,100609340956698),(531,517973337956999210),(541,106114617385105),(543,12470512451469814947858),(560,4362461226),(568,63227824889926),(569,53332220239894),(570,56630755123222),(581,122060287959235),(585,74961592138866218083991577),(591,7895909108658951888924),(600,8597218688323234226386),(604,128655343976506),(607,139104932937909),(627,517946396431958042),(629,35737282363430),(636,1116994972370608186),(646,194620672491619),(648,194621209395299),(650,15705358563),(662,8191327264457341984921),(666,76170960360533007784484912),(672,1058470169796796572),(681,30226244881179669325561871),(697,1179729),(703,1040438178831933500),(716,563013732276854829),(734,544988887131889720),(758,15503966230),(759,563016481123033141),(761,13724918087124272185396),(762,112434676561689027270869044),(763,112434676557185976996626482),(790,16040943662),(794,6510190640),(805,14315123789751604543522),(809,15089887040847405711394),(811,794701),(812,118477903405421912725274630),(814,14647165183078376472610),(819,12281315375),(821,3186987),(827,3350835),(830,9150404784419448447030),(843,282280555275775397087943393298),(845,1116992773347344434),(846,1116972981198831736),(850,1053968764360220768),(852,95665632583745),(854,6241755206),(858,47834259341382),(859,58830785011792),(861,702640713217318928),(863,534850550383464911527149207686),(885,68725987008571),(888,810742502202212376),(895,4612231017761222754369),(920,7181320218),(921,138550948143162),(924,80273610948704),(925,15503966267),(927,7181320251),(929,35738087784477),(931,7181402194),(940,128649303556110),(942,106114214764689),(944,136901748514982),(1001,544999333499248727),(1017,1040428282691068039),(1036,95667176079409),(1037,13429788191944845393964),(1039,6510166086),(1040,136347495514182),(1044,136354877743200),(1047,483350),(1048,136351925075990),(1051,12483035163),(1052,1135035761441079388),(1054,66528238952536),(1055,1135043455740772441),(1059,1058448728514674830),(1061,463901001410535466),(1062,12281446447),(1063,1058448728581857422),(1064,100617059221639),(1065,100617059246215),(1067,4362534959),(1068,8486502173637977514081),(1069,53332488445978),(1070,483342),(1072,66526963753040),(1076,544971292731129894),(1080,1425467),(1081,66527366414392),(1084,3691192334),(1086,68723839295544),(1088,9664462907),(1089,136904768675993),(1100,1117010367546597430),(1101,136905573982361),(1103,1116998272918749241),(1105,100616656707630),(1111,481917599077490714),(1116,968382781602865235),(1120,68726657990698),(1121,4243233079294842822703),(1123,66527366266918),(1126,116560246309013),(1127,10469769243),(1130,999917329071677587),(1135,16912711773),(1137,481918149437284378),(1142,9150639008432972570679),(1145,463901001343385614),(1147,1071985919098314891),(1149,66524816007216),(1150,139104059564125),(1153,544988886595018799),(1159,517946946456313882),(1166,68726658138172),(1168,68726658039856),(1169,66528238952504),(1172,8634112159971199967296),(1177,7158178974346683531402),(1180,1116998272919207993),(1182,63227757674522),(1183,58830449516621),(1187,563016481593032760),(1189,30226244881179669325561862),(1190,9150638968851158327395),(1192,66524815949849),(1196,12953297049),(1197,6174621755),(1203,213009),(1204,1135035757280067610),(1208,385050),(1210,59380540907593),(1211,7248551984),(1212,794716),(1213,7248609377),(1216,59927343505434),(1218,180241),(1219,48384350666807),(1220,5838921754),(1223,794712),(1225,68725987016733),(1227,66527366496326),(1232,5838921742),(1237,999917878962176135),(1238,15772401679),(1242,56630755123282),(1243,14161469587),(1246,94012204007450),(1247,68726658236513),(1248,136904701575337),(1249,47832514355250),(1252,270248417060904986),(1253,15772475614),(1254,8389402704),(1260,6510313560),(1266,8389402712),(1269,139104597409885),(1272,1024097),(1276,5369282577),(1279,68726456852557),(1285,68727262240860),(1288,8228121655819296432297),(1289,999917878961111057),(1290,35737819283481),(1294,544984488548507696),(1297,8389484642),(1298,563016481593188444),(1299,123617277192009961460531234),(1312,12282150963),(1316,97313691721775),(1317,3691200537),(1318,68726658236496),(1322,63229099958298),(1327,1269777),(1332,63229100089386),(1338,563016481593196636),(1339,106114751537198),(1340,8523395679932774531207),(1342,102815746990219),(1344,68723839295536),(1350,999917878961209370),(1351,134704335314994),(1355,128649303654426),(1358,522480784196984851),(1360,9187519002281500024982),(1363,14563418192),(1364,68725986951245),(1365,139103993299117),(1367,1777761),(1368,75264155666690598900261017),(1370,2515266397298923009767857142906908),(1372,139104932823221),(1377,247605539200129040543652315146),(1378,1035934027435786268),(1379,67103352950441142543343768),(1380,102816619602074),(1385,68727597441077),(1389,139104932790485),(1390,112434676557185976996888658),(1393,563016481593065532),(1395,15089887047994768236578),(1398,136905573802092),(1399,12953297041),(1401,83569326612506),(1406,5838954551),(1408,106114214731921),(1414,63227824889878),(1418,139104932790453),(1423,6980116528),(1426,102816082509963),(1431,563013182521401386),(1432,7181402138),(1436,68725651284021),(1455,12550750355),(1457,8006855301971831169081),(1463,8486502191235264069766),(1466,127005875363990),(1477,517946396499173414),(1482,563016481593163832),(1484,139104932905141),(1491,1425434),(1494,385046),(1495,3691372569),(1498,463901001410535438),(1501,4362567727),(1502,48384350765111),(1504,12214534198),(1507,6510166030),(1508,56630687907854),(1518,8781523980229606236333),(1525,1035945574924869696),(1528,121510397894802),(1530,139104597393580),(1531,139104597393579),(1535,102816082665626),(1536,15772401839),(1540,102265051127866),(1542,7181303878),(1543,7181303822),(1545,13355270158),(1546,968374537145409671),(1547,1058470169796796554),(1552,102816216883354),(1562,66527702081584),(1566,2515308503280075520234416035397666),(1573,468430991934283823),(1576,138554169589835),(1582,792729752825061391),(1583,7158178969948368552070),(1592,15503966383),(1596,517972787999858726),(1599,563008783803351057),(1605,8486502191231237406803),(1607,1135033558256771143),(1610,12483002426),(1613,9150620990736599302200),(1615,1135043460975263849),(1618,1117021365884239977),(1627,118209782366361),(1639,247606446115881703097323814922),(1657,66526963572783),(1665,102816082665619),(1670,117659959230487),(1671,8633913996085943459883),(1672,98967590600800),(1680,400868200960679950),(1684,47832514355238),(1688,6124994650490130194503),(1689,12483428448),(1692,14160846907),(1712,6510272526),(1717,9664462870),(1723,8120967241),(1724,837770148085809267),(1736,66524816007215),(1737,4612231007314788229180),(1741,68726658187306),(1755,792729753094307879),(1760,106114617417873),(1763,12483035183),(1765,117269494144196338226921506),(1766,6510215197),(1769,2029367053930761338907),(1771,483375),(1772,105565599039535),(1774,68727262158908),(1777,168799994745461830155495944966730982686754),(1779,13724936101522781741108),(1780,139104597393589),(1782,950361788171845811),(1785,1139531659721982002),(1787,66524816048183),(1788,59380137992239),(1789,873798942822842502),(1790,12953264273),(1793,5369282607),(1795,6510190618),(1796,1134986277444886544),(1797,385053),(1801,8389402653),(1808,3154403342),(1811,102266795638811),(1812,66498483964537087903039633),(1813,139101979648157),(1814,9335174016363987919017),(1816,1135035756072149085),(1823,16912711777),(1824,7181443086),(1844,138551350796352),(1851,76171477090065447249969249),(1853,138550948364315),(1864,544998784011919398),(1866,563016481593188412),(1879,15772401710),(1880,15503966254),(1884,127005875372207),(1887,16643981400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0208dc27b06a5 0x240e98b750ec2 0x46a1aac023032f 0x25416686db0dde) (w 0xd54125819706fa 0x24c1cd840c8497 0x7c60f88e2c86ab 0xea412f8e2b0de1)) (q (w 0x1b641b68adb03e2 0x2e646e684d9092a 0x1bec20c8979131e 0x1bbc374865713e2) (w 0x26dc0fc41f18c1a 0x220c25e83bb091e 0x7c4011810d10a6 0xb34004846b0496))) (q (q (w 0xc44de806e83e3 0x5dc09a8267063a 0x49402380a9015a 0x37ec1c3845f0246) (w 0x10bc4db85d102d2 0x11e429864106f2 0xb6c6fd814502bd 0xe1c1dc80cb119a)) (q (w 0x11c2478375074e 0x2465b88530532 0x11e032810d0046 0x11a032c13f0f09) (w 0x248a023caaf0092 0x287457385e90626 0x263c25282d50832 0x195c36d86ef0de6)))) (q (q (q (w 0x3ae2024c6f91aee 0x10644c78a1d04da 0x20c37280090092 0xb340f880470df2) (w 0x1b9437786db06ee 0x11e1668083008e 0x2aac55c80070c49 0xafc6bb86f50df2)) (q (w 0xcc41be808105a2 0x19040b7897102e2 0x9e432b86db0dde 0x12624a845309ae) (w 0xeac054c2f10131 0x13342038409003e 0x1bec02480ad8272 0x10644e685050a0e))) (q (q (w 0x1b8437786db04f2 0x2b613c80ac8093 0x49628380cb8a0a 0x2c54091817711bd) (w 0x220c44d800705be 0x14ca003c0230c82 0x132456e850d02b6 0x35dc1d583b3080e)) (q (w 0x1ac44e68099057e 0x23c16382f10d46 0x5bc0b880fb01ea 0x114c0048641024a) (w 0x1962091c5070a0a 0x10f46f9413585ea 0x5c40498135017e 0x9e4056878302de))))) (q (q (q (q (w 0xb340238123139a 0x135c283846b0012 0x226c3a441238a0a 0xbb42e686110bc6) (w 0x62c0c3818d0e46 0xe0c09141458012 0x11c0248507028a 0x24c09a4047859a)) (q (w 0x12613c885d105e 0x70a023c419008d 0x129428141238256 0x1294168414585a2) (w 0x56e13c8331057a 0x5c427381fb0065 0x1b2c14687a282bf 0x9b4011808906d6))) (q (q (w 0x1cdc0af8af310ba 0x1fb20afc13f0fc6 0x3943f3808b010e 0x1c3c3f78b7505f6) (w 0x1094540836301d6 0x4fc3dc882f0366 0x57c3ba80830f46 0xa1c0238d110012)) (q (w 0x57c3ba826d03b6 0x21e02380090f1a 0xcb2045c28106c5 0xcc07581fb1482) (w 0x1dd409f885d105e 0x396023800902be 0x1e3407280871101 0x1e3409f8ba7008e)))) (q (q (q (w 0x9ec3d14087808e 0x3442072c0470106 0x3941be8a1117ba 0x11c56487b90c82) (w 0x39604381710256 0xd4a0afcbff1a21 0x20c3d187e30e6e 0x25443f641b3808e)) (q (w 0xdf4508815e8387 0x1ee40958ac90366 0x5c40728047010e 0xf4c352857c81cb) (w 0x87c13487e903a6 0x254019837d03f6 0x2432080e50102 0xa2072c087008e))) (q (q (w 0x164454b84d70c7a 0x48c0fd87e902b2 0x1fcc0e487391a22 0x1fa41e9857d0d4a) (w 0x1b2c0fd8211043a 0x2240198269109e 0x9aa019c6410102 0x304a091c1c903aa)) (q (w 0x58c3f4854d07a6 0x1ee43208123055e 0x1fa435282308247 0x4ac0918185078a) (w 0x5cc0b880fb01ea 0x9e418f837d0066 0x8c37640338eea 0x1dd40198247175e)))))) (q (q (q (q (q (w 0x21c023800901ca 0x1dd41a9884c8067 0x8c04a86ed175e 0x11c3f1873706fa) (w 0x1fa2011c03304da 0x29f4667854114d2 0x74412a873906c2 0x65c3b081850fce)) (q (w 0x2418a831101e6 0x9b4043831f0fc6 0x1e8c01182470066 0xd8c02382790106) (w 0x20c3d1803304da 0xcc13681c3008e 0x2602380830f46 0xa1c6108a5f0d95))) (q (q (w 0x24376810d026e 0x8c0198087008e 0x226c0a38a968013 0xd8c3f68b63000e) (w 0xa1c0a687a311f6 0x20407586cb051a 0x21c0b8816f12ce 0x1dd4011803304da)) (q (w 0x6da003c0470012 0xcd444d81f505ba 0x23ec3f68883066e 0x4ac46789590f46) (w 0xcc1368087000e 0x1e02380090eea 0x35ac1468a150f45 0x1dd400386ed01e2)))) (q (q (q (w 0xcc13680230012 0x262458007808e 0x1fa011c03b0e39 0x1c09384910056) (w 0xce60081a48057 0xdf2023c0070a59 0x194c16a407f84c6 0x97c06b8e28810f)) (q (w 0x41c06f88d5091a 0x1c55840d7800e 0x12544c78b6281bf 0x115418340e58c4a) (w 0x4bc6c98b39082a 0x13744e689e51bba 0x1d62079ce070686 0x1c5464107812a))) (q (q (w 0xd941368b1e821b 0x48e25e86250a9e 0x49e417865702b5 0x2b4097c15b02dd) (w 0x1064255850509b6 0x4de3fa8741131e 0x20c3be8123101e 0x48c57e87da8247)) (q (w 0x25e20a3c0830efa 0x1e5401c814d9c62 0xb92091c123028e 0x24c1864147858e) (w 0x1414076809882bf 0x1fd43a084190242 0x263c09186f5095a 0x48e09c816e81db))))) (q (q (q (q (w 0x58e02980550af9 0x65e07b846f05f1 0xdf2003c00709f9 0xd0c21241b38422) (w 0x279437d41b7827e 0x7261a1857e8387 0x2f22076c0ed0fd1 0x1004047817100aa)) (q (w 0x3f43568415136a 0xe5c23a85030a0e 0x1e0c57e879a83a3 0x76e44c8bc083ab) (w 0xd420f8c9890521 0xd0c14241f5893a 0x65c17242118fd2 0x876163834a832f))) (q (q (w 0x1c8c3b5805b0e05 0x2dd2125c7750eee 0x56a12ac16f01d6 0x1e3c3cc876b1aee) (w 0xcc415f42638cae 0x1e0440782bd04d7 0x1232143c2790ffa 0x8ec3be828d9a72)) (q (w 0xaec3c14291800e 0x5bc01b825309ba 0x125450942af82e2 0xb6e0038c00859b) (w 0xbc2131c2630f19 0x1df416883d30252 0x3a16fc2790eee 0x1e6a183c0ff00da)))) (q (q (q (w 0xc363cc81df128e 0xab6156832f0ce9 0xab2188c6bb0d95 0x1dd2156c2cf017e) (w 0x2b412a43158dd6 0x263c481850506fa 0x1c9c3cc878d0832 0x9541be431d8f1e)) (q (w 0x4fc12a434b92e2 0xc7412acdd706fa 0x273414e8222863b 0x23ec131835f05de) (w 0x77c3c684a50832 0x1c9c11487990ed6 0xa0414f43538f1e 0x20bc19f833d009e))) (q (q (w 0xca4196836b10ba 0x1ff43a48781054a 0x12ac15e429f827e 0x5240b44127824e) (w 0x5dc246819101ae 0x2a744a540d7800e 0xd144bd851d0c1e 0x10bc606881f0206)) (q (w 0x9fc248848d0722 0x287404980eb001e 0x218424a84ab094a 0x263c42e882f0a0a) (w 0x1c14f86270832 0xc741a9813f055e 0x23c140835c8293 0xcfc07d885d11f6))))))) (q (q (q (q (q (q (w 0x1f8c3f6890f02de 0x4fc0a487750e6e 0x1e8a0a4c31d06a6 0x20bc1a5876d024e) (w 0x1e1403287a50e56 0x5260a4831d8f5e 0x272a093c127105d 0x4941a5432d800e)) (q (w 0x1e3c393878d0832 0xb3c111412584aa 0x23ec1af82ef094a 0x1c9c3c7898f04c6) (w 0x10644e6876b0f32 0xa1a111c1df0f1a 0xa1e3a48781060e 0x10bc16f873f026d))) (q (q (w 0x3c036848d01d2 0x114c1438d7710c2 0x263c7038979092a 0x2174049813f0832) (w 0xa1e003882f01d6 0xcc419f833d1b95 0x227c3ba835f06c6 0x23c14387370fc6)) (q (w 0x494111885d105e 0x147c2e041258292 0x49418e41498a3a 0x88e2088aa8824b) (w 0xa1e00382cd0a0d 0xdf2166c8fb0f31 0x1c32142cf85b6 0x23c049835c85bf)))) (q (q (q (w 0xdac0b9827f0502 0x1c6c15282a2863b 0xdc2151c7990f02 0x9a1a5c7370fc6) (w 0x88c6bb82d5094a 0xd044e48742804f 0x1c63841318262 0x13aa1a9c37d0683)) (q (w 0x57c0b74375830e 0x3d4163415f82e6 0x26121bbc15f01f6 0x22636180891a42) (w 0xde63fe874906e1 0xe063c7872706e1 0x21621c2c46f1c05 0x1c4409343878216))) (q (q (w 0xa8c27381310312 0xb8c01884b90486 0xbbc1168ab48063 0x23ec6fb8a69036a) (w 0x77c3c9806f04c6 0x1e3c39387990f2a 0xc40a7812505c6 0x287411a83448063)) (q (w 0x25ec6bb841909b2 0x1e343cc8c95131e 0x4943cc87930aa2 0x12a098c5710c4e) (w 0x1e041be80eb10a2 0x8d600383791062 0xe1a121c069001d 0x90c0cf82a3800e))))) (q (q (q (q (w 0x189c11a8cf306fa 0xe0c325419f824a 0x317427343458276 0x840f1834502e2) (w 0xcf419f81af030e 0x37dc434826d010a 0xdf414f88fb0612 0x67c17182a50566)) (q (w 0x2dbc4db80ce8043 0xae2042c0070216 0x3dc21b89b5072e 0x8b419081ac833f) (w 0x75c27388fb0bd2 0x67c00780850eea 0x9e41be809301d6 0x1f9c6eb885d105e))) (q (q (w 0x20dc39b87e30fda 0x15c4010c1250042 0x1c12b40858262 0x129425582c88263) (w 0x3ec19e81c0833f 0x37dc434827f0502 0x1dec15288fb063a 0x25e20d6c7f10e7a)) (q (w 0xe0c20c898f033e 0x90c15186a8833f 0x70609282e3046a 0x1daa0f1c29f0f31) (w 0xc604286270062 0xb5406e833102bd 0x14bc49f839b05a2 0x61c13f828101ce)))) (q (q (q (w 0x287425285510a16 0x263c4bc81ad1d22 0xc401083830832 0x70415981e31aee) (w 0x10d41684021824a 0xe5449f812905e2 0x2a5c1e980e70e7e 0x943f187370fd2)) (q (w 0x1fb43f389971d22 0x1a9441b87e90f1a 0x8609280850042 0x185a018c13f055d) (w 0x20f425284ab016e 0x1e6c3c985510bca 0x2163c787270f32 0x15c4405819f102d))) (q (q (w 0x8409280850166 0xa6465b800e810b 0xc6401683230dda 0x1dd414084530626) (w 0x9145408ae306be 0x20f42a883430dfe 0x1f9c3f780a50bca 0x1e3439b87e30fda)) (q (w 0x840928571010a 0x9e33b8026805b 0x129418d806b0a09 0xc3430b834f06de) (w 0xb8c1848df7036a 0x173406380270556 0x17942e58ad3056a 0x1e543cd879300de)))))) (q (q (q (q (q (w 0x9e3c787270f32 0x12540d58047107d 0x3ac45c406f931e 0xbbc2e885bd04ba) (w 0x1bc3c182a50612 0x142c64f89970722 0x1be40588171022 0x18c2c989750655)) (q (w 0x1d24404880f123a 0x1d0408b40638ffa 0x1794569862f1d2a 0x2a0443e81e700c6) (w 0x494013806f0686 0x21a013c02d0042 0x16640f3893f089e 0xd7c5718ad3056a))) (q (q (w 0x17941a18a810b96 0x1f8c3f687e70fde 0x1a943f4878d0e6e 0x494010802d004e) (w 0x18ec057863c8043 0x1ac2ca85be804f 0x1ebc0cf87a2805b 0x842b881250f52)) (q (w 0xdf4151876c80c7 0x2545f58d7702b6 0x1eac01687a50e56 0xb843d485511252) (w 0x24a4032817102de 0x843d780630f46 0xe44023402d824a 0xc0c0f2876d0a66)))) (q (q (q (w 0xc9419586e50336 0x127425584af001e 0xc6c30b8615092a 0x17bc27484e5068e) (w 0x1e943958a750c5e 0x25c2023c5e50f0a 0x4c400b837d0276 0xb54181876d10b2)) (q (w 0x12ac007859d05a2 0x1f4c02389ff094a 0x15443c287a50e56 0x4943d4883d1246) (w 0x843d7802d0bca 0x8601087a3000e 0xd44016c4190195 0x1e4c3cc87270f1e))) (q (q (w 0x4fc3c681250042 0x1c03982fc808f 0x1ae26f803680c7 0x1cc01e8d311819) (w 0x216420c84f9033e 0x1e3400387930f32 0xe044b3837d0d86 0x5c4040816f01d6)) (q (w 0x9fc16b8c3c807b 0x9044398c9b0502 0xf43b581df11f6 0x1c9c3c780470042) (w 0xf609287930f32 0x1be1bc811106f9 0x1fb475f83cf05c9 0xe5c0478821058e))))) (q (q (q (q (w 0x6c07b87490ffa 0x1bc007816f10ba 0x9fc1ae406f9012 0x1ce1b5808f0502) (w 0x5bc042c85d01f6 0x1d240378781010f 0x11c01081250ffa 0x1cc43be406f807a)) (q (w 0x2be4b882ce814b 0x4a421784930269 0x1fa439b83d30e7e 0x23c00380eb08d6) (w 0x18c28a818f0036 0xdf40b780eb02e2 0x49401082e312e2 0x11c01e806f015e))) (q (q (w 0x2de4b88eae8167 0x1f9c39f846d02c1 0x231a063c5150fd2 0x248c1cb8317037e) (w 0xdf403180c68197 0x5bc07580af12e2 0x8409280b3001e 0x18e023803d00de)) (q (w 0xe0c39e81270ef5 0x9c3f340b3833e 0x9e00987751bee 0x9e0138075001d) (w 0x1d602f8d390389 0x15c428a816f01d6 0x3c4c481da818f 0x18c01380b3018e)))) (q (q (q (w 0xf40378021024a 0xb1c34c4027808e 0x4a42278063887e 0x204441c8c510e7e) (w 0x25c41be808f05b6 0x5bc42e801b0e9a 0x84023803d08d6 0x379c59840b3804e)) (q (w 0xbdc28880cb067a 0x6bc35186b10cd2 0x231c4cb82c705ea 0x1d344b88c8f011e) (w 0x3c07b82e31016 0x217400d80210166 0x9c0b780eb007a 0x1be023806f024a))) (q (q (w 0x2ce3a6880100e5 0x6c037878310ba 0x11c013885d02de 0xe047574027807a) (w 0x2bc09f803d800e 0x4f40de80c2808f 0x77c4c48d291386 0x8409287930ed6)) (q (w 0x9fc1408ac280df 0xe042c98c3502b2 0x2b4c3ca87930f1e 0x18a061c13d0f32) (w 0x2cc409484d509c2 0x5c400d808f07a6 0x1c9c3ca80c302de 0x840238027024a)))))))) (q (q (q (q (q (q (q (w 0x9c0db802188d6 0x2f24049821c8187 0x1e3c35b83d3023a 0x31e09c813d0e4e) (w 0x1adc13c811d0439 0x3dc07e87270f1e 0x1e4c3ca80c702de 0x49406181b7001e)) (q (w 0x432061c047004e 0x31e26e89e5092a 0x27240c580bf0091 0x46409f816f0652) (w 0x841a1887d1272 0x86061802708d6 0x1be3cc8ad300dd 0x1bc09f89890629))) (q (q (w 0x9c0618021001e 0x8403280ae8043 0x1be26e885a804f 0x23c6bb80c10151) (w 0x1e94395810510b6 0x2a6417885d0036 0x1eba057c3d90661 0x9c3c280650152)) (q (w 0x8601087a30042 0x9e2e28c0d01c5 0x1c2a780d30722 0x224237882e8153) (w 0x2a2013c507004e 0x3c01086230c06 0x104312854f004e 0x9e0108573065a)))) (q (q (q (w 0x9c24a85071a65 0xa1c70440278ae6 0x10601385730a0a 0x96c704846f13f1) (w 0x3a044c5070a0a 0x9c15880890082 0x21418e40278ae6 0x10646e340418eea)) (q (w 0x102042c34106fa 0x1063c687370fc6 0x263a044c1d31af1 0x2543c786e301de) (w 0x93a054c0df1bae 0x9ec2d183cd0472 0x25468881070812 0x2c54044837d0152))) (q (q (w 0x16840e340899382 0x41c204827b049e 0x2a9c3dc809504ca 0x226044834106fa) (w 0x3c5d683850a0d 0x1c0448eb10696 0x3c406b86e28113 0x3024056816f01d6)) (q (w 0x1dac114850509ae 0x9a2054c78f0e4e 0x3ac13684910a7e 0x217441785c50102) (w 0x2a4003854f0b66 0x30e003848b0112 0x1c24580890151 0x123405d82008153))))) (q (q (q (q (w 0x1c23580eb026a 0x10bc08180730086 0x5c4246808f0126 0xe0c283816f01d6) (w 0x97c1f080a9027e 0x644061861f0c06 0x8401380850916 0xacc1be4027800e)) (q (w 0x2140448041004e 0x21404481410042 0xb44c440278042 0x2172054c7270ed6) (w 0x1c8c0a9809b0aa6 0x126c24b80a915fa 0x3c05080410a0e 0x840428089004e))) (q (q (w 0x1ee40e487ee804f 0x27343cd40858f1a 0x21420c82550113 0x1e0c73d8086810b) (w 0x2241c189cd0e9a 0x9c04280410832 0x3c144807c804f 0xd044384087852e)) (q (w 0x371c04383808153 0x214043c34106fa 0x22a042c021004e 0x24c185408b860a) (w 0x3c036877c8187 0xd0c37584dd123a 0x184248406d8f06 0x3c440886fb097a)))) (q (q (q (w 0x273441780eb060e 0x3fc18e4061800e 0x1d344008061001e 0x1064044806d139a) (w 0x2140108027010e 0x20bc183821080c3 0x1cdc3f187ef0eea 0x21c04280610f1a)) (q (w 0x9e010860d004e 0x1864288c8b001d 0xbc202fc10f00bd 0xafc1cd812904f2) (w 0x141c606850507a6 0x1c9c3c984190f2a 0x1fd4090406d8f1e 0x10bc02482c70e7e))) (q (q (w 0x3a40678b6f0176 0x2174075801b011e 0xb8c003846b105e 0x1b4438810b00da) (w 0x11c2042c027008e 0x3dc16082c705ca 0x381c26c80510036 0x1f404d882f10ba)) (q (w 0x40c01e8087827e 0x21c036403d886e 0x10dc0508103007a 0xf60138085001e) (w 0x10644178197131d 0x136c37588010e9a 0x734044408580fa 0x1e5435b800f0026)))))) (q (q (q (q (q (w 0x122043c7930832 0x20bc4c781290086 0x102426d808f0126 0x20043a6841912b6) (w 0x7344f8846b18a2 0x126009808705c6 0x1f426b81cd0109 0x11c0438049001e)) (q (w 0xf601e8021004e 0x1c01e8837016d 0x2954030873e808f 0x5bc4b880eb06fa) (w 0x1c3f488370f1a 0x1cfc06080628093 0x20bc42e82790126 0x1fbc1a1891d09c2))) (q (q (w 0x4c2358737039a 0x1ad4047803e80c3 0x3c1cb8bc90d6e 0x1fa41e9804900c2) (w 0x1f9c39b87e3008e 0x9c010803d0f1a 0x9b40fd8db6807b 0xb641b5800d05da)) (q (w 0x20043a6837d054a 0x20406389710f06 0x782006c85d027e 0x12341b68adb0752) (w 0x5bc00780eb01e2 0x262424a84530112 0x1064016865712f2 0x1e3c393876b0452)))) (q (q (q (w 0x252a01fc0070c1a 0x101c08180bb0752 0xe44217816903c2 0x125456d8491091a) (w 0x136420c8383131e 0x15c4006813f006e 0x217400d80eb0042 0x922006c007105e)) (q (w 0x263c24b80f70206 0x3c0508437127a 0x217409f800d0036 0x9c010803f105e) (w 0xa243cd400d807a 0x11e20c89cd0a0a 0x3cc00d80b30f05 0x73409f882f10ba))) (q (q (w 0x7340ea40498026 0x3c375807d09ae 0x34023c0470092 0x1ca006c03d0042) (w 0x3ac14880e90706 0x3c42e882f0036 0x8401f813f03e2 0x11c006803d004e)) (q (w 0xf4020803d0042 0x9e17281d0801b 0x2e2c298854f01c9 0xf60c3818d0e7a) (w 0x6343a08d9b0e99 0x1cec3b5403f8312 0x11e00385ec8083 0x1e3400981cd0e65))))) (q (q (q (q (w 0x1c075828c8093 0x12f40e186ec80c3 0x3b40308063892a 0x124417830701e2) (w 0x51a024c013039a 0x11cc06181230cae 0x20dc026878f0e4e 0x3fc0b9816f105e)) (q (w 0x98a024c049001e 0x20c02380a90e4e 0x1c04180410092 0x173c2f186228083) (w 0x3ac031848d085e 0xb2c1ab4047800e 0x99c035867b04e2 0x8bc2d980330662))) (q (q (w 0x2041be818903f6 0x9e46eb84e7121e 0x189c1ac813f10ba 0x3c40238033800e) (w 0x20bc07f800f054a 0x10ec37140478082 0xdf416386c30242 0x1e3c5d68123130a)) (q (w 0x7e2024c2790e4e 0x123453c86bf019a 0x1b8c24a8aa11382 0x3fc07882bd001e) (w 0x1e34061804901d6 0x104023878f0e4e 0x15c40d24047800e 0x375c019820d0062)))) (q (q (q (w 0x19b4487822f0106 0x3ec42e804f0002 0x4fc273818901ea 0x60238041105e) (w 0x48c17880990289 0x195c061827904c6 0x1c9c3cc878d1aee 0x20c02380010f1e)) (q (w 0xec46e0837c8003 0x389c125885d12e2 0x600080830ed6 0xe645de83e50189) (w 0x1544c389d90726 0x4e45e3815d092e 0x1e0a018c0ff02ea 0x1c43be8d0f1b36))) (q (q (w 0x1fc4051880a8067 0x8ac6e981870372 0xce1028033054a 0xa841ab82c50cfd) (w 0x2604048808d017e 0x53c41783f111c6 0x92c7138155084e 0x8141ac877b0e46)) (q (w 0x189c1ce80010106 0x3b400080830066 0x1fc4053880a8067 0x9dc139833a8083) (w 0x22bc15688e2808f 0x389c3918155105e 0xdf401980ed0106 0x147428d85308093))))))) (q (q (q (q (q (q (w 0x9340c58041008e 0x3ec175808d040a 0x4fc0b788af02e2 0x14740f4833a8083) (w 0xd5c0a782210bea 0x19fc357842f0466 0xcbc0cc80d9049a 0xa6c17582e7011a)) (q (w 0x3d407d818b0532 0x5bc45788e302e2 0x1240208627027e 0x814000851506b2) (w 0xce1be803301da 0x30416b855505d1 0xca42e885cd0552 0x37041d8404181d6))) (q (q (w 0x20c019824b02aa 0x126063880a808f 0x18c0da82530a05 0xb5c020864b092a) (w 0x8242e683310a42 0xa94273850b045e 0x5bc07880fb121e 0x10ec01586248083)) (q (w 0xb42015c0eb00c6 0x12ac2528697015e 0x5e4015881706a2 0x1bec703805b0e3a) (w 0xfc02080c71002 0x3d44c481a501da 0x3c024816f01e2 0xcc0d2813f1312)))) (q (q (q (w 0x2b12015c001008e 0x1fc439e86f300b6 0x17dc1bd83568067 0x148416b867b0d56) (w 0x62410485cd0662 0xa94273850b045e 0x5bc07d80f5121e 0x3c40198075007f)) (q (w 0x26240b7800f01d6 0x11c0158627027e 0x428a808306b2 0xae16d81a501da) (w 0x6f40b9801f118d 0xac438403381f6 0x10602181348057 0x4015806d0f19))) (q (q (w 0xa9c14e81fe8087 0x11e0b982f30122 0x14c11682c500f1 0x3ec0b688f3176a) (w 0x1c9c4b8805381ea 0x402185710f26 0x601580830ed6 0x1c9c3c7802d0451)) (q (w 0x1b0a02dc02b0f1a 0x1b8c02d89670876 0xac041876b01e2 0x2f1a000c00106fa) (w 0xae047817100aa 0x10c00089ad02e5 0x1a41294001800e 0x2c415f404392f2))))) (q (q (q (q (w 0x16e144850480ab 0x1860cc8ded03d9 0x1232031c0070921 0x1c4d54069800e) (w 0x1b60038b6e80d7 0x2162039c0070961 0x1c0254075800e 0x1e600380ce8097)) (q (w 0x78203ec007158d 0x1c05a4085800e 0x21e10f837c800f 0xdf2044c2471031) (w 0x2c941be409184b2 0x26e137837c8133 0xdf2051cc1706f9 0x30541be40a7908e))) (q (q (w 0x2be681837c8153 0x89a058c2470529 0x24cc1be40b3848e 0x2de08f837c816b) (w 0xdf205dc0d506f9 0x401040c598be 0x188c54780728197 0x40419340cd8c4a)) (q (w 0x212c17980670312 0x13c14740678372 0x1c9c3c98bb51096 0x19c39e8de2819f) (w 0xb4c06782a5067e 0x9ec5dd808b10ae 0x1ee03d81cc80cf 0x125407c80cd00ad)))) (q (q (q (w 0x6e44c7897905e6 0x1ea43d18419054a 0x43c2872b0f4a 0x146c2e640cd85c6) (w 0xf432e40d38a42 0xfa440d80cf0d4e 0x17142e0851f046e 0x189c17180e50a9e)) (q (w 0x1fc201ec2d304f6 0x15c033851d1896 0x2eec0458857007a 0x334313860d05c6) (w 0x1ec2d081a0807b 0xb8c01e81d9052e 0xf606582cf0ae2 0x19e000800d0f09))) (q (q (w 0x403dce690f45 0x4006803d019b 0x33e000800c807b 0x1e8c032806f0f61) (w 0xcb401e406f8002 0x3560158376807b 0x1e8c3d58065007d 0x189c01e80010f52)) (q (w 0xfe0338001001a 0x19c01f800d00dd 0x67c402403f8002 0x333a033c7e9101e) (w 0x27ac598406f869a 0x10f42f1810902c6 0x16442e885cd08a2 0xf4c2bb85950b2e)))))) (q (q (q (q (q (w 0x1ec404b87aa81af 0xe4403140978f52 0xd4c01f40d9892a 0x1e141528156807f) (w 0x33c01e803f0002 0x3760c48374807f 0x37e2c9834f03d5 0xf417184bf00c1)) (q (w 0xd4c28a4061807e 0x38e01e80cb00c2 0x282c28184550be5 0x141c1d98a4c81cb) (w 0x1ac4072836f0846 0x1834142834d144e 0x1e3c393878d0196 0x1e5401f80010f0a))) (q (q (w 0x43c2803d0116 0xb32071c0e30f36 0x43c280e304f6 0x6842c88df881cb) (w 0x43c2803f01ca 0x140a072c78d01c6 0x107c182836f05fe 0x248442b8bbb0846)) (q (w 0x1e6c2c98d9104f6 0x1c9c01f878d01ca 0x1e1401e87950f1e 0x16a071c0e30002) (w 0x14dc0dd405b8832 0x18428a803f05be 0xb5201fc03d0196 0x88c06a84e50766)))) (q (q (q (w 0x38c4c78979137e 0x1ec43d587a50e56 0x401e803f0f46 0xb4c06f403d819e) (w 0x1865f881cc807f 0xf4000800d0ed9 0xe44031800e807b 0x380c6b080eb092a)) (q (w 0x3e04a8bad131e 0x3416780011bb1 0x36c10940cb8002 0x5bc075862305f6) (w 0x1ea424a802100ca 0x1eac28380010016 0x106400780010832 0x32c01e80010f46))) (q (q (w 0x332005c001001a 0x1e8c02d8001001a 0x2c0008021001a 0x2e4e687828003) (w 0x3613d814906e1 0x2007c0750e71 0x24416f4021863e 0x7bc5fa403d86ca)) (q (w 0x80c1998b5f00b7 0xd22032c001007a 0x1d64bc8405042e 0x204465288ed1729) (w 0x1d2065c77d101e 0x265c28f87830e9a 0x142c2138b2f0afa 0x384c40540759aee))))) (q (q (q (q (w 0xc3a03ac075019b 0x5c40b980bd02c6 0x9b4116807f0102 0x265c58f81af004a) (w 0x8428585511d22 0x2012c075019a 0xadc0004075866e 0x2f610c800080ff)) (q (w 0x2043c0870001 0xce400040cd8666 0x35619a8000819f 0x206dc021041d) (w 0x6cc00040df8302 0x3960c1800081c7 0x2073c1930001 0x26400040ef96be))) (q (q (w 0x3ce010830e8133 0x2051c0a30001 0x67400040a7814e 0x2be057800081ef) (w 0x207cc1cf0001 0x77400040b5816a 0x2e605c800081fb 0x2080c1f70001)) (q (w 0x5400041058ec2 0x41e1018000802b 0x202ec05d0001 0x2dc00041098416) (w 0x2ae0558000816f 0x201cc0390001 0x31400040bb8176 0x42e0ca8000818b)))) (q (q (q (w 0x8c2000c1cb0001 0x84029410d8042 0x1be010806e80a7 0x25da010c02101ad) (w 0x174206bc597045a 0x3d405f80c100e2 0x30606b80f2817f 0x205a06bc04f01e5)) (q (w 0x412087c80f1182 0x69411f41059146 0x45e4a688088223 0x6c2007c00f0d39) (w 0x35407180c500fe 0x1fe04c81850146 0x38c03f800500b5 0x2640c280a301aa))) (q (q (w 0x289436b407f80ea 0x31fc40540999c12 0x1e0a04cc5350132 0x39da08cc77b165e) (w 0x274076411d82f2 0x32a08fc185016e 0x7ec08f809d813a 0x1d40c2807f016e)) (q (w 0xb432b812e80ff 0x1e9439587a906a2 0x6205bcd770eda 0x263c24a849d00d6) (w 0x42c06a8bf702fe 0x6603f80870a2a 0xb44bc826b02dd 0x1d243c08ebf0056))))))))) (q (q (q (q (q (q (q (w 0x189c03380190ffa 0xb5c1b94019810e 0xcc13c81290116 0x1f9c3f687750222) (w 0x75c035c1a50f46 0xf4c0ac857d0b2e 0x21c00c81a50fd2 0x38fa00cc07503f6)) (q (w 0x42404d8369023a 0xf641f082c28137 0x18c1d0825f026e 0x125425280eb01ea) (w 0x21a42de82ef030e 0x35dc1c180170612 0x2e20c800a8197 0x32c08783d3101d))) (q (q (w 0x1ec06a82990016 0x1c217816b0136 0x10c02b805d018a 0x21c28a81fb00fe) (w 0xa2003c0750032 0x1c03a81fb010e 0x29a43bd40078032 0x185c47e85048033)) (q (w 0xc242c885b90b76 0x29a4404405d91f6 0x56410d801900ba 0xf404e862700ce) (w 0x28a00cc1fb010e 0x26201ec62d11ee 0x4741b4826d14ee 0x19401780250046)))) (q (q (q (w 0x61401e801901da 0x16c0664025800e 0xf400c810701de 0xd8200cc007030a) (w 0x2fc079822d045e 0x5bc0b880fb009e 0x64005809d012e 0x4ac0c2803d004a)) (q (w 0x2441b24019800e 0x263c24a8068804b 0x3ac01280cd02fe 0xb7c003812b02de) (w 0x6401c80130c76 0xcc41e882d0804b 0x15ec2de8051094a 0x35dc02e83090226))) (q (q (w 0xbc13f80d6805f 0x6e00d88fb01ea 0x7d42528e0704c1 0x6c3bd8bc1014a) (w 0xe0c313816f02e2 0x189c03380b71aee 0x25e4015826a8037 0x1d243c08ebf02de)) (q (w 0x189c03383830036 0x4ac1678019004a 0xaec4b44019800e 0x205a00dc16f018e) (w 0x10c02b801b018e 0x4ac16780190016 0x1ac0864019800e 0xd8c13c81d704fe))))) (q (q (q (q (w 0xcc44f87a30252 0x1dd43f481a507a6 0x29a00dc7e70fda 0x5c42988081035e) (w 0x4ac00d803d0a12 0x1c00c88290fce 0x25e407480ac800f 0x661c18419131e)) (q (w 0xea4042401b859e 0x12541b68adb00d2 0x183401b898f09b2 0x5bc075817108d6) (w 0xdfa012c3831c0e 0x6c0b7802501e2 0x10dc081802c8037 0x15c050898f03e2))) (q (q (w 0x18200dc2cf0036 0x6640f680e5052e 0x1c16785150036 0x96094810c8037) (w 0x25e409482f1057d 0x31444c782790186 0x27c41c1874d1022 0x2e00d82cf0016)) (q (w 0x1d1c09584d701cd 0x6e0f6842f09aa 0x1fbc014806f0509 0x4a408686a50036) (w 0x22c1e982790186 0x14543f481a50f46 0x1dd4003860d059e 0x1e00587370fc6)))) (q (q (q (w 0x2044628850b0049 0x302005c2791016 0xf4c534802b0252 0x15200dc04b002e) (w 0xf4c4bc8419093a 0xe0c6bb801b131e 0xf4c01580248037 0x12c00b801b022e)) (q (w 0x6e3138067002f 0x1c00d80170299 0xd540864017859e 0x1a941e9812904f2) (w 0x5c00dc7e70fd2 0x3e40074017859e 0x37c05580a900be 0x1c1678515002e))) (q (q (w 0x38c00080c4801f 0x5bc09580ce8003 0x2d200ac0eb002a 0x400a80790006) (w 0x4605780108007 0xe0828b990006 0x52c013815305f1 0x1f6c20c8657072e)) (q (w 0x561c18741100a 0x142c06682990041 0x41400880010706 0x2952008c2cf002a) (w 0x5400887d90032 0xe16780031732 0x288c606839b0015 0x2e0a6850b0832)))))) (q (q (q (q (q (w 0x2e00580190091 0x4a4074801f05e1 0x9e44bc8c0f057e 0x10644c783d3181a) (w 0xc00580150706 0x6c003800f059e 0x407b4003859e 0xb3c28a80ab00be)) (q (w 0x6003800f0006 0x2001c1190ef9 0x254070400186a6 0x344002806c800f) (w 0x35401c8165042a 0x7ec5778006800b 0x2c70580228017 0x127a005c0050002))) (q (q (w 0x2c340b788cf0266 0x15c3ae8b011a1a 0x140c4678af2801f 0x1ca008c4950476) (w 0x44311862503e6 0x1d74580800f11be 0x405e8283000e 0x1e005800503f6)) (q (w 0x23cc40281431015 0x140038003012a 0x1607e800103f6 0x1e0c40580350dad) (w 0x282c2f18aec800f 0x2e07688df0b26 0x3e0d1823d0361 0x7ec00280450001)))) (q (q (q (w 0x5cc0298170800b 0x1d200ac0950023 0x15c400a4005800a 0x1db200ac7a90e56) (w 0x19ac06d401786e2 0x201401f880a8037 0xa7418082ec803f 0xa742f481fc8043)) (q (w 0x11c05f80fb03fe 0x8940dc8559003a 0x1ebc3b687a50f56 0x14740ff401d8f52) (w 0x2fc07d827518f2 0x840b98bb50022 0x25400040218312 0x4671080108047))) (q (q (w 0x4012c3d500e9 0x7ec2308014804f 0x56013800100ea 0x5a00dc01b0c95) (w 0x543918777004a 0xb746f440158002 0xd9200bc1a70172 0xa4c1ad40259492)) (q (w 0x18d443c804d025a 0x1f9c38a8a4b1326 0x1cf43f8880b0de6 0x2c40be817b004a) (w 0x5c1b3836504da 0x12fc159801c804b 0x6241b88096803b 0x6a013c8c30a3a))))) (q (q (q (q (w 0x5241178027011a 0x37418284eb0042 0x25c13d8bbb10ae 0x6e165801d0372) (w 0xc2400f84bf1011 0x1ea413d8bbb10ae 0x6e012801b0e7a 0xb742e686230cf9)) (q (w 0xc0fd80cf0532 0x1c411d80170f06 0x1400080150036 0x4ac4b880008007) (w 0xdd439540038006 0xaf437640058312 0x34c0348495097a 0x3540078299042a))) (q (q (w 0x15c095801700ea 0x3c407f8e2102e2 0x3e000817301d6 0x3a00ac28b04a1) (w 0x6a4031400f8046 0x1db401c8001002f 0x1c8c0b9811b01d6 0x1df411d80010eee)) (q (w 0xcb40008095001e 0x2eb4000400f8006 0x7619680028037 0x1894031853d05bd) (w 0x5a00fc6fb097a 0x43d586e5097a 0x5613d8014802f 0x2a010c0190dd9)))) (q (q (q (w 0x5400b802112b2 0x268402b801f02e2 0x740b980eb01e2 0x2540008003001e) (w 0x2cc03a40038002 0x54401d817702ce 0x16408a8a2509ae 0x4ac3d787ab0dca)) (q (w 0x1024270821c8017 0xf4c3f18a25040e 0x6407687ed0052 0x5cc07d80f51c42) (w 0x1dc005800102e2 0x5c40b980f10566 0x3c00180950002 0x1dd2001c01d0002))) (q (q (w 0xc005c78313e2 0x3ac06c4003801e 0x10645d6898f1c06 0x5613d8666801f) (w 0x54007c00f0f45 0x5e00180010106 0x7604a80c90f45 0xc0008083002a)) (q (w 0xacc0004003802e 0x5c40958100802f 0x7e00080950006 0x1db400dc0f10035) (w 0x5e00f80170dca 0x5fc03e8aaf0d35 0x18ec2c080cd0532 0x20c14b80130c7a))))))) (q (q (q (q (w 0x5c00182df0072 0x8e0018296803f 0x27c5d7802112e1 0xe404180010046) (w 0x1bb200fc01f002e 0x7c00d86fb13e2 0x5c00f80830016 0x740078000802f)) (q (w 0x14006400f8002 0xd9c002c00f0002 0x9f41888504801b 0x340bc85c30112) (w 0x15cc009863d0b22 0xc00b8dfd0002 0x12001c0050072 0x1f9a006c0171bfa))) (q (q (w 0x15c40038011139a 0x340058573012a 0x20c0018001065a 0x27340444007800a) (w 0xc2b980771242 0x254002800701da 0x1cbc000c00d0002 0x163dd80008007)) (q (w 0xc43da8aa70011 0x1400180010832 0x20c00a879e800f 0x2543dc80070ee2) (w 0x261a980078002 0x2e0008e410f71 0x4a415f83310081 0x141432b801902de)))) (q (w 0x24c1e986b7131e 0x1ee420c800b011e 0x2ec3e280090f82 0x40028003000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h56 h59 h61 h64 h79 h92 h94 h95 h109 h112 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575694 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,(R u39 Z1959 39),Z2998⟩,⟨Z300,(R u56 Z1200 56),Z2203,Z3604⟩,⟨Z532,Z1395,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3943⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1731 98),Z2730,Z4048⟩⟩,⟨⟨(R u1 Z102 1),Z1065,(R u56 Z2027 56),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R (R Z352 u79 79) u103 103),Z1242,Z2231,Z3773⟩,⟨Z613,Z1452,(R u34 (R u18 Z2561 18) 34),Z3982⟩,⟨(R u82 Z906 82),Z1781,Z2787,Z4068⟩⟩,⟨⟨Z176,(R u82 Z1115 82),Z2093,(R u127 Z3260 127)⟩,⟨(R u1 Z421 1),Z1277,Z2269,Z3901⟩,⟨(R u45 Z637 45),Z1503,Z2632,Z4007⟩,⟨Z940,(R u98 Z1837 98),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u65 Z232 65),Z1168,(R u98 Z2154 98),Z3493⟩,⟨Z491,(R (R Z1337 u92 92) u94 94),(R u45 Z2335 45),Z3923⟩,⟨(R Z718 u94 94),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2681,Z4028⟩,⟨Z970,Z1905,(R (R Z2964 u123 123) u125 125),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3016⟩,⟨(R u39 (R u15 Z309 15) 39),Z1213,Z2214,Z3635⟩,⟨Z546,Z1401,Z2488,Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R Z2748 u125 125),Z4052⟩⟩,⟨⟨(R u65 Z117 65),Z1074,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3195⟩,⟨Z384,Z1254,Z2239,Z3823⟩,⟨(R Z617 u92 92),(R (R (R Z1470 u31 31) u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z3986⟩,⟨(R u82 Z912 82),Z1799,(R Z2801 u120 120),Z4073⟩⟩,⟨⟨(R Z191 u66 66),Z1135,(R Z2112 u109 109),Z3319⟩,⟨(R u65 Z437 65),Z1286,(R u45 Z2281 45),Z3907⟩,⟨(R (R Z667 u79 79) u109 109),Z1510,(R Z2644 u123 123),Z4013⟩,⟨Z950,(R u98 Z1841 98),Z2922,Z4098⟩⟩,⟨⟨(R u65 Z239 65),(R Z1180 u95 95),(R u98 Z2163 98),Z3500⟩,⟨(R Z510 u66 66),Z1349,Z2343,Z3927⟩,⟨(R Z722 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2694 u120 120),Z4033⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),Z2969,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,(R u39 Z2013 39),Z3087⟩,⟨(R u15 Z317 15),Z1225,(R Z2221 u123 123),Z3642⟩,⟨Z558,Z1406,Z2513,Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,Z2753,Z4058⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1083 18),(R u45 Z2065 45),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z401,Z1262,Z2243,Z3849⟩,⟨(R u15 Z621 15),(R (R Z1494 u94 94) u95 95),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3992⟩,⟨Z922,(R u34 Z1811 34),(R u127 Z2847 127),Z4078⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u34 Z2125 34),Z3327⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3913⟩,⟨Z681,Z1516,(R u56 Z2652 56),Z4018⟩,⟨Z960,(R u39 Z1855 39),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4102⟩⟩,⟨⟨Z283,Z1185,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3525⟩,⟨(R u15 Z518 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2374,Z3933⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),Z2700,Z4037⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z2981,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1058,(R u56 (R u39 Z2019 39) 56),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z332,Z1235,Z2226,Z3706⟩,⟨Z565,Z1413,Z2539,Z3958⟩,⟨(R u18 Z894 18),(R u39 Z1764 39),Z2762,Z4063⟩⟩,⟨⟨Z139,(R u82 Z1103 82),(R u45 Z2077 45),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z405,Z1268,Z2257,Z3895⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R Z1498 u94 94) u125 125),Z2623,(R Z4000 u112 112)⟩,⟨Z935,(R u98 Z1827 98),(R u56 Z2872 56),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),Z1159,(R u98 Z2145 98),Z3424⟩,⟨(R u65 Z452 65),(R Z1311 u154 154),(R u45 Z2330 45),Z3918⟩,⟨Z702,Z1606,Z2656,Z4023⟩,⟨Z964,(R u45 Z1872 45),Z2958,Z4118⟩⟩,⟨⟨Z293,Z1190,Z2197,Z3587⟩,⟨Z528,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2378 u109 109) u112 112),Z3938⟩,⟨Z815,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4043⟩,⟨(R Z1021 u92 92),(R u98 Z1944 98),Z2992,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u39 Z1962 39),Z3003⟩,⟨(R u15 Z302 15),(R u56 Z1202 56),Z2205,Z3613⟩,⟨Z536,Z1398,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3944⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1732 98),Z2733,Z4049⟩⟩,⟨⟨(R u1 Z103 1),Z1069,(R u56 Z2028 56),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z353,Z1247,Z2233,Z3774⟩,⟨(R Z614 u92 92),Z1453,(R u98 (R u82 Z2577 82) 98),Z3983⟩,⟨(R u82 Z907 82),Z1792,Z2788,(R Z4070 u112 112)⟩⟩,⟨⟨Z177,(R u82 Z1121 82),Z2094,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z423 1),Z1280,(R Z2270 u112 112),Z3902⟩,⟨Z650,Z1504,Z2636,Z4008⟩,⟨Z941,(R u98 Z1838 98),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),(R u98 Z2157 98),Z3495⟩,⟨Z497,Z1341,(R u45 Z2339 45),Z3924⟩,⟨Z719,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2682,Z4029⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z2965,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3017⟩,⟨(R u39 Z310 39),Z1214,(R Z2217 u123 123),Z3637⟩,⟨Z547,Z1402,Z2499,Z3948⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R Z2750 u125 125),Z4054⟩⟩,⟨⟨(R u65 Z118 65),Z1076,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3197⟩,⟨Z388,Z1256,Z2240,Z3842⟩,⟨Z618,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2594,Z3987⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),(R Z2802 u120 120),Z4074⟩⟩,⟨⟨Z194,(R (R Z1150 u31 31) u151 151),(R Z2115 u109 109),Z3321⟩,⟨(R u65 Z440 65),Z1288,(R u45 Z2283 45),(R Z3909 u112 112)⟩,⟨(R (R Z668 u79 79) u109 109),Z1512,(R Z2645 u123 123),Z4014⟩,⟨Z951,Z1850,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4099⟩⟩,⟨⟨Z244,(R Z1181 u95 95),Z2170,Z3517⟩,⟨Z512,Z1355,Z2344,Z3929⟩,⟨(R Z723 u94 94),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2695 u120 120),Z4034⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z2972,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1052,(R u56 (R u39 Z2014 39) 56),Z3091⟩,⟨(R u39 (R u15 Z318 15) 39),(R Z1230 u120 120),(R Z2222 u123 123),Z3644⟩,⟨(R Z559 u79 79),Z1407,Z2525,Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1751 39),(R u56 Z2755 56),Z4059⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1087 18),Z2067,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z402,Z1264,Z2247,Z3854⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3995⟩,⟨Z924,(R u34 Z1813 34),(R u127 Z2850 127),Z4081⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3328⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3915⟩,⟨(R (R Z694 u16 16) u142 142),Z1521,(R u56 Z2653 56),Z4019⟩,⟨Z961,(R u45 (R u39 Z1866 39) 45),Z2946,(R Z4115 u112 112)⟩⟩,⟨⟨Z287,(R u56 Z1186 56),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3559⟩,⟨(R u15 Z519 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2375,Z3934⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1669 1) 34),Z2706,Z4039⟩,⟨(R u82 Z1008 82),(R u98 Z1938 98),Z2989,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1059,(R u39 Z2020 39),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R (R Z348 u79 79) u103 103),Z1236,Z2228,Z3726⟩,⟨Z575,Z1414,(R u34 (R u18 Z2551 18) 34),Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1765 39),(R u56 Z2767 56),Z4064⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1108 82),Z2080,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z406,Z1271,Z2258,Z3896⟩,⟨(R u15 Z632 15),(R (R Z1499 u95 95) u125 125),Z2624,Z4004⟩,⟨Z936,(R u98 Z1828 98),(R u56 Z2875 56),Z4089⟩⟩,⟨⟨(R u65 Z226 65),Z1161,(R u98 Z2148 98),Z3488⟩,⟨Z459,(R u82 Z1322 82),(R u45 Z2331 45),Z3920⟩,⟨Z704,Z1617,(R u56 Z2664 56),(R Z4025 u112 112)⟩,⟨Z965,Z1888,(R (R Z2959 u123 123) u125 125),Z4119⟩⟩,⟨⟨(R Z294 u66 66),(R u56 Z1191 56),Z2198,Z3598⟩,⟨(R u15 Z529 15),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2379 u109 109) u112 112),Z3939⟩,⟨Z817,(R u98 (R u65 Z1695 65) 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4044⟩,⟨Z1023,(R u98 Z1948 98),Z2994,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u39 Z1971 39),Z3004⟩,⟨(R u15 Z305 15),Z1210,Z2207,Z3632⟩,⟨Z541,Z1399,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3945⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1735 98),Z2739,Z4050⟩⟩,⟨⟨(R u1 Z104 1),Z1070,(R u56 Z2030 56),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R (R Z378 u16 16) u136 136),Z1248,Z2235,Z3800⟩,⟨(R Z615 u92 92),Z1455,(R u98 (R u82 Z2583 82) 98),Z3984⟩,⟨(R u82 Z909 82),(R Z1794 u103 103),Z2789,Z4071⟩⟩,⟨⟨Z184,(R Z1126 u94 94),Z2106,Z3317⟩,⟨(R u1 Z424 1),Z1282,(R Z2271 u112 112),Z3903⟩,⟨Z652,Z1507,(R Z2641 u123 123),Z4011⟩,⟨Z948,(R u98 Z1839 98),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u65 Z237 65),(R Z1177 u95 95),(R u98 Z2158 98),Z3496⟩,⟨Z498,Z1343,Z2341,Z3925⟩,⟨(R Z720 u94 94),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2683,Z4031⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),Z2966,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4159,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3071⟩,⟨(R u15 Z314 15),Z1216,(R Z2219 u123 123),Z3639⟩,⟨Z548,Z1403,Z2511,Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R Z2751 u125 125),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1077 18),(R (R (R Z2062 u103 103) u112 112) u120 120),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z396,Z1259,Z2241,Z3847⟩,⟨(R u15 Z619 15),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2597,Z3988⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),(R Z2805 u120 120),Z4076⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2119 34),Z3324⟩,⟨(R u65 Z441 65),(R u18 Z1290 18),(R u45 Z2285 45),Z3911⟩,⟨(R (R Z670 u79 79) u109 109),Z1513,(R Z2646 u123 123),Z4015⟩,⟨Z952,Z1852,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4100⟩⟩,⟨⟨Z275,Z1182,Z2174,Z3521⟩,⟨(R u15 Z513 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2345,(R Z3931 u112 112)⟩,⟨(R u15 Z735 15),(R u34 (R u1 Z1663 1) 34),(R Z2696 u120 120),Z4035⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z2977,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4166,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1053,(R u39 Z2016 39),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1231 u120 120),Z2223,Z3651⟩,⟨(R Z560 u79 79),Z1411,Z2537,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1752 39),(R u56 Z2756 56),Z4060⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1089 18),(R u45 Z2070 45),Z3220⟩,⟨Z403,Z1265,Z2252,Z3866⟩,⟨(R u45 Z628 45),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3996⟩,⟨Z926,(R u34 Z1814 34),(R (R Z2855 u103 103) u120 120),Z4082⟩⟩,⟨⟨(R u1 Z212 1),Z1156,(R u34 Z2131 34),Z3359⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3916⟩,⟨Z698,Z1525,(R u56 Z2654 56),Z4020⟩,⟨Z962,(R u45 (R u39 Z1867 39) 45),Z2947,Z4116⟩⟩,⟨⟨Z288,Z1187,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3560⟩,⟨(R u15 Z524 15),Z1381,(R (R Z2376 u109 109) u112 112),Z3935⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 (R u65 Z1689 65) 98),Z2710,(R Z4041 u112 112)⟩,⟨(R u82 Z1009 82),(R u98 Z1942 98),Z2990,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1063,(R u56 (R u39 Z2021 39) 56),Z3111⟩,⟨(R (R Z350 u79 79) u103 103),Z1239,Z2229,Z3756⟩,⟨Z593,Z1415,(R u34 (R u18 Z2557 18) 34),Z3960⟩,⟨(R u82 Z901 82),Z1770,(R u56 Z2768 56),Z4065⟩⟩,⟨⟨Z172,(R u82 Z1109 82),(R u45 Z2083 45),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z417 1),Z1273,Z2259,Z3899⟩,⟨(R u45 (R u15 Z633 15) 45),Z1501,Z2626,Z4005⟩,⟨Z937,(R u98 Z1829 98),(R u56 Z2878 56),Z4090⟩⟩,⟨⟨(R u65 Z227 65),Z1162,(R u98 Z2151 98),Z3489⟩,⟨Z469,(R u82 Z1323 82),(R u45 Z2332 45),Z3921⟩,⟨Z708,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u56 Z2665 56),Z4026⟩,⟨Z966,(R (R Z1900 u103 103) u109 109),(R (R Z2960 u123 123) u125 125),Z4121⟩⟩,⟨⟨(R Z296 u66 66),(R u56 Z1192 56),Z2200,Z3602⟩,⟨(R u15 Z530 15),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112),Z3941⟩,⟨Z820,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4045⟩,⟨Z1025,(R u98 Z1950 98),Z2995,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3015⟩,⟨(R u15 Z308 15),Z1211,Z2209,Z3633⟩,⟨Z542,Z1400,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3946⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R Z2747 u125 125),Z4051⟩⟩,⟨⟨(R u65 Z115 65),Z1072,(R u56 Z2031 56),Z3177⟩,⟨Z380,Z1251,Z2236,Z3813⟩,⟨(R Z616 u92 92),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),Z3985⟩,⟨(R u82 Z910 82),(R Z1795 u103 103),Z2799,Z4072⟩⟩,⟨⟨(R Z190 u66 66),Z1129,(R Z2111 u109 109),Z3318⟩,⟨(R u1 Z426 1),Z1285,(R Z2275 u112 112),Z3905⟩,⟨(R (R Z666 u79 79) u109 109),Z1509,(R Z2642 u123 123),Z4012⟩,⟨Z949,(R u98 Z1840 98),Z2912,Z4097⟩⟩,⟨⟨(R u65 Z238 65),(R Z1179 u95 95),(R u98 Z2160 98),Z3498⟩,⟨(R Z509 u66 66),Z1344,Z2342,Z3926⟩,⟨(R Z721 u94 94),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2693,Z4032⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z2968,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4160,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1048,Z2011,Z3085⟩,⟨(R u39 (R u15 Z315 15) 39),Z1222,(R Z2220 u123 123),Z3641⟩,⟨Z554,Z1404,Z2512,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R Z1745 u66 66) 98),(R Z2752 u125 125),Z4057⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1081 18),Z2064,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z400,Z1260,Z2242,Z3848⟩,⟨(R u15 Z620 15),Z1490,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3990⟩,⟨Z917,(R u34 Z1810 34),(R u127 Z2843 127),Z4077⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2122 34),Z3325⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3912⟩,⟨Z671,Z1515,Z2647,Z4016⟩,⟨Z953,(R u45 (R u39 Z1854 39) 45),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4101⟩⟩,⟨⟨Z281,Z1184,Z2179,Z3524⟩,⟨(R u15 Z517 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2348,Z3932⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),(R Z2699 u120 120),Z4036⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z2978,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4167,Z88,Z88⟩,Z1057,(R u56 (R u39 Z2017 39) 56),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z329,(R Z1234 u120 120),Z2224,Z3697⟩,⟨(R Z564 u79 79),Z1412,Z2538,Z3956⟩,⟨(R u18 Z887 18),(R u39 Z1763 39),(R u56 Z2757 56),Z4062⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1094 18),(R u45 Z2076 45),(R (R Z3224 u125 125) u128 128)⟩,⟨Z404,Z1267,Z2253,Z3868⟩,⟨(R u15 Z630 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2621,(R Z3999 u112 112)⟩,⟨Z934,(R u98 Z1826 98),(R u56 Z2871 56),(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z213 1),Z1158,(R u34 Z2134 34),Z3422⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),Z2329,Z3917⟩,⟨Z701,Z1526,Z2655,Z4021⟩,⟨Z963,(R u39 Z1868 39),Z2948,Z4117⟩⟩,⟨⟨Z289,(R u56 Z1189 56),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3561⟩,⟨(R u15 Z525 15),(R (R Z1388 u92 92) u95 95),(R (R Z2377 u109 109) u112 112),Z3937⟩,⟨Z814,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4042⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),Z2991,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1064,(R u56 Z2025 56),(R (R Z3118 u123 123) u128 128)⟩,⟨(R (R Z351 u79 79) u103 103),Z1241,Z2230,Z3765⟩,⟨(R Z612 u92 92),Z1447,(R u34 (R u18 Z2560 18) 34),Z3981⟩,⟨(R u82 Z902 82),Z1780,Z2778,Z4066⟩⟩,⟨⟨Z175,(R u82 Z1114 82),Z2088,(R (R Z3229 u94 94) u128 128)⟩,⟨(R u1 Z420 1),Z1274,Z2265,Z3900⟩,⟨(R u45 (R u15 Z634 15) 45),Z1502,Z2630,Z4006⟩,⟨Z938,(R u98 Z1836 98),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4091⟩⟩,⟨⟨(R u65 Z231 65),Z1167,(R u98 Z2152 98),Z3491⟩,⟨Z486,(R u82 Z1334 82),(R u45 Z2333 45),Z3922⟩,⟨Z710,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2671,Z4027⟩,⟨Z967,(R (R Z1904 u103 103) u109 109),(R (R Z2961 u123 123) u125 125),Z4122⟩⟩,⟨⟨(R Z298 u66 66),(R u56 Z1197 56),Z2201,Z3603⟩,⟨(R u15 Z531 15),(R (R Z1393 u95 95) u123 123),Z2446,Z3942⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1730 98),Z2727,Z4047⟩,⟨Z1027,Z1955,Z2997,Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
