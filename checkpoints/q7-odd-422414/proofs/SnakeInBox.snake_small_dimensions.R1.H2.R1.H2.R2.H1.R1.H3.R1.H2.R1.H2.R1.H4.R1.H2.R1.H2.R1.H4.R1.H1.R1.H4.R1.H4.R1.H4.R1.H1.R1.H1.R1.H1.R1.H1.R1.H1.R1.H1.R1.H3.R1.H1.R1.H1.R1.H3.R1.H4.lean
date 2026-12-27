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
private def s2575824 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4362477613) (lf 14564270233) (lf 10469810204)) (node (lf 1204243) (lf 35737953558581) (lf 7047274569) (lf 12885729344)) (node (lf 121506840682651) (lf 35738222010417) (lf 66528306159669) (lf 121506840682651)) (node (lf 11879653543) (lf 7315628109) (lf 3162411) (lf 11879653543))) (node (node (lf 2617434119) (lf 63225878470707) (lf 68725718556701) (lf 1597603)) (node (lf 954862087250813074) (lf 106115288719529) (lf 59380809154602) (lf 16643981379)) (node (lf 106113677861009) (lf 1663171) (lf 9298276040562678857908) (lf 106113677861009)) (node (lf 58827026554891) (lf 1712209) (lf 3342697) (lf 58827026554891))) (node (node (lf 1138699) (lf 8929061900174174208146) (lf 1859683) (lf 11677491246)) (node (lf 48929945346069) (lf 9150449853405299277976) (lf 139104127639725) (lf 136354877866086)) (node (lf 1417385) (lf 6912794631) (lf 68727329366109) (lf 1417385)) (node (lf 4094009387) (lf 1089987672217763986) (lf 13087408144) (lf 4094009387))) (node (node (lf 1171471) (lf 31339772796951) (lf 1892455) (lf 128655075131446)) (node (lf 237595) (lf 102816283967642) (lf 64329148424243) (lf 237595)) (node (lf 88859811120682653817520134) (lf 14564335817) (lf 3260675) (lf 88859811120682653817520134)) (node (lf 26391433527310) (lf 14497235142) (lf 13087473688) (lf 26391433527310)))) (node (node (node (lf 1597575) (lf 106114751783085) (lf 16711885001) (lf 133051376877596)) (node (lf 5570224147) (lf 66524816023607) (lf 8121032745) (lf 133053792796736)) (node (lf 990879889489035404) (lf 4362534960) (lf 68727597867061) (lf 990879889489035404)) (node (lf 11879653513) (lf 15906513101) (lf 3309875) (lf 11879653513))) (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 16980353229) (lf 15436374118)) (node (lf 1677910023) (lf 106115288703129) (lf 130307900334251) (lf 15435874405)) (node (lf 864779649611399312) (lf 1646787) (lf 66527500640313) (lf 864779649611399312)) (node (lf 102816082665643) (lf 5436448785) (lf 3342709) (lf 102816082665643))) (node (node (lf 2885902347) (lf 7852171315) (lf 106994141370980030466244642) (lf 126455514972206)) (node (lf 396347555212083208) (lf 33539064422427) (lf 1925295) (lf 138554169589866)) (node (lf 1876141) (lf 15503777927) (lf 68727262249020) (lf 1876141)) (node (lf 7315365933) (lf 7852466261) (lf 128652524994576) (lf 7315365933))) (node (node (lf 3154239499) (lf 30790016876566) (lf 57181517660198) (lf 105565599039546)) (node (lf 221203) (lf 68723839311931) (lf 63228495937586) (lf 221203)) (node (lf 127005875314855) (lf 14564270217) (lf 3350935) (lf 127005875314855)) (node (lf 11879702699) (lf 14497136790) (lf 128653061865496) (lf 11879702699)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 6174687306) (lf 11678277678)) (node (lf 10403111059) (lf 66524816023605) (lf 136904835670185) (lf 1597541)) (node (lf 180238) (lf 12953518240) (lf 136905641320661) (lf 180238)) (node (lf 15637749897) (lf 15906480269) (lf 3293509) (lf 15637749897))) (node (node (lf 13356032135) (lf 102816485367955) (lf 14832836817) (lf 16241680498)) (node (lf 10256632912558071889926) (lf 136902151184553) (lf 8389501035) (lf 16241279077)) (node (lf 811043) (lf 1745097) (lf 66527433523256) (lf 811043)) (node (lf 102816082649227) (lf 114912656949392) (lf 83572547584016) (lf 102816082649227))) (node (node (lf 10403045515) (lf 7852236853) (lf 827491) (lf 138550143057966)) (node (lf 6789122479188201341064) (lf 32989308600346) (lf 7315726385) (lf 6789122479188201341064)) (node (lf 30239724216359) (lf 5973286983) (lf 16980541676) (lf 30239724216359)) (node (lf 11879686285) (lf 16443416787) (lf 85772107743256) (lf 11879686285))) (node (node (lf 385039) (lf 101717107859607) (lf 15638257863) (lf 15369453626)) (node (lf 3959644179) (lf 35738221977629) (lf 133605898215603) (lf 3959644179)) (node (lf 6715398561535624495238) (lf 876619) (lf 3227941) (lf 6715398561535624495238)) (node (lf 1450033) (lf 66526426767385) (lf 10469269532) (lf 1450033)))) (node (node (node (lf 1006706695) (lf 32439284441139) (lf 1810525) (lf 12483584058)) (node (lf 14161240211) (lf 66524816023577) (lf 1925227) (lf 15704342595)) (node (lf 10805813401) (lf 614467) (lf 139104933028053) (lf 10805813401)) (node (lf 58827026571307) (lf 5369315398) (lf 3318163) (lf 58827026571307))) (node (node (lf 92919001325703) (lf 133602945163411) (lf 14765719712) (lf 16912769148)) (node (lf 12282159251) (lf 9150449853405433594024) (lf 8389501005) (lf 16912449637)) (node (lf 1859747) (lf 1876181) (lf 136905573990584) (lf 1859747)) (node (lf 8633913990596238000266) (lf 12470512450370236071954) (lf 95667175669776) (lf 8633913990596238000266))) (node (node (lf 86321394720907) (lf 12416622741) (lf 1876195) (lf 13087719478)) (node (lf 7969822190145161576584) (lf 12550815914) (lf 7248412720) (lf 7969822190145161576584)) (node (lf 56628540203047) (lf 14027399367) (lf 3162371) (lf 56628540203047)) (node (lf 1433647) (lf 16443482325) (lf 100065759117336) (lf 1433647))) (node (node (lf 360314359609671688) (lf 101167352135830) (lf 127008828350631) (lf 136351925076026)) (node (lf 85772310036618) (lf 68723570810909) (lf 133605831098546) (lf 85772310036618)) (node (lf 3825541159) (lf 5436448843) (lf 3162407) (lf 3825541159)) (node (lf 3288719401) (lf 1777865) (lf 102265050841116) (lf 3288719401))))) (node (node (node (node (lf 1138823) (lf 4362477609) (lf 16711884953) (lf 15369207836)) (node (lf 1812111379) (lf 66524279136309) (lf 7047274537) (lf 15369502784)) (node (lf 720662262378037388) (lf 35738154893360) (lf 68727329415253) (lf 720662262378037388)) (node (lf 12416524455) (lf 14027432139) (lf 3244331) (lf 12416524455))) (node (node (lf 4764917767) (lf 63225610002451) (lf 68725718491165) (lf 1876003)) (node (lf 954862087519248530) (lf 106115288719513) (lf 58830449360938) (lf 16644595832)) (node (lf 10805780625) (lf 1728707) (lf 2039929) (lf 10805780625)) (node (lf 90067113590792198824411146) (lf 663629) (lf 3244397) (lf 90067113590792198824411146))) (node (node (lf 1812062219) (lf 1482805) (lf 63229100089443) (lf 13087653934)) (node (lf 48929945346057) (lf 1531963) (lf 139104127393965) (lf 138553901154406)) (node (lf 1482921) (lf 12027736542807803314182) (lf 68727329366077) (lf 1482921)) (node (lf 7315234859) (lf 1744981) (lf 9664503824) (lf 7315234859))) (node (node (lf 3154255887) (lf 31339772698647) (lf 57731273482279) (lf 133053121708086)) (node (lf 1946378259) (lf 35738222026805) (lf 63779392733266) (lf 1946378259)) (node (lf 100617059377319) (lf 15638077641) (lf 3285391) (lf 100617059377319)) (node (lf 26391433494542) (lf 118761350283414) (lf 10201374744) (lf 26391433494542)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 14564270233) (lf 136349911810076)) (node (lf 3422773267) (lf 66524279136297) (lf 108807751456828358694338600) (lf 136352327729216)) (node (lf 1812127759) (lf 106115288670369) (lf 112434528969722038816768052) (lf 1812127759)) (node (lf 15637815465) (lf 14027432077) (lf 3326269) (lf 15637815465))) (node (node (lf 13355835527) (lf 102816619602099) (lf 14832738461) (lf 15704342563)) (node (lf 3691192343) (lf 136902151184565) (lf 15772442795) (lf 15436914790)) (node (lf 319523) (lf 1679555) (lf 66528238960728) (lf 319523)) (node (lf 96218878664843) (lf 5436416017) (lf 3252619) (lf 96218878664843))) (node (node (lf 5033517067) (lf 4094107701) (lf 8634112179769926238370) (lf 128654538260526)) (node (lf 101715631349911) (lf 32439015923739) (lf 1892527) (lf 136355683172466)) (node (lf 1876149) (lf 1035937878814244998) (lf 68727262117948) (lf 1876149)) (node (lf 11879686315) (lf 7852499029) (lf 133050571571216) (lf 11879686315))) (node (node (lf 122891) (lf 30239925518358) (lf 57181517430822) (lf 12482797626)) (node (lf 3959644171) (lf 68723570860085) (lf 134706483716307) (lf 3959644171)) (node (lf 100617059360903) (lf 15638012041) (lf 3211543) (lf 100617059360903)) (node (lf 11745452199) (lf 14094483606) (lf 133051108442136) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 6174687258) (lf 12214255651)) (node (lf 12013723795) (lf 66524279119897) (lf 1117020816129425608) (lf 1876163)) (node (lf 1745010702) (lf 12953452704) (lf 136905641320629) (lf 1745010702)) (node (lf 8560118009301034123400) (lf 5436432455) (lf 3342661) (lf 8560118009301034123400))) (node (node (lf 7305658333200028598407) (lf 133603213615283) (lf 14832836769) (lf 16643981347)) (node (lf 10268893331) (lf 136902151184537) (lf 7315742797) (lf 16242221170)) (node (lf 1368227) (lf 1876169) (lf 136904835801273) (lf 1368227)) (node (lf 129205167055019) (lf 1728595) (lf 85771570872336) (lf 129205167055019))) (node (node (lf 11476787339) (lf 12416622771) (lf 860261) (lf 102266795671606)) (node (lf 7969714099905612644488) (lf 32438948806682) (lf 7047094321) (lf 7969714099905612644488)) (node (lf 56628003282983) (lf 7047028807) (lf 16980541660) (lf 56628003282983)) (node (lf 15906250925) (lf 14832836821) (lf 10200834072) (lf 15906250925))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 15638257831) (lf 126456320278586)) (node (lf 3959644171) (lf 68723839311925) (lf 134156727894226) (lf 3959644171)) (node (lf 8486285992611741450374) (lf 614411) (lf 3260709) (lf 8486285992611741450374)) (node (lf 35737416622125) (lf 1777877) (lf 10940022812) (lf 35737416622125)))) (node (node (node (lf 1543626759) (lf 63225610018867) (lf 8389369941) (lf 12885426211)) (node (lf 14161436819) (lf 66524279021593) (lf 59930564976683) (lf 15705071722)) (node (lf 106113677893777) (lf 680003) (lf 139104933028021) (lf 106113677893777)) (node (lf 58827831877675) (lf 5369315342) (lf 3162467) (lf 58827831877675))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 14765654176) (lf 100067235512366)) (node (lf 12282159239) (lf 9150449853405433594008) (lf 8389500973) (lf 16913309820)) (node (lf 368681) (lf 1026937276964864194) (lf 136904768684216) (lf 368681)) (node (lf 8633913991695749628042) (lf 16309199059) (lf 100065222246416) (lf 8633913991695749628042))) (node (node (lf 95118293082253) (lf 16443187381) (lf 1908965) (lf 12214640694)) (node (lf 1269787) (lf 12550815898) (lf 6979977264) (lf 1269787)) (node (lf 56628003266567) (lf 14564270279) (lf 3187075) (lf 56628003266567)) (node (lf 26941189349391) (lf 14832803989) (lf 102264782405656) (lf 26941189349391))) (node (node (lf 6493974569610265067656) (lf 101167352037526) (lf 1044962122311188646) (lf 138550948364346)) (node (lf 102264984453258) (lf 68723570745373) (lf 2007157) (lf 102264984453258)) (node (lf 3825606697) (lf 6241755211) (lf 3211559) (lf 3825606697)) (node (lf 35737416622097) (lf 2040025) (lf 105563585773596) (lf 35737416622097))))) (node (node (node (node (lf 1204359) (lf 3288670225) (lf 16711885013) (lf 126454307012636)) (node (lf 1812127763) (lf 35737953558569) (lf 66527500754985) (lf 126456722931776)) (node (lf 990879889489084556) (lf 4362567736) (lf 68727329415221) (lf 990879889489084556)) (node (lf 15637749927) (lf 14832738507) (lf 3309867) (lf 15637749927))) (node (node (lf 4765048839) (lf 63225878437907) (lf 16980353237) (lf 1876131)) (node (lf 1237015) (lf 136902151184567) (lf 15906726115) (lf 16912449603)) (node (lf 12953329817) (lf 1859779) (lf 66528306077785) (lf 12953329817)) (node (lf 90068884478223274941366282) (lf 663625) (lf 3285391) (lf 90068884478223274941366282))) (node (node (lf 2885804043) (lf 3825639475) (lf 106993846205060452603936802) (lf 11677769774)) (node (lf 48932092846103) (lf 33539064487979) (lf 1067481769849749676) (lf 133056611369066)) (node (lf 1876137) (lf 15503794375) (lf 68726792364093) (lf 1876137)) (node (lf 4094042157) (lf 6241820755) (lf 15369109520) (lf 4094042157))) (node (node (lf 139279) (lf 30790016974886) (lf 57731273252903) (lf 136351656640566)) (node (lf 3959660571) (lf 35738222026797) (lf 63779392733234) (lf 3959660571)) (node (lf 96218610196615) (lf 14027399305) (lf 3293443) (lf 96218610196615)) (node (lf 25841342136334) (lf 14497235094) (lf 15369175064) (lf 25841342136334)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 16711884953) (lf 138548935098396)) (node (lf 10403094675) (lf 66524279136281) (lf 136904835915977) (lf 138551351017536)) (node (lf 213014) (lf 106115221553312) (lf 112434676557187076642734132) (lf 213014)) (node (lf 12416524425) (lf 15906611405) (lf 3350935) (lf 12416524425))) (node (node (lf 11208417415) (lf 100617462112403) (lf 16980353181) (lf 15704809578)) (node (lf 3691175955) (lf 136901614280857) (lf 1062978719843958954) (lf 15704342629)) (node (lf 352291) (lf 1745091) (lf 66528238960696) (lf 352291)) (node (lf 102815948431499) (lf 14027432081) (lf 3187075) (lf 102815948431499))) (node (node (lf 10403029131) (lf 7852204085) (lf 8929260084949279064226) (lf 133052584837166)) (node (lf 101715094462601) (lf 32989308665898) (lf 15705358510) (lf 138554706460786)) (node (lf 1026919682631073954) (lf 1646665) (lf 68726725247036) (lf 1026919682631073954)) (node (lf 11611234445) (lf 14564368595) (lf 136349106503696) (lf 11611234445))) (node (node (lf 3154239495) (lf 101717107957927) (lf 56631426072614) (lf 13087752250)) (node (lf 221195) (lf 68723570860077) (lf 134706483716275) (lf 221195)) (node (lf 127005875364007) (lf 1663051) (lf 3178789) (lf 127005875364007)) (node (lf 11745452175) (lf 1777753) (lf 136349643374616) (lf 11745452175)))) (node (node (node (lf 873787397950750854) (lf 797232803100295312) (lf 6174621722) (lf 12215148598)) (node (lf 14161207443) (lf 35737953443865) (lf 1049465172316979368) (lf 15435874371)) (node (lf 88521223381137) (lf 106115221553312) (lf 139104664576213) (lf 88521223381137)) (node (lf 1400875) (lf 5436399631) (lf 3342663) (lf 1400875))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 14564335777) (lf 16644333688)) (node (lf 10268893319) (lf 136901614182553) (lf 7315742765) (lf 16643981413)) (node (lf 1400995) (lf 1745101) (lf 136905574121688) (lf 1400995)) (node (lf 129205167022219) (lf 7718215763) (lf 9663963152) (lf 129205167022219))) (node (node (lf 11476885643) (lf 12148170901) (lf 893029) (lf 105565330604086)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 7248609360) (lf 7969822190145161576596)) (node (lf 56628540153895) (lf 5973352521) (lf 16980476124) (lf 56628540153895)) (node (lf 15906218125) (lf 16443449557) (lf 10939990040) (lf 15906218125))) (node (node (lf 79174434898054) (lf 828762948696850582) (lf 15504007367) (lf 128655343566906)) (node (lf 102814874558611) (lf 68723839311917) (lf 134156727894194) (lf 102814874558611)) (node (lf 8486322021408760414342) (lf 112163810721930) (lf 3309861) (lf 8486322021408760414342)) (node (lf 26941189365777) (lf 16711885013) (lf 95667980976156) (lf 26941189365777)))) (node (node (node (lf 2617368583) (lf 63225878454323) (lf 8389369933) (lf 12886237248)) (node (lf 99516339658901) (lf 106115288719541) (lf 59380809351242) (lf 16241279043)) (node (lf 10805813393) (lf 811075) (lf 9150688575524852891828) (lf 10805813393)) (node (lf 32438747488267) (lf 5369282574) (lf 3309923) (lf 32438747488267))) (node (node (lf 110511187435657) (lf 6863008549520194945170) (lf 14497218720) (lf 102266258800686)) (node (lf 819738705199775878) (lf 9150418326558640242840) (lf 110016824868412175078228012) (lf 128658296356966)) (node (lf 10773348927599370633250) (lf 1630279) (lf 1121530463204868280) (lf 10773348927599370633250)) (node (lf 1417261) (lf 14295916691) (lf 102264245534736) (lf 1417261))) (node (node (lf 112711552966797) (lf 16443154581) (lf 1941733) (lf 15369420854)) (node (lf 1946378251) (lf 12550750362) (lf 1990771) (lf 1946378251)) (node (lf 88858040197222780681601030) (lf 15638012103) (lf 3195139) (lf 88858040197222780681601030)) (node (lf 26941189316623) (lf 16443416725) (lf 105563317338136) (lf 26941189316623))) (node (node (lf 7674638247921714299016) (lf 100617260679318) (lf 1908841) (lf 12885450816)) (node (lf 51131384569883) (lf 95507501207548606221221916) (lf 68727597867123) (lf 51131384569883)) (node (lf 3288670217) (lf 6241787981) (lf 3309863) (lf 3288670217)) (node (lf 4362477615) (lf 1777817) (lf 10469531676) (lf 4362477615))))) (node (node (node (node (lf 1335431) (lf 4362477585) (lf 14564368537) (lf 128653330300956)) (node (lf 3422740499) (lf 35737953558553) (lf 8121032777) (lf 128655746220096)) (node (lf 990878240020267148) (lf 4362567728) (lf 68727597867093) (lf 990878240020267148)) (node (lf 12416589993) (lf 14832771277) (lf 3277107) (lf 12416589993))) (node (node (lf 13355786375) (lf 92484965266054652776169490) (lf 14832803997) (lf 15435874339)) (node (lf 1677910035) (lf 136901614297257) (lf 15906726059) (lf 16913031292)) (node (lf 12953329809) (lf 11953940565911115726914) (lf 66528306077753) (lf 12953329809)) (node (lf 90068884532266470469812234) (lf 663569) (lf 3277173) (lf 90068884532266470469812234))) (node (node (lf 5033287691) (lf 4094074931) (lf 106994141352965631956762658) (lf 15369355310)) (node (lf 396347555212083220) (lf 33539064487963) (lf 1925351) (lf 136355146301546)) (node (lf 1482925) (lf 13490512007) (lf 68727262249052) (lf 1482925)) (node (lf 7315267629) (lf 7852433491) (lf 126453501706256) (lf 7315267629))) (node (node (lf 3154255887) (lf 30790016974870) (lf 57181517660230) (lf 138550679928886)) (node (lf 3959644179) (lf 35738222026781) (lf 63779392602162) (lf 3959644179)) (node (lf 100616656707719) (lf 15638143177) (lf 3326211) (lf 100616656707719)) (node (lf 97318524510375) (lf 118761350283414) (lf 126454038577176) (lf 97318524510375)))) (node (node (node (lf 1597579) (lf 106114751783057) (lf 5570650139) (lf 11677319203)) (node (lf 12013707411) (lf 35737953542169) (lf 136904835915945) (lf 1876035)) (node (lf 213006) (lf 12953518256) (lf 139104933028083) (lf 213006)) (node (lf 15637881001) (lf 14832738445) (lf 3178821) (lf 15637881001))) (node (node (lf 13355901063) (lf 133602945179827) (lf 1135028616360984732) (lf 16241279011)) (node (lf 3691175943) (lf 106115288604825) (lf 1941613) (lf 15705350250)) (node (lf 417827) (lf 1679561) (lf 66528238829624) (lf 417827)) (node (lf 129205167038635) (lf 14027399313) (lf 3219847) (lf 129205167038635))) (node (node (lf 11476770955) (lf 4094074901) (lf 8929278099347788546210) (lf 136351119769646)) (node (lf 119307280490633) (lf 32989308665882) (lf 7315726417) (lf 138555109113976)) (node (lf 1368103) (lf 5436416071) (lf 139104597410012) (lf 1368103)) (node (lf 15906218155) (lf 14832804051) (lf 138548129792016) (lf 15906218155))) (node (node (lf 122887) (lf 101717107957911) (lf 128108608643271) (lf 12483076154)) (node (lf 483355) (lf 68723570860061) (lf 134706483585203) (lf 483355)) (node (lf 127005875298439) (lf 630859) (lf 3195173) (lf 127005875298439)) (node (lf 792729753094504590) (lf 66526426865689) (lf 138548666662936) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 1466419) (lf 5503533082) (lf 12482723875)) (node (lf 12013756563) (lf 66524816023593) (lf 1117020815994978472) (lf 15436636262)) (node (lf 106113677893785) (lf 581699) (lf 139104664576181) (lf 106113677893785)) (node (lf 32438747504683) (lf 5033746447) (lf 3342675) (lf 32438747504683))) (node (node (lf 92918464454791) (lf 133603213631667) (lf 14765719760) (lf 16912449571)) (node (lf 12282175639) (lf 7084382990303170461848) (lf 68726792478765) (lf 16644874360)) (node (lf 1466531) (lf 1876173) (lf 136905574121656) (lf 1466531)) (node (lf 8633859947400709554314) (lf 7718199315) (lf 10939924496) (lf 8633859947400709554314))) (node (node (lf 13624369291) (lf 16443154611) (lf 958565) (lf 12214362166)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 7248609328) (lf 7969822186296669536392)) (node (lf 30239724199943) (lf 7047094345) (lf 139104597410012) (lf 30239724199943)) (node (lf 1062946280693907596) (lf 14564368533) (lf 95667712540696) (lf 1062946280693907596))) (node (node (lf 44533509398543) (lf 101167352135846) (lf 15504007335) (lf 133053390143546)) (node (lf 102814874558603) (lf 68723839311901) (lf 134156727763122) (lf 102814874558603)) (node (lf 3288670247) (lf 1679437) (lf 3326245) (lf 3288670247)) (node (lf 35737416622121) (lf 14564368537) (lf 100066027552796) (lf 35737416622121)))) (node (node (node (lf 4764852231) (lf 32439284424723) (lf 8389369885) (lf 1597475)) (node (lf 117108525703317) (lf 136901614297269) (lf 59380809351210) (lf 16241942642)) (node (lf 12953329821) (lf 1630403) (lf 9298262528114529304756) (lf 12953329821)) (node (lf 58827831894059) (lf 4966629390) (lf 3342691) (lf 58827831894059))) (node (node (lf 900812294115631238) (lf 8929043885775664726162) (lf 120960776274080) (lf 105564793733166)) (node (lf 1253401) (lf 9150449853405433495704) (lf 139104127639757) (lf 133056342933606)) (node (lf 1417379) (lf 6912811079) (lf 2072701) (lf 1417379)) (node (lf 3288703019) (lf 16309182611) (lf 105562780467216) (lf 3288703019))) (node (node (lf 918828892453707914) (lf 1499191) (lf 2007269) (lf 126456051843126)) (node (lf 3959660571) (lf 102816283967642) (lf 64329148555347) (lf 3959660571)) (node (lf 88859811084653856798556166) (lf 13490512009) (lf 3227907) (lf 88859811084653856798556166)) (node (lf 26391433527334) (lf 14564352151) (lf 10201096216) (lf 26391433527334))) (node (node (lf 7674638256168252850316) (lf 1515577) (lf 8121032807) (lf 13087801408)) (node (lf 414364153013288980) (lf 1581121) (lf 66528306159701) (lf 414364153013288980)) (node (lf 7046897705) (lf 7315529805) (lf 3326247) (lf 7046897705)) (node (lf 3288719377) (lf 16711885001) (lf 13087506460) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b460ff82070c7d 0x1b442dc81fd0b7d 0xc5c18e84668da7 0x4ac09884688dab) (w 0x1b6636984da8daf 0x43236dc06303c1 0x36c16d46dd81de 0x1b8610383088dbf)) (q (w 0x14aa200c4010675 0x3bc33946e388fe 0x1b9e13f82788dcb 0x12f42b885ab0b45) (w 0x168e0ac81de897b 0xb62374c19505b9 0x7f418446eb846e 0x1bbe05282788ddb))) (q (q (w 0x43a378c0b507d1 0x11fc36c46f381de 0x1bd60cf81e08db3 0x1bde09b823b0029) (w 0x148237cc28904c9 0xbac2a446fb84b6 0x122426b42eb8a12 0xd841f446fd83f2)) (q (w 0x11fc29846ff86b2 0x1c0e05581108e03 0x1542382c2530479 0xba41824707839e) (w 0x1c2e201853a8e13 0x1c3631c86a70029 0x187633f861d0029 0x186633686190029)))) (q (q (q (w 0xc9c387c5690b25 0x109419d47118aee 0xfdc20047138852 0x117422f85508803) (w 0x189631280148e2b 0x85c16747178676 0x196430a80148e33 0x1c6e10483128c2b)) (q (w 0x18e432882090299 0x158c2c3471d8d76 0x19422b1c5730452 0xc9a38ec71d0416) (w 0x18e40a6471f8b1e 0x15a42bb46398d76 0x143c29c4569827a 0xb6c02a82d88aef))) (q (q (w 0x4cc09b827c8e43 0xc7c19183ea8e47 0x12f625e813c8e4b 0x14d2393c50f09e9) (w 0x49418847298a1e 0xba4173860c8e57 0x1cbe17b83068e5b 0x1cc633982e70c09)) (q (w 0x1cce30482e70ced 0x1cd62fa82f70ca1 0x1cde30382f70d91 0x5239cc47f08d5) (w 0x28a391c7250e46 0x117c279425584aa 0x4cc0b9473b88b2 0x19cc06f860482e7))))) (q (q (q (q (w 0x1cfe11582d88e7b 0x1d0622d845f0a6d 0xbbc3a1c19f05a1 0xafc0a182ba8e8b) (w 0x5040a382bc8577 0x1d1e0fd8308857f 0x13e027805300f5 0x14e18f832307c5)) (q (w 0x15623a4c25305b5 0x42b6874b8b5a 0x6640d0874d827a 0x1d3e27f852e8343) (w 0x1a1a3a8c19f03c9 0x9d23a9c6c70512 0x15640004755842e 0x13f427345598ab6))) (q (q (w 0x1d5e0e581b88ab7 0x1d6614382890bd9 0x1d6e33c819f0c9d 0x11b23aec15903c9) (w 0x1164226475f82b2 0xa24184444d8272 0x1d8e27d85528ec3 0x1d9633f82890d45)) (q (w 0x99a3b3c3d50a39 0x88416747698156 0x12bc27d85508ed7 0x1dbe25785548edb) (w 0x13623b8c5190aa5 0x12c42a6477383e2 0x1dde0ca82e08eeb 0x13623bcc28d0d15)))) (q (q (q (w 0xbbc2fd477b8962 0x1dfe23f852c8efb 0xcea3c0c3d30675 0xfe419d478387aa) (w 0x102419d478587e6 0x1e260a082c08f0f 0x147a3c5c3cf0675 0x1e3629a853b04b6)) (q (w 0x1e3e34284430d0d 0x9fc3c8c47d0a75 0x1e5612982b68f27 0x14d429c818f0929) (w 0x1e660c5853a8f2f 0x1e6e13c818302e5 0x175400a479d84fa 0x7c418a45d58bc2))) (q (q (w 0x51c10a83128f3f 0x1d2c2c747a18286 0x112a2c7c3270002 0x1d323a5c4cb0992) (w 0x10e210cc219043e 0xaf210fc3e5079e 0x1e8e1898311030e 0x1e9629a845f0f19)) (q (w 0x9f23d3c44109e9 0xe1c21c47a9846e 0x8dc17047ab887a 0x1c46388813c8f5b) (w 0x1ebe21d83610871 0xb6a225c4590895 0x100437847b1846e 0x1ece1ec84f28de3)))))) (q (q (q (q (q (w 0x1ed624883ff0a69 0x1ede29a818f0a71 0x1ee631d80630b75 0x1f22b1c5630279) (w 0x4323ddc387071e 0x8dc27c47bd81b6 0x49c1d6843a8f7f 0x1f0e27e852e8f83)) (q (w 0xdbe1b783730b1d 0xc121b9c3fb07c9 0x13bc28e458f85ee 0x4741d847c584ae) (w 0xcd419884370872 0x1f26258849c8f8f 0x10523e5c1170621 0x10143c347cd81de))) (q (q (w 0xdc407084148f0f 0x1f461b884a28f9f 0x43a3e9c25705b1 0x37c08647d580ca) (w 0x1f66038810e8faf 0x14c23edc6d30611 0x13d23eec5d70532 0x85c13347df846e)) (q (w 0x1f8e070810c8fc3 0x16e43f2c0650221 0x14441fa87968fcf 0x1fa60da87ac87eb) (w 0xc9a3f5c18102e5 0x13ec37145938b26 0x1fbe23f84668fdb 0x1fb427987f18882)))) (q (q (q (w 0x1fd603081108fe7 0xf543fbc4a509e5 0x10f23fdc3e10ff3 0xd2c3fd47fd8246) (w 0xe841cc47fb8c86 0x20061a583e08fff 0x1532401c2ef059d 0xbc1f2480585de)) (q (w 0x1fe63fc802f87c2 0x1fea403c4a509f1 0xb6431e47f98ff2 0x131c3fc47fb85de) (w 0x200601788008ff3 0x10da404c3fb0f2d 0x95c290880b87f6 0xe341c487f70c8e))) (q (q (w 0x191c321833b097e 0xb40b947f78ff2 0x203613b82790ff3 0x1fe23fbc7f7100d) (w 0x1fe613b82790286 0x1e5a403c0ef0825 0xe2421b480f87a2 0xfec19d8811871a)) (q (w 0x1e1c40748138776 0x204c3fb480f8676 0x14c2409c6470c86 0x1f0431f4815851a) (w 0x14c41d382990b72 0x11fc1fe85d709aa 0x10dc40bc3ed0c9e 0x20661c4838d095e))))) (q (q (q (q (w 0xa6440dc1230bad 0x18fc26b85310da6 0x19244098818903b 0xf341e784369033) (w 0x206432386430676 0xe8426a47f78fee 0x12bc23f87f71033 0x1fde32488130c9e)) (q (w 0x9e2409c2a104ed 0x131c3fb481f812a 0x2086287854e8fef 0x190c411c3fb1001) (w 0x6160c28494904b 0x16e2413c4fb0a95 0xe9c21d8829823a 0x1942dc482b8742))) (q (q (w 0xe9c414843e905b 0x164419348298742 0x20c614c85d6905f 0x1482419c44109e5) (w 0x20d627984f904ae 0x1fce32487f30c9d 0x15fe193870f0afd 0x11a4283829b02ba)) (q (w 0x190440a86e30a62 0x193c23f86450c1e 0x191c29f88350882 0x19243f9833f0682) (w 0x20041f683fd0bae 0x191c321833b06ee 0x1fbc324470f904a 0x20de14c83048fe7)))) (q (q (q (w 0x13ec40083ed0a55 0x190c3fb87130a9e 0x2094327847f0c8e 0x1c3e38786510c92) (w 0xe6a412c50f0aa1 0x1554328483980ca 0x20f6032839c9077 0x200241fc6e30c91)) (q (w 0x1cd418248418c86 0x175c31f88438532 0x1f1c1d88123024e 0x211621c8437066a) (w 0x1c3a423c4b909a9 0x153a387c84107e6 0x3942094841884a 0x153e389854e9093))) (q (q (w 0xeec387c4c70e1d 0x213607084129097 0x104c28380e306dd 0xcfc1a0854b0822) (w 0x191430786410fe6 0x10ac2fa87fb0c92 0x13c422083b30832 0x13ac2a786510956)) (q (w 0x212c19d87f70e1e 0x1b72071c6470c86 0xcf41f487fb814a 0x213e16c863d0fe6) (w 0xa6c146857d02b9 0x164429884690b32 0x20fc19f8507064e 0xfb41fe85d70fe6))))))) (q (q (q (q (q (q (w 0x190400a8017109e 0x11fc32286110c1e 0xefc19d83770c92 0x13ac2a786511096) (w 0x12ac32386430fee 0xa6e387844109e2 0xfa41d680a50fcd 0x9e431d4327886e)) (q (w 0x175c298827f051a 0xc9c1f683df07fa 0x13c414d80030696 0xcec324847f0e1e) (w 0x38c32386431096 0x38c404864e81c7 0x38e387864709d6 0x104214dc7130aa9))) (q (q (w 0xecc40b883f0a82 0xc9e324864f07da 0x19442a784fb107d 0x10dc32783ed064e) (w 0xdb41c283831016 0xcec07187f7095a 0x191c321870f0776 0xdb642685f4864f)) (q (w 0x17d420c83b31099 0x190c1dd833b0856 0x1f521c1c70f0c8e 0x47c2fa854181c2) (w 0xeb42dc86d90afb 0x164621b84390742 0xe9c166854309a9 0x1f0411b85b90c7a)))) (q (q (q (w 0xa64146863f0c76 0xff42eb883f0a62 0x193c23f859107da 0x13bc2a788090ca2) (w 0xeec19d8649042e 0x153e0ca86470c86 0x2941f4833d0739 0xa1c18445918222)) (q (w 0x164603285908c23 0xe841d687e78b72 0x20fc32747f3886e 0x13ec3f983ed07f6) (w 0xc9c1c1854f09ea 0x190c32383bb0676 0x38e071870f0fee 0x1132193c2a50a71))) (q (q (w 0x23c12a4383864a 0x112e09c844a84ab 0x5c2120c1370481 0x117c28e41718266) (w 0x147622f851e889b 0x8fa227c139089d 0xc8c1e0423f826e 0x6e609a81b88783)) (q (w 0xdd20dbc135036d 0x4cc0ba43218642 0xd2e18f834a82eb 0x1bea11ec1370479) (w 0x117c290437588be 0x6ee09a81ba8a3f 0x124a262c45d0989 0x116c24a449388b6))))) (q (q (q (q (w 0x125e22d8496892b 0x1b4a290c1370e09 0x117c3b3454f85fe 0x1c1609a87568df7) (w 0x1f123a5c1390e95 0x4b40d2475788be 0xd0e18b8342834b 0x122a0d3c12d034d)) (q (w 0x115c286448b88a6 0x142e22b850a8a1b 0x89a114c12f0451 0x4ac0ae4227825e) (w 0xee618d83b882bb 0x5820d1c12d0345 0x4ac0af41618256 0x111e098844682bf))) (q (q (w 0x1122222c1310889 0x109c3e344498262 0x68609681a08ecf 0x21b7c31906dd) (w 0x159c00045658aca 0x15762ae80008acf 0x22afc55f0001 0x15b409e40018ac2)) (q (w 0x15b62b7813c8ac3 0x4f22b7c5710279 0x15d409e45718ae6 0x15ce2d6859a827b) (w 0x16022bac5ad0af1 0x16bc2ae45798b5a 0x15b62d7856c8abb 0x15ba2afc5ab0abd)))) (q (q (q (w 0x1694000456f8b56 0x15c62d285708003 0x20ba2b2c5990ac9 0x16342c545818b32) (w 0x159e2c685668b17 0x52099c1330029 0x4d400a41398272 0x4de09b8014826b)) (q (w 0x5209fc13f0029 0x18c400a458d8c52 0x166e2f980148b33 0x522d2c6350029) (w 0x16dc00a45ab8c5a 0x1e003814c802b 0x532006c00d0299 0x18840a640118022))) (q (q (w 0x111e18e8446829b 0x1122222c31d0889 0x11442234449863a 0x11162288444888f) (w 0x1892224c4510891 0xc9422545ad8d26 0x113e22c844e8897 0x1d5a2d7c4590e95)) (q (w 0xc9409c45b787a2 0x536349814c8273 0x16322f9c3890989 0x1a7c2cc458d8d2e) (w 0x166e2ff859a8b33 0x16aa2d2c6a30b49 0x170400a45ab8d36 0xfb41fe87dc802b)))))) (q (q (q (q (q (w 0x38e26380e28b83 0x200a310c2a50c75 0x9bc290462581ca 0x18b6180852c8c53) (w 0x4da318c4d70a92 0x105a31ac00d000e 0x1d5e077874b86e2 0x10423e2c2e70609)) (q (w 0xd54388441186e2 0x1f7614c83088f8f 0x6da3f9c4b10a8d 0x2543ce47f780aa) (w 0x3e416d4803800a 0x1b7e36f8412902f 0x1622417c4330621 0x80c09e45898aca))) (q (q (w 0x1ece1e787b2907f 0x212e27a83d109f1 0x1944426c3710f91 0x10943d9864b0882) (w 0x21043e48650909f 0xdc4220849d095e 0x1444422864e9083 0x21041ea8515108b)) (q (w 0x191c19d884f0c96 0x192a420c0e30c86 0xcf41cc48518f92 0x213c1ea884490a7) (w 0xcec42084f30a2a 0xeec07186430c8e 0x210632186470676 0xc1a422c2f50ad1)))) (q (q (q (w 0x1532427c6d30e6a 0xe6a42ac2ef083e 0x107c3e7482d905a 0x20ca42cc5f510af) (w 0xe9c26c48338766 0x4742dc86d310b7 0x20a641485f490bb 0x10ac1d6811d0875)) (q (w 0x10ac415882d10bf 0x192c1b888570bea 0x20b613f83109057 0x20ae071882b1081) (w 0x20e2430c3b309ed 0x143c2a9486386e2 0xb6426187f690cb 0x219e214855505b6))) (q (q (w 0x1552434c28d0a5d 0x1944214886b8712 0xe6a436c8411056 0x16e4437c065074e) (w 0x21c621483710f82 0x20ac32884290aa9 0x8dc43348739082 0x219c3e2863c90cf)) (q (w 0x154c27d88690c76 0x21cc257885d0bea 0x18fc14c843b07da 0x175c327864b10e2) (w 0x10a4436843707fa 0x38c41586511082 0x20841c4880a81c7 0x20ac328842901c6))))) (q (q (q (q (w 0x85c3d340e39082 0x1b9e10b86e68f4f 0xfaa2a7c54f060d 0x7c418948218692) (w 0x21061db836e9057 0x21761e783d31001 0x219e32186470676 0x192a436c0ab0219)) (q (w 0x194427e84c70fe6 0x38c326864f0832 0x190c323833b084a 0x12c426a487190ce) (w 0x21d6208864a90e7 0x219c29a847107c1 0xcec1ec83cf07a6 0xf4e43886430c8e))) (q (q (w 0x152c31284e10825 0x219e1e8855288e3 0x29418283e50e6a 0x175c0708299021a) (w 0x17d409381230c7e 0x191c19d87670762 0xf4c21c84370c86 0x107c17b854a90e3)) (q (w 0x21c4327487789fa 0x21e608e86d290e3 0x10e243bc8770c7d 0x2941f4487b87a6) (w 0x191c1f9833a90fb 0x43a438c8710c86 0xec421b487f81c2 0x220e25885489103)))) (q (q (q (w 0x1c42442c0df0fa9 0x136a443c4bb0972 0x9fc293831503e2 0x21ea293c52b0a62) (w 0x191c19d8871080a 0x1014440487b8c86 0x222632186470676 0x191c263880f1045)) (q (w 0x2162407c8710c86 0x21c41e98889023a 0x1dc4328485990f6 0xcec43883d310b2) (w 0x203c32586430c8e 0x1dc61d983e487a7 0x11c620f80e508e1 0x203e070841f0825))) (q (q (w 0x200a42cc7ab07a5 0x15042dc48038136 0x21dc444c12710f7 0x1c4c2fa865110ef) (w 0xf4c32386430856 0x175a445c0e30c9a 0x46431f86d30fba 0x21dc41d47dd823e)) (q (w 0xeb41c487dd0bea 0x38c326864f07a6 0x2164327888b086e 0x1f7608e87dc9077) (w 0x216606d821705b5 0x2823e5c2a30f95 0xfaa046c105011a 0xc4431f48778056)))))))) (q (q (q (q (q (q (q (w 0x175c3e1827f0532 0x38c32683ed07fa 0xe2421d488b8c9e 0x22362aa83d30852) (w 0x222c32883d30852 0x7c1a1488b9076 0x223e1d984108687 0xf02448c4fd0a8d)) (q (w 0x224e1f483e1012a 0xd0e1cd83430731 0x13ca1c9c39308cd 0x14ba44ac5150776) (w 0x2dc1f447638ec6 0x145e28b84f4912f 0x432410c0bb1041 0xcf41f44899814a))) (q (q (w 0xe041bd849c9137 0x16862b485a08703 0x1fca44ec34507c1 0xdd43fc489f89fa) (w 0x13b42a847f98a3e 0x228e1a483e89143 0x6d4452c0f705b9 0x1dce3b98312914f)) (q (w 0x1f0a454c2e9060d 0x213c31f48319062 0x1dce2588772909f 0x18fc42788431035) (w 0x131c258864a9037 0x1b64369864909b2 0x210e07183a1075e 0xc0a427c2010279)))) (q (q (q (w 0x141c44382970406 0x22ae2a6854b0a12 0xb7240dc7dd1035 0xe8c42348ad835e) (w 0xfb41fe8830908f 0x20c440d84389063 0x193c328864d0c7e 0xcc41ac8892915f)) (q (w 0xcc41a288929163 0x22d6458843c9167 0x152c39a842b10e2 0x22bc20c88311036) (w 0x1944327864d09fa 0x210c21e47358c7e 0x1cd407183f90c9e 0x2943b847358ca2))) (q (q (w 0x193c40d87348ee3 0x206e1d984e68e6b 0x1f042dc857d1115 0x20ea418c3d30e6a) (w 0x20c6418888b0866 0x47c093887b0be9 0x20c439a87af1087 0x10bc3ee88b490e3)) (q (w 0xcbc19883f910e2 0x136a418c64f1062 0x21ee23f88719056 0x21ec32484c710e9) (w 0xe841ac83e10766 0x193c21c843d0832 0x20c407183f90e6a 0x21d605281109063))))) (q (q (q (q (w 0x1cd639a88431061 0x22d2418c7af1119 0x190c418871307f2 0x213a418c7350c8e) (w 0x14bc18485810a02 0xa6424484870e9e 0x1904322863f103a 0x1344184474f8c1e)) (q (w 0x18fc3a782990b82 0x22241fe85d707da 0xddc41d87dd0bea 0x20c4327864d07a6) (w 0x1d3e1d085908b83 0x1f7621b83af0b72 0xdba2e0c5c107f2 0x4341da83b70152))) (q (q (w 0x175c0708413082a 0xdbe30786450246 0xe9c2be86d109b5 0x192423f836f0b72) (w 0x10cc1a685f51166 0x170420c8713085a 0x1cd432386431062 0xdb21dbc64f0c9a)) (q (w 0x21ec36c436d885a 0x1f3c32584c70c92 0x193c21e83a1075e 0x1ebc21685f50832) (w 0xfe439a83b701c6 0x9da2bec3b701c6 0x1f7407145c1846e 0xedc07183f9076e)))) (q (q (q (w 0x4343b88412876f 0x10cc20c80e10c1f 0x15f41db842d0bea 0x15a42d443b78e6a) (w 0x15bc2c181a48afb 0x19161a383e88adf 0x902368c2a5061d 0x1b6613e827b04a6)) (q (w 0x1e3239ac2b30629 0x13042aa477187b2 0x207626185548fbb 0xb40c1827102e1) (w 0x14da138c3e908f6 0x154a418c51b053e 0x12fc2aa483b8a36 0xb7404b823e9087))) (q (q (w 0x21ee253884f85b2 0x1e32444c4c70705 0x68a445c33106c6 0x9f2446c5610af2) (w 0xb6a457c0b9046a 0x210c19d48b58456 0xcc419a83d2916f 0x12540a1851c9173)) (q (w 0xd7426388091177 0xedc323878d1126 0x1c4c42148bd9172 0xf4e323864307a6) (w 0x16423edc7db0c7d 0xdbc2dc8591874e 0x10f420c842d0bea 0xf4c1a688b11016)))))) (q (q (q (q (q (w 0xdbe45e83b70c9a 0x20a21e9c3a110a5 0x151a414c419083e 0x1354414841109be) (w 0x12c41b8864d10a2 0x1e3423e836f0c96 0x194445c83b70c8e 0x20a619e889289bf)) (q (w 0xedc40583d31125 0x22e41b7864b06e2 0x190c32384df0e26 0x202a1e9c3b7091a) (w 0x9c4389833d0ffe 0x190c22786471166 0x137c1b7864b06e2 0xf4e1db83d30a76))) (q (q (w 0xe6423384cf0939 0xf4c32484431052 0xdbc32583711172 0xed4420436f8c9a) (w 0xdbc1fd83b687a7 0x1c3c1ae83e086df 0x8dc0d782d889bf 0x1c3e05283ea8c97)) (q (w 0x21e23ffc2f30609 0x202c21e842f023e 0x11f419788b909b6 0xdbc071840906c6) (w 0x4742174841876e 0x22e4421c80b087a 0x10241b18851865e 0x16e41db836f01c6)))) (q (q (q (w 0x2032420c841074e 0x99c3104853846e 0x18f417482c70c7e 0x13bc20980db05b6) (w 0xfa41f080a50766 0x9fc1db80e30812 0x18861b784fb0a96 0x18841ac88430fcd)) (q (w 0x14d429d832f1172 0xdbc07184091082 0x2142310c651076e 0xedc1b780e30812) (w 0x18841d385b90742 0x18f608f87da8c43 0xdbc07183631015 0xebc31e47db876e))) (q (q (w 0x14ec13f84370872 0x10641db84090fb6 0xdbc071841f0bea 0x10da310c6210ca2) (w 0x143c29a836306da 0xdbc07184090c42 0x14d426f83b3076e 0xdbc07184090a1e)) (q (w 0x12342668621076e 0x1024310850f0a6a 0x10641db836f01c6 0x143c29a8363086e) (w 0xdbc07184090c42 0xbbc238436d876e 0xede0c5849486df 0x11c619885190f2d))))) (q (q (q (q (w 0x14d226fc4c10aa1 0x13ec29e462186c6 0x18f627e854a8a7b 0x194610082030ad1) (w 0x556242815508d1 0xc423edc0db021d 0x15f428547e7854a 0xefc05c83e48afb)) (q (w 0x1e2e1c2878a9083 0xf02113c587044d 0xcd42624587879a 0x214623f84da9087) (w 0x22da43cc6f705b5 0x85c13b48b78e26 0x22f628d85389173 0x1c4a45fc51b0aa1))) (q (q (w 0x102621e843b0812 0x1542437c37110dd 0x7c418748c183a6 0x23161ea851c9187) (w 0x141c44348c78a6e 0x1e4426d48c98a12 0xb404a81328f23 0x15842bc81a6812b)) (q (w 0x23360d882dc9197 0x1992467c3fd07d1 0x15409a48d18532 0x235617b866691a7) (w 0x221a46bc3710829 0x1ffa46cc4870912 0x9342a547ff8522 0x159246dc2f3060a)))) (q (q (q (w 0xcea46ec0e901da 0x10dc46fc42b084e 0x44006861491c3 0x23542fb48e38cba) (w 0x238a46ac42b0852 0xf3427948e3800e 0x3bc3ea43d587aa 0x238e32e88e291cb)) (q (w 0xb6a473c2110625 0x74c2aa48e98476 0x8cc28984f491d7 0x23be01583e891db) (w 0xb62419c8330f91 0x782478c2dd012e 0x53c0f148f383fe 0x1dc63b8853491eb))) (q (q (w 0x1e363c688bb0f2d 0xfa245dc257047d 0xfa204ac3e1012a 0x24c09b45878b0e) (w 0x13cc12b823c91ef 0xd6c1a548f989f2 0x1d3247dc3eb07ca 0x81c45448fd8382)) (q (w 0x24060ff85bc91ff 0x240e29d847d09ad 0x1582482c7410d6d 0x88413249078af2) (w 0x18460fe86109213 0x242e1b3835d07d1 0x226a486c06703c5 0x16dc2a8489b87da))))))) (q (q (q (q (q (q (w 0x243e16e82db094e 0xfa2488c4fd0a59 0x53c45c4913868a 0x58245cc1df059a) (w 0x139248ac55d0af6 0x143c3ef49178886 0x246e25f85509233 0x13cc48d83230f0d)) (q (w 0x11742a8491d8a1e 0x2476287891d123f 0x94c22d84df0c69 0x247429c87b70a6a) (w 0x13d427983230136 0xe9c41e491d8a1e 0x248e1d384da9243 0x2ac492c0710221))) (q (q (w 0x24a60ac81e2924f 0xbdc495c1fd060d 0x24be030810e925b 0xb7406d87d906d9) (w 0x14840d784c90a42 0x1edc29c82530c6a 0x13d427983230136 0x14861fd853508b6)) (q (w 0x1612498c2e90599 0x1662499c1a30aca 0x24d6359800d000e 0x24de1058209000d) (w 0x24e610582090c69 0x19c400680070c31 0x7bc26581749277 0x24ee008893a82eb)))) (q (q (q (w 0x1dea49ec3cf0781 0xf64226493f874e 0x250e2aa89418aa2 0x1c00680110c39) (w 0x212c1ba49458d06 0x25043ee494789ea 0xe3426249418982 0x1c1c4a4c5530aa2)) (q (w 0x252e0e784c48e0f 0x7ba4a6c25305b1 0x23ea0c1c1870306 0x167c223494f8996) (w 0xdc41cc44478ad2 0x254e1b8839a92a3 0x10ac21d838b0211 0x60e0c181748717))) (q (q (w 0x1a4aac16b04f9 0xb6a4abc2ab0562 0x1b124acc749047e 0x13f42e5495b89fa) (w 0x1eac217495d8b9e 0x110c32f495f8872 0x258e0f4894c92c3 0x10ba430c4fb10c1)) (q (w 0x1ebc4b2c32f0662 0x25a6158831492cf 0x25ae1f2802f0179 0x25b61d683af0675) (w 0x14dc29c83670309 0x92c1be87c6830b 0x151c26a81c502f6 0x135a1bec4d70a92))))) (q (q (q (q (w 0x25be0fe87c788fe 0x127a1c1c4ed0705 0x141a544ed833e 0x125a4b8c3c11126) (w 0x63e299818f06ce 0xcea299c94704f1 0xa9413b4973891a 0x11b6221846c92eb)) (q (w 0xc524bbc2a50a75 0x25ee10589798542 0x13bc4bec09b0481 0xcd41d8497f84ae) (w 0xdc436449818662 0xf944bf82789307 0x20024bfc2a5064e 0xc3a4c2c3e106ba))) (q (q (w 0x24c12049878412 0x10da4c4c27b04ee 0x13142ab498b8742 0xfa24c6c335084a) (w 0x2d406c498f8696 0x81c26c49918072 0x2656159872a9327 0x265e1f0835d0a75)) (q (w 0xb6c16e81b111ed 0x266e03881129333 0x8524cec7850879 0xc94227499f92da) (w 0x16be19285ae889f 0x24f22f9c1d30be5 0xc8c3c5493d8132 0x18d600886348f17)))) (q (q (q (w 0x22c24aac0bb12a9 0x51c4a048b186c2 0xffe1ff89969283 0x20d2378c0090de1) (w 0xce423848358e76 0x24ce096893288e3 0x221a0c2c7410309 0x114c46c488788aa)) (q (w 0x232622a88c891b3 0xc3a31ac14d0c69 0x19c449d4997857e 0x212c28f84f49277) (w 0x212e01488768a3f 0xc4243bc16b0db1 0x110c23449a18556 0x269614e830e9347))) (q (q (w 0x269e00780130c39 0x906120800502e5 0x4fa4d4c09909f1 0x8bc11c89450356) (w 0x11fc36741ab934e 0xf3c44049a78d86 0x57219ac331066a 0x168424548818af6)) (q (w 0xf761ee80a08917 0x168629b825704f1 0x1b2a4d5c2ef0c79 0x1b1a4d6c6bf08fe) (w 0x16324d7c6bd08fe 0x82449b800d0022 0x442d249b18416 0x26ce35b8007001a)))))) (q (q (q (q (q (w 0x61c104829d054a 0x26de1e883e4936b 0xb6a4dcc09105b5 0x51c39f87f78fee) (w 0x26f605b82789377 0x112a4dfc237128d 0x1dda4e0c51f02d2 0x10ac3c2477781b6)) (q (w 0x271623f89229387 0x170217dc2fb0279 0x1aea429c8530302 0x271e35b86b309fa) (w 0x169438684fd1269 0x271c003800d0022 0x7bc13682d88b4b 0x3400881389393))) (q (q (w 0x18d24e5c459000e 0x4409949cd8456 0x172a4e7c14d001a 0x107c30549d1874e) (w 0x1cfc0f3830e93a7 0x275e0e0888c93ab 0xc3a4ecc4fd0cc9 0x3e24edc2b10416)) (q (w 0x15e47882dd00ae 0x19823c6c3d90f19 0x12b24eec4b10992 0x84c4e648899112) (w 0x3d416b49df8422 0x1704016827893c3 0x273413c49e3846e 0x154a016c02d02ce)))) (q (q (q (w 0x1e0249ec5b7127a 0xf941f5872506b6 0x279621680f88f03 0x25244a188430899) (w 0x14ea4f3c25b1087 0x14724f4c36306c2 0x250a28ec2370456 0x22024f5c84303a6)) (q (w 0x2e413c49ed8ada 0x104c430854a93df 0x27c61d0839c90c3 0x14ea463c8c712ed) (w 0xc524f9c537118a 0x27de15789f5824a 0x272a4fcc22104cd 0xa9c4e549fb8556))) (q (q (w 0x442ea49fd853e 0x179400385e5001a 0x3400385aa8bab 0x23c24ffc6af0022) (w 0x1c09a4a018352 0x272c28f4a038022 0x14da502c2a50542 0x3842fc4a078a1e)) (q (w 0x282e4a986609413 0x1632506c00d0029 0x1aac0068011000e 0x28460cf85a2941f) (w 0x24a249ac0111269 0x28563398a1380c6 0x285e33281590d81 0x23f250cc071073d))))) (q (q (q (q (w 0x286e0f181df008a 0x1e9a50ec0df10d9 0x14b437c846909f6 0x287e11985168f4f) (w 0xc12510c07103c5 0x2d409a4a23850e 0x2944924a258166 0x28a606f82ce944f)) (q (w 0x28ae22f845b0a69 0xc4a516c4b109d9 0x28c60938a2f841e 0xc94191832d1069) (w 0x28ce0d686ea865b 0xf9251ac23709ed 0x51c3c44a378126 0x28e6031810e8f13))) (q (q (w 0xbcc4224a3b81de 0x142c32885a8908b 0x14242234a3d849a 0x121c2c94a3f89fa) (w 0x78400e81609483 0x840af416183be 0xa2c141856882bf 0x14b42a184d68517)) (q (w 0x29160ac84689487 0x14e2075c0eb0ab1 0x12c424f4a47881a 0x10e4213896c9493) (w 0x217c2008a4b887a 0x293e1d98756949b 0x294616782610219 0x1052529c2071245)))) (q (q (q (w 0xc4a52ac54d0936 0x47c1884a57823e 0x296e057855894b3 0x135a52ec1d10205) (w 0x99a3b6c52d0eda 0x143252fc10d058e 0x15d42b04a61878e 0x206e27d881a8aeb)) (q (w 0x422531c96d087d 0x101c4b643d787ae 0xc22532c4390876 0xaa43954a6783e2) (w 0x29ae057811094d3 0x442536c1fd1151 0x39c0754a6f84c6 0x1f62075c56101cf))) (q (q (w 0x2b452d4a7181de 0x29ce093831294b7 0x232253ac19f0599 0x10ac3c34a7783f2) (w 0x13a253cc43b087a 0x1114530c4e514c2 0x15842b485730b52 0x111428084e48ae7)) (q (w 0x8f253dc59d027a 0x159453d4a7d8136 0x291e1598a4694ff 0x2a06263844f08f5) (w 0xeda524c4431491 0xede2bb8a0706ce 0x146c24a83670a71 0x8bc28b48319062))))))))) (q (q (q (q (q (q (q (q (w 0x2a160ca81de9507 0x782543c4430945 0x18b43e34a8980e2 0x58c4c4462d88fe) (w 0x2a363b3896c9517 0x2a3e42f8a790f0e 0x1e1a548c0a504f5 0xebc3894a93875a)) (q (w 0x29960918a64952b 0x2a5e30484fd0c19 0x8a236dc1fb0db5 0x1ba40f042298b12) (w 0x22960d888a48b13 0x1f6254cc9cd05b1 0x22c1144a9b81b6 0x12c44c9408b825e))) (q (q (w 0x2a76492836c8453 0x148254fc2810ac1 0x1ef2550c4ef09e2 0xdac01f4aa3814a) (w 0x2a960c0830e86d7 0x2a22553c07106d9 0x23442ec4aa983e2 0x1de42ee48d18eb2)) (q (w 0x3450147598eb2 0x3407c4779829a 0x1fdc16c4a038022 0x24d635989348fef) (w 0x2aae2e682890b75 0x9da556c2890609 0x1c0068aaf8266 0x2ace038839c9563)))) (q (q (q (w 0xb8255ac07110fd 0xb6255bc6350ef2 0x2aee31a8ab98ef2 0x7ec3a38a6f03c5) (w 0x2ade5018ab694df 0x1bb2537c07114dd 0x23c407c4abd8512 0xbc41824abf85ba)) (q (w 0xc6c20886989583 0x4b409581e48637 0x23d647a827a9587 0x182a562c14f03c9) (w 0x27c2563c07110fe 0x37c08749f1867a 0x23d2565c0711593 0x1f5a47ac111014a))) (q (q (w 0x23d2377c2170dde 0x5a44c44acd80e2 0x2b3e13f88f482d3 0x2b4622b84530a55) (w 0xdb2569cac90bf5 0xdc42e44ad594e2 0x2b6655a85f895af 0x3e256dca710cd1)) (q (w 0x2a2256ec003000a 0x445064adf832a 0xbdc3674a0d800e 0x1407d4ae18c16) (w 0x146429c40fb8006 0x2ac631a8ab08a33 0x1b1a557c137155d 0x2b3c184475b8eb6))))) (q (q (q (q (w 0x15ac0584acf80e2 0x15ae46c84da8163 0x14e2571c0db0225 0xec068451d8a3a) (w 0xae60c382b88077 0x2b9620a83d30825 0x26ca573c23305b5 0x166a471c8e30512)) (q (w 0x2ba600680070022 0x159203fc06100fd 0x228416c40f381e6 0x3c607880f29143) (w 0x14ec29b85a11189 0x14de0528a9c81e7 0x268a2d0c1cb0ef1 0x1c449448c582b2))) (q (q (w 0x2bb622187d095d7 0x198433388570bed 0x1af43bf86c695df 0x19cc3bf867895e3) (w 0x2bd60a78a2095e7 0x19ea57bc1471291 0xfb41f34af98de6 0x5340088ab087cf)) (q (w 0x2bee47a836c9563 0x2bf60a181470429 0x2bee1b6807115f5 0x7fc2de80df0b65) (w 0xb6c39080f895ff 0x2c0605287d68e43 0x844109829d1365 0x239a581c3130622)))) (q (q (q (w 0x4ac48a411b8236 0x7fc26d81e30912 0x2c160f88acc922b 0x273455c4b07861e) (w 0x17145064ab98e2a 0x30606080fe941b 0x24d207fcab50c19 0xf6c0504b098f86)) (q (w 0x18d2081c103020a 0x84418643db920a 0x277e4ef880c861b 0x9ec1f5803111f5) (w 0xf561ea88349617 0x1740ea83210959 0xc2c52e405d839a 0xa7431a8a0483ab))) (q (q (w 0x2c36077867a94bb 0x27060a189c11025 0x112a502c29d1409 0xa944df8b0f88ee) (w 0x2c4611b82790f52 0x26ca3a2c0df0e89 0x182a584c6391612 0x2c4e33c86cf0c4a)) (q (w 0x2c5633d819f0d91 0x1b04363875b1491 0x5a258bc6cf0d96 0x8ac4dd41698286) (w 0x228c0c7847a9377 0x9b40d687230692 0x36c16d82dd046a 0x18d4003879c84db)))))) (q (q (q (q (q (w 0x1c8e0808adc800f 0x2032451c8c11291 0x1132460c277154a 0x4d2226c6fb136e) (w 0xc8c40182a113c6 0x12ac54187bf0ef2 0x15438a84cd0c96 0x200e375823705b6)) (q (w 0x155418987230269 0x11343c085528e47 0x277e10989de936f 0x9e413d81811399) (w 0x1c8a541c715061e 0xb6c0e581cf0132 0x8dc51986eb0f7e 0x2a960e982148e47))) (q (q (w 0x248a2b5c56b09b1 0xc40b94b1983fe 0x5ce37786248063 0x90640682411311) (w 0x1724377c4b10f8d 0x12c44ad480d8b9e 0x2c6e27e888292b7 0x2c7636186bf0d7a)) (q (w 0x147a58fc06311e9 0x8dc2e089bb08ee 0x180c5744b21898e 0x2c8e3de82dc95d3) (w 0x1b8a479c06711e5 0x11dc4a34b2589fa 0x4fc52e4b2784fa 0x16b415082a5065a)))) (q (q (q (w 0x16b60ec86d2827f 0x26e24d8c6ab1361 0xabc39549b98126 0x222e199888a8e57) (w 0xcd2245c4530915 0x4b44464335879a 0x275e09689d6911b 0x2932098c131147d)) (q (w 0x4bc10c4a3f822a 0x231e15288c68433 0x4c2445c3611115 0xa744ea413188ae) (w 0x212c015858693ab 0x161e0e787788057 0xc42109c21312f1 0x25f4585484b853a))) (q (q (w 0x247c003497984f2 0x247e22689790542 0x12c444f80fd0a91 0xb740e7884292f3) (w 0x18c43f497d9286 0x1c8c587827c949b 0x6dc07c80130122 0x8dc37582db00aa)) (q (w 0x262e20c898a8e47 0x1b12587c1ff0b91 0x2222594c6770dea 0x3943064b2b8642) (w 0x2cbe20f85f8965b 0xb6447880f7026d 0x8d44f04b3185ba 0x14c43e189a693c3))))) (q (q (q (q (w 0x109c1eb84389667 0x2cd63eb860c87af 0x231a59bc4010879 0x2a620c5c1430316) (w 0x250c4f584c10b0e 0xc742bf48c78e2a 0x28b4250816106f2 0x586258819f0ef6)) (q (w 0x122423f84870a0e 0x14c42978ad1134e 0xbac22884468aff 0xbae2588a2d0dfa) (w 0x1602223cb2110a5 0x2a66402813d0846 0x1bac18981cb1571 0x82c1b64b399096))) (q (q (w 0x2cf6265836c9677 0x26b2000c001044d 0x2c72113c5311666 0x171a58ec6c305de) (w 0x2d0639e8b3f8faa 0x17442f589ab0bdd 0x2d16264836c9687 0x2d1e2d888850ba1)) (q (w 0x262e439898b0ee9 0x17221d5c3ab0b01 0x135c25888f500c6 0x2d2e58f85cc9693) (w 0x20325a6cb1f0b8d 0x49c5a58b4d163e 0x2d2e0f8830b06da 0x271c35d87f30d5d)))) (q (q (q (w 0x22c4449831f0676 0x10f421c8419084e 0x25e408749c78f56 0x1af42e3860500c6) (w 0x14964d6847f0a4a 0x149426b895b0a59 0x269c49185ce8a4b 0x26b449145258a4a)) (q (w 0x11fc3554b4d8b96 0x26cc2d280070a5a 0x44406d80a5115a 0xa741508071021e) (w 0xdb42668b0704fe 0x112c4dd851e969f 0x111c1874b51846e 0x8dc5a8864b140a))) (q (q (w 0x1bbc4ff4447969e 0x281610581f11362 0x2940f387bd05ad 0x2814115827904ee) (w 0x1fd40f741e7930e 0x79e0f3830e8f7b 0x2ec09b81b10f79 0x8d41158939014a)) (q (w 0x11a40a7827704f6 0x1b2436189a70886 0x1ef636686bb0d4e 0x273413c8aa305ad) (w 0x65418786b70416 0x1b1c22184b1093e 0x1ef40f386cb0d82 0x28120f3c447130e))))))) (q (q (q (q (q (q (w 0x11fc50742d78412 0x1d23dec5a50a5a 0xb64028826f11de 0x272409381a905ba) (w 0x89c1f682d70626 0xa7415087bd0352 0x1d622381e704fe 0x119c088833d10f9)) (q (w 0x1b0c4d380610886 0x8244e486cd0d92 0xfb43de81a900ea 0xa7413f8447044e) (w 0x157a03ac1e70542 0x43c08880850152 0x12c0d180610b06 0x6a43e4849f1392))) (q (q (w 0x26cc22184b1037a 0x1b042f686c7136a 0x1b2c31986a10d9e 0x79c14e82a100ea) (w 0x1d622381d90586 0x17040f5873f0a3d 0x112c03a89bf046e 0xc4203ac4470992)) (q (w 0xa8c0d1c30f1696 0x11fc4d141e780ea 0x24d44e686ab088f 0x261c0b189b313fe) (w 0x9ec0a7822b03ce 0xa8c4de8237016e 0x7c457d41e780ea 0x79c26489f50546)))) (q (q (q (w 0x1c7203ac0750546 0x18120f3c1d905ae 0x203216bc673163a 0x7c408f82d7138a) (w 0xc440d18075041e 0x1b1c49f85cc8abf 0x7c4107855f0d9e 0x14920d1c30f0346)) (q (w 0xfb43de89c70422 0x9fc0f3836d044e 0xc2c0f882a1053a 0x26d458b45258346) (w 0x14960d180750a4a 0x22322afc11f138d 0xbbc54b45838096 0xe8421e811f1316))) (q (q (w 0x256c362867709aa 0x14b411383ed09fa 0x2a5c58083e88e3b 0x110c3f7855f067a) (w 0x1c7436686c90cf6 0x89c1f6847f0a5a 0x1c760d1827f00ea 0x1c741f6855f05ad)) (q (w 0x68c13f8075044e 0xf2c282871085af 0xbbc40285490702 0x141452b860a8a0b) (w 0x1a8431984830902 0x6f422184b10d6a 0x14141c988728a0b 0x26cc2588443093a))))) (q (q (q (q (w 0x1b3c36086790d8e 0xa8429282d70d96 0x68e03a81a3053a 0x1f1a16bcb2f0a99) (w 0x2cd21c9c4b11186 0xc4413d811f014a 0x173a282c1df029e 0x7c40ff8315024e)) (q (w 0x141633d8b150a0a 0x49c58781271691 0x11fc28283930622 0x8bc3fd82788a0b) (w 0x19ec292c1e7045f 0x149433a455f861e 0xdb42af8393061e 0xe4e0d180750a0a))) (q (q (w 0x67c17582ed1171 0xdb411789b08a0b 0x189c26e81f10a0a 0x1b0c33986bd061e) (w 0x8be0d180750726 0x136c1f683a10879 0x5821c9c47f0e02 0xbac1f883ef0276)) (q (w 0x19cc35e85e70afe 0xe4c31386a90d86 0x1d412f81e706da 0xa7413f81a309ba) (w 0x8bc18581f10546 0x141c21085468277 0x13541d483aa82c3 0x19bc25882f9027a)))) (q (q (q (w 0x1bbc10286170cd6 0x16f42fc816105ae 0x12c423f8127023e 0xa8414e893b037a) (w 0x1d4117813b0626 0x16cc03b86f282c3 0x262c093811f05de 0x135c18983ed10e6)) (q (w 0x9fc25881610e02 0x1de23f813b045e 0x1b74177841f0181 0xc4c08f860701de) (w 0x1dc33a85e90e02 0x8bc151827f00ea 0x1942e740778276 0xc4c0938af90183))) (q (q (w 0x1de09d807500ee 0x12c442a8a570c09 0x1dc36186730d7a 0xb4203bc13b00ea) (w 0xbbc20f80e514aa 0x182c4e988048277 0x28b423181de82c3 0x82426b836d0eb6)) (q (w 0x26cc08f831303e2 0x58452c829d0542 0x1b3c36384b10cf2 0x68e07288d682c3) (w 0x1d403b81610d81 0x23d457f810e80ef 0xc440b0c12700e2 0x1dc03a84c906da)))))) (q (q (q (q (q (w 0x19dc27e8af283cf 0x7fc5a6420584fe 0x171a117c4fd12ba 0x14b423f873d1472) (w 0x1dc5a28127045e 0x8be0f3807504fe 0x14b426d8a7709a9 0xb5e23f86d50dae)) (q (w 0xb5c35f89ab0c09 0xe8420c8b4307e2 0xfb4151843d0872 0x8bc102827f044e) (w 0xdb2102c07503ce 0x8bc3de82050e36 0x79c13f82a1053a 0x8be44285ce840b))) (q (q (w 0xe8443842eb824e 0x2ccc1f682eb087a 0x269c33d860d0d9a 0x79c13f8075040a) (w 0x49c58c85bc840b 0xbe6538867308fe 0xfc421e83a105ad 0x176c1c9c70107da)) (q (w 0xcea1d4c27f0ce6 0xb5c1a688010776 0x179421e87ab0742 0xb5e380839307da) (w 0x141c28488c91531 0x14c42978489090e 0x23240fc856a8727 0x10642a588050a12)))) (q (q (q (w 0xfbc21e84390742 0x6f41c983ed07e2 0x181450785e705de 0xb5c31386950d52) (w 0x7e61dd8800837b 0x9fc17c81bd0751 0x79c15082a3053a 0x814264836d065a)) (q (w 0x18920dec07500ee 0xbe60728861042e 0x257a1c9c2ef083e 0x259c38083ed03f2) (w 0x1b0c33d860d05d6 0x9fc102832d037a 0x2a2a0dec07503ce 0x221c1be41e78286))) (q (q (w 0x81652c81bc83f3 0x22c4449831f0675 0x10e43de84270292 0x89c1f687ab087a) (w 0xa7413f81bd023e 0x40a102c2050542 0xe2a175c8410fb6 0xbac3c2842b011a)) (q (w 0x171c0e8806707ae 0x1aac507811b0626 0x9fc1b6832d05ae 0x132415082a3053a) (w 0x8140de8a59023e 0x7c4491408d80ee 0x297408d83130b9e 0x269c08f8a590542))))) (q (q (q (q (w 0x6f4102808d0d76 0x1324565836c811b 0x1d433c80770c16 0x28ec1b64077811a) (w 0x26cc08d871b0b9a 0x47c188829d0542 0x23403a867900ee 0x1de583836c80eb)) (q (w 0x17244ae89790b65 0x7fc2c4408d8b96 0x1c408780db011a 0x2452102c127037b) (w 0xe9c05380a901ba 0x1c42e781110faa 0x1a9430685ef024e 0x1dc151836d040a))) (q (q (w 0x1d4263846104be 0xdb203bc0750996 0x17a20b0c07702c2 0x24fc3e180790186) (w 0x2bfc0468b29074e 0x24fa03cc071021e 0x1e4492408d83fe 0x19ec117860c80f3)) (q (w 0x49c263807980f2 0xdb40b0827f0546 0x5a203bc07700ea 0x132c03b40c38542) (w 0x28cc09f407780ea 0x2ec05c851f1396 0x2c444e089bb1642 0x4fe26382370996)))) (q (q (q (w 0x2c5409388f30b9d 0x131c49f867482c3 0x29c41b685bd1202 0x1dc09f836d024e) (w 0x131c1b6816100ea 0x132c03a8077027e 0x586188807780ea 0x1f943ea80a504d9)) (q (w 0xa740de86390b9e 0x113c0b0836d0542 0x18e20b4c075098e 0xfb421c84190fe6) (w 0x239c58485a513fe 0x1dc03a84c702d2 0x584150829d04fe 0x27fc3a2893a82d3))) (q (q (w 0x87a0dec21115d2 0xeb4392896d0f0a 0xa740de8312840b 0x18e20dec36d0542) (w 0x1e40dec1bd11ce 0xa8c14e827f00ee 0x5a41b681610542 0x16f203cc075098e)) (q (w 0x1bcc0b0c675127e 0x173a0b4c82b00e2 0x5a410fc6c910de 0xc4414e82a1037a) (w 0x1e4263813f06da 0x1d4265807700ea 0x5449f85aa80ef 0x561eb83c11042)))))))) (q (q (q (q (q (q (q (w 0x3dc00a87d50b9d 0x72c4f0810301b6 0xa743e5821503a2 0xc4418981f10542) (w 0x271a00ac4c7023e 0x46c03ccb0907da 0x9fc14e82a1002a 0x131c09f811f0622)) (q (w 0x29fa00ac07700ea 0x6740cb82cb0912 0x1bd40f0810f0a5a 0x44413f80a9014e) (w 0x1da054c4fd11ea 0x2a42f4413f823e 0x18ac34c86ad0d8a 0x20ac03881610dea))) (q (q (w 0x7fc37a40a986da 0x2a4364867b0b9e 0xa8c1b6846100e2 0x1d400a813f0622) (w 0x1e2054c075098e 0x30c188827f053a 0x46c00a8075027e 0x1d426380770152)) (q (w 0x1e14489833a80f3 0xefc13780a10716 0xdd419684f3128e 0x2e457181028153) (w 0x13c45934161814a 0x2a423a816107d6 0x8540e8814907ae 0xa8403882a3053a)))) (q (q (q (w 0x58644e833a8153 0x1d418880a90625 0x20ac37a40a986da 0xa7449d89ff00e2) (w 0x2a4109811b0622 0xdb409f8079098e 0x132c03b8075002a 0x2342e6401580ea)) (q (w 0x1b1a03cc12700ef 0x2c0c32784c700ee 0x193c26386c700f2 0x132c00a80750d9e) (w 0x107c4d5401580ea 0x1de3d9883480eb 0xb64137893d136d 0x50418784c30b0e))) (q (q (w 0x25f4421894313d6 0x16e203cc7151376 0x24943278649138a 0xc2c54180a513be) (w 0x1e44a0871503e2 0xa8455c408d802a 0x2504046830f134a 0x231a046c01500f2)) (q (w 0xc4c42583110542 0x544018015011a 0x27545518274811b 0x27344f582db0616) (w 0x1c54046820b0412 0x47c07c40a9802a 0x161c50089c900a2 0xa844a18ab912fa))))) (q (q (q (q (w 0x1c54054830f134a 0x27aa054c08d002a 0x132405483131096 0x2ae2054c015011a) (w 0x145c0f581a91026 0x132411b86eb0896 0x23600a808d0152 0xdb40f8830b1599)) (q (w 0x2694513891e8153 0xdb426689410152 0x1db2054c015011a 0xa8450789b308fe) (w 0x212c18881f104fe 0x13344a080a90626 0x271433c40a9802a 0x117431a84f48237))) (q (q (w 0x4fe26f85511396 0x46e480811b0b79 0x5a60388b410de6 0x2341b6811f024e) (w 0x65c5828314832f 0x2c04003419d86da 0x5a4108893b15d2 0x5344b6400786da)) (q (w 0x155421d87dd154a 0x117c28a8007085a 0x13344258313027e 0x2a40cb819d0542) (w 0xc52003c015011a 0x20b438040a98416 0x5a603285cc827f 0x65e33a886f0b79)))) (q (q (q (w 0x9fc27d89871291 0x171a0cec7010dc6 0x17320dec6bd10de 0x6740e8c6c710de) (w 0x5400384c9037a 0x1c1c0f7419d824e 0x9ec13e830b0b6e 0xfa419e8739029e)) (q (w 0x1bcc052806107ca 0x13241f681970dba 0x6740de81d1002a 0x1c264808d024e) (w 0x10b40d18ae8833b 0x4fc1f684390832 0x283c4ff893b1366 0x674425871b12f6))) (q (q (w 0x5400384c9011a 0x27ac1508b38800f 0x23642583130622 0x1c263872300f1) (w 0x78203cc11f002a 0x1c40cf810f15fe 0x22142e4413f86da 0x131c0cb813f0c0e)) (q (w 0x1e4093811f000e 0x15541c4878480f3 0x84c473893a827f 0x29c442584c7032e) (w 0x131c03c808d06da 0x1c2658015000e 0x1e611a89ee800f 0x147a046c0911331)))))) (q (q (q (q (q (w 0x8dc3f4844b116a 0x8dc3cd87a88123 0x8d405c879c832f 0x4e44df8aae833b) (w 0x26c36c41a3865a 0x2a1416e41bd84fa 0x8263a5868683a3 0xc1416780a50dcd)) (q (w 0xf344c7422f821a 0x2c7a136c3c10662 0x9d60fd874704fe 0x1a14344846d0d0d) (w 0xa8636e8668853b 0x2862136c26d11f5 0x26c40f42a386e2 0xd6c1af80d68597))) (q (q (w 0x24604881a285af 0x26a20d1c0550dd5 0x26fc4f142eb812e 0xae002802a86b7) (w 0x8e611c83bf09f1 0xf821bac3fb1455 0xec21bec323063e 0x7f40f1438b9116)) (q (w 0xeae1fd837c8753 0x25921d6c78d0f2d 0x32e08c80cb0aee 0x1dd21e6c20710b5) (w 0x1e5427a444f85ee 0x1d02231c5390f6e 0xade0a58145056e 0x19ea261ca530b75)))) (q (q (q (w 0x14162fc8675089e 0x23e228ac35907c1 0x145e19283230026 0x1952290c4ef0a41) (w 0x235c36445258eb2 0x197405585e48a8f 0x15ae05587e48abf 0x46408e85db0b7a)) (q (w 0x198457586bc8aff 0x16de1d988068b13 0x182c2e888150bed 0x235c16487748b73) (w 0x1b72164c4b10942 0xdc416446498156 0x193e38c88608593 0x193a352c1f114e5))) (q (q (w 0x193a36ac0ef05d2 0x1b6620c86d781de 0x1a1a373c44100ed 0x193e32788d705d2) (w 0x1aba37ac2c90c0d 0x582164c96d0592 0x3bc32741618e76 0xbbc17c464f8832)) (q (w 0xd642db83e085f3 0x10f416483b10e23 0x1bd4213842b023e 0xb26327841905f2) (w 0x106417c86d50bf5 0x20d419e87f08c9f 0x201c34283b307c2 0x109c36c82e9098e))))) (q (q (q (q (w 0x1b6616484190c9e 0x1a2a38cc3af0879 0x1b5620c86d90daa 0x259426385b71001) (w 0x147a2dbc2c90832 0x8f236cc14b08b2 0x52c36c871d877e 0x131c38888df1002)) (q (w 0x10642db811f087a 0x1b5400382c90586 0x28ac4b985348593 0xa8236ac4270856) (w 0x201c1d983e5014a 0xb0c20c86d705d2 0x1c465388b3c8daf 0xffc27c80930c51))) (q (q (w 0x209c3cb43ff87ca 0x18a6515841912ca 0x181a391ca2b0f2d 0x13ca39ec2ef11ae) (w 0x1c72237c53508de 0x14e427984f50556 0x1cf4314471d864e 0xc4a314c41901de)) (q (w 0x28407d895703aa 0xa9415983bf017a 0x10f44f483ff0dfe 0x144c314811f11be) (w 0xb0c22587b30e3a 0x1c4416486d71456 0xd8c08f8a788143 0x28ac404853512ca)))) (q (q (q (w 0xffe05585f683ab 0x3ec4ab805d0205 0xefc27580bd0006 0x1bfc15282b307c2) (w 0x237c21e89e906b2 0x75428985b7023e 0x1b5c51582c30142 0x25a202ec7110592)) (q (w 0xf82050c2b10f32 0x3ee1e783d908de 0x131c081cb2d0a8d 0x1b22164c05d0832) (w 0x9c2237c411098e 0x11ba138c53b0996 0x109c21581610766 0xb2602e84190592))) (q (q (w 0x183440083b31091 0x174164841912ca 0x11be47285ce8593 0x25b423745b7823a) (w 0xb2421385b7087a 0x1aba02ec05d0d76 0x11be1d982c98822 0x17942dbc2990e01)) (q (w 0x270c35b86830d56 0xfec1f687110c9e 0x1bd2314c05d07fa 0x193e20c84c705f2) (w 0x1b641df80070479 0x16e211ec14b0e76 0xbe4305860508fe 0x8f44e1864f000e))))))) (q (q (q (q (q (q (w 0x10641fd83fd0c52 0x8f602e83ed0586 0xdb2105c20b12d1 0xabc05442f9841e) (w 0x16e639688368153 0x1c380828d0ccd 0x1a3408184c70d86 0x270c36785ef0b72)) (q (w 0xfb420c83fb07fa 0x17611e86bb00ba 0x1b24225888f1069 0x104442486068207) (w 0xecc3fd83e4847b 0xebc3fe423d847a 0x10b420c823c875f 0xd1c378423d80ba))) (q (q (w 0x149413386548b73 0x23e404984f88c53 0x2ec322464f87ca 0xc0e0fe83028c8b) (w 0x32c27a826f08c5 0xd8c485844b0812 0x28ac2bb8713091a 0x112a36bc50f0a6a)) (q (w 0x1c62327c64f02c2 0x132456a46f5824e 0x1c4a11ec23d0e33 0x11bc39d471d87f2) (w 0x1cee38a871c88df 0xc2202ec23d00ba 0x2ac150423d91a2 0x2c0439242a18bba)))) (q (q (q (w 0x4c004800f0b36 0xcb61d5832c8b37 0x17602e859b085a 0x166e32a80ab1539) (w 0x17721ffc3ff0ba1 0x8dc3fc459b8b36 0x1f3c2fd473d8fbe 0xc123a2c6870e7f)) (q (w 0x1414334474b91a2 0x1a343ba86868a0b 0x2af457047598e96 0x1d643a2875b91aa) (w 0x1e2403c47598832 0x2b7402a8135036e 0x1d6411b86eb05b6 0x141426580e3085e))) (q (q (w 0x1d664b2841900ba 0x3843b6c4110c0d 0x20d43c6c3b30826 0x1d6620c87590896) (w 0xbdc3cac7cf0d91 0x1e363c688008f2f 0x38430687750c0d 0x4c43e4460f8c1e)) (q (w 0x1d841b887f30406 0x1834305860705ea 0x1d1430788d50f2e 0x11e4299460f8832) (w 0x8dc05b827d07d2 0x1e341fe84610c1e 0x1d641fe842f12ca 0x11e620c805d0a0a))))) (q (q (q (q (w 0x1fcc20884fb1065 0x11d4400453386e2 0xf3c3d983f307c2 0x203a23cc96508f2) (w 0x259421988010766 0x1742fc867b098e 0x16f403f810e8c1f 0x38418387d503e2)) (q (w 0xe3c33485f905ee 0x17433d842f070e 0x11e4263885d0c1e 0x1d6c3a5407f92ca) (w 0xb822cdc59b071f 0x7840ca84ad09e2 0x166c09180710b5a 0xecc20c841301b6))) (q (q (w 0xb861c683850992 0x12ac3d680db0825 0x38c20c82e10e7a 0xecc4b2842f0992) (w 0x217403f84331002 0xb864b28479098e 0x1a2c34285250e01 0xb844af4385871e)) (q (w 0x11e44b284c710ba 0xf7c56e879c85c3 0x1fe425584f70f5a 0xff41c282370e7a) (w 0x132407182e107da 0x131c42e842f00fe 0x1db203fc96508f2 0x11d403b42e1901e)))) (q (q (q (w 0x1de1e783f307c2 0x24921c2c7950c19 0xecc41a84750e1e 0x38c03b838505c2) (w 0x1de4b284190996 0x20d41d982e10205 0x106403b844b10ba 0xbec2a6407792ca)) (q (w 0x142428388c90b02 0x189c30284870912 0x1c04298852f0d2a 0xfb420c882d15a2) (w 0x44443f83fe870b 0x21b21c7c12500e2 0x182c33283ff81c2 0xffc33344758bda))) (q (q (w 0x11d41c2860d0bde 0xddc1c7895f07fa 0x10bc264896501c6 0x1fc4b2885d002a) (w 0x16ca00ac077098e 0x16fa03bc607127e 0x1dc397868710de 0x174203fc0ff0b5a)) (q (w 0xe1649685f7124e 0xe142fd88570d0d 0x68c07c438581fe 0xe1411b884105b6) (w 0x38c282807f0246 0x259402e84190996 0x141203fc01507f6 0xfec39184ef0e42)))))) (q (q (q (q (q (w 0x106403f8823077e 0x1fe00a896500ba 0xfec51580fb07e9 0x16cc0ff807681f7) (w 0x136203bc0ff156a 0x38a07fc3a703fe 0x1de09384cb00ee 0x208c1d982e1043d)) (q (w 0x257c03f812700ee 0xfec4b2841901f6 0x1c43ae4077802a 0x171c0ac85ba80ff) (w 0x87e0da881681f7 0x87c2fc880f0cf5 0x13bc27584ad00ba 0x1e2c217838d0e46))) (q (q (w 0x208c42e83b3077e 0xfec5158077098e 0x18d200ac965002a 0x25aa03bc2330352) (w 0x229443c421f946e 0xb7403b82da85c3 0x16402d81b680ef 0x5bc05d87a880b3)) (q (w 0x15407a813482df 0x19d202ac6eb0f62 0x270c0b043858822 0x21321c7c4270856) (w 0x19ec20883b30dce 0x1b7a23ac4190cea 0xe3c1d9841909e2 0x16b456f438f88b2)))) (q (q (q (w 0x11e6080811d05ba 0x53c04a80f703a1 0x25b41b185ad08f6 0x132c1b68479087a) (w 0x237c1a2838f084e 0xecc20c82c91386 0x256213838f106a 0x1a1a0e8c0f50271)) (q (w 0x11d2164c68d0a66 0x25602e8015012a 0x237c246834504e1 0x1b540b08a2b09d6) (w 0x9c6213842b07f6 0x1bdc07a813505b1 0xb8645282e101eb 0x3d20e8c0f703a1))) (q (q (w 0x9c404a40f581ee 0x14cc33d4095802a 0x11bc00640f78cea 0x21e416e8749035a) (w 0xc4c188818701ea 0x10f415f899e801b 0x10ac21389c30de2 0x341a4846f030e)) (q (w 0x132c07b83130622 0x17420c811f000e 0x541388095002a 0x25620c8384801b) (w 0x237417a82f3107d 0xd3420988ab1486 0x198446f847f0512 0x18ac35686c70d7a))))) (q (q (q (q (w 0xb2423781030636 0xb8400b835b0822 0x20d41d980950832 0x54006844b0f66) (w 0x7f42c440f580ba 0x1cf41b684110592 0xecc04a841901ea 0x3422587b3106a)) (q (w 0x258c49c40f580ba 0xc44266894708de 0x106407a811f0626 0x20d41d98095077e) (w 0x54006844b0f66 0x1064299409580ba 0x1b7a07ac67b0cea 0x1bc41d9846309de))) (q (q (w 0x112c1708347005e 0x237c21584191456 0x3d426683fb1456 0x54006809500ba) (w 0x40e0d8813481ef 0x237c07b864500a9 0x25407a83fb1456 0xb8207bc01500ba)) (q (w 0x47c18984cd126e 0x23b41fd8a2b01ee 0x25402e801501ea 0x164a006c00d0896) (w 0x11fc3e38651108e 0x19cc12885070a86 0xa2426388ab15e6 0x19ac33786170ca6)))) (q (q (q (w 0x3204ac67b0cf2 0x106404a40f58992 0x19c446f834d0cd2 0x3de263800c812b) (w 0xbcc0d38153120d 0x22ac0f081e305ea 0x7f407b867300e2 0x191442086190082)) (q (w 0x270c46f834d012a 0x3424c80150832 0x19ac33786170ce2 0x19a41b6867b0cf2) (w 0x2852020c0f500ba 0x131c32985bd1202 0x270c46f80070dea 0x174338800d002a))) (q (q (w 0x10607a804106da 0x197c51f847f0985 0x2560fe8abd047a 0x25450b80710751) (w 0x3de14487a6812b 0x16741d988dd0825 0xcf41a0844907c2 0x11fc0ac873908d2)) (q (w 0x19f4342868b0caa 0x137420c80950c36 0x131c1b689c30932 0x25600a800d01ea) (w 0x1bfc2dc8a251661 0x10f43d08187057a 0x1bd418988a70622 0x270c46f8095023e)))))))))) (q (q (q (w 0x10ac07a8041001a 0x9fc52c4095802a 0x85c07b82650d06 0x1adc36c847f02b2) (w 0x254355865d0c8e 0x5407a800d098e 0x19140e88090812b 0x1cf44e188df1082)) (q (w 0x25411b84c70db2 0x1040068015084e 0x12ac375404181ea 0xf3c1ec8a348123) (w 0xdb40fe8aea812b 0x74632986690992 0x1c6c1b689011425 0x27a428982b11276))) (w 0x1bd453c85bd03aa 0x19cc32981d1023e 0x237c138800d00ba 0x74600a83fb1456)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,16644579511),(6,1135040712465424578),(8,1026919682631073939),(10,1135040711592788124),(21,133050974462087),(22,68915671629080378624761991),(23,14497235079),(24,1035937327380496551),(29,55616823422429918951276689),(32,1135043461848473794),(39,6494024117452704669832),(41,14497112214),(42,8965991420967171367046),(43,111612980969628),(44,8633859946850014077069),(46,16309264443),(58,563016481592795165),(59,8966144543353965183130),(60,102816686727315),(63,56628540203050),(69,282270278373146871828672757766),(70,7158178969947026382982),(72,1094503917302538423),(74,1094496219781619895),(80,1121515067424448672),(84,869290946692645017),(88,14462490561363849658374),(96,138548129792015),(97,8929264569304701395113),(101,616567589962094734232985477271),(113,133604085973038),(115,14351864159359312551942),(117,2028404386283927211470834052063238),(120,14942159969718018203654),(121,76171514204269010885206166),(122,1135040711592788143),(123,73446708122085550532780070),(125,8486322008206566809616),(127,7248142353),(129,7158178969948368552070),(141,9150422809262378401839),(152,37783396502000237560561704),(153,873790146729820294),(154,873792345753075846),(155,873796743799586950),(156,124804368777350),(157,68726657867805),(158,14905419600110310195234),(159,9335079442972916981954),(166,107214464712872),(170,544992186337779753),(174,10846928735012546469894),(175,10847144907794660253719),(176,73450766910244858015350978),(180,136349106503695),(183,1094501715594895495),(184,819750800968704134),(185,828762945139204125),(186,55012618834602977764950150),(193,55919534564749182701256838),(194,1121530463070388391),(197,76171514204247570341306537),(199,15638143161),(203,73450729886136376067539078),(206,8486344547653704114310),(208,2170465435547780508135207559380998),(209,1094477526070419595),(210,10994736874783114616842),(211,10994736881380184383498),(213,4929100957977402469016370397888576),(219,1053937981860438154),(220,1053944578930204810),(221,1053944579064422538),(222,8929174493463661822102),(232,76171514208766563869737142),(234,623997044435149726610372444353),(243,8929061902373466005673),(252,1393954483208407668336018004288269117213179938),(258,1026935624744222865),(260,1053947871424413722),(261,1121502421832769696),(265,869295344739156113),(268,2028404386284037923462673126735878),(271,972892980448223384),(275,76171477310779759725838392),(276,563008782662639633),(279,824194469963718682),(284,133605830877331),(286,1116992773347090480),(287,1089971177462849682),(288,599232499111769452597506064552),(298,116560246309013),(310,1089997563728380038),(312,9187573050425233391773),(314,100609676402705),(325,123617129618052973334986786),(333,1139540463399272642),(334,73148646198845033249505318),(336,864793393237590071),(337,7181221935),(347,1121522214183026840),(348,9150449853405433594033),(349,1116998273120780440),(357,116010826260627),(363,7416487435122425118868),(373,133605830647955),(380,106114751537198),(381,1000293334364073782189368819741),(385,35738154893359),(390,869295894763405457),(400,13691871370),(403,1121530462130938039),(406,16913424579),(410,14295916688),(417,1468229558985113672),(421,126457260597382),(437,1049431081818857606),(438,1425454),(439,68727194738717),(441,16711827606),(442,2040037),(446,1769667),(448,58830449516621),(449,134705611301043),(453,9298280542511763652752),(457,133599051866141),(468,35737282330638),(469,2040003),(470,623997044361362754164160659656),(471,118760745934993),(475,9335174031210347692209),(476,1522279351851835410),(480,133055135768722),(486,7248289809),(489,34760307036575336273035270),(490,9298276039463033053394),(491,117108727062668),(493,6789212565475876470904),(494,1103480874954039442),(499,115462009700441),(506,9187573049875947495624),(511,3691225113),(512,1026940025743884441),(516,9335174022962534170784),(520,7181402194),(546,194620672491619),(547,544998784011919398),(549,15705358563),(550,1117027414004105366),(551,563008783467946013),(566,517972787932479526),(567,133606368125020),(568,1139547610359202005),(581,297137347494716228791800496162),(585,136355080093896),(586,128108541313192),(587,136355079848104),(606,2515288693821595256373964144181282),(609,819734303998484534),(610,130307833036972),(623,139104597401773),(630,486447590205251631),(645,13724918087124272185396),(646,13724936103172250435636),(650,118761350373577),(651,133603750527158),(652,1139547609419653304),(654,623997043402050974995499638963),(655,9298276039463032750258),(656,75264598447100660375011507),(658,9150449851754151936057),(659,7121163854919699726416),(667,1425559),(670,1121523865061097589),(672,237585),(675,1135035757280067610),(679,95667175825468),(684,14351864145614343323654),(685,563016481592983602),(686,14499438098204019736582),(687,125906296438807),(688,14315123789751604543522),(689,2312442300355490579888528234397714),(690,14942159955973048975366),(691,15089733908562725388294),(692,15089887040847405711394),(693,3691192337),(694,14499591230488700059682),(695,2150183021712667094620374800023562),(696,14794739135668052885538),(697,168799994745461830155495944966730982686754),(698,10884029392041627942946),(699,1139547611231617208),(700,3186987),(702,2434178864865468816020628893401122),(703,837758051913515063),(704,14942313105852063088706),(705,247610677356250354299502420008),(707,1067478468093370536),(709,3350845),(710,1035908187906162790),(711,68723839270941),(712,1769489),(713,15052993570294320398402),(716,1089951383434608754),(720,1026919682966642856),(721,463901001410535466),(722,76171477310752275358351477),(725,1053922586415644778),(726,105562780344367),(727,1859759),(731,544992185666773017),(732,1026932878716641415),(736,1094477526137757862),(746,810742502202212376),(761,130307833077937),(776,35737819275289),(778,819735405792378934),(780,837749804301860922),(782,864771402066083904),(784,1121530462131069129),(786,68723436568605),(788,74960485185570012660121622),(790,4464634542775027114045),(792,4612231017761222754369),(796,1135006073687965820),(798,563016481593065532),(802,118760746180743),(804,3959873561),(805,1094503914618151085),(807,4929204954915558095533148091138230),(808,15089887047994768236578),(850,12953198641),(872,136902151168176),(873,105564794388529),(875,626472924476845013411261071552),(877,35737282363409),(878,483350),(880,4362534929),(881,66528238952536),(882,126456320278555),(884,12550619179),(885,133603213631658),(886,4362534959),(887,563016481056284720),(889,483342),(890,118760746262673),(892,544971292731129894),(893,1117027414004408500),(894,66527701622825),(895,14027399318),(896,66527366414392),(897,3691192334),(898,1053944579265749130),(899,139104597393579),(900,68723839295544),(901,136904768422041),(902,1134987379708313724),(904,1892411),(905,1139536064882999490),(906,2072805),(907,64080595611984007657504902),(908,1925179),(909,106114617548960),(910,1139536064883138754),(911,14315123807345938333762),(914,1597590),(915,1139547611231699122),(916,1139547611231748312),(917,12953395353),(918,1134992872366907451),(920,8486340029205837258813),(921,8929061886975671803965),(922,1121502421899804825),(923,9298212941231439749181),(924,66527366266918),(925,139103053750466),(927,864776897543503936),(928,16711983288),(929,481918149437284378),(930,1053947876390699072),(931,35737886384145),(932,102816753819802),(934,2028404384168011861222355525255174),(935,14497226769),(936,481917598876090382),(937,9150639008432972570679),(938,828762947891413043),(939,7181320251),(942,463901001343385614),(943,463924642386993199),(944,66524816007216),(945,1139531660124684344),(946,1116999922856960055),(947,14497259677),(948,30790016974873),(949,517946946456313882),(951,16980344941),(952,76171514204269013838307544),(953,869282697402212432),(954,68726658138172),(955,102816282927131),(956,1026919682631098536),(957,68726658039856),(958,7084252354570109820987),(959,66528238952504),(960,1026942225169875094),(961,9039931536143424225474),(962,125358889861314),(963,1121521666105114818),(964,1116998273120706712),(967,8634112159971199967296),(968,1121515066819739696),(969,136903694032953),(975,106115221422129),(977,9150454355355659141272),(978,9298280542513307254996),(980,1094477526070509718),(981,14497194144),(983,14765596832),(984,133603213631642),(986,136905573867689),(987,136905573990569),(988,819750799357165583),(989,8154384215269987958920),(991,1094498968359362743),(992,120960037953681),(993,563016481593032760),(994,35738087784477),(995,66527702081584),(996,68726658187338),(998,6174621755),(999,7181402141),(1000,7181451306),(1001,134702725243050),(1002,213009),(1003,3959660566),(1004,385050),(1005,1269774),(1007,1099011914909311159),(1008,98410049232918),(1009,237590),(1010,180241),(1011,136902151168160),(1013,1035925232752582790),(1014,134698295418968),(1015,66527366496326),(1017,68727262240860),(1019,1053945129088696492),(1023,68727597441077),(1024,1035946675645513922),(1027,6174687291),(1028,1121530463070748872),(1029,16711909584),(1032,15906570445),(1036,14026637416),(1037,134704335314994),(1038,139102986543277),(1042,139104933011692),(1044,133055404212295),(1045,12953321521),(1046,12953321529),(1047,121510599073976),(1048,76473745605103084304244904),(1052,5369315345),(1053,139104932823221),(1054,5369282577),(1057,9335169527061232910508),(1058,123617277192009961460531234),(1061,106115154485408),(1062,8389484642),(1063,1089973926376145066),(1064,66527366348848),(1065,73450729886136926427553966),(1067,8389484573),(1068,12549775387),(1070,1035949424625909954),(1071,13758603409),(1073,7181303825),(1074,139104933011676),(1075,139102986608851),(1076,544999332492271641),(1077,139102986576077),(1078,3691200537),(1079,876561),(1081,68726658236496),(1082,1237006),(1083,73146875099735434166681735),(1085,8929291613992276902068),(1087,237582),(1088,14462490573459618586630),(1089,68727262240828),(1090,3959660561),(1092,1090000867967975594),(1093,1135044011537080521),(1094,247605539200129040543652315146),(1095,14160846940),(1096,563016481593196636),(1097,133055404212422),(1098,139104530219221),(1099,118760544854169),(1100,1237018),(1101,10067058759),(1103,563016481593188444),(1104,9335147005764091469994),(1105,139104597393585),(1107,129205166907531),(1108,68723839295536),(1110,129205167038618),(1111,102816619479187),(1112,16242057417),(1113,133056410878153),(1115,9335110972568019468482),(1117,1103514961828012178),(1118,1139547609419415733),(1119,139104932954293),(1120,8486371569801828384942),(1122,4243233079294842822703),(1125,2150183023526277184971203076702218),(1126,102816082509963),(1127,13288808598),(1128,1116992773347090489),(1129,873792346357121158),(1131,7181402138),(1132,309521583849251543470790049826),(1133,68725651284021),(1134,1823994135250690054),(1135,1026942224498704541),(1136,8412688189493700214941),(1137,74960116241692341310070841),(1138,483345),(1139,106114483224721),(1140,133603213394067),(1141,139102986313901),(1144,12550750355),(1145,3154460689),(1147,873796744135131270),(1149,126457931284614),(1150,16616688737389691836617105506075492358),(1151,68723839295505),(1153,1121515066819969072),(1154,15369437304),(1156,517946396499173414),(1157,15638012054),(1158,26391433494545),(1159,9335169523211398766746),(1160,563016481593163832),(1163,522480785875066930),(1164,9335174031210079281335),(1165,139104597401805),(1166,1139547611231772898),(1168,573457),(1170,385046),(1171,3691372569),(1172,463901001410535438),(1173,4362567727),(1174,68723839197213),(1175,1171482),(1176,562985691509047338),(1177,163425616307353245215308726278),(1178,1089970077414260850),(1183,68726657777681),(1185,1139547061408858292),(1186,864790096045736000),(1188,139104597393580),(1189,130307833036971),(1190,102816753819818),(1191,115460466196614),(1192,7181303878),(1193,7181303822),(1194,100617260753031),(1196,8929066406522781909138),(1199,1135025867581554844),(1200,8486321992267675230262),(1205,972892980448002194),(1206,1026937277300359313),(1207,544994935452475439),(1208,8929260078351202803912),(1210,1121502422369714342),(1211,1121523865061171383),(1215,9187451432342224560278),(1216,14295900304),(1217,138554169589835),(1218,1049465171511754946),(1219,106115221545133),(1220,8929061902373466046630),(1222,1139544861848543404),(1223,1035946674974015622),(1224,7969822195093433688199),(1225,59378997141521),(1226,16711688345),(1227,9150454355355390812312),(1229,3154329622),(1230,1026935077941559456),(1231,564564738694185799157019934888),(1232,136902151151776),(1233,517972787999858726),(1235,1135043460975263849),(1237,4612231017210392829981),(1238,1117025763930816617),(1239,1117021365884239977),(1244,12550594707),(1246,101167352135833),(1249,1026942225639555229),(1252,56524108186546687029100686),(1254,8412557571359201657000),(1255,8412526040113757872262),(1256,133050571571281),(1258,7121285486199667286183),(1259,247606446115881703097323814922),(1260,9150404784419448447030),(1261,136902151102633),(1262,819751347838361654),(1266,1139532212162674826),(1267,76473708779200820555489452),(1268,136903225057464),(1269,9335169527061232910513),(1270,2028374673607142817089751238328326),(1271,101167352135827),(1272,14027382798),(1273,9298280542513306992820),(1274,106115221553305),(1275,106114684625049),(1276,517946396499173398),(1277,9187500971938058436776),(1278,1121521114201645228),(1280,102816082665619),(1281,8412526040113757782171),(1283,1139547611231748280),(1284,102265050841115),(1285,1053942373731975182),(1286,810742502202146832),(1287,1035926881885814886),(1288,3948067134974747607087),(1292,4966629423),(1293,136123914136696357036982884273683326713862),(1294,32439284244505),(1295,1139544311555645621),(1296,3221610534),(1297,35738154885145),(1298,873792346222944394),(1299,1237039),(1300,32989308665885),(1301,16711983320),(1303,106114617442449),(1304,12953444497),(1306,1099011913835569335),(1308,3154329617),(1310,2434178864865468816027776591470626),(1311,1026927378205712529),(1312,123314898185690955624579138),(1314,468430992672481327),(1315,136905573802137),(1316,563013182521401386),(1317,8412688181794434162833),(1318,3154354193),(1319,14160846907),(1320,270248417060904986),(1321,6979854353),(1323,12953452701),(1324,12953518237),(1325,14351864157160289263626),(1327,274752016621166614),(1328,112434676557185976996626482),(1329,68916889258320375925964945),(1330,1026941674339901585),(1331,11878801464),(1332,12953493657),(1333,3691102215),(1334,68723839295535),(1335,35737819275281),(1336,483375),(1337,12953452689),(1338,481918149437308975),(1340,9187505483784626897053),(1341,67128468243458542767206983551720685602),(1342,950361788171845811),(1344,1089998668676251814),(1347,517972787932512298),(1348,3221610538),(1350,8412688190043053072529),(1351,9187505476085763776657),(1352,101167352037399),(1353,9187505488733436133521),(1354,9335079443522135802001),(1357,1269807),(1358,1425430),(1359,960671696029278924051612762146),(1360,9187573052623585460403),(1362,1067450430144184464),(1363,1425423),(1364,11878653994),(1365,9150404794861318774800),(1366,66524816048183),(1368,8412544060560386654376),(1369,5369282607),(1370,385053),(1371,8412557569709464420508),(1373,1026923531458674856),(1374,66524816007215),(1375,102815746982026),(1376,35737886433309),(1377,3154403342),(1378,91812375379982),(1379,136349911810095),(1380,3959660558),(1383,100609676410927),(1385,864776894657552398),(1387,128652524740624),(1388,102265050841135),(1389,105565599039535),(1390,10470252679),(1394,34760307077106081101725702),(1395,133603213615258),(1398,63229100089386),(1399,1135035761172906038),(1400,9150639029324364988472),(1401,9150620990736599302200),(1402,11207573551),(1403,139104597393589),(1404,138550948364302),(1406,99517682008208),(1413,1035943375365660822),(1414,138550948364315),(1417,9298276008122253246514),(1421,563016481593188412),(1425,12550750230),(1426,563016481593155672),(1429,8929287110393790283914),(1435,8412652158497255063705),(1437,106114751733806),(1438,1892398),(1439,126453501706266),(1442,1925166),(1443,702645114417668120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575824,get4 s2575824 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575824 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c255852112d5 0x40408c82dd11d2 0x1ddc209410187f6 0xf841d984ef03c2) (w 0xd642d680710a6a 0x40453c896d06c6 0x28ac46f84270832 0x74407a836d07f6)) (q (w 0x40600a800d0082 0x72c256838305b1 0x7544cf832103a6 0x284453831314f2) (w 0x74407a8101023e 0x9c42158427001a 0x1041fd8a2b002a 0x47413a85bc81eb))) (q (q (w 0x74643a86fe8203 0x19a40e8810114f1 0x13241b6807111be 0x3d400a8a2b001a) (w 0x3602e804107f6 0x47c4bb836314f1 0x40402a800c8203 0x28ac46f80f50c8a)) (q (w 0x36020801507f6 0x19d200ac1fd1511 0x10a420c864f111e 0x106338871d084a) (w 0x19cc0ac847f01ed 0x19e4264836d098e 0x176a02ac6690ca6 0xd8c20480cb07fe)))) (q (q (q (w 0x15428785351216 0x19c438e87130ca6 0x34020842d0bf2 0x17408d405580ba) (w 0x27ea07ac4c906da 0x24742bb87b509be 0x131c33980f50a1e 0x1c7402080550dea)) (q (w 0x174338800d0e26 0x1562658a9c8083 0x1c741a283e9014a 0x3420c846f0e26) (w 0x13e405287e081eb 0x106420883b30f02 0xebc37085c881ef 0x181c070886d0bd2))) (q (q (w 0x3de225828901ee 0x40630587cf0d8d 0x11bc08080f70e89 0x87c27c40f78832) (w 0x1c7421480f68203 0x106407a846f0e26 0x1f3c33040f5801a 0x3d620c80f50bee)) (q (w 0x13241b68abd158d 0x16b448640f781ea 0x249c2ee411b8b7e 0x1c740ac811b075e) (w 0x3dc34186850e26 0x3d426384c906da 0x2ad42fb40f7801a 0x13241b680f70237))))) (q (q (q (q (w 0x3d6006842d01ea 0xb6c0d88add0269 0x3de1df84ef05b2 0x7464a488a3132d) (w 0x340eac7150e25 0x13bc56e82da843f 0x11ea138c1d1017a 0x5c4451836309d6)) (q (w 0x16e43958313087a 0xfa41df8271024a 0xcc41a284cb02c2 0x9c638a832f0f0a) (w 0x3de0e880f70201 0x1cac38d8a0300ed 0x287c26680f7024a 0xcbc3c282710896))) (q (q (w 0x3d40208715043e 0x129445040f7801a 0x1f6c487421f8956 0xdb4038821f0202) (w 0x15c25641018992 0xc4c10a8aa5035e 0x1bd408081250e56 0x132438a87130e3a)) (q (w 0x10407a80f7043e 0x2aa418740f5801a 0x3421680f481ef 0x4061fd86d681eb) (w 0x3d210fc187076d 0xb7a138c00d0202 0x209405e84a915ba 0xefc55084090196)))) (q (q (q (w 0x14d44c283631216 0x143c02083fb0e26 0x9c448e8459098e 0x242a065c00d01ea) (w 0x23c43898add017a 0xaac159858705ba 0x1e1c2bb85350f6e 0x32c2a88715071a)) (q (w 0x3407a850f0082 0x19d2020c00d085a 0x17420c85f90f9e 0x234a065c00d085a) (w 0x1c743d886eb0c8a 0x8e43ef845f0e26 0x2dc3c4894881eb 0x11dc1f484eb0b82))) (q (q (w 0x1c4c38e834502c2 0x10a407a84590896 0x32c0208095001a 0x32e0d187b0812b) (w 0x2542648ad906d9 0x586006842d00ba 0x254006809101e9 0x104003804102c2)) (q (w 0x25600681010123 0x1c4c29a8a271215 0x174338850f0e76 0x24404a84c906da) (w 0x32c09c4095801a 0x28d41df891902de 0xf7c13c40f58a1e 0x112c32589fd0aee)))))) (q (q (q (q (q (w 0x246411b8a3501ea 0xe3441240f58a1e 0x19c404a83270f0e 0x104048850f01ea) (w 0xf9a006c05d001a 0x1d94133852f014a 0x4c3df8615063e 0x13e410b8009001e)) (q (w 0xc9419184f309f6 0x10cc3d140418d46 0x143c020837d07fa 0xcb450f87bf09e6) (w 0x3419283230cda 0x21744b8400d80ba 0x22ca020c00d1002 0x4d202ec8df1386))) (q (q (w 0x24613e89550172 0x25608686dd1411 0xaa07ac147109d 0x8b44f740298052) (w 0x1b3417b86088057 0x58648584948203 0x23f20b7c2070b95 0x214024802102f2)) (q (w 0x44408781e303c2 0xa9c49a40218496 0x8b60bf848a8347 0xc1a11cc5550d99) (w 0x432010c3090042 0x20e05380c70106 0x29e15782a91269 0x1bd201dc03b1269)))) (q (q (q (w 0x67c16942718816 0x15e02b888884eb 0x9e40b582350265 0x13f4346413384f6) (w 0xabe0f1836c8553 0xab615a82ad0ef1 0x10e2158c8d10a49 0x34a15ac42d023a)) (q (w 0x253429c42bf8146 0x27942aa42c98a36 0xc6e038802085c3 0xafe1988361057d) (w 0x127a190c2ab061d 0x8fa193c7c90b06 0x102c1d7432d8136 0xd6e53287130693))) (q (q (w 0x9a412380870ac5 0x80c100830504ca 0x146c4a443618612 0x12bc3164363828e) (w 0x1f4c2a8438389f6 0xe360338020870b 0x19521c7c3710941 0x22142fb43af8986)) (q (w 0xf66093811f0b76 0x1d321efc7ef0d09 0xb44022801b0336 0x164a1f3c10d021e) (w 0x16821d1c3a50746 0x10461898311030e 0x640e2824f0e99 0xc2404180c702fa))))) (q (q (q (q (w 0x10200cc1110192 0xc12041c80b07f6 0x2c8a00cc0430032 0xa2433440c78362) (w 0x29a455b40c98cf2 0x71611082d282fb 0x1a62127c1fd03bd 0xb4e18c831d093a)) (q (w 0x43a215c3cb0a15 0xa0414282e501d6 0x4441848307015e 0xb3c171856081d7) (w 0x2a7a224c10b14b6 0x1124086826701ce 0x1ac03782198432 0xc2407582e5050a))) (q (q (w 0x4643d740eb860e 0x10b408c843a8893 0xc44129841088c7 0x101c20588b688df) (w 0xcc41b3851c8817 0x8ac11b89f3092a 0x8d41d5813686cf 0x10a440e41378176)) (q (w 0x11d61e883c08757 0x14ec23a84cb1309 0x9bc11b83fb0a72 0xdb411a8137001e) (w 0x6d402b426f944e 0x6b60d681d680af 0xdb20ebc4050a31 0x127a23cc1f11442)))) (q (q (q (w 0x2414558448b8886 0x262224ac523054a 0xe7210fc181043e 0xd5c11644a5874e) (w 0xd5e03285ba845b 0x12a6093820f0629 0xd3e1a7835309a9 0x9e44c381631399)) (q (w 0xfec4bf427984f6 0x47c3f34353800e 0x239c42583da8957 0x1b42109c1270426) (w 0x62c1b342118422 0xa9436888c110a6 0x5ac4ea89ce8317 0x9e4137827702c6))) (q (q (w 0x9e61528741130e 0x25d41b3c26f04f5 0xc8c3df43db854a 0x65a256c1350272) (w 0x1ec417585af08ee 0x8dc00289b904fa 0x1a1448b8688832f 0x3d4262427d8d0e)) (q (w 0xd9c13b42eb9296 0x59c1b3c2a704ef 0x11de28784f282cf 0x16e20cec0050339) (w 0xdf440044c3865e 0x137e5158770898b 0xa6a275c37d1309 0xcc41fa429b8e2a))))))) (q (q (q (q (q (q (w 0x13c6096856e87eb 0xeb215fc365057d 0xdf402043659456 0x15e45380568083) (w 0xfd21d6c3330985 0xa7c41843f58672 0x4fe218813e8987 0x22a113c523044d)) (q (w 0x1682218c043003a 0x1ec084820d013a 0x47c21c407b822a 0x4260328a0c813b) (w 0x87a106c7151575 0x87e0a18007054a 0xdb2279c7e7000d 0x281c06144f782c6))) (q (q (w 0x30e00382a5091e 0x87a247c495000d 0x1b4400340c38186 0xc3c5528824843f) (w 0x5044c382111312 0x1c1ed82a5028e 0x50c26584c28423 0x21d41a943db800e)) (q (w 0x5cc2e7435380ca 0x47c15283530b66 0x5ce00384f3024e 0x49c0b983530b79) (w 0x2bd41b6417389e6 0xa940b9827702da 0xd4e10f81f1000e 0x5cc00382790315)))) (q (q (q (w 0x261c120417386a6 0xedc06184c3091e 0x1faa0c5c007054a 0x16844c382dd15ba) (w 0x6140c0851b091e 0x241410f818b04ee 0x5cc25582a50a46 0x11cc29d4185800e)) (q (w 0x49c55285550866 0x9dc3f3818102da 0x6140b98007054a 0x6060a7847882db) (w 0x25d410882130429 0x1c15285230302 0x6060b9816d0186 0x6044c383db091d))) (q (q (w 0x1c152816d0186 0x1e00386d102e6 0x19e2061cb0d0a8d 0x43a0b6c5db0532) (w 0x13e20b9c6f31412 0x194a0c0c3bf0476 0xdc424e40c98192 0x62e1448708830b)) (q (w 0x19a2108c2e91445 0xdb2109c5bf11ca 0xbdc33d421593b6 0xbea10fc72d0bf2) (w 0x6fc278423b8496 0x9e616782cd0092 0x217c4ce87851519 0xad43d78782854b))))) (q (q (q (q (w 0x21bc33042fb885a 0x1d8436343538b76 0x224a1dbc6870cc2 0xdf41dfc71306ba) (w 0x74c41284250292 0xc2439f43db91d6 0x11e6184868688e7 0x1324005853704d9)) (q (w 0x11e2005c4291656 0x10b420c800b08e6 0xd141a3843d0616 0x14ec389835904fe) (w 0x20941ed837d1126 0x72c0e9814903e2 0x34a005c8eb084a 0x17e2069c0d904b2))) (q (q (w 0x1c4a0e5c0e101de 0x1c4a12cc67f0d06 0xc2e21686030bfe 0x51c189800b0f45) (w 0x10b404a4345800e 0xf6e2468712868f 0x10fa239c38f0cc1 0x16b40f1443f8742)) (q (w 0x1a2452985ca88f3 0x123e2578818891b 0xdca0c2c1850d0d 0x9bc478855308ea) (w 0x9be2aa81cf05b2 0x51c13788990899 0x73c16e80db0aa6 0x15c595426f8aaa)))) (q (q (q (w 0x15e1d584c1035e 0x1343c3800b0359 0x3e41d58149001e 0x133450081a905ba) (w 0x9bc21681471286 0x9cc585400b80ae 0xb6426681ef1392 0xf0455f82dd00a2)) (q (w 0x74c0e7842511e2 0x9bc21680570016 0x1363c288b28017 0x1463928a270c85) (w 0x132c028804d0e25 0x9bc1d581490016 0x65c0e782e08017 0x2c37580cb0f62))) (q (q (w 0x17dc00385fa8017 0x24fa026c28d0532 0xb42028c5bf0b5a 0x174202bc0e505ce) (w 0xdfc24e404d809a 0x5e423440cb86f2 0xfdc1f2417982fe 0x110c33941978776)) (q (w 0x258433041ad8cea 0x74e2b585ca835f 0x3bc137c585034d 0x44c0df80ed11ba) (w 0xdaa089c75d1252 0x12c436141918322 0xe32139c4a1150e 0xbdc30241fb83f6)))))) (q (q (q (q (q (w 0x1bbc36242d18d86 0xb8635f86cb0d9a 0xba1b5c00510ed 0x14a40fc402f87aa) (w 0x17da0fcc291052e 0xbb42fd80070516 0x17c430085f9043e 0x91c53d42ed8a7e)) (q (w 0x14b43bf848911b2 0xbf2123c4bb09fa 0x7e412582ed0586 0x164c2c0858b048e) (w 0x18f444884bb0972 0x1fcc2fe85f10c02 0xed427141f989fa 0x23642b4859f088a))) (q (q (w 0x18f4448824b0976 0x1fcc2fe85f10c02 0x14bc295817f09fa 0x91e30584fd0dc6) (w 0x7c418089f50bf5 0x174429684db04fe 0xbb61f8848706aa 0x17ec0fd84c90be9)) (q (w 0x257c09181250b66 0x7e41e183ef0ba2 0x91c1f6863d05da 0x17c430087f30c0e) (w 0x182c27e853f0bfa 0xc1c2a283cc83f3 0x4942d985fb040e 0x10742c942478246)))) (q (q (q (w 0x121c24488450836 0x17c430085450c62 0x106c46c42ed8bfa 0x1f0c295829105fb) (w 0xbb42a4843907da 0x91c20c85fd0be2 0xbb630584fd03f2 0xbf62fe85f105f9)) (q (w 0xa0c17e879f09b1 0xe843e1852b04fe 0x106421c843b07da 0x1c2fb84fd048e) (w 0x182c0fc82ed0bf6 0x49c2b585b2848f 0x164c1bd83428507 0x8f43ff86510b2a))) (q (q (w 0x180412f82830bf6 0xfc41f785fd0be2 0xe8421c84fd0efe 0x7e420c85d1086e) (w 0x91c02687c307da 0x132c2fa41f98c16 0x17dc00385fb0dda 0x1343bf860503f2)) (q (w 0x7e630584fd048e 0x1a1a123c3a11015 0x10f2141c5c9040e 0x145426242ed87f6) (w 0xa9608e82a485fb 0x9fc3458a6703dd 0xd56370868a8687 0x1eec2aa807b1625))))) (q (q (q (q (w 0xcec1aa85cd006a 0x7343c483ad032e 0xd0c38281b9039e 0x9ec3d4821704fe) (w 0xc0b580bb12aa 0xd600386b70d46 0xdb401a8a4f11f5 0x29403086c700e2)) (q (w 0xf9a01ac10f021a 0xc1410e822502f6 0xd436582cf060e 0x1a2c35a86a10c66) (w 0x5a201ac6c7000e 0x1a8c173860b054a 0x43c003868b0d6e 0x263201ac0ef006a))) (q (q (w 0x25b417d83d700b6 0x16e216843b10be 0x8a203dc5070745 0x2a3c53c85cb0742) (w 0x1a220e6c69f0d66 0x5be08f811d02de 0x17ac08b887f0c11 0x1c33189250156)) (q (w 0xbee2e5864d00c6 0x1c331882d0ed1 0xfc0c483148687 0x34606880d506d2) (w 0x22b436289d112a5 0xd0c2f580d1014e 0x19342e5806305f6 0x24c04b8005042e)))) (q (q (q (w 0x239c0534097811e 0xc3401d40d18242 0x193201dc12101a2 0x17ac068c0ab124a) (w 0x25c01d80070cc6 0xee0498231011e 0x23e00380d10cc5 0x7840a881f50ac1)) (q (w 0xb7452d819503ca 0x18bc492810f01ba 0x1c33186b10d3a 0x45c2e580630c12) (w 0x23c2f583110242 0x8fc12982430c9a 0x193201dc0070076 0xee16d803b1536))) (q (q (w 0x48447380a70621 0x18e3268a390b96 0xee03180db0075 0x17ac00387030cc5) (w 0x10e43e0878680c7 0xee01d8062811f 0xea031c9a10821 0x19da01dc64d00e2)) (q (w 0xee01d864d14e2 0x25e0868089082d 0x1a7431781fd0635 0xec344864d0d62) (w 0x25e07480968077 0x12f2053c4c90075 0x2ac52f40d186fe 0x294063803a81bb)))))))) (q (q (q (q (q (q (q (w 0x1a7c0468598818f 0x17aa046c0c70076 0x10c408640c787fe 0x210a074c69d0222) (w 0x1c1c45d8257026e 0xec16d82dd0352 0x43406d80050006 0xe053808d014a)) (q (w 0xe3a046c1190399 0x1b1436681178962 0x29408680db0dd2 0xea001c003014e) (w 0x6cc3e941378996 0x1acc0b7805a839b 0x2c07a41e18d3e 0x58c1b341e58352))) (q (q (w 0xb643e989cd1086 0x1a7c09941639292 0x68c42141f58076 0x58c0d881f504b6) (w 0x58e4a4803b0d66 0xd8405580e904cd 0xc0f281630cc6 0x182439982e705e2)) (q (w 0x172c1ad81e10bd6 0x18bc0538309040e 0xec34f86b30d62 0x220c126830481d3) (w 0x24d20b1c651108a 0x68e29d88bd0922 0x1acc38988df0201 0xbdc11c41018d3e)))) (q (q (q (w 0x40421c81190c12 0xc2414385eb081a 0x7863b086cb060e 0x17cc3bd829b0d99) (w 0xe84362869f03e2 0x49c0e985ea83eb 0x7d41898239824a 0xa24142857c83eb)) (q (w 0x153418283c3096e 0x40419d88db0a96 0x18bc21c87ab0832 0x1b1434f86b30d62) (w 0x2a4c2e5425b8d12 0x1dec4398207135a 0xe8409b869f0d66 0x1a24362825b05e3))) (q (q (w 0xac4298425b83ea 0x101420386cb135a 0x78217dc3ed026e 0xe240f0c5cb040e) (w 0x10e417d833b12da 0x1acc12d86cd0e26 0x7d4344825f0d3e 0x25b440881e084b7)) (q (w 0x260434f86b30676 0x7d4344825b086a 0x99c42c867683c3 0x2ac4368287143a) (w 0x47409186090bd6 0x7d4344825b03c2 0x1b2c20685ea83c3 0x7d61848761050e))))) (q (q (q (q (w 0x113c3448125018d 0x106438986090d9a 0x1acc21e843711c2 0x31e0f086c50d3e) (w 0x1a2451789d10ee5 0x237c3668609089e 0x1acc20c87130866 0x31c362803b0d3e)) (q (w 0x96c11c843a84b7 0xa1c00c423983c2 0x17ac055886d0222 0x7d410385cb0246) (w 0x96c21d82390d12 0x1a7431780c707da 0x182200cc1e10d62 0x3a4366858f054a))) (q (q (w 0xd242f58287060a 0x31e00c869f0d66 0x23617b808d0c11 0x68a0f0c42d0891) (w 0x1b340f0873303ca 0xa1c36585eb011a 0xc243b081f504fe 0x31c2e58207060e)) (q (w 0x23600c86c50076 0xfb4063c6f503a5 0x4dc35f828d0e02 0x68e04686890032) (w 0x17aa0e9c125166d 0x23434481d3018e 0x1acc34f8019065e 0x17ac0d186ca818f)))) (q (q (q (w 0xcbc046868903a6 0x68e359869f0032 0xcbc0d18787018d 0x31e359869f0032) (w 0xe84439888b1359 0x1b1409b86cd018e 0x22c400c40c78032 0x10b41ff86088347)) (q (w 0x1a7c19781d30bd6 0xfe421b41d38d66 0x68c0e980190346 0x640468689018e) (w 0x16dc2f54019814e 0x1acc3c384010d96 0x1a2409b86bf0d3e 0xfb400c8663000e))) (q (q (w 0x12bc4f4829a811b 0x1a7c18484d904fe 0x198c00383a10d12 0x101423840c78032) (w 0x31c10385cb12da 0x1a2409b869f0d66 0x31e00c8663000e 0xa64074c0e90609)) (q (w 0x26b4246835b0bd6 0x1a7c35980c70d96 0x6433180070d12 0x3a434440c7826e) (w 0x3a600c8663000e 0xa64246835b0bd5 0x1afc34f86b308fe 0x198c0038689026e)))))) (q (q (q (q (q (w 0xefc29d41a38032 0x1b2c0eb83fb086e 0x1acc074827f0346 0x17aa063c0c70d3e) (w 0x81c14c85cb14ca 0x1acc36582e1044e 0xfb406386890d3e 0x643318007026e)) (q (w 0x1dd4215888281d3 0x18bc0b183010b52 0x31c36686890d62 0x68e00c8663000e) (w 0x19dc23e800301e5 0xa540d188a909ae 0x1c344827f051e 0x1b3425880190cc6))) (q (q (w 0x1822001c523018e 0xc184858f02de 0x1b14074840d0bd6 0x198c0038689014e) (w 0x10ec06386cd0032 0x29e26486c48007 0x23419781010eea 0x1a2401d80030832)) (q (w 0x1b3400c8663000e 0xbc40534003818e 0x198c00386890076 0xc06386cd0032) (w 0xb8425889028007 0xc2413f84c90d8a 0x31c36686890076 0x198c00381370006)))) (q (q (q (w 0x113c304408d8032 0x10dc21e8419023a 0x172c00180c70d9a 0x1c344808d040e) (w 0x132436280190cc6 0x108c22740a78076 0x1d9c24086090b26 0xe844b688730786)) (q (w 0x172c3628163014e 0x23410382030992 0x1a2406386cd0006 0x1afc00c8663000e) (w 0x1acc34f803b026e 0xe317869d0d62 0x129200cc371073d 0x13440ef403b867a))) (q (q (w 0x1c0e8408d9346 0x13244b7836c814f 0x136a063c5ed095e 0x17bc42286e300f6) (w 0x178c2ef85d30aaa 0xa5c18381fd08fe 0x13241b681fd0dda 0xfec2f683ed018e)) (q (w 0x243203dc5dd001a 0x16c4063c15903fe 0x13243e085d901c6 0xfe4006807b000e) (w 0x179c2f285e10f0a 0x22dc59285ee80f7 0x17b42f085e50006 0xfcc1fc83ed00f6))))) (q (q (q (q (w 0x1ee26383fb0bce 0x14ac20d828b1481 0x66409887f30a5e 0x12c437e884d071e) (w 0xddc2f185df0ba6 0x16c2071c0070bb2 0x15543e084af01fe 0x179407185ef0e26)) (q (w 0x17b42eb85e90bc2 0x177c2e9831a81c7 0x175c2ee81fd0bc6 0x1ec23084cb01c6) (w 0xfe42f285e10f0a 0x1772071c3ed07f6 0x1f1c328800d0f82 0x93428385b10b26))) (q (q (w 0x14c437183a7074a 0x177c2e984b110e6 0x1e141bb83ed0bc6 0x1ec2f485e50bc2) (w 0x179c1fd85ed08fe 0x1fb42a940e981c6 0x179c1fd85ed07da 0x17942f0871301c6)) (q (w 0x3a607485ef07f2 0x13f42f783ab1291 0x1e141f686e309f6 0xfec2f685e50bc2) (w 0x38c2f380e90006 0xf6c394407b80f6 0x10b421c40e990ca 0x3fe158830481e7)))) (q (q (q (w 0x1774265892b0bad 0x137c1ae83648203 0x104c2f683b307c2 0x106403d81010c7a) (w 0x40600680030bde 0xd7431e87a50bd9 0x174446f84271126 0x17842f2800301c2)) (q (w 0x4042f7841900f6 0x110c4264101801a 0x4f446e8ae48263 0x1c40f1815302b6) (w 0x17a426485d703fa 0xc02e85e70262 0x174446f834d001a 0x40417b82f505e6))) (q (q (w 0x178c2ef85d30bde 0x10642ee85e10bca 0x43400d8ae480bb 0x178c2e9800310fe) (w 0x1784389834d0832 0x10b42e880e10bca 0xbf202ec00d00ba 0x1c41b684cb10ce)) (q (w 0xad44b685d110fe 0x17421b85e10bca 0x1dbc4c9410180f6 0x40421b85b10742) (w 0x40603d805d0bba 0x1dec1b684c90bd1 0x177c2e9820703f6 0x215c2f441378bc6))))))) (q (q (q (q (q (q (w 0x1744496836d0992 0x179409b85b1054a 0x4042f785dd0bc2 0x17403d84370742) (w 0x11fc26385e680bb 0x4063bd84db0bd2 0x13242f380c70bad 0x17400385d9098e)) (q (w 0x4dc43785e8826f 0x17bc4158100826f 0x10e421e87130742 0x17842f281270dea) (w 0x2142080c05d00f6 0x4dc2d8415383fe 0x832080c5ed0202 0x18c05083450592))) (q (q (w 0x204443d82ea80c7 0x1c2aa88651076 0x224c19e8920826f 0x109400681270b62) (w 0x1ec2f28063026e 0x1742031c10100ba 0x49c2d8811f0a82 0x239c2ea413780ba)) (q (w 0x34188838b0556 0x4dc21e87ab0142 0x18c080805d00f6 0x16c43a7843680c7) (w 0x1ec0318439024e 0x49c5a3406380ba 0x3421c809d0143 0x18c2ed805d00f6)))) (q (q (q (w 0x2604414883c8203 0x1ec21c81270b62 0x4de02e81010742 0x56e1c388b10761) (w 0x17bc17780e50ed5 0x1bd415287130ba2 0x404001813702b6 0x176403d85e10bca)) (q (w 0x18c2ed805d000e 0x10f408f80a081cb 0x17403185db01ca 0x2474001406380f6) (w 0x2864f3894880f7 0x39618b83191431 0x35c16b8027007d 0x2ac031403f87c6))) (q (q (w 0x19840d787d08203 0x56e0ec87f6826f 0x23a0b7c4f90005 0x23e0938409152a) (w 0xc8c19483fb0989 0x7463c388bc8347 0xa0e9c51f0005 0x2c6c34341d789ea)) (q (w 0x3453241df8d1a 0x7d6107873483c3 0x8e63f286dd0b79 0x19ca12dc37104e5) (w 0xa0413c42738fde 0x742145c17b0442 0x52c1b188bf097e 0x8cc00141d18556))))) (q (q (q (q (w 0x8fe26e823e8467 0xa14dc4dd0781 0xeec00142ab8a1e 0xb8627780028593) (w 0xa11bc2370005 0x137437d42eb8a22 0xbee26e87a485e3 0x224a186c7bf0005)) (q (w 0x2254001431389ba 0xc6e26e88b2862b 0x22c219dc4dd1115 0x137426f434389ba) (w 0xd564748002868b 0xa1b0c4dd12b1 0x6ac00143678e4e 0xda626e85a48357))) (q (q (w 0xa1bbc7df0005 0x13744a143798dd6 0xdfe26e884286f7 0xa1c3c4dd13d5) (w 0x15dc001438b90ca 0x89e26e8226871b 0x79a120c4dd0481 0x137414e41e789ba)) (q (w 0xe961fa8002853b 0x6f2014c4dd0051 0x137413641bd89ba 0x36006800284db) (w 0xa03bc0770005 0xe4c00143ab8a2e 0xd9626e83648727 0x25c21dac4dd1501)))) (q (q (q (w 0x11dc00143bb89ba 0xf063948002877f 0xa1e1c4dd1175 0x137413e43d58f62) (w 0xf5e256800284fb 0x3d21edc4dd08e9 0x60400140f589ba 0xf8657380028303)) (q (w 0xa1b5c4dd06d5 0x13741964197832e 0xbe0178002865b 0xa0f2c4dd03c9) (w 0x137405040e981d2 0xe0f080028143 0x16fa0f0c6d3055d 0xcd414d42af9556))) (q (q (w 0xde01b8192866b 0xb721f1caed0d09 0x235a1aac3550206 0x11b433943ef883e) (w 0x49408043f18cea 0x136411684d687e7 0x19cc4628652845b 0x88413e43f58cea)) (q (w 0x231432a43f78caa 0xffe2d38a6087f3 0xfe634283f90d0d 0x1c7213ac22104e9) (w 0x1952200c6590cba 0x18f413f82f7105e 0x199420086670f86 0x17dc1f6841907f6)))))) (q (q (q (q (q (w 0x122c265865e85ef 0x1f4c0e681950cc2 0x154c2aa82f1095e 0x10842c0823a839b) (w 0x1fcc58d84870846 0x184c32d866102fe 0x14ac26486670cae 0x73433389d90f86)) (q (w 0x199417b85f707da 0x1f0c1fe88d082ff 0x5fa0e6c66507da 0x1ba4479417f87f6) (w 0x16ec1b687d901b6 0x1d8c333423b8f82 0x8ec32a82b1039a 0x196432e878507fa))) (q (q (w 0x19940bf82f707da 0xac43b1417f87f6 0xfec1fe80fe839b 0x194c2fb82e705fe) (w 0xa4c46c40ff82fe 0x1f0c2a4852b0842 0x184c17789d91356 0x19942fb83ed0cae)) (q (w 0x4fc333423b8ca6 0xff4031843b0476 0x197417b817f07f6 0x5fc32983d90cb2) (w 0xac207fc0ff0caa 0x1f0c13f83fd14b2 0x5fe07f83ed0a46 0x5fe0bf83fb0cc9)))) (q (q (q (w 0x4fc21d811f0399 0xfec332842d07da 0x5fc333865d0cb2 0xe844a9413f81fe) (w 0xd6c231866106ae 0x5fc333813f0816 0x3fe07f86590cba 0x237c04f80cf14c5)) (q (w 0x474525403d807a 0x197432c82a4813f 0x19541588746819f 0xe840a9413f8c76) (w 0x18ec09f811f0876 0x199406785bb0992 0x19744e1413f8cbe 0x4fe263813f0cb2))) (q (q (w 0x16ec09f83a71415 0x33c2dd8065019e 0xe7419e831280cb 0x16ec2138357074e) (w 0x4fe07f80cf0872 0x19840d784b1064d 0x18ec18382f50992 0x23fc1848295051e)) (q (w 0x17642dd81fb040e 0x47c08c811d0caa 0x184c32d8667027e 0x9fc3c8413f8cae) (w 0x81c11e830902a7 0x16ec32a81190742 0xad404e8439086e 0x4fe07f813f085a))))) (q (q (q (q (w 0x138c27482490001 0x103c46e859d088a 0xe6c04280ed0046 0x1f5425286f312a6) (w 0x184c2dd83570fca 0x33c2dd83a70cae 0x118a000c13f08c2 0xff421c402390d6)) (q (w 0x409fc00d010b 0x736006843882ff 0x1960bf800100ca 0x10e20bfc0010019) (w 0x196032817f07f6 0x195410381190479 0x33c2dd8065023e 0xc243c983ae82ff))) (q (q (w 0x1954103817f07f6 0x33c2dd8065023e 0x33e185855680cb 0x19a20bfca450d09) (w 0x57c132423b860a 0xed4342415f84ce 0x11f40f084a508ca 0xe9c31f85ad09b6)) (q (w 0xa343e141e18b7e 0xa3658d86388493 0x1a320efc1df0d15 0x180a149c21f0efa) (w 0x1aea14ac1190b1e 0xccc17482e7019e 0xc0a067c45d08be 0x131c1b6824104fe)))) (q (q (q (w 0x52c0a289450992 0x85c0eb42418292 0x117c22c82cf03af 0xa3435742b581de) (w 0x19c406782410e2a 0x5240a58145128a 0x251406786b7056a 0x19c40a4814b028a)) (q (w 0xb0413d40cf86ea 0xf941f583fd0062 0x2c8a018c1450296 0x29405d8717036a) (w 0x13240ce829b0062 0x1a4c19c83370666 0x117c067837706ea 0xa642f2403188b2))) (q (q (w 0xc4c1f683fd0a62 0x1abc22187ef067a 0x251419c847f0062 0x33c1bb83750d6e) (w 0x524507845908be 0x1aba018c14b028a 0x11ec263833d0546 0x116403881e3029e)) (q (w 0x132c1b681fd08b6 0x52c0a289450062 0x132c55340318292 0x9fc3a088e2819f) (w 0x6760a481450296 0x6d615b840d1455 0x6635580cf0031 0x6600c84c70d5d))))))))) (q (q (q (q (q (q (q (q (w 0x157c1fe82950399 0x52c0a28945033a 0x99a067c0310292 0x117c22c80cf03ae) (w 0x52c0a28945033a 0x33e018865d0292 0xc4c355833d0031 0x1f0c1b483ed0efe)) (q (w 0x67419c8639019e 0x5240a58145128a 0x1c5401881b50d6e 0xc605d836a8033) (w 0x44c05288cf0201 0x1a3c311833d0682 0x12641b680710cba 0x6400384c7141e))) (q (q (w 0x33e0a581450292 0x56423584d31565 0xdb4038865d1252 0x283c0678019000e) (w 0x5240a2814b098e 0x215c52b8602819f 0x7c4338820d0c72 0x19740ac89290ea2)) (q (w 0x52c0a4814500e2 0x1abc00c800706da 0x29cc5064113819e 0x53c0f181f103fe) (w 0xdb40a5814900e2 0xa8a0cec1450032 0x67423d81b5867a 0x33c35781130d56)))) (q (q (q (w 0x33e1b6845b08b2 0x28bc06741138996 0x12942e2419d8032 0x149a0cec33d033a) (w 0xec41d3843d07da 0x6419b83330b8a 0x5d20ebc3750d6e 0x33438b8073009e)) (q (w 0xaf446780b3016a 0x6740eb84a9041e 0xce419b833308fe 0x6406780070d26) (w 0x44c50783750d6e 0x13e0a581450292 0x13c09281010221 0x13e00c80070cba))) (q (q (w 0x5140a58a2f0211 0x13c06780190292 0x1cc093810880e7 0x5240a2814b009e) (w 0x1bb433440198032 0xa4c10f8668809f 0x2ce00c82a480e7 0x1e1205ac11f0f55)) (q (w 0x6440440cd8032 0x42600c8786819f 0x25b2008c0190021 0x644e641138032) (w 0xb600c802c828b 0x28fa0a4c01914c9 0x643bc414b8032 0x67600c820482eb))))) (q (q (q (q (w 0x237a03bc01900ed 0x6415641d78032 0x5f600c817c83ff 0xd6a102c0191339) (w 0x64205420f8032 0x90600c8a8e843f 0x11ba02dc01900b5 0x64074427b8032)) (q (w 0x23e00c808e81d3 0xf2001c0190005 0x6404f403d8032 0xc1c1e58a3c8033) (w 0x27e4418775060a 0x51c14f802d04ed 0x98e1318308805b 0xba4384828b1151))) (q (q (w 0x39607286408517 0xb4a146c1c11195 0x119c1cc84cf0992 0x39418e8319062e) (w 0x39607284cb0d2a 0x28a2149c00d0715 0x59c0ba429585ce 0xec421d402d805a)) (q (w 0x10b43d7820f0046 0x41c08c83dc8047 0x3b40874107820a 0x44c405416780d6) (w 0xa963e080cc8547 0x4ac131865b0041 0x394492807103c6 0x4840fa42ad83fa)))) (q (q (q (w 0x7d606e8a228243 0xad610284290875 0x27a417581130761 0xacc523843d0f56) (w 0x68215bc125081a 0x3942b241a181ca 0xb060728566857b 0x164a169c0e50e3d)) (q (w 0x3942ac42eb81ca 0xbc6072855c85df 0x286a17bc0e51265 0x39407342ff81ca) (w 0x22e072808a81cf 0x82078c0e501e1 0x3941f3402181ca 0x8660728218862f))) (q (q (w 0xe8a075c0e501d5 0x3940fd431981ca 0x7ee1aa836c81cb 0xf62041c1a30105) (w 0x1c0d5431d800e 0xc9e56986688357 0x1a1c33a818b0d8d 0x16f20c5c6c90cc2)) (q (w 0x28e43dc85c904ea 0x1ce2199c36d021e 0xbda19bc7011136 0xdc43e8849d0386) (w 0x7f403880208387 0x132c26381ba85ef 0x125c0c782768673 0xc7c194847b06fa)))))) (q (q (q (q (q (w 0x132c1b68071158a 0xce40ca81410272 0x131c0db418f826a 0x6da0c7c4cb031e) (w 0xd560a384c70996 0x5040b8849708f5 0x4e426384cb036e 0x63c09a831f0652)) (q (w 0x155420c841482e3 0x252c16d837101b6 0xefc11f84c70b56 0xcac191813902e2) (w 0xd5419c818f026a 0x63e08b85aa82e3 0x5c43868195098e 0xdf41fe80bc82e3))) (q (q (w 0x9ac0528724817b 0x13240c741b782b2 0x15520c7c1b706da 0xcac264894b001a) (w 0x5bc10b818f0d4e 0x5c42c683d70c2a 0x4d409c8323032a 0x63c0db836c831f)) (q (w 0xf5c0b78615042e 0x163409a83230272 0x234245418f82e2 0x16340ca807e811b) (w 0x187203fc36d02e2 0x196419cc007002a 0x65409a836d00fe 0x132457685aa80ff)))) (q (q (q (w 0x16340ca818f00fe 0x654576407f82e2 0x13242d581710b1a 0x1554173830a831f) (w 0xb3649886a7059a 0xc8c0b782170652 0x63c1d5816f0356 0x13240dc894b0282)) (q (w 0xcac1918139032a 0x50603f8619026a 0x1c10b82cd0c39 0xca409c83ab02de) (w 0x6da09cc6190646 0x4e419c86150442 0x5041b681bb094e 0x4d40ca807f0c32))) (q (q (w 0x4c03fc1710b1a 0xc12048c09112aa 0x4d6286828f04a2 0xe7a09cc1fd0041) (w 0x19a20a0c06f0682 0xbc4058416f81de 0x59c37986dd00de 0x5c610183088163)) (q (w 0x63e33c82490cf5 0x6ae006834303ad 0xa9421c41b7887a 0x6de0db84388373) (w 0x6ee1fe837d07fa 0x5f20ebc1f90c19 0x266c59e417d91ce 0x104395817d0396))))) (q (q (q (q (w 0x10f421c819d014a 0x642020c27107fa 0x5f606c83e9004e 0x64606681ab0871) (w 0xdb20cec0990535 0x2b5c1cf41ab83de 0x15a41754249894a 0x6460c8820484a3)) (q (w 0xa1c51180dd009d 0x7400f846c81bb 0x7e0d4836c803b 0x6a607782e9045d) (w 0x842df803b03c1 0xdb42d681e3029e 0xee174809e8043 0xbba04fc57502bd))) (q (q (w 0x19841698371012e 0x4020afc1670cb6 0x19940b481e1841e 0x23443e242058d46) (w 0x9c61ab85f7041e 0x2cf2147c20f0b79 0x4e459e42a58fb2 0x185c15280550216)) (q (w 0x25202ac7110cde 0x83c08082cd8166 0x5bc15242d38cda 0x165c1dc405580aa) (w 0xb061e282a58582 0x115426b42ef812e 0xaf42c242f188a6 0x27a0d2c1a50617)))) (q (q (q (w 0xca617282e30406 0x80c035806f0431 0xcae07581110402 0xce6278806b1591) (w 0x1f12194c3291559 0xd0606f82e714a2 0xbda1aac12b049d 0xbda1adc6b50c66)) (q (w 0x18a21b4c66f0c2e 0xcda1b5c6550202 0x6f4165814f04fe 0xb2e01888fb04da) (w 0xc66257831909a9 0x1d841448abd0651 0x1aa4313865f0442 0x87407783168653))) (q (q (w 0x18cc35a84e5044a 0x66c0e3849e86eb 0xe8406684368337 0x155425784bf09b2) (w 0xb9c180860b085a 0x2d12066c6790d46 0x182a066c0cd1256 0x1b843e285cd0166)) (q (w 0x33633c86a3019a 0x128c00d80470579 0xb1c162810d021e 0x4f42d48a61044a) (w 0x11e17182e50ad2 0x4d427083cb100d 0x83c2d485ed14c2 0x81c12685cd0ca2))))))) (q (q (q (q (q (q (w 0x5e4023830706ea 0x1b3c35186330d6a 0x80c02341358886 0x110c09a83050612) (w 0x19e436780cd0d8e 0x15435a86330d82 0x173c1f68018808f 0x4d608089f8819b)) (q (w 0x3420e3c20f0b65 0xc043e384db0392 0x34623f8291052e 0x13fc2b483190aa1) (w 0x80410184fb0a02 0x19bc068830915e6 0x19cc023847f0c2e 0xa3a0e4c49900aa))) (q (q (w 0xc14183816d040e 0x3944f6424d8cda 0x83c3e385bd096a 0xa2414882970602) (w 0x185c337866d02da 0xb4c0ae428f849a 0x14042de856d0af6 0x2bcc37082010406)) (q (w 0x94147804f0612 0x19d40d6844704e6 0x185c339824d0392 0x72602a80470cde) (w 0x178c2e980d10bcd 0x46407942738532 0x3ce34b8605043e 0x87e2f8860101a1)))) (q (q (q (w 0xa3e2a983830aa9 0x9cc079821f085a 0x1bb45a240f38932 0x17fc37081c6843f) (w 0xb9c079821e84e7 0x87e19c805681e7 0x4742aa848f0875 0x16c410f804d085a)) (q (w 0x11fc10381fd0402 0xa6414885e30bce 0x81c0e3404d852e 0x8940d241c78bfe) (w 0x76c0df80450036 0x1f5c5648295025a 0x46404241db80ae 0x1340ed81c7085a))) (q (q (w 0x12640798305060e 0x1360e48055008e 0x16cc2bd80e502b9 0x83c2b687ef004a) (w 0x17c43008443088e 0xa2439886070bfe 0x21614c829700ba 0x1a5c10780ef167d)) (q (w 0x118c1d0885101e7 0xa64180805d010a 0x21617282e305ce 0x119c162c0251101) (w 0x80c22384430ada 0x17c4300847f0dda 0x16a163c7310c0e 0x16e34b85c7023a))))) (q (q (q (q (w 0x13ec21b848f0aad 0x11fc380877f07da 0xb1c21686e100b6 0xb9417182e7026a) (w 0x1c0202dc0850612 0x46421c80f307da 0x21402d8273085a 0xb143f7405b85ce)) (q (w 0x111c0cd81fd0ada 0x178c2e985e70886 0x111c35440858bd2 0xdb40f78317029e) (w 0x4b40ca8061044a 0x2b2414a81db0e86 0xa440e380df00ae 0xc1c0f88305052e))) (q (q (w 0x11fc2478554826b 0x4d4216846301e6 0xa4414c8297010a 0x16c1828307155a) (w 0x15402381c9009a 0x89c37080cc809b 0x1ae4361807301a2 0x16e24c86a70c6e)) (q (w 0x17bc2e7814b03ad 0xc1c14c820703b6 0x11c24c805b060a 0x134353867b00aa) (w 0x39c3ec815c80b7 0xa5c2b685610af6 0x9431b86b90512 0x21633d82e505c6)))) (q (q (q (w 0x32e06584b309a9 0x19441e4835105d5 0x21418482270efe 0x18dc35c867b05c6) (w 0x1b2422187ef088e 0x8044f640858d86 0x2ab44958291052e 0x32c0428305060e)) (q (w 0x110c22387ef004a 0x18dc4d3805b0d92 0x15402686c30d72 0x29b45a24047808e) (w 0xd3c233404d8cf2 0xe0428182eb0902 0x110c3ba888302c6 0x5ec02686c70962))) (q (q (w 0x19e417488a9060a 0x13635a86330d82 0x1ce42ad814f0ea9 0x225c1f2833d0766) (w 0x9fc064816d016e 0x1b8c23f83ed0a5a 0x26f202dc4fd0ce6 0xba45368279042e)) (q (w 0x76c0eb806508aa 0xa2413f817b0a7e 0xba42a483050522 0x12c4454804d09fa) (w 0xc1414c854900ba 0x13402d82e909fa 0xc5a023c04700aa 0x4341678087043a)))))) (q (q (q (q (q (w 0x16fc08e8326809b 0x19fc1d38395056a 0x16e1d080470d1a 0x5bc08781dd1689) (w 0x1f1c26a805b0e72 0x154342868b08fe 0xd341e9405b808e 0x106412c84130f9a)) (q (w 0x1a34340861b0aaa 0x434087801b095e 0x11c334805b02de 0xb2c080815e80b7) (w 0x235c1b6820f078a 0x1c41098209067e 0x94065861b0cfe 0x43c342847f08d2))) (q (q (w 0x1a1c0b7810d014a 0x16c3c783df0f1e 0x154023868b0d1a 0x36401e8212804b) (w 0xdbc2fd811901aa 0x43405286690cfe 0x5bc08680c50bba 0x1b8c3bf83ed04fe)) (q (w 0x1a2c01284fd0d0a 0x932012c055008e 0x19cc216803d851e 0x2c340e580550cf2) (w 0x3401e404781de 0x9433c867b0ce6 0x132401a403d80aa 0x86201ac35b06da)))) (q (q (q (w 0x3ac03582030402 0x16e08686f3015e 0x1ad431980350cca 0xd601e804700aa) (w 0x1762f3820f0b8d 0x8ba042c7d91689 0x1d8a05bcb3f051e 0x18c21b829907da)) (q (w 0x3405b820f0226 0x29422583150e4a 0x21402a8025021a 0x2de023803d006a) (w 0x172062c06504e1 0x43405587d5051e 0x3439280c5155a 0x2dc087810d014a))) (q (q (w 0xf401a802500aa 0xbbc3ab4035808e 0x132436480c31306 0x18dc3ec836d00d6) (w 0xf408686f30036 0xd601a8025008e 0x21407783691689 0x804101888c807b)) (q (w 0xda425887c7071e 0x1ffc33a86730cde 0xa92023c0ed0cf2 0x235c04b84170836) (w 0x43c00d806b06e2 0x185c33a8047021a 0x9401e803500aa 0x11e01a81a9007b))))) (q (q (q (q (w 0x294409780870161 0x2fc077810d059e 0xf417487090562 0x152201ac047006a) (w 0x21201ec45708aa 0xb02023c03502de 0x82446b806b0112 0x6c343816f0c36)) (q (w 0x11c33486dd0de6 0x19ea012c035004a 0x19b42de85db041e 0x136c4a88282806b) (w 0x1765388368808f 0x5c202dcb0d00b5 0x1bc535406b850a 0xae14f802a80df))) (q (q (w 0x14d2042c2a703cd 0x24c436140b189d6 0xff432480e2816f 0x2741f98094817f) (w 0xdf40ea809d8872 0xb4c2de40c38636 0xff405f81010fca 0xf3c21740c58186)) (q (w 0xf9421c87ab0322 0x3261be80a507e6 0x25408f80b50321 0x38a05ac37d0192) (w 0xfb41fe80bf031e 0x75205fc0c5016a 0xd5c21c86670dea 0x17dc0b9831d00ea)))) (q (q (q (w 0x407f86590ca6 0x1d600380bf0cca 0xff407189271679 0x1d405fc00d013a) (w 0x316388865280eb 0x2d203ac00700ea 0x2d603a83fb0186 0xd5c1b7808f0ccd)) (q (w 0x42fb86590de6 0x1c05a8653000e 0x1c06280bf00ea 0x1d61fe81008003) (w 0x5f4385408f8192 0x2d615981210806 0x4b402281c10349 0x6c3b581c5015a))) (q (q (w 0x88c10d81a0817f 0x30e088826b00da 0x9ac13482450115 0x10e021815900da) (w 0x1240df82bd04dd 0x2bc085875d1252 0xdb43ec8049815a 0x43402181108117)) (q (w 0x1264264808a8087 0x194c00086730c2e 0x28c42de4001800e 0x449287e506da) (w 0x75400882be8003 0x2008ca69085a 0xff404e40018e32 0x402045c101001a)))))))) (q (q (q (q (q (q (w 0x47c00380650376 0x402062c0b30472 0x3140e5810d0082 0x235c20c81b88083) (w 0x400380410cc2 0x42020c0c50396 0x2a44c0842f0e36 0xccc04e843d0f56)) (q (w 0x294045810100ea 0x72c0008007021a 0x1041a98041018a 0x432008c001000e) (w 0x44093835307e6 0x3140e58001000e 0x29403a80528003 0x4633680ef021a))) (q (q (w 0x600380010cb2 0x1061b38a7d077d 0xdb2029c1b306d9 0x5941b6408b82d6) (w 0x2a60d8836c813b 0xdb2062c1ed06d9 0x7a41b640c983d6 0x336466836c8197)) (q (w 0xdb2068c94f06d9 0x25541b640d58306 0x38e4ee836c81b3 0xdb2073c1d915f9) (w 0x76402c407780ee 0x246048836c80b3 0xdb2076c13306d9 0x40c1b640ef83ca)))) (q (q (q (w 0x40e0ec854e81e7 0xdb2010c1d90041 0x2141b640b5816a 0xc6018836c810b) (w 0x9208fc20b06d9 0x206c27541218002 0xa32099c53b0a72 0x19cc49485a3008a)) (q (w 0x114427241358c2e 0x21c185415d88ae 0x6c09681c1034e 0x24241328269008a) (w 0x6e0ac89290b46 0x242417181510ae5 0x19cc313822105ca 0x6e0fe83030036))) (q (q (w 0xd42de80ab0599 0x1161fd85910a7e 0x19a406e80e50069 0xd600086170cde) (w 0x31c13581e10b7d 0x37633f868502b2 0x4ce13f83fb0265 0x88406e81210dda)) (q (w 0x2d1429f8001006a 0x1ac1408134806b 0x19a402781fd1256 0x5fa06ec0010cde) (w 0xf0413f847d0dda 0x246c2208109071a 0xd4155807b0756 0x48412f8001168a))))) (q (q (q (q (w 0x139c23e853c806b 0xf9419e83b308d6 0x100c13580a507d2 0x1b0c2f7815900f7) (w 0x1bb4536861104fe 0x16442df41098442 0x4d633f83fb0166 0x17ea08ec11d0481)) (q (w 0x19a41108625026a 0x48400080350d1a 0x10e419d8364826b 0x16f20a8c3fb05da) (w 0xc1c2ed82070246 0x42bf80731446 0x48401a815102bf 0x2fc0864151826a))) (q (q (w 0x5741458af9161a 0xd424c81510442 0x9042de40bf826a 0x1d400c85fa826b) (w 0x24940ac862508f2 0x19fc342868d00e2 0x88401a81090002 0x126409080bf01ba)) (q (w 0xba401e832a817f 0xa0413c8261025e 0xf438488a902f6 0x1d40e640dd85d2) (w 0x2543f28134825f 0x4334815f025e 0x2fc12f83ab006a 0x4640db41358242)))) (q (q (q (w 0x1b742ee85fb00ea 0x434686490726 0x16a03ac25f0756 0x1d406e86370d72) (w 0x4d405f80350932 0x84c039810280b7 0x40409781230232 0x16c03ac001124a)) (q (w 0x7d201ac0bf006a 0xd202dc5ef050e 0x4ac04f4035898e 0x242417282e302ee) (w 0x8840ae83050612 0x2fe19486c0813f 0x19b400080450049 0x37617989d6808b))) (q (q (w 0xc1c14082011119 0x1f2402580dd0476 0x1ac022867b1492 0x19cc0d686750cd2) (w 0x12e01a80010cde 0x181c141814b0201 0x3761a080eb0656 0x110c04f8133017d)) (q (w 0x2c204fc22104be 0xcfc12840b187f6 0x1a2c3f781550a02 0x12cc1d983c70162) (w 0x61427484fb096a 0x1a14343878f07ee 0x8840ae825f0c36 0x37631580dc817f)))))) (q (q (q (q (q (w 0xecc27d80b10241 0x37404f84e909ca 0x2fc110815d0022 0x4600080350096) (w 0x1a1434681310d0d 0x15c411183fe8097 0x93c0e0801d0342 0x120c49582810752)) (q (w 0x19a4027815908fe 0x19cc0d683f50cea 0x97c00086170cde 0x13b200ec011006a) (w 0x1e3c1fc8a1109a2 0x13e12f86850d0e 0x17a40ac827f00f5 0x8840ae86bd0036))) (q (q (w 0xd4008801d009e 0x184436385230002 0x4400e804f157a 0x242200dc001006a) (w 0x29d40ac8a110602 0x55c078407b8442 0xb94035824f027a 0x9d453a835505c6)) (q (w 0x574027801b033e 0xd4000801d0442 0x19a200dc53f0022 0x4401a8001009e) (w 0x1f241cb83a8803b 0x19d433d81590ebe 0x4401a8673035a 0x62a027c01b003a)))) (q (q (q (w 0xd412f80010212 0x13c00d801d0022 0x67c03d80b680d7 0x6c027806b0442) (w 0x1dd2008c011003a 0x44c20c842700e6 0xf3417684390b7a 0x19a433683fb02be)) (q (w 0xd433a867b0962 0x15200dc001004a 0x4b41aa401d8002 0x4600e8010804b) (w 0x12c400ec2f50459 0x1560fe83b6809f 0xd412f83630081 0x2cf422540418022))) (q (q (w 0x1ae01a81210082 0x1ce22583fb01d1 0xbfa00dc06b0035 0xa04142806d015a) (w 0x24ac09c81590086 0x19bc30b86730dda 0x10e000866903fa 0x1bb449582810039)) (q (w 0x10c2308abd03fa 0x6c022867b0962 0xd433a86170022 0xe6a00dc0010cd2) (w 0xf3403383a70936 0x4ec2fd401d8db6 0xd434686870036 0x6410940438002))))) (q (q (q (q (w 0x1ac33f840d0086 0xa8200cc0010242 0x73200cc0190002 0xea021c40d0232) (w 0x183430386010be2 0x6c00883410086 0x1ac09085230032 0x174c01d4043806a)) (q (w 0xba4108803d0bd2 0x484291804300b6 0x4400d801900d6 0x260c41c4019806a) (w 0xeac039401b8b9e 0xd4008825f0082 0x6400880750242 0x6640f985a28023))) (q (q (w 0x1a2c154827c8033 0xee0bc804c806b 0x6fc1018245043d 0x15c18382cf060a) (w 0x13a01ec0df05ce 0x54c37640418496 0x110c01d404383fa 0xf406f87c505ce)) (q (w 0x196c032865f0bee 0x432a86530c26 0xf430340118022 0x1f942e4403b8d5a) (w 0x11b4216803a807b 0x2d14405829d07e2 0xbec19e8359029e 0xfa40de83bd0776)))) (q (w 0x41b9816104da 0x4401883fb010a 0x13ac17d40318242 0x2540598767066a) (w 0x202a01dc1a307f6 0x11c414d82fd068e 0xc405280b90076 0xc609083fb0022)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581242),(1,106662896738418),(3,1581239),(5,139100771770541),(6,1810546),(8,1035930181091352622),(10,4362461226),(12,3948067138273282482221),(13,1135035758622507088),(14,58828234547217),(15,102815948431406),(16,58033752521764364620152846),(17,1139517369091334297),(18,4362461219),(20,9597673587),(21,136901480063123),(22,9187320822454533054599),(23,9298276030116109803634),(24,1035930176594960430),(26,623996741834759925529190072370),(27,70124486732194071538966663),(30,128652524994582),(31,534853572365972554773314044048),(32,2535598338408416397509264081813538),(33,1121515059840294959),(35,8633940996796342468678),(36,262474420308425731350481559575),(37,9298212981919141748800),(40,7084198311377467080751),(41,129205167022126),(42,74962034757124696029274159),(44,8633846428353745231919),(46,12482781231),(49,1245208),(50,12215099446),(55,450567),(59,842265499630714926),(60,102816686727315),(63,94018043199622),(65,136904634400968),(69,100616522227758),(70,4243233078741328805926),(71,138551417561111),(72,6752310065730753216558),(75,606227),(78,92919940833326),(80,9335169522659897999475),(83,9335169528160744644760),(84,102815813951534),(89,13020405905),(90,9187347831406638317614),(94,878301993030008966),(96,138548129792015),(97,2332742053813524014039424399884310),(98,11476787246),(99,56628540203025),(100,11476983854),(101,11879669806),(102,102814673100846),(103,136905574105288),(104,115458788343854),(105,7969808679346279465096),(106,55919534564746432043073582),(108,100617260425262),(113,819723858973474862),(114,450395700019347473),(115,99517681762351),(116,9335174024612338483314),(118,58639802162356029163126830),(119,1139513521672708142),(121,7158178967747667476526),(122,842273197487636595),(123,106115220496426),(125,8486322008206566809616),(127,119309226369078),(128,10200997911),(131,74054823829522724078895244),(139,8389484586),(141,100066027552815),(142,136902218064017),(143,1121502421430042670),(144,2031802),(152,68727195132007),(155,8634112154473641459754),(156,450395700019347470),(159,10738671730),(160,6912819207),(162,842273747646120104),(164,120959299428497),(166,107214464712872),(173,1053945129088679983),(179,11),(180,136349106503695),(186,98967590625448),(192,124257364500594),(203,117108257243250),(206,116562393784435),(208,264949393471234821048244518918),(209,16711991491),(211,10994736881380184383498),(213,792727004046802990),(215,8634112154473641828406),(218,13355540527),(225,32342381497763845858476038),(232,1139547607943094453),(233,9298276030114096889970),(235,1135043456009134108),(239,76171477274730071583096892),(252,1116978477884399644),(253,7158178958401013170222),(255,1121498023584948377),(258,9335169494068232380431),(262,1139513522142937256),(263,139101241286801),(266,136902151053358),(276,563008782662639633),(279,824194469963718682),(281,102816485367922),(283,102816619585650),(286,1116992773347090480),(287,819754100241612915),(291,16711909457),(292,128652524699662),(295,35737282363430),(298,116560246309013),(301,1135033557652955178),(305,292764215570391063),(310,1035910387466289267),(315,1121499123901980838),(317,106114885968032),(318,70730646814484620961644594),(329,16980582514),(337,1121517267722977425),(342,12214345775),(343,9150449851753615007760),(344,1116998272919207993),(346,139102181146784),(347,1121502972796412018),(348,9150449853405433594033),(349,1116998273120780440),(356,14295916658),(360,9298194926832661831741),(363,7416487435122425118868),(368,134704335839346),(374,16711811232),(376,827440),(379,54979943850018),(380,106114751537198),(382,126458334429393),(390,1017928977057505394),(393,118761484501107),(400,136902151151792),(406,950359589014364275),(410,116008275804275),(411,675606471471726630),(417,14027399283),(418,9298280537015010918515),(420,13490135185),(421,126457260597382),(425,128655075442742),(426,35737282363427),(427,100065222246415),(432,6899915549564329934963),(433,139104932937909),(437,9150449851754151936050),(444,102816619511922),(445,1139547061005746291),(447,9335169522659562455155),(450,1139540460647653546),(451,9335169522659562496115),(453,139104932823154),(455,7248633898),(466,136904634441842),(470,13490135175),(477,8486475167988299923571),(481,1103481976277581939),(490,102816619380850),(493,134704335569011),(496,102816485163122),(497,8486367028263948648490),(503,68726657622042),(505,106113677058071),(508,579425458704555252495883436079),(543,120960775880785),(549,15705358563),(568,1139547610359202005),(569,1053942375611023402),(585,136355080093896),(635,100616656707630),(688,14315123789751604543522),(689,2312442300355490579888528234397714),(700,3186987),(711,68723839270941),(721,463901001410535466),(726,105562780344367),(784,1121530462131069129),(850,12953198641),(880,4362534929),(882,126456320278555),(886,4362534959),(892,544971292731129894),(895,14027399318),(899,139104597393579),(920,8486340029205837258813),(923,9298212941231439749181),(932,102816753819802),(937,9150639008432972570679),(939,7181320251),(944,66524816007216),(1002,213009),(1004,385050),(1009,237590),(1010,180241),(1029,16711909584),(1032,15906570445),(1073,7181303825),(1076,544999332492271641),(1087,237582),(1103,563016481593188444),(1111,102816619479187),(1122,4243233079294842822703),(1127,13288808598),(1144,12550750355),(1147,873796744135131270),(1149,126457931284614),(1151,68723839295505),(1160,563016481593163832),(1170,385046),(1172,463901001410535438),(1173,4362567727),(1175,1171482),(1188,139104597393580),(1189,130307833036971),(1193,7181303822),(1217,138554169589835),(1223,1035946674974015622),(1224,7969822195093433688199),(1226,16711688345),(1232,136902151151776),(1233,517972787999858726),(1235,1135043460975263849),(1239,1117021365884239977),(1260,9150404784419448447030),(1272,14027382798),(1275,106114684625049),(1298,873792346222944394),(1316,563013182521401386),(1318,3154354193),(1335,35737819275281),(1352,101167352037399),(1376,35737886433309),(1377,3154403342),(1383,100609676410927),(1389,105565599039535),(1390,10470252679),(1399,1135035761172906038),(1400,9150639029324364988472),(1403,139104597393589),(1437,106114751733806),(1438,1892398),(1439,126453501706266),(1442,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575824 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8bc2e380b30e61 0x434281a30faa 0x4401886e50ce6 0x3415140118242) (w 0x218c3434031874a 0x19d201dc0010b7e 0x1722022c5bd0452 0xec02288ff0eae)) (q (w 0x91c00d82fd0766 0x68c018838b1016 0x445a283fb001a 0xbc417b40118242) (w 0x2b6a00dc02503fa 0x44000c05d0002 0xb0c000c001167a 0xee1e189488023))) (q (q (w 0x1b244d787531221 0x832022c6610d8e 0x13600081d1042a 0x2027c00101ea) (w 0x8ac000405785ba 0x176118800080b7 0x2033c2330001 0xb54000405380a6)) (q (w 0x1b616c800080d7 0x2039c2df0001 0x440d3407585b6 0x21611b800080f7) (w 0x200fc01f0001 0x8d400040958152 0x2a61868000813f 0x2058c8f10001)))) (q (q (q (w 0xd8400040b7819a 0x3363a48000817f 0x206ec1450001 0x1e400040df86f2) (w 0x1de03b800080f3 0x2075c8af0001 0xe1400040ed81da 0x3d60ad800081e3)) (q (w 0x2081c3d50001 0x442b1410984ee 0x2e00580008227 0x2090c1810001) (w 0x3bc000412387c2 0x3ce079800081df 0x2095c1fb0001 0x440e14001805a))) (q (q (w 0x460088048805b 0x21c04481af09d1 0x8540ba4049815a 0x2261c381aa810f) (w 0x2240f883090069 0x42201ac92f0356 0xdfa044c2a709ee 0x1d400f80f300ba)) (q (w 0x1401d405d968a 0x2d1403a801f00ba 0x197c524866680bb 0x11612d80448213) (w 0xee058803b00d9 0x4be1f284710339 0x260c22180970059 0x25e0b386c30d92))))) (q (q (q (q (w 0x4ba016c1410059 0x3ca097c10d014a 0xb2000c01f0002 0xc3a016c3710886) (w 0xf8c34340bf817e 0x26c47b88fa8267 0x26e079809500ea 0x1f9404b81310b8d)) (q (w 0xf6047806f007a 0xd4a037c005017d 0x2d1403782f9007a 0x26c5a28195008a) (w 0xe3a01ec05700ba 0x13ec2aa8af1095e 0xc3c053800d04fe 0x2cec4fb8053032a))) (q (q (w 0x11600f812302ea 0x11ca02ec3f304cd 0x174037c66701c6 0x85c13d830f04fe) (w 0x5d459d804503a6 0x7c0ca803d0246 0x4a2022c0530896 0xad408382bb006e)) (q (w 0xe241c883fd0926 0x15544a58811065e 0x274002800d0e0e 0x5d402980450256) (w 0x32c00f803d0246 0x233c4f88436806f 0x444052810107fa 0x2cfc23f804680bb)))) (q (q (q (w 0xe8413f82670216 0x10dc0b4833d0326 0x289446780390926 0xe61d683fd0292) (w 0xe4158810104cd 0x274029809500ba 0x1dc03a821700de 0xdc0958195001a)) (q (w 0xe601e8053008a 0x264406b811904a9 0xdaa023c3fd144a 0x61c10b8047047a) (w 0xb2403b80750312 0x4ac0f88095005e 0xf402280370072 0x2bba017c0530896))) (q (q (w 0xbc02b403780ca 0xe60848660805f 0x3042e48a490b8d 0x11604c83da807b) (w 0x9740228143007d 0x2524050837f041e 0x2b744c7403f87fa 0x1161fe80b30692)) (q (w 0x43c01f87d5007a 0x43409b8101014a 0x654029801f01b6 0x3bc01d403f805e) (w 0xf9201dcb45007e 0xff402280b1066a 0xdc08680a50202 0x2d1401f802f01b6)))))) (q (q (q (q (q (w 0x34c0e9403b8076 0x233c08c80270046 0x434052810107fa 0x48407c80f300ca) (w 0xec035809501b6 0x9e5a2802f0896 0xff4032886900c5 0x3441f28add07da)) (q (w 0x1b42a984fb05c2 0x294087800d040a 0x10e201fc0db021a 0xae406a40458232) (w 0x2b74051834b05ae 0x65c0368067008a 0x23c08083fd119e 0x294030803f006e))) (q (q (w 0xbc06d810d021e 0x112c090800d004e 0x5d2013c03b168a 0xbe00f89a1023e) (w 0xfcc08887e50079 0x13401c802f024e 0x2d140138195003e 0x21a01dc057005f)) (q (w 0xec02b8123003e 0x4041ab403b804e 0x2d201fc10d021e 0x434052810107e6) (w 0x2d1406d804f006e 0xbe013803b005e 0x36c018c031007d 0x9c017803b056e)))) (q (q (q (w 0xd0c1dd82fc805f 0x7fc03e81288077 0xd7c216853b00be 0x202c176832f06ba) (w 0x32c189803b0106 0x3bc1fd8471018a 0x15c05b802f004e 0xec1e880ce805f)) (q (w 0xee1fd834305fa 0xcc41a2835d0625 0xfec01d80831016 0xfe0ca80568077) (w 0xbe013802f0075 0x9c06d83fb025d 0xbe013803b005e 0x1d2022c621019d))) (q (q (w 0x202c17e804505c2 0x116013802f001a 0x1bfc08c8add0695 0x29421c880b07d2) (w 0x36c018810d001a 0x9c01783fb008a 0x17ec1f7868c804f 0xdfc042402f8d0e)) (q (w 0x2d14013807500b6 0xf41244031803e 0xcc0eb833d0166 0x9fc0c6858f0dc2) (w 0x2ec04b80dd01da 0x5c045802901b2 0x171a00bc027168a 0xb42014c5cd066e))))) (q (q (q (q (w 0xa40598737005a 0x53c13f83050dc2 0x20407580790172 0x59c099801701e6) (w 0x7c0ca8b45000e 0x40c0138031012a 0x5d200bc057004e 0x22400f80010056)) (q (w 0x600b8057004e 0x25401380c90121 0x1b400bc00100d6 0x9fc548810c803f) (w 0x9b4003808b006a 0x5c06d810d014a 0x85c000809f00b6 0x37c0138b45003e))) (q (q (w 0xea000c017004e 0x7c04280dd0016 0x2cf401380010112 0x17ec070802e8003) (w 0x24c00288fa802f 0x1603a823f065a 0x7e35e81170d85 0x1b0c36489a71189)) (q (w 0x73c1bf40278cce 0x44087402986f6 0x126403880118222 0x1952015c6850c36) (w 0x15e403d402d85ee 0x1af402086c2805f 0x86c14082648063 0x86c280827c8067)))) (q (q (q (w 0x30c02480af0342 0xfe40ac8485011a 0x1a2c32a86810d0e 0x114c0d040358d0a) (w 0x12405781f71346 0xcc08889290022 0x1c40004033825a 0x1c456180108077)) (q (w 0x3340ca80f68023 0x4002803d80ae 0x65400a802a8083 0x56020800100ae) (w 0xb2015c02f0ac1 0x54309865b007a 0x2bda00ac001000a 0xb60a380f504ae))) (q (q (w 0x29242d186a50b91 0xc441f9826a805f 0x654039821704a6 0xb401380c7005e) (w 0xfc00f402782b2 0x39a00fc02d004e 0x7c4d08321024e 0xd8c1568034803f)) (q (w 0x4b417b804a804f 0xaa017c8c508a6 0xbc40e0802f00d2 0x94142824f0066) (w 0x12c0fe892b0dda 0x96121802702b2 0xa2401883630d81 0x1a140fe892b0dda))))))) (q (q (q (q (q (w 0x7e00f80250c4e 0x94c272853913b1 0x654039821704ae 0x3fc01686670072) (w 0x400a801f035e 0x1f640004005800a 0x186a002c00501b6 0x18a00ac12d06aa)) (q (w 0xa419683e50806 0x36c016805700ea 0x44405280ab021e 0x98c0f1401f8002) (w 0x7e01d801e804b 0x4013c1b507d1 0x198407f8111014a 0x131c0008071003e))) (q (q (w 0x2494000401f800a 0xae26380048053 0x1a1c2ee8403004d 0x7f401240278002) (w 0x9c4ca8062804b 0x44405280ab004a 0x403880010056 0x9e047868c804b)) (q (w 0x454082805900ad 0x227c20c80fd03f2 0x1a1c2ee805103be 0x442016c0db0d16) (w 0xab4013802d011e 0x408781110156 0x400f802500e2 0x3942dd40258056)))) (q (q (q (w 0x142638036804f 0x2b3a002c01f004a 0x2cc2fd401f83fa 0x1c4340802110fe) (w 0x40028007002a 0x160028001003e 0x200ac2911581 0x74157401f855a)) (q (w 0x762d680550612 0x1408780db0205 0x46a010c00100e2 0x2ac014402580ca) (w 0x7c2ee86550053 0xa4012401f8042 0x7c003800100c6 0x19540088684803f))) (q (q (w 0x184c32d80268023 0x12640088000804b 0x6c0004011898e 0x1f8c2d940118022) (w 0x4601080108037 0x3a2013c0050525 0xa600f8005081a 0x8e00f81190045)) (q (w 0xae2df8a4d0bf5 0x8c00f820f0002 0x4400e8000805b 0xb4014801f041e) (w 0x1be40fb81128053 0x1d8400a8019015a 0x16d42e185c90b66 0x17342e3801b01f6))))) (q (q (q (q (w 0x29bc000802b000a 0xac01280010056 0x440008029004e 0x56011801f041e) (w 0x54008811d002d 0x4343868d00a2 0xa00cc0150022 0x2001c01f000a)) (q (w 0xe8400f840d0086 0x64002800d1016 0x254c08c843e8033 0xff4038800d002e) (w 0x44343801f000a 0x72006c0150002 0xc008800d0032 0x4fa000c0210002))) (q (q (w 0x14000801f024a 0x2001c3250003 0xc8c00040058012 0x3618f80008013) (w 0x2007c00f0001 0x187c00040118026 0x5634880008027 0x3c002801100fd)) (q (w 0x4405e83ea801f 0x340048001000a 0x5409c400584be 0x1964003867f0026) (w 0x1e0008071000a 0x2241bf400d967a 0x2c25780f1029a 0x4c422186a7093a)))) (w 0xdc400286590152 0x1a5c0038b450d36 0xc0078001001a 0x12))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h56 h59 h61 h64 h79 h94 h95 h107 h109 h112 h120 h123 h125 h128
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575824 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u56 Z1197 56),(R u107 Z2258 107),Z3953⟩,⟨Z406,Z1395,(R u56 Z2653 56),Z4071⟩,⟨Z701,Z1617,Z2969,Z701⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z3517,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z102 1),Z1248,Z2348,Z3992⟩,⟨(R Z509 u66 66),Z1425,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4099⟩,⟨Z820,(R u98 (R u65 Z1692 65) 98),Z3017,Z820⟩,⟨Z1039,Z2011,Z3800,Z1039⟩⟩,⟨⟨Z194,Z1286,Z2488,Z4020⟩,⟨Z569,Z1446,Z2788,Z4156⟩,⟨(R u82 Z906 82),(R u39 Z1765 39),Z3194,(R u82 Z906 82)⟩,⟨(R u18 Z1081 18),(R Z2115 u109 109),Z3905,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,Z1344,Z2594,Z4045⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1499 u95 95) u125 125),Z2922,(R u45 (R u15 Z622 15) 45)⟩,⟨Z941,(R u98 Z1836 98),Z3323,Z941⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3927,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1210,(R u112 Z2266 112),Z3958⟩,⟨(R u1 Z421 1),Z1401,(R u56 Z2665 56),Z4076⟩,⟨(R Z723 u94 94),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2978,(R Z723 u94 94)⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),Z3560,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1260,(R u112 Z2369 112),Z4006⟩,⟨(R u15 Z517 15),Z1432,Z2733,Z4141⟩,⟨(R Z824 u79 79),(R u98 Z1730 98),Z3091,(R Z824 u79 79)⟩,⟨Z1051,(R u56 Z2027 56),Z3849,Z1051⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1297 18),Z2513,Z4028⟩,⟨(R (R Z590 u16 16) u140 140),Z1455,(R u127 (R u119 Z2847 119) 127),Z4161⟩,⟨(R u82 Z912 82),(R u107 Z1792 107),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z912 82)⟩,⟨(R u18 Z1094 18),(R u34 Z2131 34),Z3913,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4050⟩,⟨(R u45 (R u15 Z631 15) 45),Z1504,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u45 (R u15 Z631 15) 45)⟩,⟨Z952,(R u98 Z1840 98),Z3328,Z952⟩,⟨(R u119 Z1159 119),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3935,(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1222,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3982⟩,⟨(R u65 Z443 65),Z1407,Z2693,Z4089⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2994,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),Z3639,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1267,(R u112 Z2472 112),Z4012⟩,⟨(R Z536 u43 43),Z1438,(R u56 Z2755 56),Z4147⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1063,(R (R Z2060 u103 103) u120 120),Z3895,Z1063⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z4033⟩,⟨Z612,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u56 Z2872 56),Z612⟩,⟨Z922,(R u34 Z1801 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z922⟩,⟨(R u82 Z1114 82),(R u98 Z2151 98),Z3918,(R u82 Z1114 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1375,(R u119 Z2626 119),Z4058⟩,⟨(R u45 Z637 45),Z1512,Z2958,(R u45 Z637 45)⟩,⟨Z964,(R u45 (R u39 Z1866 39) 45),Z3491,Z964⟩,⟨Z1182,Z2243,Z3941,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1236,Z2329,Z3986⟩,⟨(R u65 Z450 65),Z1413,Z2700,Z4093⟩,⟨(R u112 Z816 112),(R u34 (R u1 Z1666 1) 34),Z3003,(R u112 Z816 112)⟩,⟨Z1027,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3756,Z1027⟩⟩,⟨⟨Z175,Z1277,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4016⟩,⟨(R u107 Z554 107),Z1442,(R u56 Z2767 56),Z4151⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),(R (R Z3120 u123 123) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1074,(R Z2088 u43 43),Z3900,Z1074⟩⟩,⟨⟨Z275,(R u82 Z1328 82),(R u98 (R u82 Z2577 82) 98),Z4037⟩,⟨Z616,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z616⟩,⟨Z935,(R u98 Z1826 98),Z3317,Z935⟩,⟨Z1129,(R u98 Z2160 98),Z3923,Z1129⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R (R Z1390 u95 95) u123 123),Z2636,Z4063⟩,⟨(R (R Z666 u79 79) u109 109),Z1519,(R (R Z2964 u123 123) u125 125),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z3498,(R u18 Z972 18)⟩,⟨(R u56 Z1189 56),(R u112 (R u107 Z2254 107) 112),Z3945,(R u56 Z1189 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z1200 56),(R u107 Z2259 107),Z3954⟩,⟨(R u1 Z411 1),Z1398,(R u56 Z2654 56),Z4072⟩,⟨(R Z718 u94 94),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2971,(R Z718 u94 94)⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z3521,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z103 1),Z1251,Z2349,Z4002⟩,⟨(R Z510 u66 66),Z1426,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4100⟩,⟨(R u112 Z821 112),(R u98 (R u65 Z1694 65) 98),Z3071,(R u112 Z821 112)⟩,⟨Z1044,(R u56 (R u39 Z2014 39) 56),Z3813,Z1044⟩⟩,⟨⟨(R u1 Z205 1),Z1288,Z2499,Z4021⟩,⟨Z574,Z1447,Z2799,Z4157⟩,⟨(R u82 Z907 82),(R Z1770 u43 43),Z3195,(R u82 Z907 82)⟩,⟨(R u18 Z1083 18),Z2117,Z3910,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1349,Z2598,Z4047⟩,⟨(R u45 Z625 45),Z1501,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u45 Z625 45)⟩,⟨Z948,(R u98 Z1837 98),Z3324,Z948⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R u107 Z2218 107) u111 111),Z3932,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,(R u112 Z2267 112),Z3959⟩,⟨(R u1 Z423 1),Z1403,Z2671,Z4077⟩,⟨(R u15 Z735 15),Z1649,Z2989,(R u15 Z735 15)⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),Z3604,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1262,(R u112 Z2370 112),Z4007⟩,⟨(R u15 Z518 15),Z1433,(R u119 Z2739 119),Z4142⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1052,(R u56 Z2030 56),Z3854,Z1052⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1299 18),Z2537,Z4029⟩,⟨Z597,Z1464,(R u127 (R u119 Z2850 119) 127),Z4165⟩,⟨(R u82 Z914 82),(R Z1795 u103 103),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 Z914 82)⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3915,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4051⟩,⟨(R u15 Z632 15),Z1507,Z2946,(R u15 Z632 15)⟩,⟨Z960,(R u98 Z1841 98),Z3424,Z960⟩,⟨(R u119 Z1168 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3937,(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3983⟩,⟨(R u65 Z446 65),Z1410,(R Z2694 u120 120),Z4090⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2995,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1021,(R u39 Z1959 39),Z3641,Z1021⟩⟩,⟨⟨Z139,Z1268,(R u112 Z2474 112),Z4013⟩,⟨(R u107 Z542 107),Z1439,(R u56 Z2756 56),Z4148⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z3117,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1064,Z2064,Z3896,Z1064⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),(R u34 (R u18 Z2557 18) 34),Z4034⟩,⟨Z613,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u56 Z2878 56),Z613⟩,⟨Z924,(R u34 Z1802 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z924⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3920,(R u82 Z1115 82)⟩⟩,⟨⟨Z329,Z1381,(R u119 Z2627 119),Z4059⟩,⟨(R u45 Z638 45),Z1513,(R (R Z2959 u123 123) u125 125),(R u45 Z638 45)⟩,⟨Z966,(R u45 (R u39 Z1867 39) 45),Z3493,Z966⟩,⟨Z1184,(R u112 (R u107 Z2250 107) 112),Z3942,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1239,(R u45 Z2335 45),Z3987⟩,⟨(R u65 Z452 65),Z1414,Z2710,Z4094⟩,⟨Z817,(R u34 (R u1 Z1668 1) 34),Z3004,Z817⟩,⟨Z1032,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3765,Z1032⟩⟩,⟨⟨Z184,Z1280,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4017⟩,⟨(R u107 Z558 107),Z1443,(R u56 Z2768 56),Z4152⟩,⟨(R u18 Z890 18),(R u98 (R Z1745 u66 66) 98),(R (R Z3122 u123 123) u128 128),(R u18 Z890 18)⟩,⟨Z1075,(R u107 Z2093 107),Z3901,Z1075⟩⟩,⟨⟨Z287,(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),Z4042⟩,⟨Z618,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z618⟩,⟨Z936,(R u98 Z1827 98),Z3318,Z936⟩,⟨Z1132,(R u98 Z2161 98),Z3924,Z1132⟩⟩,⟨⟨Z400,(R (R Z1392 u95 95) u123 123),(R Z2644 u123 123),Z4064⟩,⟨(R (R Z670 u79 79) u109 109),Z1520,Z2965,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),Z3500,(R u18 Z981 18)⟩,⟨Z1190,(R u112 (R u107 Z2255 107) 112),Z3946,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z1201 56),(R u112 Z2261 112),Z3955⟩,⟨(R u1 Z417 1),Z1399,Z2656,Z4073⟩,⟨(R Z721 u94 94),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2972,(R Z721 u94 94)⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z3524,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1254,(R u112 Z2367 112),Z4004⟩,⟨Z512,Z1427,(R u119 Z2727 119),Z4101⟩,⟨(R u112 Z822 112),(R u98 (R u65 Z1695 65) 98),Z3085,(R u112 Z822 112)⟩,⟨Z1046,(R u56 (R u39 Z2017 39) 56),Z3823,Z1046⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),Z2511,Z4026⟩,⟨Z575,Z1452,(R Z2802 u120 120),Z4159⟩,⟨(R u82 Z909 82),(R u107 Z1780 107),Z3197,(R u82 Z909 82)⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3911,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2604,Z4048⟩,⟨(R u45 Z628 45),Z1502,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u45 Z628 45)⟩,⟨Z949,(R u98 Z1838 98),Z3325,Z949⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3933,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,(R u112 Z2268 112),Z3960⟩,⟨(R u65 Z437 65),Z1404,Z2681,Z4078⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R Z1653 u94 94) u95 95),Z2991,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1010 82),(R u98 Z1948 98),Z3613,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1264,(R u112 Z2371 112),Z4008⟩,⟨(R u15 Z524 15),Z1436,(R Z2751 u125 125),Z4143⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1057,(R u112 Z2052 112),Z3866,Z1057⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),Z2538,Z4031⟩,⟨Z599,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4166⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1108 82),(R u98 Z2145 98),Z3916,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z317 15),Z1369,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4052⟩,⟨(R u45 (R u15 Z633 15) 45),Z1509,Z2947,(R u45 (R u15 Z633 15) 45)⟩,⟨Z961,Z1852,Z3488,Z961⟩,⟨(R u119 Z1171 119),Z2223,Z3938,(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1231 u120 120),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3984⟩,⟨(R u65 Z447 65),Z1411,(R Z2696 u120 120),Z4091⟩,⟨Z814,(R (R Z1657 u95 95) u128 128),Z2997,Z814⟩,⟨Z1023,(R u39 Z1965 39),Z3651,Z1023⟩⟩,⟨⟨Z172,Z1273,(R u112 Z2479 112),Z4014⟩,⟨(R u107 Z547 107),Z1440,(R u56 Z2757 56),Z4149⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1069,(R u45 Z2070 45),Z3898,Z1069⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),Z4035⟩,⟨Z614,Z1490,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z614⟩,⟨Z926,(R u34 Z1810 34),(R (R (R Z3227 u94 94) u125 125) u128 128),Z926⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),Z3921,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z1388 u95 95),(R u119 Z2632 119),Z4060⟩,⟨Z650,Z1515,(R (R Z2960 u123 123) u125 125),Z650⟩,⟨Z967,(R (R Z1900 u103 103) u109 109),Z3495,Z967⟩,⟨Z1185,(R u107 Z2252 107),Z3943,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1242,(R u45 Z2337 45),Z3988⟩,⟨Z497,Z1421,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4097⟩,⟨(R u112 Z818 112),(R u34 (R u1 Z1669 1) 34),Z3015,(R u112 Z818 112)⟩,⟨Z1037,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3773,Z1037⟩⟩,⟨⟨Z185,Z1282,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4018⟩,⟨(R Z559 u79 79),Z1444,Z2778,Z4153⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,(R Z3123 u128 128),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1076,(R u107 Z2094 107),Z3902,Z1076⟩⟩,⟨⟨Z293,(R u82 Z1334 82),(R u98 (R u82 Z2586 82) 98),Z4043⟩,⟨(R u15 Z620 15),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2912,(R u15 Z620 15)⟩,⟨Z938,(R u98 Z1828 98),Z3319,Z938⟩,⟨Z1135,(R u98 Z2163 98),Z3925,Z1135⟩⟩,⟨⟨Z402,(R (R Z1393 u95 95) u123 123),Z2647,Z4065⟩,⟨Z681,Z1521,Z2966,Z681⟩,⟨(R u18 Z982 18),(R u34 Z1916 34),Z3505,(R u18 Z982 18)⟩,⟨(R u56 Z1191 56),(R u112 (R u107 Z2256 107) 112),Z3947,(R u56 Z1191 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z1202 56),(R u112 Z2262 112),Z3956⟩,⟨(R u1 Z420 1),Z1400,(R u56 Z2664 56),Z4074⟩,⟨(R Z722 u94 94),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2977,(R Z722 u94 94)⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z3559,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1256,(R u112 Z2368 112),Z4005⟩,⟨(R u15 Z513 15),Z1429,(R u119 Z2730 119),Z4102⟩,⟨(R u112 Z823 112),(R u34 (R Z1729 u2 2) 34),Z3086,(R u112 Z823 112)⟩,⟨Z1048,(R u56 (R u39 Z2021 39) 56),Z3847,Z1048⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1293 18),Z2512,Z4027⟩,⟨(R (R Z588 u16 16) u140 140),Z1453,(R u127 (R u119 Z2843 119) 127),Z4160⟩,⟨(R u82 Z910 82),(R u107 Z1781 107),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u82 Z910 82)⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3912,(R u18 Z1089 18)⟩⟩,⟨⟨(R u39 Z310 39),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4049⟩,⟨(R u15 Z630 15),Z1503,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u15 Z630 15)⟩,⟨Z951,(R u98 Z1839 98),Z3327,Z951⟩,⟨Z1156,(R (R u107 Z2220 107) u123 123),Z3934,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1216,(R u45 Z2294 45),Z3981⟩,⟨(R u65 Z440 65),Z1406,Z2682,Z4088⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2992,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1011 82),(R u98 Z1949 98),Z3632,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1265,(R Z2380 u109 109),Z4011⟩,⟨(R u15 Z529 15),Z1437,Z2753,Z4144⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1058,(R u112 Z2055 112),Z3868,Z1058⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1305 18),Z2539,Z4032⟩,⟨Z606,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u56 Z2871 56),Z4167⟩,⟨Z917,(R u34 Z1800 34),(R (R Z3224 u125 125) u128 128),Z917⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3917,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1370,Z2623,Z4057⟩,⟨(R u45 (R u15 Z634 15) 45),Z1510,Z2948,(R u45 (R u15 Z634 15) 45)⟩,⟨Z963,(R u45 (R u39 Z1854 39) 45),Z3489,Z963⟩,⟨(R Z1176 u95 95),Z2239,Z3939,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3985⟩,⟨(R u65 Z449 65),Z1412,(R Z2699 u120 120),Z4092⟩,⟨Z815,(R u34 (R u1 Z1663 1) 34),Z2998,Z815⟩,⟨Z1025,(R u39 Z1971 39),Z3706,Z1025⟩⟩,⟨⟨Z173,Z1274,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4015⟩,⟨(R u107 Z548 107),Z1441,Z2762,Z4150⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),(R (R Z3119 u123 123) u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1072,(R u45 Z2083 45),Z3899,Z1072⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z4036⟩,⟨Z615,(R (R Z1494 u94 94) u95 95),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z615⟩,⟨Z934,(R u34 Z1811 34),(R (R Z3229 u94 94) u128 128),Z934⟩,⟨(R Z1126 u94 94),(R u98 Z2158 98),Z3922,(R Z1126 u94 94)⟩⟩,⟨⟨Z363,(R (R Z1389 u95 95) u123 123),(R u119 Z2633 119),Z4062⟩,⟨Z652,Z1516,(R (R Z2961 u123 123) u125 125),Z652⟩,⟨(R u18 Z971 18),Z1905,Z3496,(R u18 Z971 18)⟩,⟨Z1187,(R u107 Z2253 107),Z3944,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1247,(R u45 Z2339 45),Z3990⟩,⟨Z498,Z1424,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4098⟩,⟨(R u112 Z819 112),(R u98 (R u65 Z1689 65) 98),Z3016,(R u112 Z819 112)⟩,⟨Z1038,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3774,Z1038⟩⟩,⟨⟨(R Z190 u66 66),Z1285,(R (R u112 Z2487 112) u128 128),Z4019⟩,⟨Z565,Z1445,Z2787,Z4155⟩,⟨(R u82 Z902 82),(R u39 Z1752 39),Z3177,(R u82 Z902 82)⟩,⟨(R u18 Z1077 18),(R u107 Z2106 107),Z3903,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1341,(R u98 (R u82 Z2587 82) 98),Z4044⟩,⟨(R u15 Z621 15),(R (R Z1498 u94 94) u125 125),Z2920,(R u15 Z621 15)⟩,⟨Z940,(R u98 Z1829 98),Z3321,Z940⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u107 Z2200 107),Z3926,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z403,Z1394,(R u56 Z2652 56),Z4066⟩,⟨(R (R Z694 u16 16) u142 142),Z1606,Z2968,(R (R Z694 u16 16) u142 142)⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z3506,(R u18 Z985 18)⟩,⟨(R u56 Z1192 56),(R u107 Z2257 107),Z3948,(R u56 Z1192 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
