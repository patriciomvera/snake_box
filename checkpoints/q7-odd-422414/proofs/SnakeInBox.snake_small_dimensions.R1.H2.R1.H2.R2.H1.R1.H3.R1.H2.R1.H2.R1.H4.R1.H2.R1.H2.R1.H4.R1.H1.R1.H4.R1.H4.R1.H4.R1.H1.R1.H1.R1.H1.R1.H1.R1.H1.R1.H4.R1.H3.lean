import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1326214 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279119897) (lf 68727060930637) (lf 11677958190)) (node (lf 46731190542357) (lf 680003) (lf 3359007) (lf 16644874360)) (node (lf 123708011454621) (lf 1080978823225868432) (lf 3457383) (lf 123708011454621)) (node (lf 15906349229) (lf 68725987057741) (lf 136349643374616) (lf 15906349229))) (node (node (lf 13356032135) (lf 136902151184537) (lf 132506990739632) (lf 13087801408)) (node (lf 963870386017198214) (lf 6912925767) (lf 3506479) (lf 16644014200)) (node (lf 1417385) (lf 16443416787) (lf 3424627) (lf 1417385)) (node (lf 91880723694654925561987088) (lf 123709823844560) (lf 11677319198) (lf 91880723694654925561987088))) (node (node (lf 42333143965709) (lf 11658630518499183001628) (lf 134705476960436) (lf 15436636262)) (node (lf 50029725442059) (lf 15638077641) (lf 3293509) (lf 50029725442059)) (node (lf 8486322021408760414342) (lf 1777753) (lf 3441021) (lf 8486322021408760414342)) (node (lf 1466419) (lf 1612345848116297766) (lf 11677319203) (lf 1466419))) (node (node (lf 82209907429036952849072136) (lf 4362575921) (lf 1711436585663037500) (lf 868442)) (node (lf 53328528793629) (lf 183623811153934) (lf 3391835) (lf 53328528793629)) (node (lf 11745452171) (lf 136904298930377) (lf 131951059927056) (lf 11745452171)) (node (lf 16443220149) (lf 132506789404841) (lf 1015843) (lf 16443220149)))) (node (node (node (lf 1597575) (lf 101717107974297) (lf 131957302001836) (lf 117659958689846)) (node (lf 1237015) (lf 1859779) (lf 3178789) (lf 15435972710)) (node (lf 1008894837687255184) (lf 63228026200147) (lf 3441003) (lf 1008894837687255184)) (node (lf 97318524510375) (lf 123709890928797) (lf 95667980976156) (lf 97318524510375))) (node (node (lf 92919001391241) (lf 1548467) (lf 1666395641519816754) (lf 12885729344)) (node (lf 84628054252200188107210760) (lf 127008023060679) (lf 3326259) (lf 84628054252200188107210760)) (node (lf 1876141) (lf 16443482325) (lf 3375481) (lf 1876141)) (node (lf 106114751783081) (lf 63229100089443) (lf 1597470) (lf 106114751783081))) (node (node (lf 1140973575) (lf 12685058205) (lf 1693419988130267192) (lf 16644595832)) (node (lf 1286173) (lf 7181393995) (lf 3457357) (lf 1286173)) (node (lf 11879653543) (lf 66526963769429) (lf 3383707) (lf 11879653543)) (node (lf 819754100241744018) (lf 127558852821190) (lf 12885426211) (lf 819754100241744018))) (node (node (lf 114910844690577) (lf 11806208974138999439392) (lf 3293443) (lf 1015898)) (node (lf 53328528793617) (lf 5436448785) (lf 3539291) (lf 53328528793617)) (node (lf 4094009387) (lf 9150593986187708924056) (lf 10200793112) (lf 4094009387)) (node (lf 3825655859) (lf 8855486620552901755048) (lf 11677491246) (lf 3825655859)))) (node (node (node (lf 1335443) (lf 136902151184567) (lf 1657386792527921232) (lf 15369420854)) (node (lf 118207768879251) (lf 1679561) (lf 3309861) (lf 933994)) (node (lf 811043) (lf 63228026183699) (lf 3408241) (lf 811043)) (node (lf 96768768688270) (lf 1843297) (lf 10469720092) (lf 96768768688270))) (node (node (lf 9597722763) (lf 1466523) (lf 68727597867123) (lf 131954281152576)) (node (lf 119309428072601) (lf 7047028807) (lf 3244351) (lf 119309428072601)) (node (lf 96218610196615) (lf 1540279456911376406) (lf 3473785) (lf 96218610196615)) (node (lf 132504104607919) (lf 860261) (lf 827422) (lf 132504104607919))) (node (node (lf 3154370575) (lf 532535) (lf 136905641238713) (lf 131955757547606)) (node (lf 8117414155484147122316) (lf 7315628109) (lf 3457359) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 66526426767385) (lf 100065222246416) (lf 15637815465)) (node (lf 93091568025198314593337364) (lf 127008761233574) (lf 737315) (lf 93091568025198314593337364))) (node (node (lf 10403111059) (lf 106115288670369) (lf 3482023) (lf 131956428636256)) (node (lf 53328528777241) (lf 7583965201) (lf 3440993) (lf 53328528777241)) (node (lf 7315267629) (lf 1558296054712582170) (lf 105563317338136) (lf 7315267629)) (node (lf 100617327796375) (lf 1630362445917470794) (lf 123156980039726) (lf 100617327796375)))) (node (node (node (lf 11208351879) (lf 106115288703129) (lf 132507057856721) (lf 12214747190)) (node (lf 118209782145159) (lf 1630279) (lf 3309867) (lf 136355548954736)) (node (lf 1859747) (lf 7852433491) (lf 3506545) (lf 1859747)) (node (lf 62125695688721) (lf 1585320401323032608) (lf 136349911810076) (lf 62125695688721))) (node (node (lf 11476787339) (lf 68723839311925) (lf 68727597867093) (lf 737347)) (node (lf 17044376608787) (lf 14027399367) (lf 3547567) (lf 17044376608787)) (node (lf 127005875364007) (lf 972895731106496662) (lf 3219847) (lf 127005875364007)) (node (lf 106114751733905) (lf 1941733) (lf 16107044894) (lf 106114751733905))) (node (node (lf 95667176464522) (lf 450591) (lf 136905573990584) (lf 15033172058)) (node (lf 10551681742394114621454) (lf 15906513101) (lf 3408215) (lf 10551681742394114621454)) (node (lf 10994466657705893576714) (lf 136903762043081) (lf 9664413712) (lf 10994466657705893576714)) (node (lf 16443154611) (lf 66528037642313) (lf 1335402) (lf 16443154611))) (node (node (lf 14161436819) (lf 106115489988768) (lf 3490065) (lf 15436914790)) (node (lf 53328528744465) (lf 62128917192721) (lf 3342691) (lf 53328528744465)) (node (lf 15906218155) (lf 53332555816989) (lf 15369175064) (lf 15906218155)) (node (lf 101167352037526) (lf 1941613) (lf 11677810734) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 66524816023577) (lf 68727060930605) (lf 105565330604086)) (node (lf 117110136348821) (lf 811075) (lf 3408159) (lf 1015909)) (node (lf 106113677861009) (lf 1728595) (lf 3506535) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 10201563160) (lf 8707709976289488486540))) (node (node (lf 13745036271623) (lf 9150418326558640242840) (lf 132506990543024) (lf 117660629778496)) (node (lf 1253401) (lf 5839052807) (lf 3522863) (lf 1253401)) (node (lf 1482921) (lf 14832836821) (lf 3473779) (lf 1482921)) (node (lf 106114751783085) (lf 123709823844512) (lf 12214255646) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 12953559221) (lf 2039929) (lf 1597546)) (node (lf 10537361555) (lf 15638143177) (lf 3342661) (lf 10537361555)) (node (lf 1384489) (lf 66526963769431) (lf 3473789) (lf 1384489)) (node (lf 11289650596080848748562) (lf 1612345848116068390) (lf 11678277678) (lf 11289650596080848748562))) (node (node (lf 88520417992845) (lf 4362575905) (lf 1711436585662906428) (lf 16107044954)) (node (lf 18144022437905) (lf 183623811121166) (lf 3440987) (lf 18144022437905)) (node (lf 783720904639398026) (lf 136904298930329) (lf 9664610320) (lf 783720904639398026)) (node (lf 16443154581) (lf 136904835915945) (lf 1335420) (lf 16443154581)))) (node (node (node (lf 1204363) (lf 136901614297269) (lf 130307430383788) (lf 12214550582)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 3195173) (lf 136354877866086)) (node (lf 1008911880453062800) (lf 63227623530515) (lf 3457387) (lf 1008911880453062800)) (node (lf 97318524477583) (lf 123160135106716) (lf 100066027552796) (lf 97318524477583))) (node (node (lf 900812294115631238) (lf 1548459) (lf 1666395641519685682) (lf 15369502784)) (node (lf 119307280507029) (lf 963880284776317062) (lf 3522869) (lf 119307280507029)) (node (lf 1026919682631073954) (lf 16443416725) (lf 3408249) (lf 1026919682631073954)) (node (lf 97318524493969) (lf 106993846205060452603936802) (lf 14362001438) (lf 97318524493969))) (node (node (lf 2080514063) (lf 12684992669) (lf 1693419988130136120) (lf 1597564)) (node (lf 51131384569877) (lf 6241755211) (lf 3359055) (lf 51131384569877)) (node (lf 12416524455) (lf 66526426865689) (lf 9663922192) (lf 12416524455)) (node (lf 1482805) (lf 127558852821158) (lf 12886237248) (lf 1482805))) (node (node (lf 1204243) (lf 106115557171377) (lf 3326211) (lf 15369764960)) (node (lf 53330676293663) (lf 5436416017) (lf 3318163) (lf 53330676293663)) (node (lf 3020251149) (lf 51133398278219) (lf 10939990040) (lf 3020251149)) (node (lf 101717107957927) (lf 9150634525732254580904) (lf 13087653934) (lf 101717107957927)))) (node (node (node (lf 873787397950750854) (lf 101717107875993) (lf 1657386792527921200) (lf 126456051843126)) (node (lf 100615582834823) (lf 1745097) (lf 3326245) (lf 16643981418)) (node (lf 1368227) (lf 116562394103954) (lf 3441009) (lf 1368227)) (node (lf 96768768655502) (lf 53332287299617) (lf 123155772080156) (lf 96768768655502))) (node (node (lf 10403029131) (lf 1400987) (lf 66528306159701) (lf 12885835840)) (node (lf 7969822190145161576596) (lf 4899528713) (lf 3309887) (lf 7969822190145161576596)) (node (lf 100616656707719) (lf 1540278906820018198) (lf 3506553) (lf 100616656707719)) (node (lf 132503030849681) (lf 893029) (lf 1875998) (lf 132503030849681))) (node (node (lf 96216999387275) (lf 532527) (lf 136904835801273) (lf 14362230870)) (node (lf 2080595991) (lf 7315496973) (lf 3490127) (lf 2080595991)) (node (lf 15637881001) (lf 123709622509781) (lf 105562780467216) (lf 15637881001)) (node (lf 12416622771) (lf 1908841) (lf 1335386) (lf 12416622771))) (node (node (lf 12013723795) (lf 869298094524989600) (lf 3547567) (lf 15033319520)) (node (lf 35736342732817) (lf 62128917192781) (lf 3473761) (lf 35736342732817)) (node (lf 4094009357) (lf 1558295504352788506) (lf 13087473688) (lf 4094009357)) (node (lf 828762948696850582) (lf 1630362445917470762) (lf 11677769774) (lf 828762948696850582)))) (node (node (node (lf 13355835527) (lf 136902151184565) (lf 132507057856689) (lf 136351656640566)) (node (lf 819738705199775878) (lf 5839069255) (lf 3326251) (lf 16107143280)) (node (lf 10773348927599370633250) (lf 5704933397) (lf 3539313) (lf 10773348927599370633250)) (node (lf 62125695672337) (lf 1585320401054597152) (lf 10469998620) (lf 62125695672337))) (node (node (lf 11476885643) (lf 68723839311901) (lf 68727597867061) (lf 1597530)) (node (lf 17044376608779) (lf 14564270279) (lf 3178821) (lf 17044376608779)) (node (lf 127005338427527) (lf 118761685926038) (lf 3375485) (lf 127005338427527)) (node (lf 132504104607913) (lf 2007269) (lf 933918) (lf 132504104607913))) (node (node (lf 95667176464518) (lf 385055) (lf 136904768684216) (lf 827482)) (node (lf 1318945) (lf 14027432077) (lf 3424599) (lf 1318945)) (node (lf 11745468587) (lf 136903762043033) (lf 123154966773776) (lf 11745468587)) (node (lf 12685090997) (lf 66528037642281) (lf 16107462768) (lf 12685090997))) (node (node (lf 7748434236364146507923) (lf 106115221553312) (lf 3522833) (lf 1876074)) (node (lf 53330676293649) (lf 132506252353741) (lf 3359079) (lf 53330676293649)) (node (lf 12685025453) (lf 68725718605901) (lf 126454038577176) (lf 12685025453)) (node (lf 100617260679318) (lf 68727060930667) (lf 131953073193006) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 66524279021593) (lf 132507057627309) (lf 12214362166)) (node (lf 954848893111279762) (lf 1630403) (lf 3473695) (lf 1876092)) (node (lf 123708011454617) (lf 50033618231379) (lf 3359083) (lf 123708011454617)) (node (lf 1433647) (lf 68725718556701) (lf 10469228572) (lf 1433647))) (node (node (lf 40133852274697) (lf 9150449853405299277976) (lf 132506722107568) (lf 12885639232)) (node (lf 48932092846089) (lf 6912794631) (lf 3211569) (lf 48932092846089)) (node (lf 1876137) (lf 16443449557) (lf 3506547) (lf 1876137)) (node (lf 97318524526737) (lf 123709823778976) (lf 12885426206) (lf 97318524526737))) (node (node (lf 918820095555379338) (lf 12953559213) (lf 66528306077785) (lf 16107724912)) (node (lf 10537361547) (lf 7181279307) (lf 3211591) (lf 10537361547)) (node (lf 3825606697) (lf 53332287348761) (lf 3506557) (lf 3825606697)) (node (lf 12282405043) (lf 1612345298024710182) (lf 12214255651) (lf 12282405043))) (node (node (lf 114908697059469) (lf 4362543153) (lf 1711436585126035516) (lf 933978)) (node (lf 53328528793625) (lf 183623408467982) (lf 3473755) (lf 53328528793625)) (node (lf 1417261) (lf 8265118743802991411352) (lf 136349106503696) (lf 1417261)) (node (lf 9002857885867424759956) (lf 136905372803273) (lf 100067235512366) (lf 9002857885867424759956)))) (node (node (node (lf 1335435) (lf 106115288719529) (lf 1974385) (lf 123157516910646)) (node (lf 47832447000599) (lf 1646787) (lf 3227941) (lf 15436054630)) (node (lf 352291) (lf 63228026216531) (lf 3285391) (lf 352291)) (node (lf 792729753094504590) (lf 123160135041180) (lf 105563585773596) (lf 792729753094504590))) (node (node (lf 1138699) (lf 1548443) (lf 1666395090623021106) (lf 126456722931776)) (node (lf 101715631349911) (lf 1035937878814244998) (lf 3244349) (lf 101715631349911)) (node (lf 1368103) (lf 1540279456911474758) (lf 3424633) (lf 1368103)) (node (lf 132503030849705) (lf 125359560868002) (lf 737310) (lf 132503030849705))) (node (node (lf 3154255887) (lf 106115557138589) (lf 1693419987324829752) (lf 123159664394326)) (node (lf 85837127663781805736280084) (lf 5167996941) (lf 3408207) (lf 85837127663781805736280084)) (node (lf 15637749927) (lf 66526963769417) (lf 10939924496) (lf 15637749927)) (node (lf 4094107701) (lf 1044962122311188646) (lf 1597603) (lf 4094107701))) (node (node (lf 5570256915) (lf 106115557171361) (lf 3350935) (lf 126458870415456)) (node (lf 18143888220177) (lf 7584096337) (lf 3375457) (lf 18143888220177)) (node (lf 7315234859) (lf 1558296054712647754) (lf 95667712540696) (lf 7315234859)) (node (lf 101717107957911) (lf 9150666052578913616040) (lf 117659421818926) (lf 101717107957911)))) (node (node (node (lf 4764852231) (lf 136901614297257) (lf 1657386792527724592) (lf 12214681654)) (node (lf 118209782161559) (lf 1745101) (lf 3162411) (lf 1015914)) (node (lf 1400995) (lf 1744981) (lf 3457393) (lf 1400995)) (node (lf 96218677297294) (lf 1585320401323098192) (lf 15369207836) (lf 96218677297294))) (node (node (lf 11476770955) (lf 103366039781530) (lf 66528306159669) (lf 136352327729216)) (node (lf 7969822190145161576584) (lf 5973352521) (lf 3350935) (lf 7969822190145161576584)) (node (lf 127005875314855) (lf 119311441649815) (lf 3539321) (lf 127005875314855)) (node (lf 106114751766673) (lf 1876195) (lf 15435874334) (lf 106114751766673))) (node (node (lf 96216999387271) (lf 532511) (lf 136905574121688) (lf 136353804124246)) (node (lf 2080595983) (lf 100344827939109294114947084) (lf 3539279) (lf 2080595983)) (node (lf 8560118009301034123400) (lf 136903762043093) (lf 13087408144) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 66528037642343) (lf 15033720928) (lf 12685058227))) (node (node (lf 14161207443) (lf 106115490054320) (lf 3383707) (lf 136354475212896)) (node (lf 53328528777233) (lf 62127843418129) (lf 3490145) (lf 53328528777233)) (node (lf 11879686315) (lf 1810525) (lf 117657945423896) (lf 11879686315)) (node (lf 101167352135846) (lf 1630362445917274154) (lf 15369355310) (lf 101167352135846)))) (node (node (node (lf 11208417415) (lf 106115288604825) (lf 132506789224625) (lf 12214829110)) (node (lf 963853893275631750) (lf 6912811079) (lf 3408175) (lf 16643981426)) (node (lf 1384611) (lf 14564368595) (lf 3359091) (lf 1384611)) (node (lf 62125695639569) (lf 12986944727638820388896) (lf 286750) (lf 62125695639569))) (node (node (lf 13624369291) (lf 68723570810909) (lf 136905641074869) (lf 15033983072)) (node (lf 50029859676187) (lf 15638012103) (lf 3195205) (lf 50029859676187)) (node (lf 127005875298439) (lf 118761685827734) (lf 3391869) (lf 127005875298439)) (node (lf 132504104607889) (lf 57731273482311) (lf 16643981342) (lf 132504104607889))) (node (node (lf 1187857) (lf 1432179869500162078) (lf 1121530463204868280) (lf 1876058)) (node (lf 18144022470681) (lf 8707854109071898132620) (lf 3473751) (lf 18144022470681)) (node (lf 96218878664843) (lf 136904298930389) (lf 126453501706256) (lf 96218878664843)) (node (lf 12416622741) (lf 136905372803303) (lf 1335410) (lf 12416622741))) (node (node (lf 15944596496403) (lf 581699) (lf 3522841) (lf 16108003440)) (node (lf 106113677893785) (lf 132506252353737) (lf 3408231) (lf 106113677893785)) (node (lf 11879686285) (lf 68725718605853) (lf 10201415704) (lf 11879686285)) (node (lf 1515577) (lf 68726792478797) (lf 11677876270) (lf 1515577))))) (node (node (node (node (lf 1335431) (lf 106115288719541) (lf 131957302001868) (lf 13087719478)) (node (lf 954862087519248530) (lf 1728707) (lf 3522847) (lf 15435907174)) (node (lf 123708011454609) (lf 63227757764691) (lf 3391851) (lf 123708011454609)) (node (lf 11142049619144025096206) (lf 68725718491165) (lf 10940022812) (lf 11142049619144025096206))) (node (node (lf 92918464454791) (lf 12685041835) (lf 1666395641519816786) (lf 123158187999296)) (node (lf 84628054252200188107210772) (lf 98531217821732469624815622) (lf 3162419) (lf 84628054252200188107210772)) (node (lf 1482925) (lf 14564368533) (lf 3252619) (lf 1482925)) (node (lf 132503030849709) (lf 123709555343520) (lf 548894) (lf 132503030849709))) (node (node (lf 1171471) (lf 12953559197) (lf 1693419988130267224) (lf 1597554)) (node (lf 85772310036618) (lf 58829979623499) (lf 3375433) (lf 85772310036618)) (node (lf 7046832169) (lf 66526426882073) (lf 3539325) (lf 7046832169)) (node (lf 12282388627) (lf 128108608413863) (lf 12215148598) (lf 12282388627))) (node (node (lf 114909770817679) (lf 4362477601) (lf 3162371) (lf 16643981402)) (node (lf 35736342749201) (lf 1712209) (lf 3490139) (lf 35736342749201)) (node (lf 3288703019) (lf 9150562459341049888920) (lf 9664692240) (lf 3288703019)) (node (lf 1499191) (lf 136905372803241) (lf 105564793733166) (lf 1499191)))) (node (node (node (lf 1597579) (lf 106115288719513) (lf 62129722695729) (lf 12214640694)) (node (lf 100615582834835) (lf 1679555) (lf 3260709) (lf 16107044970)) (node (lf 417827) (lf 50033618214931) (lf 3375473) (lf 417827)) (node (lf 96768768688294) (lf 121510263619740) (lf 13087506460) (lf 96768768688294))) (node (node (lf 5033517067) (lf 1466539) (lf 2007157) (lf 12885770304)) (node (lf 119307817394327) (lf 5436416071) (lf 3277117) (lf 119307817394327)) (node (lf 100617059377319) (lf 1540279456911474710) (lf 3449251) (lf 100617059377319)) (node (lf 106114751783057) (lf 827491) (lf 15033171998) (lf 106114751783057))) (node (node (lf 2080497675) (lf 106115557073053) (lf 136905641238745) (lf 15369683030)) (node (lf 85837127663781805736280076) (lf 6241787981) (lf 3440975) (lf 85837127663781805736280076)) (node (lf 12416589993) (lf 66526963769369) (lf 95667175669776) (lf 12416589993)) (node (lf 7852236853) (lf 127558852591782) (lf 14362632278) (lf 7852236853))) (node (node (lf 12013707411) (lf 106115557105825) (lf 3449251) (lf 15033253984)) (node (lf 35736342732825) (lf 6510223377) (lf 3408225) (lf 35736342732825)) (node (lf 4094042157) (lf 1558296054712647706) (lf 100065759117336) (lf 4094042157)) (node (lf 101717107859607) (lf 59930565173323) (lf 11677679662) (lf 101717107859607)))) (node (node (node (lf 10134610055) (lf 136901614297241) (lf 1657386792259289136) (lf 131953610063926)) (node (lf 118209782145171) (lf 1026937276964864194) (lf 3244331) (lf 16107061360)) (node (lf 1466531) (lf 5973385299) (lf 3482023) (lf 1466531)) (node (lf 1450033) (lf 1585320401323098144) (lf 131951865233436) (lf 1450033))) (node (node (lf 10403045515) (lf 1548349) (lf 68727329415221) (lf 12885917760)) (node (lf 1269787) (lf 99135754527527676485877768) (lf 3522881) (lf 1269787)) (node (lf 100617059360903) (lf 118761685926086) (lf 3187075) (lf 100617059360903)) (node (lf 132504104607917) (lf 1908965) (lf 868382) (lf 132504104607917))) (node (node (lf 79174434898054) (lf 450607) (lf 136905574121656) (lf 14362312790)) (node (lf 2080563215) (lf 14832771277) (lf 3359063) (lf 2080563215)) (node (lf 1400875) (lf 136904298930391) (lf 117657408552976) (lf 1400875)) (node (lf 12148170901) (lf 66527500755017) (lf 15436374118) (lf 12148170901))) (node (node (lf 14161240211) (lf 106115490054304) (lf 3375377) (lf 15033401440)) (node (lf 53330676293661) (lf 62128917192777) (lf 3514795) (lf 53330676293661)) (node (lf 12684992683) (lf 68725987057755) (lf 123155503644696) (lf 12684992683)) (node (lf 101167352135830) (lf 1630361895557480490) (lf 126455514972206) (lf 101167352135830)))) (node (node (node (lf 13355901063) (lf 136902151184553) (lf 132506990739664) (lf 12885450816)) (node (lf 963870386017198226) (lf 56630687899719) (lf 3440943) (lf 1015922)) (node (lf 1417379) (lf 14832804051) (lf 3391859) (lf 1417379)) (node (lf 62126769446929) (lf 123709622460577) (lf 1335326) (lf 62126769446929))) (node (node (lf 13624500363) (lf 68723570745373) (lf 136355885383892) (lf 1876163)) (node (lf 50029725442067) (lf 14564335817) (lf 3227973) (lf 50029725442067)) (node (lf 8486285992611741450374) (lf 118211594469526) (lf 3416479) (lf 8486285992611741450374)) (node (lf 8855234388183685070992) (lf 1612345848116297798) (lf 1015838) (lf 8855234388183685070992))) (node (node (lf 82209907429036952849072140) (lf 1581121) (lf 1711436585663037532) (lf 15435874394)) (node (lf 18144022470673) (lf 183623811153990) (lf 3359067) (lf 18144022470673)) (node (lf 11611234443) (lf 123709622493337) (lf 9664544784) (lf 11611234443)) (node (lf 16443187381) (lf 132506789404873) (lf 16644333688) (lf 16443187381))) (node (node (lf 29139004497941) (lf 614467) (lf 3522845) (lf 1876082)) (node (lf 106113677893777) (lf 132506252353681) (lf 3424615) (lf 106113677893777)) (node (lf 15906250925) (lf 68725987057749) (lf 131951596797976) (lf 15906250925)) (node (lf 66524279136281) (lf 68726792478765) (lf 136351119769646) (lf 66524279136281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202351c54909f5 0xd3c2bf44818a92 0x14c2352c6990ce2 0x1a9e280844908e2) (w 0x14b225bc473096d 0x14bc28946a98a5e 0x112420b86ab8a5a 0x1abe29784f08d5b)) (q (w 0x1ace1cd86b18a5a 0xf5422346b58896 0x120624084ec8d6f 0x1ae6237852d0895) (w 0x1adc1df86a30a51 0x11c428046bb87aa 0xf0235ec3c50a03 0x5341f646a78d4e))) (q (q (w 0x1b062a4850e8d7f 0x11e2243c473090d 0x4dc0fc447989ee 0x3e41cd46c38126) (w 0x9642d246c585f2 0x39c2ad46038c06 0x14dc25340e781d6 0x109416c842081d7)) (q (w 0xae415f833c894f 0x13ee36084fa8573 0xf5422686ab0825 0x4e41e546c787f6) (w 0x1b2e10c812a8d93 0x1b3629e853f09dd 0x13d2367c4750a75 0x145c26846d189ee)))) (q (q (q (w 0x8841b1845c89a3 0x11761db83bb0d02 0x134a369c1bb04f5 0x12041cc44d389ee) (w 0x152426f448181b2 0x4a36bc4ed0dab 0x3142e9c63b0ba6 0x1b5429d463b8186)) (q (w 0x178c32580128db3 0x18842e580128c97 0x175431e80128b97 0xa2c23684c28bab) (w 0x874365463d8926 0x1b6e09c818e8d97 0x135a36ec52f09b5 0x1b7e29484d78a92))) (q (q (w 0x1b8630385c70025 0x133a239c4730945 0xb8c19884a38dba 0x5760ae81908dc7) (w 0x186a372c1a304f1 0x1b9e30686090686 0x4aa374c53f0a79 0x1794375c2430352)) (q (w 0x1bb60bd86110b8e 0x193c2e786eb0bd9 0x68c09546eb82f6 0x1bbe34285e30c02) (w 0x18442e382450d95 0x1bbc0d486008b8f 0x193c2e7812a8d97 0x1a142f1812a8b9f))))) (q (q (q (q (w 0x193e12c85a08bc7 0x95c2d146ef8bca 0x1bc6377825784b6 0x11b608d846d0925) (w 0x168a249c0370329 0x6c413a46f384a2 0x15ee1d4857a8deb 0x132a37bc6cf0995)) (q (w 0x1bee27686f98a92 0x14fc27046fd85c6 0x1212380c4d90dff 0xc342d6448589a2) (w 0x140426e47038b76 0x7840a8812a8e0b 0x1c1e0bd845908b6 0x1c1c089811703e9))) (q (q (w 0x9ec221836308ba 0x1176107810504ee 0xf3a267c52f099d 0x4e40ca43cf8272) (w 0x189418686328e0f 0x169412985a08e13 0x95412d85e68e17 0xa241e8470b8e16)) (q (w 0xf541e1470d850a 0x170c2f580128e1f 0x16ec1d485b68b87 0x21e0eb80868e23) (w 0x4fa0ebc1a7094d 0xb041f5413f8226 0x64a253c4230842 0x115a389c12f0352)))) (q (q (q (w 0x7da38ac3b70776 0x109238bc08f038e 0x145238cc2bf0586 0xdf432c447188e2) (w 0x141228ac5930cee 0x49c11145938a92 0x14bc29042238242 0x141636085048a43)) (q (w 0x14ea2a4c5490a39 0x1524287471b8b26 0x1476367851c8e3b 0xfd2367c5290899) (w 0x1502282c4150a0a 0x11be296846308de 0x14aa205c3b90815 0x112422f871f8dd2))) (q (q (w 0x119e29b84668e43 0x147a391c4310b79 0x152429447258a7e 0x13f2394c4290e4f) (w 0xf1428fc51f0a7e 0x1c8c2df472b885a 0x1ae635c85408e47 0x117a396c6e90a21)) (q (w 0x1ac4226472f8706 0x1b042654731873a 0x142e28b850a8997 0x1b060bb817b0321) (w 0x1cc2283c53f0a0d 0x1192398c2f907aa 0xfec20a473387f6 0x10c422a86348e6b)))))) (q (q (q (q (q (w 0x5441f54737885e 0x188a39cc41f0846 0xd8414b473b867e 0x109c393844a86c3) (w 0x1cfe09082248e7b 0x115422d81df0881 0x1d061a3844a83bf 0x1cde21383d30e6d)) (q (w 0x1d0e1e9842f08a9 0x115422c815307d1 0x1d1e0a8845a8e8b 0x15ae2b9856b0025) (w 0x15ce13d81db04f1 0x11d623a853b08c9 0xa2c00084670975 0x1f4012802308cf))) (q (q (w 0x3b405380a90102 0x20608e801280fb 0xe8a076c2fd052d 0xd9c08ec3a705ae) (w 0x46a16bc291052a 0xafc1d142fd8c7a 0xa541c642bf874a 0xbe41cd43678716)) (q (w 0xe3627b85188717 0x137a241c53f0905 0xfc223ac36d08ea 0x3f413b44bb87f6) (w 0x120e24184e089bf 0xc16187830508cd 0x3b2187c35d06c1 0x2f41b840ed85f6)))) (q (q (q (w 0x1acc22642fb8592 0x13861ea8361869e 0x18f61b786d7072d 0x10521c6c38d09e9) (w 0xbb41cc44f585da 0x136c35783968d67 0x1abe176841089b7 0x137a3a4c149027d)) (q (w 0x130c145474b848e 0xe0c12385888987 0x106620c84548e9b 0xcda3a7c1050e15) (w 0x7c19d4751855a 0x54c13d4753866e 0x14fc29e84648eab 0x14b429784e28a7b))) (q (q (w 0x14be3a987508a5b 0x14fe14c8341066d 0x7d40fb801d027d 0x1d4e36b83988ea3) (w 0xefa3abc2a10659 0x1b74197475987aa 0x4d41e5475b89e2 0x1d7e17683948ebb)) (q (w 0x117a25fc4bf0515 0x1d8e20887618e5a 0xf241e580210555 0xf2435f83d08ecb) (w 0x1d9e1e984108d7f 0xfa23b4c3570a5d 0x1db622d876b829a 0xcdc19f809506d1))))) (q (q (q (q (w 0x1306260828a8edf 0xe623b8c6b1088d 0xe6a37dc2e10df6 0x13dc27346fd8dfa) (w 0x17dc3ac85fa89cf 0x133e26784fe89ef 0xb7a27fc23704e9 0x41c38547598542)) (q (w 0x1dd609683c08ee7 0x193c2f282110e15 0x1dde025854e8c9f 0x21a3bcc21108b1) (w 0xeec21f406f80de 0x10fe1dd8440810f 0xaaa1d6c1190759 0x45c0e442ab850a))) (q (q (w 0xa1e14383128393 0x5020b1c11502c5 0xa1415641418226 0xc4e1db83e8855b) (w 0x101a1f4c3b707d9 0xee420443ed8772 0xfae1db83ea880f 0xa9a204c25f0e15)) (q (w 0x43c0e1427d84fa 0x5660868158821f 0x171a088c1110755 0xa0418241c3841e) (w 0xa9e23480008503 0x46a000c46b0001 0x122c08d43058912 0x1106246811a8757)))) (q (q (q (w 0x46a234c48f0235 0x12ac0e8411b8922 0x11ae258825c83a3 0xa2a12ec4b304b9) (w 0x131c15b428b897a 0x145c26482d4856f 0x11ee25c847a85ab 0x11fa23ec4b908f9)) (q (w 0x12e40e8447f8972 0x122629b849483a3 0xa2a1d5c5390755 0x149c220428b8a72) (w 0x122e29384be8883 0xa9a234c50d08d1 0x13ac26042a789d6 0x123e25a849a891b))) (q (q (w 0x2248c4b50951 0x44c0094001896a 0x46608c80128227 0x4a08ac1150025) (w 0x47c0094117822e 0x12562cf8012823f 0x4a24dc5d70025 0x176c00944a98bba)) (q (w 0x12c62c380128957 0x4a259c5df0025 0x153400944b58bb2 0x1e003812a8027) (w 0x4aa006c00d0255 0x173409540118022 0xebc14181108257 0xa0e1da83ac8223))))))) (q (q (q (q (q (q (w 0x4aa08cc2890231 0x16a424a412b8c7e 0xebe320849a875b 0x12aa24ac6470951) (w 0x163c258449b8c8a 0x12ae32484b28953 0x4a258c6430969 0xb243ac40138aaa)) (q (w 0x12d637f84cc8967 0x109225cc2e70965 0x102c0bf812107d6 0x8442f244bd8e72) (w 0x340038116897f 0x131e16483728983 0x1ada15ac2b505f9 0x1b7c19744c98e3e))) (q (q (w 0x128c17244eb8896 0x10940bf840a8947 0x1c6c25d450d883e 0x149e36c83708a2f) (w 0xa0229bc2990d7d 0xa061b8837306f6 0xdee1ed83d905f9 0xa6c02780d50501)) (q (w 0x13e16f82e10546 0xb9c17f877705c1 0xa8e1be82fa8503 0x150c17884710829) (w 0x153639684608a73 0x1c2e14555882a 0x170a2c3c00d0022 0x117a2c7c0970132)))) (q (q (q (w 0xea41fd84270a3a 0x14bc2f6459f8862 0x12415282e28a5f 0x12e425a836c8093) (w 0xb7a25cc2c9061a 0x1ba427e45c78532 0xfec27b845f0b9b 0xfe422f44f78752)) (q (w 0x176636c836e8baf 0x176e1b78701065d 0x177618683470116 0xb2422f86f705bd) (w 0xbc42a745df87f6 0x190620485e68c7f 0x1bba275c08d09d5 0x193c22c46438422))) (q (q (w 0xdb427385028c8f 0x139e16482a1077e 0x161a25fc259097d 0x19262fa821b043e) (w 0x1d8c35fc3fb0bf1 0x17ec21885f707aa 0xa0c29b85de8db3 0x10c42fa85eb0bf2)) (q (w 0x14de2fd85fd0bfe 0x17fc1ba82e70db2 0x167c2fc45df8bfa 0x17ec21884f68b3f) (w 0xcdc14c85f90bee 0x17dc2cf830d0bda 0x41c31f44f78bf6 0x17ec20485e70a6e))))) (q (q (q (q (w 0x17fc2ef83a709ee 0xc7c19183750bfa 0x17d414b86010bde 0x150422f44f78bd6) (w 0x109c39c852107f2 0xc342fc83a90972 0x17f42ff84310bea 0xc8c1ba852f0bee)) (q (w 0xa5c30085ef063e 0x12e627b85eb0bea 0x8ec1fe848d04b9 0x118c22f829b03d2) (w 0xb7c140842b0892 0x134429086a90a76 0xdb427284e30daa 0xb9c3b282c907a6))) (q (q (w 0xc342f485f30bd6 0x17f41ba84310bda 0x109c1f7845e84bb 0x1b542a486e906da) (w 0xa6e21885290a56 0xd1c2b681050c81 0x14341e9829b088e 0x17e4141825d074e)) (q (w 0xdd418a85ed061a 0x17bc1c485890646 0x18042fe85ff0862 0x13dc2f585f5052e) (w 0xa8c2d0425d8972 0xb9c16f84cd0dfe 0x1344172429b8592 0x153c272804b062b)))) (q (q (q (w 0x179c2d081070546 0xa6c1d382c90812 0x97419b82990bf2 0xe242c4831f0646) (w 0x17d414b86010bde 0x12dc134425d8bd6 0x191c12e42698a8e 0x17d414b83230652)) (q (w 0x132c16f425d8bd6 0x404385429b8822 0xe2605e85dc8647 0x44a1f7c3db05f9) (w 0x7fc27544098032 0x11be237844a896f 0x12e6218837d0476 0xe22275c725084d))) (q (q (w 0x16242d0838986fa 0x1d3c2b6870b0202 0x14be18083a089ef 0x180229bc1510ea9) (w 0x12d414044f789ee 0x17e430082c90546 0xc04140c5890b42 0xe841d181070202)) (q (w 0x167e2f7870b04ba 0xb2426886ff009d 0x17e430084dd09b2 0x17cc2d0808b065e) (w 0xd7c2b683410b82 0xc3412e83a505ce 0xa5c2cf83530bda 0x13e2fe85eb0bea)))))) (q (q (q (q (q (w 0xd7e201840105f9 0x9ec13b817b037d 0x179e1ff82fc8bbf 0x17ba027c04f0bdd) (w 0xd4c2f6804f09ee 0x17ac2fa82970b3e 0x9e2027c5fd0bfe 0x13de0db8353848a)) (q (w 0x3622cfc3fb0821 0x18fe15184838906 0xc0438581010501 0x10bc22c42818ee6) (w 0xe8c14083a08c83 0x17ac2fa829706ba 0xefa027c04f04ba 0x13c2f7425d8542))) (q (q (w 0x2f41be836e809f 0x191e10784de8503 0x96438585e5048e 0x1bde00d833e8db3) (w 0x161a380c04705c1 0x17d60bd85878bea 0xf6c20b81450891 0x1ce61fd845e8e37)) (q (w 0xdb414c8303066d 0xcdc03a82868eab 0xf7c1e44759867a 0xb2c1f847658552) (w 0x1b341cb42cb85a2 0x1ce23bbc46305a3 0xaf41e547398862 0x1d6c1cb477b87a2)))) (q (q (q (w 0xa441ef850c8eb7 0x121624282e087bf 0x9d23bec42f08ad 0x1b34232477f8422) (w 0x1e0e1a084588f03 0xd561ac8355052d 0x77a3c2c22104f5 0x10fc22c47878652)) (q (w 0xc1424481588f13 0x1e2e0e381fa8913 0x11c422f87430821 0x1d0e27786e909e6) (w 0x13a3c6c1e1087d 0x10fa3c7c293052a 0xdc23c8c3130246 0x1d5a3c9c3970dae))) (q (q (w 0xb9c2114757861a 0x167e176859e8f2b 0xc4a3cbc24504e9 0xeac252479982a2) (w 0xf9c1ee813e8f37 0xbe407a83988f3b 0x1e861c684148f3f 0xe5a3d1c43108c5)) (q (w 0xa2c26246b18d62 0x131610882768517 0x1e96208838d0735 0xe6a3d3c31d050d) (w 0xbdc1ec87718ee2 0x1eae186832e8f53 0x1122196c30d0659 0xc3425b452d8a5a))))) (q (q (q (q (w 0x7040fa44b78862 0x124624884c28f5b 0x161a275c4eb09b1 0x5440bd87af8486) (w 0x1ec6229827b04ee 0x13cc238859f0bf1 0x167e06d82ed0736 0x17ea3d9c19704e9)) (q (w 0x167e1e983410b3e 0x1ed61c18781072d 0x17c4300859f0f61 0x1ebe3cb87ae8b3f) (w 0x13bc37486bf08c9 0x91c2c48383072e 0x9d406d82370f63 0xfa40a8815304f6))) (q (q (w 0xd042f886010bf6 0x10fa2cfc59f0586 0x1ee622b87b7864a 0x13cc23886bf0829) (w 0x18042fd82ed0736 0x36c13a81970682 0x1e841c547bb84ee 0x1eec2f847a185f2)) (q (w 0x1ba43be84628f77 0xe6c2c484ef0706 0x8dc13d80db048e 0x1efe0f084568f7b) (w 0x17d63df85f50f79 0x14f23dec43f08ad 0xe6c2c484ef0706 0x14f611b80db048e)))) (q (q (q (w 0x91c3d080f50b11 0x9ec0cb81b90a9e 0x17d42fc83fb0a7a 0xd0430085fb05da) (w 0x17d61c187768a7b 0x8dc06d82470b12 0xe0c07a87768f7f 0x17c429e87ba8eef)) (q (w 0xbf229ec6430b3e 0xbdc1ed8439047e 0x104c22f846505e6 0x13bc23886e9082a) (w 0xe0c0e5839709e6 0x3fc0da85890b0e 0x17cc3d0854f0372 0x36c0cb85c10bd2))) (q (q (w 0x17c413a82770d7e 0x13d2179c5ff0682 0xe0c232854308e2 0x17e41fd82470b12) (w 0x167e11b827b032e 0x8dc2cf80db0f61 0xbce1a085f105e6 0x12bc1bf824108c5)) (q (w 0x1c6c100846906be 0x11c437486a90896 0xe2c27984ef09e2 0x3f42a7856d05f2) (w 0x17a42f980c901fe 0x1ea4201825f0b82 0x43a1bfc0db0862 0x109c214830b03d2)))))))) (q (q (q (q (q (q (q (w 0xc1427c80eb0222 0xf6c075c35f08da 0x111c35b844b047a 0x152437486a908c6) (w 0xe5c27684ef09e2 0x1ea41bf85890706 0x17042f485f30862 0x44620183fb01b6)) (q (w 0x153a0f4c2f30bf5 0x81c3628587036a 0x96436c85e50ada 0x105a179c5a1029e) (w 0xc2e238830585da 0x10ec21c835f09e9 0x113422583db07b2 0x13cc27884710d52))) (q (q (w 0xdfe2e085e90be6 0x7f41a082f385e6 0x13d613c81970bf6 0xe0c27cc37f0ebd) (w 0x9e40cb84f50b12 0x13d62fd81fd0682 0xdfc232840f0899 0x13bc27886e90d52)) (q (w 0x16241c1840f8ebe 0x167e0fe8237048e 0x130c120838108c9 0x11a4236835f095e) (w 0xf6421d843902ca 0x1134225858707b6 0x1ba43548207041a 0x96427784f10bca)))) (q (q (q (w 0x3fc2a785a10716 0x17042f485f30192 0xe0606d81fd04be 0x12940d0805d0211) (w 0xdfc232816f0756 0xf6421d843906be 0x1aa4226844b07b6 0x1d7c27784f10dd2)) (q (w 0x2c41c085890706 0x7a40fe859f09ea 0x17a42f9853d0bfe 0x97c30085fb0b82) (w 0xd7a0f4c3410be2 0x3aa1bfc43b0872 0x8fc11e83db07b2 0x117c22584470d6e))) (q (q (w 0x152421884630e72 0x1aa427786e909da 0x51418240eb89e2 0x117a1d5c3db089a) (w 0x105a088c4310222 0xdfa17bc2f707b2 0x11642ff82f70756 0x1aa42318465085e)) (q (w 0x13bc27884710dd2 0x17042f485f309e6 0x9dc11b827b032e 0x11642ff42f78ebe) (w 0x105c2318445085e 0x13cc27784710dd2 0x3842a782f90732 0x91c2c385890372))))) (q (q (q (q (w 0x5ec0cb85a10486 0x1d3417b823704f6 0xc12070c5fb04ee 0x13cc238845b07a6) (w 0xbde0cb80db072e 0x4462ff81110bf9 0xe5c27786e905ee 0x3842fd827501b6)) (q (w 0xbde30085f103d2 0x1efc21784590221 0xe5c27786e905ee 0x7a407080db0bf6) (w 0x13ca088c6010be2 0xf4c17bc6b30616 0xc160cb80db08b6 0x11141af823d08c5))) (q (q (w 0x1ba420b841507b6 0xe6427984ef08e2 0x40c2c4854f05f2 0xd341a7856d09be) (w 0x65c18285ff0692 0x17042f485f304ea 0x1904231430581b6 0x151436886b28617)) (q (w 0x8dc06d830b0693 0xdfc23243ab860a 0x50c27786e908c6 0x153c17c87af0732) (w 0xd341a7856d0206 0x8dc13783ab0bfe 0x17a42f98111060a 0x38406d85fb0b82)))) (q (q (q (w 0x38630085f103d2 0x180407083770bdd 0x13e42ff40e18be2 0x7f413c81970c86) (w 0x7a612286488223 0x8dc0f4840f0bfd 0x17fa088c1fd0222 0x9e40cb864f05e6)) (q (w 0x4441c1874d0b12 0x1bba088c1fd0bf6 0xd3c2b681e9841e 0x44608886430bfe) (w 0xe042c480eb0bf9 0x17042f485f3072e 0x17fc06d86010bf6 0x17c407081110c86))) (q (q (w 0x12fc2ff42f38c02 0x16241c083058b42 0x4442fd82f30706 0x44630085f101c2) (w 0x15b4088834f0609 0x3862f880e103d2 0x44600e80750225 0xe62179c34f0c35)) (q (w 0x100420a430585de 0x4400686e0869b 0xde431e437f8c22 0xdfe003837e8703) (w 0x6421d5c0550325 0x69c0c843d98366 0x111606d8278881f 0x117c1ce83f90f29)))))) (q (q (q (q (q (w 0x14ac29986e90da2 0x11b616483f688d3 0x1d5a252c4d70d9d 0xdfa251c2a10946) (w 0x5340a0437f8c22 0x12fe35486b6895f 0x13d6122824306fd 0x13e610c821d06fd)) (q (w 0x1d12299c78708a9 0x109a29ec1df0f22 0x17961e2859f8a3e 0x44619b81110679) (w 0x484308c1a7094d 0x147e28f84288c83 0x190e35b8727084d 0x45a324c7a70679))) (q (q (w 0xaec156464f80e6 0x1b1619f833b0577 0x12ba367c6a90891 0x4e40fc46d987ba) (w 0x45408981948ddf 0x1c9e14c83c48e37 0xe723a2c649067d 0x1a021cec735071a)) (q (w 0x6dc3cb474d8e2a 0xb0c15e833c8ebf 0xfdc28384fc8f0f 0x6c15d4791878a) (w 0xf4215dc33f0676 0xcea3cac0190036 0x1c7c23047a986d2 0xd3c234844a8e3f)))) (q (q (q (w 0x1ae439c44698862 0x1ebe0c1800c8d73 0x152a3d8c3fb08c1 0x105a028c04d00a2) (w 0xbb43d247bb85e2 0x156e178855a8f4b 0x189c2d280e90aa5 0x1efe12c85b881d3)) (q (w 0xdc23e0c2ed05c1 0x12623a9c3790ea6 0x1252153c159054e 0x126633f800d000e) (w 0x1f0e0d481a3000d 0x1f160d481a30981 0x183427c81050dc9 0x70e10782590386))) (q (q (w 0xeb227cc5b30021 0x1b962d9800d000e 0xdfc12c84f989f2 0x87410c820f0f8f) (w 0xbc421186168f93 0x12d417047cb85ce 0x4141a944b586e2 0x454089818e86a7)) (q (w 0x1f36095800d000e 0x14921a9c3530f91 0xd0c21583970da2 0x1e419d85ab0e06) (w 0x16ec0e483830e46 0x16f411a81c10b7e 0x1f261a1863c8a4b 0x643e7c03700ad))))) (q (q (q (q (w 0x16142928191031e 0x1022292c15b0b5e 0x10260c8818f006e 0x181e12c860702b6) (w 0x1824373830d0c79 0x187430c83770c7b 0x181c03b860b0676 0x18f2303c259016e)) (q (w 0xe0c03c80bd0676 0x187430c81c90c16 0x70c2c58607046a 0x3f4058852504b2) (w 0x9e406d80ad0206 0x83c3e3824502b6 0xd4c10e82210432 0x83c12b81e880f3))) (q (q (w 0xb243a9407980f2 0x3400883ac815b 0xdfc12c85b30f86 0x87410c820f0346) (w 0x72411a407980f2 0x83c03c86f08163 0x70e00887cc80f3 0x72630182550de5)) (q (w 0x1ab20f4c31f050d 0x1e542da83d505e2 0x1cd426582e08433 0x11c110c2f10592) (w 0x16e40f5819506a7 0x6940d382350a96 0x16dc0cb86e502ea 0x8d21bfc5bf0b5a)))) (q (q (q (w 0xdfc00881c702ea 0x9a4399437f8b66 0x3ce11d80f306fa 0xeb409b82190329) (w 0x10c40798585018a 0x16dc14185bb0b5a 0x161210cc5a90b7e 0x16dc2d680c301e6)) (q (w 0x152c2dc82190b7e 0x5ec0d281a706fe 0x16f40fe819702ea 0x1c0c23a421989f2) (w 0xdf4164823b0b56 0x16b42c282bb07f6 0x8d406180770b6e 0x9a627c815b0322))) (q (q (w 0x16ec38887230d4d 0x149c39942bb8b7a 0xf5415d437f8592 0x4e42da812d0b7a) (w 0x11d627c815b031e 0x1b542d5870306dd 0x11841a0853b0676 0x1c8c25c837d0476)) (q (w 0x1dc2dd85ad0b0a 0x8d405b84090186 0x16e425383f90302 0x7bc0f585bf08ea) (w 0x7f410c818f0272 0x56c2d985bd0b52 0x1ca4224421989f2 0x7042dd87110e46))))))) (q (q (q (q (q (q (w 0x1c7c22444758b7a 0x1c2c10c85a48973 0x72410982170412 0x442e5421980f2) (w 0x56c0b080070a4b 0x3429245278c56 0x1022292c62b000e 0x24c0fd4603834e)) (q (w 0xf543674607826e 0x4e422f862d0a82 0xdc2c6819506fa 0x8c430385cb018a) (w 0xfec31984310c4a 0x8842a946078c5e 0x6540cb81a5008e 0x181c11a81eb031e))) (q (q (w 0x149c10b863503fa 0x82410985250e16 0x189431786370392 0x181e10c825500f2) (w 0x18f60c781eb0469 0x181c31881a70c06 0x149438585270c42 0x824109821904aa)) (q (w 0x1cea303c0790392 0xa041e2830d0532 0x1a9e12a86d50d46 0x117c31883f90c21) (w 0xea4353853b0e72 0x4e4218837d0c5a 0x18cc312858d025a 0x1dc06181fb0c5e)))) (q (q (q (w 0x181c04781c7046a 0x149c10b86350c56 0x82410985250e16 0x95403c86370392) (w 0xf5425c408f8432 0x129c318860787f6 0x18cc09c84310c5a 0x18d4315818f0c5e)) (q (w 0x23c11b817b0302 0x95429385250c6e 0x82410b82130432 0x1e40fe870b0392) (w 0x109416c840a80f3 0x8ac0c7408f8842 0xa8418685e48413 0x85e358844a8427))) (q (q (w 0x1bea10cc23d05f9 0x188a16cc2ef0592 0x63a308c62d0542 0x1f22353c14f0296) (w 0x1af427246ad861a 0x151436883048d63 0x1af61bc82d8860b 0x1b3e0a7814b0319)) (q (w 0x1b961bb83790b35 0x1bf2379c78707d5 0xb8237dc34f05de 0xb2417046fd8df2) (w 0x1ca617680ac8e3f 0x7ea18ac31509c9 0x87c003473b826e 0xbbc1cd47538436))))) (q (q (q (q (w 0xa5414387a88737 0x11a42fe47a98522 0x15b430085ff01c2 0x19a2234c07903fa) (w 0x1b9637285910706 0x1f262b384310ac5 0x1f361a78431042d 0x176a25bc347096d)) (q (w 0x1b8a3e8c37d061a 0x13615082f1009a 0x1b8e11a80730161 0xada26dc4db0f55) (w 0x941eb82e30df2 0xc541b842b785d6 0xb8c15884168fa7 0x11dc23c86f90a32))) (q (q (w 0x96178802500c2 0x9ea23bc24304ed 0x1e423cc2770dda 0x9ec0e446ed8ade) (w 0x11dc27c47d580f2 0x1f540d481a30faf 0x724378856900f2 0x1f5412c86ec8fab)) (q (w 0x1bb637881850392 0x1af23eac22b0d4d 0x9641d646bd81ea 0xbc428247d98dc2) (w 0xa4c1c745058592 0x1b9428a47db8522 0x1f6e3ed82be8a2b 0x1f762d782590c19)))) (q (q (q (w 0x85a30bc7bf0c2d 0x16ec1a780f10e46 0x9ea3dfc5bd0b0a 0xdf430547df843e) (w 0x14ec36a82a28fc3 0x1f8e1fd837d08be 0x724378818508f1 0xd3c3d047e584b2)) (q (w 0xd041ba86b88fcf 0xe9621883a7074a 0x112c1ba83410745 0x144c37486a90e72) (w 0xe9417384150a22 0xfec21887e70c1a 0x7f437686150c32 0x15440cb821b0c36))) (q (q (w 0x7240d88617035e 0x1544071861d0de2 0x96437686f1035e 0x90c13c81c90fca) (w 0x1f5427a46b98392 0x9640e486f104f2 0x724378818508f2 0x6a43e3447984b2)) (q (w 0x1bc435c84790346 0x1aac22544798392 0xe8c1738341082a 0x1e8235cc3fb074a) (w 0x1ae23f2c34f01f2 0x16ec391873906ea 0x1f942d781fd0a72 0x16f42df85b707f6)))))) (q (q (q (q (q (w 0x1f1c12182770436 0x6c430b81a30352 0x1bc40e481af0a96 0x1ae623c86ed032e) (w 0x45427c81310755 0xeae2d4815b02c2 0x63c02a80530225 0xeae2d483ab0322)) (q (w 0x91412187d509f1 0x11e435c827904f6 0x63235cc6f10392 0x1bb60d5813100aa) (w 0x1f560d581230755 0x64a3f2c2830795 0x13e23f3c017003a 0x1daa3f4c1ad034e))) (q (q (w 0x1dae22b84590586 0x10fc19282930ed9 0xb3c15a476d8ed6 0x10440b78145039a) (w 0x516209846108be 0x7d20e6c3c10b69 0x1ccc2df42b58312 0x65c22242cf846e)) (q (w 0x11c436884150d66 0x111617685430a8a 0xf7a3f5c3d50825 0xf7e149828d01da) (w 0x1bc23f6c0ed0741 0x74e0e281d30dea 0x1c4425984cf077d 0xefa259c2a10b6e)))) (q (q (q (w 0x1415643bf8b3e 0x1da419082870eb2 0x133c25985aa899f 0xb041e982e70b52) (w 0x16f2160c5b5089e 0x12ce1a0834308b6 0x133e0da815109f1 0x7d22cfc2110f2d)) (q (w 0xd1c2b745a98422 0x84422d47698c36 0xd0c1a385768fdf 0x16041a286748fe3) (w 0xd3c2ba47f18fe2 0x83413d45758c9a 0x1a8c15083c28fe7 0xc021e1c4630a76))) (q (q (w 0x77c1d08293052a 0xdf41bf41df8a66 0x1fc42ba86548a67 0x1fd604b83ac8aeb) (w 0x27228ec51d08c1 0x14041e047f7826e 0xf023fdc5230ff3 0xe40c745cd8b9a)) (q (w 0x1ffe156833c8ffb 0x7e4400c0950b55 0x13e40a881490966 0x9dc13d824f049a) (w 0x93427c4803841e 0x1ff40c94805849e 0x6ec0db84f88ffb 0xbfe17f8050900f))))) (q (q (q (q (w 0x202610f821b09f1 0x4b43d587050781 0x114c0fb81f50112 0x724388834107a6) (w 0x203611481f49017 0x203e40682090de1 0x20460a8814d0325 0x116a409c2590b6d)) (q (w 0x18f215ec337057a 0x83410381c302b6 0x1ac41b9463d84ea 0xcca1b9c2c90752) (w 0xea418683c50e0a 0x109c1a3857a8d63 0x14ec26b85490f56 0x15ee18684310f46))) (q (q (w 0x39c2a580fb0b5d 0x3ee144828281cf 0x3a20f4c07703d1 0x4426040e981ce) (w 0xa2604c873a8507 0xa9a15ec3590579 0x1c543b542a7821a 0xd7e1d9835e86b3)) (q (w 0x16a15bc29d056d 0x28202cc0590006 0xa0a02dc09f000a 0x4a4320409f8256) (w 0x74e0ea81d28143 0xada079c19f01e5 0x88c3cb428386a2 0xece00b86f6856f)))) (q (q (q (w 0x161a1c0c30d0701 0x108c1db81810386 0x81c13a44c1884a 0x83410381c28c83) (w 0x102e148840a8def 0x7da382c3d3011d 0x1bdc0e1827503aa 0x1b043bf84a68e77)) (q (w 0x1c4c0c8812902f2 0x161a0bcc1930272 0x1082389c20d040e 0x108a1dcc3b70772) (w 0x19c02b476b80ce 0x5dc36d80a0902b 0x4bc25340a18302 0x5c0fc46db8272))) (q (q (w 0x20660838056902f 0xd621f5c40b07d5 0x1dec1f4440b8272 0x83427c43e98796) (w 0x1294198477b840e 0x16bc083854a894b 0x1a8240dc2ed05e2 0x1c3a40ec68d07aa)) (q (w 0x14ba387c6a30542 0xc7e1498295063e 0x1e8a297c1491019 0xde43c944c98992) (w 0x1e4e3b0841286f3 0x7da40fc64f03e9 0x16d2410c45703b2 0x208e14c82a1079e))))))))) (q (q (q (q (q (q (q (q (w 0x209634483d50d39 0x1f0c00680110e35 0x1c6e0d181a90256 0x1f0c0068011075d) (w 0x81c3e1c1a90346 0x12aa413c6790c5a 0x1a04003800d0022 0x68c10382111053)) (q (w 0xfec3d0482b829e 0x194c2188656905b 0xf4c40a84248ca7 0x4b409c85b50576) (w 0x18f40c78019006e 0x9b4108815b02f2 0x6c41dc81fd0dee 0x63c11381f282f3))) (q (q (w 0x1e5c12181c3025e 0x6c41dc81790dea 0x205600288188caf 0xb1421c843b0bcd) (w 0xb842318465053a 0x13bc37c86e905c6 0xe0c177839909da 0x6c410486f4853b)) (q (w 0x10e60a6808e858b 0x1e5c12181c3058a 0xb160d883b90dea 0x11c02982d90a95) (w 0x88c36c818e85b3 0xd3c10b443b82b6 0x16ec2de87230bcf 0x1b662df85ad06ee)))) (q (q (q (w 0x64403382d900ad 0x20240ad843b084a 0x36c2d683770db2 0x16dc03c856903fa) (w 0x20662df87dd0362 0x49c0ad86030161 0x1b62417c009000a 0x36c40c882f1012)) (q (w 0x9b403c856903fa 0xc8419d48198fba 0xa1415582970832 0x3ec1e483df073e) (w 0x504210842503ae 0x88c417818f0876 0x88e1dc812102b6 0xe7c19e82c90b8d))) (q (q (w 0x117c1fc842305ce 0x14a429586f90dd2 0x12dc1be84490b56 0x16f42dd85ad0e46) (w 0x168c04783d30b7e 0x16142db856903fa 0x206411188090202 0x6c432b807904da)) (q (w 0x13dc37b4223858a 0x6c41dc86b904f6 0xaae03880c6850b 0xe7c164875505bd) (w 0x117c1fc842305ce 0x14ac37c86d50dd2 0x1c8c1be84490a52 0x16fc2de85bb0b5a))))) (q (q (q (q (w 0x7f4404808f07a6 0x16dc03c822300b6 0x206408085850362 0x26a02dc28502f2) (w 0x56c41786e300e2 0x9b40bc805b024e 0x16e142822300f2 0x8ac0bcc439031d)) (q (w 0x6c43cb824309f2 0x1e0202dc05b0dea 0xbbc210839907f2 0x63c11381f48447) (w 0x4bc0fa4285825e 0x9b412282430022 0x1c40d883b90c7a 0x205440842c580e6))) (q (q (w 0xe7e00586f509ea 0x186c3f084310e41 0x1f1c30c821b0c3a 0xe7c0fe81530876) (w 0x109421183d307f2 0x41402d82590362 0x3641648484873f 0x182c05e861507bf)) (q (w 0x15441cf82e70096 0x22402d8259020e 0xb1406d81b10fce 0x182c05e80ac873f) (w 0x18342c580db0c2a 0x162c1cf82e704b2 0x2b602d8259058a 0x18741f386e70f69)))) (q (q (q (w 0x24437a823709ea 0x1ed2048c60d00f2 0x13d430e83e705e6 0x186a179c6f5046e) (w 0x187437284198f9a 0x10ec3e386190436 0x15bc17981fd02a6 0x109421183f90122)) (q (w 0x162c1cf860d015a 0x6c43f3805b04b2 0x1062048c2c501b6 0x54c1bb87c70436) (w 0x56c047861d0c16 0x15bc30681fd0c32 0x3f408086f5046a 0x36c1628091048e))) (q (q (w 0x1c402d82590362 0x844050409180e6 0x9ec13c84790dee 0x63a050c1b10772) (w 0x1bdc0f780ad82b6 0x1bd2162c1b10772 0x70a1cfc2c5048a 0x1bd41cf8243050a)) (q (w 0xa160d883b9058a 0x1bd43cb817909e9 0x1b8404d816100f2 0x6c43f38091050a) (w 0x24602d80a104b2 0x5e63fe814d0445 0xfe421080571021 0x162c1c1817908ca)))))) (q (q (q (q (q (w 0x8dc27a861d01fa 0x41430680790dea 0x28406d81030aa2 0xc140d8805b04b2) (w 0x187407e858b0706 0x40c2a881050c1a 0x16c12c80a101b6 0x186c14e861282f3)) (q (w 0x11c1f383e10c2a 0x5e40988193011e 0x8dc27a861d0286 0x1e5c2a8860d0b16) (w 0x40c08280fd0dea 0x28406d81b100f2 0x96430785c50c0a 0x6c4104417980b6))) (q (q (w 0x1bd40a9808e8447 0x4840988223050b 0xbbc1b041318362 0x1da43a286088447) (w 0xb24305429d800a 0xfe43e542c58c2a 0x164c16283f50e02 0xa7422685290df2)) (q (w 0x18542a8808f07a6 0x64c0ab80550036 0x186c0fe8091031e 0x6c41dc882f0ea6) (w 0x4c427a86f502f2 0x129a14ec05b04b2 0x23c0d883b907d6 0x1d4c14e813b0362)))) (q (q (q (w 0x1bd40d883b9105e 0x16c12c813109ea 0x6c412382848263 0x14b4151413b82b6) (w 0x96430e860b0862 0x186c0fe82858c32 0x50427a83dd0dea 0x41c02b81931022)) (q (w 0x96409880a10362 0x186a0a0c3d300b6 0x54c008821b050a 0xa161e9825903fa) (w 0x13d41fc876b1021 0x42414286f505e6 0x6c41dc81410c1a 0x5e42b780a101b6))) (q (q (w 0x9642c581310fb2 0x6c4047814180b6 0x9640b0815b0c2a 0x1c14111428580b6) (w 0x440fe821b0c36 0x4ec37a85510c1a 0xa1412380ff0202 0xee40b0815b0fb2)) (q (w 0x15bc05080db0362 0x4c402d825902f2 0x2c40e982348277 0x15c058c00b006e) (w 0x16c050824701fe 0x86e0d881910262 0x2c427a82450871 0x6440c7805b04b2))))) (q (q (q (q (w 0xada058c1b10276 0x10940a084af07ba 0x86c058805700ce 0x185409d818f0322) (w 0x16c05082590362 0x1cea058c13102f2 0x1f3c31e41318b3e 0x63c0c883b9026e)) (q (w 0x70a09dc1b10162 0x19520a0c2450486 0x1a2c34e86670eae 0x13c426b86a9089a) (w 0x177432c417989da 0x15dc32686730cea 0x14542ba8179072e 0x109425e83d30f0e))) (q (q (w 0x3fc0838067080a 0x7f403c86f7016e 0x50437a863d0276 0x4bc09c81310db6) (w 0x6c41dc818f0322 0x24402d80a101b6 0x4bc0f9405b8162 0x1bdc37a82270282)) (q (w 0x6c41dc805b02b6 0x167a02dc0b10122 0xc943c64067836e 0xf9c3bf87ef08ae) (w 0x1c540e9809f0376 0x16c37880670422 0x2863dc87ee8123 0x2c63bf82430422)))) (q (q (q (w 0x4c6403825b0b0d 0x1e7405881bb00ce 0x2440fb81f5003a 0x4ee02d86f10422) (w 0x2c03881630469 0xcd407d83c88283 0x9dc0578141013a 0x6ec09f813b0486)) (q (w 0x743ce87ef0162 0x19c04881f703ea 0x19e02d86f10422 0x422048c25b0759) (w 0x21c3c7832901a2 0x20c08440b183c6 0xa6437d40838f1e 0xa1c191876f0be2))) (q (q (w 0x2c40f28083010a 0x15b42a785ff0096 0x20e06d86f104b6 0x2c61a5820505f9) (w 0x107c1e984470892 0xffc1fe82e705d6 0x134c1fa82e107f2 0x127c25085070d52)) (q (w 0x1c8c1648187093a 0x152c2de85ad00a2 0x16ec2df85690b6e 0x169c2ce85b10b42) (w 0x55c01d80350106 0x3ec3b2812d0396 0x4fc0938141013a 0x1bc40fa81f7003a))))))) (q (q (q (q (q (q (w 0x5b4058403b8246 0x61c22f84470892 0x11cc354853b07a6 0x138c36a82e90792) (w 0x12d414c82af09d2 0xb241be87d306e2 0x16b42c280510e46 0x15a42db854b0b7a)) (q (w 0x16c42d085bb0b7e 0x20e07d85a70b3a 0x1e3c042808703c9 0x314084808304b6) (w 0x72c01d8235016e 0x504091813f025a 0x7dc0fa801d024e 0x2442e1403b8de2))) (q (q (w 0x9dc033803a8107 0x20c13a81bd032e 0x7dc0a081f5003a 0x74c12186f1040e) (w 0x1ab201dc05b024e 0x16242f885ed017a 0x96c2fe85ff0bde 0xc341a1875a810f)) (q (w 0x16f42d685af0b56 0x3f428a80870b76 0x22401d874f012a 0x36c0e9806703ee) (w 0x1bc4103824304ee 0xd3c3da403b80b6 0x24604a81f6810f 0x16c0db81bb0261)))) (q (q (q (w 0x163c0fc40b18076 0xd0c40085688263 0x16ec39185f5069e 0x16fc2de85850b5e) (w 0x4fe12d84f88277 0x13dc10681798e26 0xec02d86f104f6 0x5e437841878162)) (q (w 0xe820bcc03b00b6 0x10141c7804f0e32 0x4043c780ed0846 0x6de12d85eb0252) (w 0x17c4300837708d1 0x96c2f780db036e 0x61c058806700b6 0xb2437e41b782f2))) (q (q (w 0xbfc39184490a52 0x108c2dd83d305ce 0x16dc2d081fd0842 0x1c7a0ddc5ad0b7a) (w 0xf4c28682e705fe 0x150437c86a90892 0x16ec391845f0a76 0xdf42df85bd0b6e)) (q (w 0x6ec1fc84050b7e 0x7f405881010b0a 0x16c2d08179030e 0x5e60db85ad00ce) (w 0x15a40bc86d90b5d 0x19c0fe8079036e 0x161a033c18701b6 0x16c0338797027e))))) (q (q (q (q (w 0x203a01dc0b10076 0x9d4090808f029a 0x16c378803b041a 0x96c2fb403b8162) (w 0x96c300405b8b6a 0x1d3c2d740678b7e 0x2c61a383430ad2 0x4861a78383042d)) (q (w 0x4fe2fc87e30bdd 0xbc4164804b0969 0x11241a883ee82f3 0x4fc2fd41878896) (w 0x16242d080670076 0xb9c39a41b78202 0x17e42fe81bb874a 0xec2fd853108e2))) (q (q (w 0x1c4c1228279032e 0x7bc3f241bd8de2 0xe9c08e804f0572 0xf4c1ea85ed0bee) (w 0x112c2248341068e 0xec2fd81b7037a 0x6de37885eb00ce 0x5ec121852f0b0d)) (q (w 0x74e13d8277037b 0xdf42f741e38de2 0x1182102c23708de 0x1fc1af845f0196) (w 0x2a405383070566 0x29e0458331065e 0x22403e82f50699 0x17b409881f9005a)))) (q (q (q (w 0x50c0a485fd014e 0x81413a8197037e 0x17a42f985c10bf6 0x135c29a847d0a9e) (w 0x11c429586e90a52 0xdea03ec44b0a62 0x104c1c28387047a 0x65c35f845f08c2)) (q (w 0x11c403e81650f2e 0x112c29585310dd2 0x168401d85fb0de2 0x1f62f485f30b82) (w 0x29e2fc82f10e69 0x8c13e80410515 0x12c03082e300be 0x1aa422483d505e2))) (q (q (w 0x143c289847b0df2 0x17cc2d080a70a36 0x4d440640a78bd2 0x16c30385f88153) (w 0x8dc12185870152 0x29c0cb82750f2e 0x1f41a383510696 0x40408385890a9e)) (q (w 0x19c01d85fb03c6 0x74a03ec1b70de2 0x1c4a053c0790e9e 0x91c13b8279036a) (w 0x38c06e854f0b12 0x29c2b6807d01b6 0x1e4a03ec5a10de2 0xfec22b837d07a6)))))) (q (q (q (q (q (w 0x16242fc843f0bde 0x49c12282770202 0x65c108878f0bf6 0x48c0a887bc814f) (w 0x90c08382768197 0x29c0658587037e 0x1f42053c2110f1e 0x2032098c5ef017a)) (q (w 0x1e3c21f8457029a 0x90c2c382430422 0x29e053877f0b3e 0xfec1d485cd08c1) (w 0x16c1ea85f902cb 0x19c2fd812d026a 0x17f411b85ff0de2 0xa641e983cc80b7))) (q (q (w 0x1be423882e30822 0x6de230853b0a86 0x90c2c3805b1019 0x1f40fe82750f2e) (w 0x1bc403380a70bfe 0x6f4378405b8076 0x40409f8588837b 0xec2fd81bd04ee)) (q (w 0x1f40fe805b0b42 0x1bc403380a70bfe 0xdac39c405b8076 0x1c4c23b407d884e) (w 0x6e40da80a78b0e 0x9e41228712827f 0x41c09f81bd84f6 0x17fc21885fc827f)))) (q (q (q (w 0x74a0f1c21103a7 0x6f40f185df0196 0x17b404581308197 0x17fc3bc834106ae) (w 0x4042c4842f0862 0x4fc06581050ada 0x168402d85fd0f1e 0x16e01d86f100ce)) (q (w 0x1a0433f84310d09 0x192c21884988197 0x1c00680110956 0x68c31e41318196) (w 0x2c204413f848a 0x4dc02b41bd801e 0x6f413c8107031e 0x56c0c880cb027e))) (q (q (w 0x83409881a3048a 0x74e02d82070422 0x64402b8005018d 0x56c094813f037a) (w 0x68c13c81070202 0x1bda09fc24500b6 0x6f610886811056 0x1524374807d0975)) (q (w 0x1124294852b0b26 0x19e433d83d50752 0x19f433f86850cba 0x6bc02b871a80fb) (w 0x1f437b8007001a 0x81c0fe803b037a 0x4fc0e9805b041a 0x34008811880fb))))) (q (q (q (q (w 0xfa208cc3b5000e 0xec03e81bd8272 0x4fc08c821100b6 0x27a02dc207041a) (w 0x44089407d838a 0x1e5a08cc12b001a 0x10c434b413f8346 0xdf433341d38d36)) (q (w 0x62413a41e38b32 0x86e4098614840b 0xf54214871d0825 0x5a424442238752) (w 0xec41ed810d005e 0x104c25d83f308c2 0x1524238850b0a76 0xfec21884290a46))) (q (q (w 0x11042568240821b 0x161412c858a82d3 0x9f61bb85ac8483 0x105428c86d10732) (w 0x185c06d854b05f2 0x4043ee80ff0076 0x17a142c6b90392 0x105428d847b0096)) (q (w 0xa1412c855105f2 0x90407f81010fba 0x5bc201823f02e6 0xec30b86b901b6) (w 0xddc305416f8392 0xbe435c80db0732 0x6740e7816882e7 0x5a61fd873508be)))) (q (q (q (w 0x171430a860b06ee 0x11c437482f90c1e 0x15440b984f309de 0x5bc01d861704be) (w 0x90408087dd01fe 0x16da0b9c6b90392 0x13bc23886e902d2 0x36c12f839909e6)) (q (w 0xbe42d8859d02de 0x3fc0b982590a96 0x1ae412081010fba 0x9f40e4803b0c2e) (w 0x4043ee817304b2 0x5a635c81c90482 0x5ce2d682590c15 0x186a0e7c16906fa))) (q (q (w 0x16ea142c6190862 0xa1614282590e46 0x87e10f81a904e9 0x2f4145c7030b55) (w 0x1eaa14ec37106da 0x168c2dd85ab011a 0x22c3d5408d8ad2 0x9642b786190c12)) (q (w 0xa7427186dd011a 0xb1c16a408d82e6 0xd2c0c382f50082 0x168c2de81ff0896) (w 0x16742d885690a96 0x41c01d86170b4e 0xbec35c81c9020a 0x150c2a086d50d52)))))))) (q (q (q (q (q (q (q (w 0x5bc142845f0a76 0x5cc0e78169047a 0xec30b821b07f6 0x5e42a840418392) (w 0xec30b8259017a 0x72408381cf02d2 0x5e60b986b90436 0xcdc00c80750135)) (q (w 0xa640c8818f067a 0x9c4404829b02b6 0xd5c0ef845907a6 0xbc42d981050de2) (w 0x185c35c81070a96 0x77a03ac1c90076 0x13941a084710ece 0xec30b829d011a))) (q (q (w 0x1ae40e48105020e 0xf4c3b1408d82e6 0xd5c03a81df085e 0x152c17882c9011a) (w 0xfec02081790b66 0xec30b821b02e6 0x1ae408381cf02d2 0x9642a840418392)) (q (w 0x185c35c881b05e2 0x97203ac1c90076 0x2362d585b50e22 0x105204dc3fb0c29) (w 0x1e404d81798f66 0x5a406482370212 0x1acc279847105da 0x185c0e786b901b6)))) (q (q (q (w 0x1043ee81c90076 0x1e6c0d0418784b2 0xbb43578415028e 0x61c02e809b03bf) (w 0x95c12c85c50c1e 0x5a411e816f04be 0x36c35984f308e2 0xec30b81cf0d72)) (q (w 0x26e02087dd0392 0x77c0c3c3fb0b6d 0x8f40b7825f04ae 0x1acc279847102d2) (w 0x185c0e786b901b6 0x1043ee81c90076 0x5be04d85b10b3a 0x72401d81870c2d))) (q (q (w 0x42403c81790136 0x13cc238816f00ba 0x1ae406d82ed0d66 0x8dc0e4803b0c2e) (w 0x1f740e781690192 0xfec10d40418082 0x26e0e4803b0c2e 0x1d603a81070fb9)) (q (w 0x185c35c82e10f82 0x1d20b4c1c90076 0xec30b86b905da 0xd2423240758392) (w 0x56424784c282df 0x3341b7816b0636 0xbe017827f019e 0x105400a8167054d))))) (q (q (q (q (w 0x11c40b482df07ea 0x30405f86f90b26 0x1ccc1bf853b0a86 0xec30b825706fa) (w 0x1d404d80410392 0x111200ac21b0592 0x1f741bb8733048e 0x5cc00a82410202)) (q (w 0x72401d86170d72 0x5610d809b0082 0x2e400040418b4e 0x181400a40018176) (w 0x11aa00ac04104b2 0x10540a381990882 0x9da020c2f90822 0x1694020854b0206))) (q (q (w 0x8dc11d823d047e 0x13bc23886e90e66 0x167400a81e709e6 0x1061fd80790b62) (w 0xa42d580950169 0x90c2de84f90686 0xd041398785048a 0x6e40da87d68053)) (q (w 0x36c07b85a50052 0xa603c8399072a 0x91412181b909f1 0x13e203ac27704f6) (w 0x4bc04dc3ab034a 0x2e60fb81f9038a 0x1e7c2a582ed0051 0x1692014c0150082)))) (q (q (q (w 0x36c07b854b00ea 0x152a020c5f50eee 0x36c07a80bb80ea 0x16da05fc0f70b4a) (w 0xa62b485af0052 0x4e41e9835b0119 0x1c8c0c7842108b2 0x1e40e285bb0fd2)) (q (w 0x10bc01d870b02c2 0x1c0c3ad408d802a 0x7dc2d580890183 0xfe4351808d0122) (w 0xe5c3da85f509da 0x8ec07b8079002a 0xf0a046c03b0b4a 0x16f41e98459085e))) (q (q (w 0x4e41a184b30b6a 0x2440fa85ab025a 0xd0401d870b00f2 0xa4c03740cd802a) (w 0x42c05a80b30056 0x63c1d581f1025e 0xd0406681c50fd2 0xc0058161011a)) (q (w 0x16bc0648079002a 0xec38585a50476 0x1c5c36183ac8057 0xec385802b00df) (w 0x1e400a80290b72 0x1ba418540298ad2 0x1acc1a184ef0b7a 0x1e40fc80950b56)))))) (q (q (q (q (q (w 0x16f2015c0150682 0x8d41a182490eda 0x16cc04a81f10b56 0xf540b285b6811b) (w 0x16ec3b685bd0e46 0x16d404681f7038a 0x16e4015812d0272 0x58406280790b66)) (q (w 0xb642d6402b802a 0x7143f481910b6e 0x540b0802b019a 0x58416c81908057) (w 0x1c4408685bc811b 0x65438385b50eda 0x2343f485b905b2 0x8e413085bb0b5a))) (q (q (w 0x16940e081c50b6e 0xac11b84df046a 0x5406280790b66 0x1cd2015c161030a) (w 0x16dc39980b38e5a 0x98c02983d90b72 0x200c2d280e904ce 0x58401580db0726)) (q (w 0x16142b485af002a 0x3f4401402b8052 0x16bc00a802b0e16 0xae01485850ad2) (w 0x16da05ac0790e95 0x3a417c819f073a 0x16e42d285af0a96 0x13e412482348193)))) (q (q (q (w 0x6440ca81a503e2 0x2c02987d50172 0x8d2066c161018a 0x16b207ac249038a) (w 0x1fa4046c5b7011a 0x3d42d780e90192 0x54062870b02c2 0xac05a870b019a)) (q (w 0x16142b48079002a 0x1bc00a402b8052 0xae015856900f2 0x1614015874b0e15) (w 0xa62b480790052 0x13cc23887350b6d 0xbe407c83990057 0xec2dc85a10332))) (q (q (w 0x6e403e406f8e16 0x3fc13980b5836a 0x16cc123806f0a96 0xcc2064c0150e16) (w 0x13b41af84d7053e 0xe5c3da8307086e 0x16d41a2875b0082 0x26409d83e30b56)) (q (w 0x9c0fc81550112 0x91403e81430266 0x16cc05a8275046e 0xec2dc859d0b4e) (w 0x161407880150b76 0x16f2013c0290b5e 0x8dc3d184630efa 0x105c1e982770083))))) (q (q (q (q (w 0x13cc27784710dd2 0x4243cf819905f2 0x3242c280270a96 0x168401480a30b5e) (w 0x16ec385803b0b72 0x1ba42eb8182804f 0x152c29580b50086 0x1f4037834f0896)) (q (w 0x1efc2de8723100a 0x9c0fe8211041a 0x16bc2d980150b76 0x152a013c70b0052) (w 0x91c13c806f01fe 0x31c11a40438e16 0x83409981f4818f 0x31c1218245000e))) (q (q (w 0x31e1d685b3002a 0x6e403a820709f1 0x1bc2a580ff036a 0xeb401380c70086) (w 0x1c2c01485af002a 0x2d4037854a804f 0x5412380c5046a 0xaa037c70b0b66)) (q (w 0x2d42a5879f05f2 0xec2dc85b3002a 0x1ca42db402b832e 0xac11a80b70b5a) (w 0x3c4385803b0b72 0x16bc013806f0b0a 0x1ba4020402b8052 0x152c3cf85bb09de)))) (q (q (q (w 0x9bc27c807502a2 0xac121824504d6 0xa42d7806f0b0a 0x9c385803b0b72) (w 0xec0c385b8804f 0x16e411b816f0e16 0x1614078870b0076 0x16ea015c0290b5e)) (q (w 0x16f41a7839701d6 0x1614078802b0efe 0x16c42ce85a7002a 0xec2dc80290b5e) (w 0x9c02180270e16 0x8d2013c0290b5e 0x106123802b8186 0x7dc0fe82110db1))) (q (q (w 0x1614078823500e2 0x10e00a81c70082 0x25c2d583450181 0x13e410681f70112) (w 0x3c40218243048a 0x9c0e380410b0a 0x1c2c01485af002a 0x7f406d86d8804f)) (q (w 0x5d43cb859f04f2 0x54005822b02c6 0x9c38580290b5e 0xd3c16887388087) (w 0xbb43a186b280df 0x1a41b382dd06aa 0x3c01f803501fe 0x58c203809d037e))))))) (q (q (q (w 0x7d40ba801d0292 0x8443bf827703ee 0x16cc00a806f0b7a 0x10c01480a30b5e) (w 0x16ec013822f0456 0xec2dc85b707f6 0x5d43bd40298e16 0xa406d827904ee)) (q (w 0x9c38580150456 0x4cc03e81f6804f 0xe3439a4029803a 0xfe24b8158806b) (w 0x13e403e820b03e9 0x3ec1e840438b66 0x11c171829900d3 0x16b2037c15b032a))) (w 0xb842db80758592 0x49c2cf84cf00a2 0xa3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123615100178952994481725446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,1491069),(18,34154847844938411757674510),(19,1008901982431969310),(20,8412544060559849742471),(21,846774597890318483),(23,258933880825669236251485454218540471619247552109715482),(26,13023964328121953026096),(29,1974465),(31,1783450744159297546),(32,869292596027170963),(33,9187302802008441143326),(36,1504258905759424519),(38,34155954829757057471791121),(39,1013422079767593006),(40,6774941372186272300993727940648990),(44,11678122127),(45,1013416031447081006),(51,1425532),(52,15503769766),(55,12323465468970781687888),(58,7181262878),(60,1515673),(62,1026921332368310440),(64,873791246241448070),(65,95667310641286),(67,309521583812322013329930559513),(70,53199193049523162722861086),(71,132506721845420),(72,968375087236792473),(77,6641616088839004233758),(79,1026919683100868776),(80,9187523489936128270516),(83,58337423088457739813519406),(84,1040435430120939689),(86,96768768712870),(88,6420192083717357494302),(89,14056981996249687916592),(90,8412584592956965920913),(92,55617339998816327693377566),(93,869295893889925136),(95,828715659964956701),(101,16644874357),(112,1080987068824666158),(115,123154966519841),(117,480499473734255572127530993747382554083357),(118,8892357587952331268290),(121,309519165923762277076787503121),(122,824258249020907674),(125,227),(135,1378131176279400466),(136,7969961822627082592394),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,8412526040113757872262),(141,14905419600110310195234),(142,123709555318944),(143,873793445264703622),(144,309521584107469916310260129817),(149,107214464712872),(152,1116991675178483829),(159,106115221545133),(160,6936777508117518934163),(162,34714767393885933500583382057903757640672481845282),(174,792729753295634571),(177,95669055742090),(178,2535588437306359771240771785031718),(195,68727060930590),(219,38386042613893747362376040610110341134),(221,61149051744445547747235199958311698480),(222,74962256293718160435437736),(225,8412526042313250930856),(228,1573046),(230,13208904641871515795486),(232,130870499888155476302905364),(233,131949516464240),(235,1085495067303862445),(241,1116978477884440669),(244,14832787611),(258,7121289990348647784615),(260,103915661418662),(265,35063091983885843059892262),(267,36574286124867380446691360),(268,170157800514327138535910292742315400511517),(271,1121502422705234089),(272,37783101309053011197304846),(273,2454458798891753094050231674617904),(308,21011182551713274403872601936479011256841349373982),(318,68725987057694),(320,12765709898993713274909),(321,4464575976733182926862),(323,14228807826),(324,968374537145409671),(325,14361976862),(337,12765709907790410276893),(339,19948973322278186973741062),(341,85772310077578),(342,126457260597382),(346,6789226075725338370219),(349,9150053491549791371294),(350,1121514518809747640),(351,123709823721632),(352,616568194867789462908745506846),(357,1630361895557636173),(359,14020376738478420623390),(363,9150598488137598763160),(379,4169432588352093552672),(381,12765628834750780399645),(391,9187505493132019597506),(393,1080992019110232232),(394,190770234048526),(399,8855450584058294853776),(401,123706736386205),(406,12618090910408166268998),(425,43223710246207008255901713),(426,9187505488733838868674),(428,9187577558973266985127),(431,2535581007851665260734022372622370),(435,15034196124),(441,284758551601751306392154980378),(444,29319808829433623911571482),(448,284755528844466903997535723546),(452,309521584070549423607439925273),(453,12987016787981636993041),(461,1585320401054203921),(469,6641620596286922301470),(470,80273610948638),(471,1035908187906162790),(473,118211594018951),(476,16175112368),(479,35063091988392191936053318),(487,1044962120432017583),(492,1085463728873414798),(495,264946674421090795667916505102),(500,9150666051479267508390),(502,16108069068),(516,7158129430352400441490),(517,75264635363083714307678375),(519,1085463729074946190),(543,16443408564),(558,1121520015226888345),(563,2028448957264014187361744988487686),(566,1630361895557619754),(568,3481969),(570,9150391262074754236446),(573,3547409),(575,3547421),(576,240188175866838093827227697166),(577,12802184519386679918606),(579,3547423),(581,14647165200672710262850),(582,14942313105852063088706),(584,11326751267404990971970),(585,788223404419539083),(586,80273610948722),(588,810742502202163314),(589,1080944184179867760),(593,34760417753075723381850126),(594,36573843362474464784089110),(596,702641815480746012),(600,80273610948714),(604,37783396497499936803749944),(605,13356005721448725102666),(607,15532703509397612847192),(608,72845455328595368381579310),(609,15052993570294320398402),(610,1121502422705299616),(611,1558304301049856026),(612,2535600817009057893944520178597948),(613,3023183),(615,8597052032044659515422),(616,3481935),(617,3514703),(619,3383639),(621,284755528881373903497283764246),(624,299615645461932312132019552281),(627,264950604278852041718247383122),(629,1544798451580813394),(635,132504104575136),(636,98967590600734),(637,3023207),(639,106115221553213),(640,3481959),(642,34156139382768386577874961),(643,3416427),(645,3481963),(650,15033663581),(651,14056981996249688064074),(654,1670904189016703036),(655,1616856045618741298),(656,3449203),(658,864790096045736000),(659,7084360468456138932288),(663,851281496925151401),(665,37783101309053012002709530),(667,128106058031264),(668,1715933587683278865),(670,75264487744119319828267208),(671,118211593576519),(676,3383667),(678,1661896989761962044),(682,37783212016548399215509552),(685,1008885488952279121),(693,684627416971264024),(697,106115020226720),(698,1117015867252736089),(701,313085035434784116494421007724866032861206),(707,810743601982406702),(713,3383659),(719,1121502422369697965),(724,1121502422369714342),(741,864771402066083904),(743,963869287847886934),(745,80273610948698),(746,1008886590141939808),(748,1715922041670615066),(749,27808651554922487624187926),(751,72542670448848202592682128),(753,98967590600828),(754,35063091983885842455773222),(755,36574286124867378299011097),(762,37783211944479808718897181),(769,72844938756707061037490322),(776,1035945574924869696),(797,86322065752154),(799,2535566147129109001853299071303694),(800,869298094457921712),(801,299616552599090951114170499154),(803,869298094457725081),(804,968389931650171026),(805,80273610948732),(807,873796744135131270),(809,117655865303126),(849,3383655),(850,9150666047626010296409),(851,101716571013289),(852,3449209),(853,3088753),(854,299616249703458678613349761050),(856,284758551601751309140934049814),(858,36574286124865180886564896),(859,13872496542763753201752),(861,36574286196931022469922886),(862,3948040130967424344078),(864,103915594293390),(866,1035946125889290374),(867,309521583996834513706558095408),(868,1044962122311065775),(869,869293696008290350),(870,3121505),(871,833262149740863630),(872,3514721),(873,1085473625417785504),(874,3383643),(875,2892123),(876,9150021940512265846809),(877,614091105974070521880817033383),(879,3088727),(884,3416445),(885,7896075762191498395694),(886,788223404620783751),(887,1040432681274695830),(889,9150634525731381903510),(892,3383631),(895,3416411),(897,5839151134),(899,1040432130981970062),(900,105558955417664),(901,1573038),(902,15503745190),(903,15237555602568321359910),(904,6913024030),(905,7121276478999942758446),(906,16711983288),(907,101167351931027),(909,8412584591307564245134),(911,1504261105521393678),(913,136347294523422),(914,3416435),(915,1612398074918617126),(917,34760417784597621097512998),(919,14020088509751603503133),(920,2454451367624149555046293497446417),(921,14020088508102268911676),(923,7505026401481140886631555256696896),(924,114852565094406983399596124),(926,36574286205935472274456632),(927,9150449853405299318936),(928,13872496542762007986201),(930,118210788769938),(931,1121515066820534441),(932,1035925232752582790),(934,15369437304),(935,123706736386201),(936,8486331036855090659496),(940,118761685942470),(941,29319845722928921511723030),(942,1044962122311065769),(943,132504104665261),(944,1661896989761962076),(945,37783212016548400826384464),(950,75264487744119317680521383),(952,36574286156395326617550880),(953,123706736386193),(954,1612380482799722594),(956,1121530462130938039),(959,1121502422705299632),(961,136905573728345),(964,1121515068699639988),(965,100616455241875),(967,123709353738286),(968,32342566145363964701524006),(970,127008760782983),(971,106115221553325),(972,1080992019110232241),(973,11252964273515818975266),(974,9187564044322335940742),(975,12987016787981905403921),(976,34156139337730741036646417),(977,14020088512500852293692),(978,4169450606599229603872),(979,14564352146),(980,74961665925838660739186834),(981,12618090910408166268950),(982,101167352037427),(983,4787213223945863495938016134922379),(984,14020088509751939129404),(986,37782916796574629366071325),(987,16443449524),(989,1657386792259026961),(993,69521647212432485109850214),(994,564559297937638673671957897362),(996,79172958330896),(1005,123708548317340),(1007,1121502421899878560),(1010,127558852559014),(1011,96768768532615),(1012,1085466478122491934),(1013,13577348635934797389872),(1014,72846193360509896266252482),(1015,1121523865061171383),(1016,1117015863091470423),(1017,869295345208991904),(1018,7932924193449306013726),(1019,64684283645935392755212434),(1020,1914087023150120998),(1021,1670892643272114214),(1022,96768768655499),(1023,8486475169636828758150),(1029,41376947707567169440095176796085608478),(1030,103916198355110),(1032,128104850071694),(1035,828762947891355783),(1037,869283246352506910),(1038,1117019159747502185),(1039,58639691477378641496719494),(1040,9187523484988258820246),(1041,8560113505146147233822),(1042,1117019159076413545),(1043,69520060747404500412448832),(1044,1116991675178483832),(1045,7121276479000144109688),(1046,309519165923789311318398599185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1326214,get4 s1326214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1326214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e4178881b0175 0x26a051c03b0422 0x115c0e281c707c6 0x2b204dc13903ea) (w 0x26c10a8043034a 0x26e09c82f10a96 0x109422b820b0fd1 0x1c2c04d85b907ba)) (q (w 0x1f9204dc2e70146 0x1ba056c1390e1a 0x65c04d87bb0996 0x4e40c781a50a96) (w 0x2b41e9806f82b6 0x4e40c787e90b72 0x85410584f902b6 0x16fc1a985ac8137))) (q (q (w 0x56c2a581950b6e 0x21407f81be8177 0x9d40a083270156 0x13e412181e504ee) (w 0xd5c04e40858076 0x8d43d080710b5e 0x5d42a580db015e 0x167c2678277032e)) (q (w 0x7dc0428127048a 0x5343bc83410b72 0xec1ac813d08ae 0x1be40518050810b) (w 0x167c0cb84130a1e 0x16cc0a6808500fa 0x115c1e9803b0b72 0x1fa438540518b42)))) (q (q (q (w 0xcd404e40858076 0x2bc07d83d1003e 0xc4c037870b04ee 0x10c0bd80850b72) (w 0x7e40e381c502a2 0x7d422c82c307a6 0x1c2c122821104ea 0x65c0d280ba80df)) (q (w 0x1bc0ad80a3831e 0xc5c0a2406f8b72 0x14ec2238449084e 0x164c35485210a1e) (w 0x1c441ea83f30a12 0xfec2d8859d0b4e 0x7d2055c5bb0b6e 0x1e540a98081038e))) (q (q (w 0x1292040c3cb0e1a 0x16f404485ab068e 0xa64021878b012e 0xf4404083d3075a) (w 0x15a40fe83cb0f2a 0x1c8c275408180f2 0x16ac3818347065e 0x2243f383ad012e)) (q (w 0x15a42d9807d03f6 0x16d438885bb00f2 0x5840c980fb0102 0x16f438581c902b6) (w 0xf5421085b88177 0x14a41f9844d07f2 0x16f426e84d70a16 0x30441183308183))))) (q (q (q (q (w 0x25c04485ab068e 0x7f42db81570f16 0x16d438880790ad2 0x5840c980fb0102) (w 0x16f438581c902b6 0xa22040c0bb02a6 0x1c2c0b083ad045e 0x1c8c22540c18392)) (q (w 0x1242063c5bd03fa 0x10b4213810f0866 0x164c03a83f68193 0x16dc0ab80c70a52) (w 0x4e435181cc80eb 0x113405d8529025a 0x1c2c0e483d302a6 0x1d205dc5bd03fa))) (q (q (w 0x56c09784f90416 0x72409c85b50e22 0x1c9406440758e16 0x1e442d684fd058e) (w 0xcec14c8303078a 0x1d41a08351067a 0x72c10587110b7a 0xeb427c85b500d6)) (q (w 0x4dc097813903de 0x9442d885a7025a 0x5840ad81570b4a 0x1e42b4870b0b6e) (w 0x204060406b8392 0x854021407580d6 0x72403580750183 0x7ea035c70b02b6)))) (q (q (q (w 0x2041d687e7045e 0x5840ad81c90182 0x208c1e240758e16 0x2ec06385290d46) (w 0x82c38885bd068e 0x4bc09c84f90b6a 0x56c0e48075025a 0x16ac03c85690e16)) (q (w 0x1a9c385406b80d6 0x65c0dd4075841a 0x16142d7810104f2 0x11c439c837d06ee) (w 0x16e429585310dd2 0x41c18f40818076 0x1dc0f482870746 0x7ac0f782350676))) (q (q (w 0x16ac2d785b507d2 0xd041a3834f07aa 0x16b4040844b0892 0x16dc07d85bf0e46) (w 0x1e42b481fd0b76 0x8442de803b0b72 0x20610384f9048a 0x41c2a581990a09)) (q (w 0x36c1fd86d90b5e 0x7f413c85bf0b5a 0xec2dc80790ad2 0x5d42d085b702ae) (w 0x914108808102b6 0x16ba040c20709f2 0x3fc3b985850706 0x2ae39180aa8177)))))) (q (q (q (q (q (w 0xdf41648517059d 0x92c2c287110b5a 0x140c269871e8183 0xb9c38885ad0782) (w 0x16e421084c107a6 0x4e42da85b70182 0x1b040c78047025a 0x13e40ad817b0302)) (q (w 0x1694129870b03b6 0x30c02240c18102 0x19416d8235075a 0x60c09b81eb0062) (w 0x1fa40c784230322 0xeb2022c15b024e 0x1960c5803704d2 0x161406180c50759))) (q (q (w 0x6440d2854b01e6 0x7ac0f7823500ca 0x3042d281fd026e 0x204385815b024e) (w 0x16e405185ad0b6e 0x204385815b008a 0xac401740458182 0xf041e283f3059a)) (q (w 0x1a8c2c980cf06e2 0x151c29d847f0daa 0x3bc11d837d08ca 0xdc1d680c30b0a) (w 0x4dc0f58235016e 0x5fc0c78191025a 0x16d4388804507f2 0x94c03c85690b62)))) (q (q (q (w 0x204385815b0b4a 0xbe2d685b70182 0xbc05684510135 0x1c2c03c8127044a) (w 0xd1c3d5402f8102 0x8d401b8706808b 0x16ac04b83ad02c2 0x112429484d7008a)) (q (w 0xf4404483d3003e 0x7f409c81fb0796 0x8d2032c0790ad2 0x25c1d681610926) (w 0x1c9a04dc28903de 0x26c0fd833f025a 0x109c18187030b56 0x1c442dd86a30a92))) (q (q (w 0x4b418185e48147 0xcf40fd833b0532 0xd041a385ab0136 0x1c4405185290896) (w 0x16b439180650b6a 0x82c2de85bb01f6 0x304017807d09f2 0x1e42b481fd0b66)) (q (w 0x16ea017c0810e16 0xbc2df406580d6 0x52c032818e805f 0xbc106870b029e) (w 0x19614487f4805f 0x1ae1a782f90d69 0xbc040c0150b7d 0x2400783ac805f))))) (q (q (q (q (w 0x28e16483788137 0x27200cc019102d 0x9a056c35706c6 0x1eda060c5af04fa) (w 0xd8c22b809d1042 0x71421f40c786ae 0x161405f80a28193 0x16dc2d680b7018a)) (q (w 0x3243db81e1046a 0xeb41a08457064a 0xbc04080c70b5e 0x2fe09b81948147) (w 0x324093802903e9 0x28c22b83250f6e 0xa6040802f0b66 0x4f41ac803b0e15))) (q (q (w 0x1342a540a3826e 0x16ac1a083650ee6 0x1c2c01d85b90b42 0x16bc1c18026809b) (w 0x91c2c2804d06ba 0x5442da82750fbe 0xec03784f907c6 0x26404482c30e16)) (q (w 0x7d40e281f90126 0x204017844f0146 0x6340428798809b 0x7d40e2804d0e0e) (w 0x20401780190146 0xa4161844f0b7e 0x24e3f4818e809b 0xb0c1898151031d)))) (q (q (q (w 0x28c1f184f88147 0xa4227809300de 0x20401781f5038a 0x1bc05680c080df) (w 0x16fc040802f03f2 0x61c028406f809a 0xbc385879d0b72 0x13422785bf0102)) (q (w 0x108a028c02900de 0xc3c1ae80ed080a 0x16bc073839a8147 0xf0428186d10146) (w 0x1f42a587e90e22 0x16cc0fb80b9038a 0xd0404d8081005e 0x16b2051c03b0b4a))) (q (q (w 0x152c12585850d7a 0xeac2db8235008e 0x13e43f486030322 0xe0c04640b98136) (w 0x14c07a80e70b0a 0x26c04081910812 0x31407a408d8b5e 0x1a8c38883c0818f)) (q (w 0x16141c1839709da 0x2340d980e7018e 0xd042df85af0172 0x28c0f8803b0b4a) (w 0xbc20581390b6a 0x4b40a68051089e 0xa41e9804d075a 0x28c056806f0102))))))) (q (q (q (q (q (q (w 0x14420581390b6a 0x134037812d029a 0xbc01483d3089e 0xdd427340298102) (w 0x1c443f685b70b5a 0x26c2d9843d0e06 0xf742da83d308b2 0x16ac017802908b6)) (q (w 0x130416085ac809b 0x24a028c3dd046a 0x1fa4301805103e2 0x116c0c2809b09f2) (w 0xbc014808108b2 0x134156875880a3 0xf741f28459087a 0x136017802908b6))) (q (q (w 0x1c44037c51f0781 0x7dc051c1c10b76 0x1340498051025a 0x16d422c842f07a6) (w 0xbc014845b07ba 0x4b4051404d8102 0xb72028c0930172 0x106c1b3803d0066)) (q (w 0x31c11a8297083a 0x7140f0843d011a 0xeb402685af00a2 0x169404d85bf0b66) (w 0x10bc1f283d30076 0x116c1ee85b508b2 0xce040802f0052 0xcc01ec019017d)))) (q (q (q (w 0xf2019c081005e 0x88201ec081005e 0x14c3fe854b032e 0xc4c3838139008e) (w 0x16fc21f85ad0526 0xcc01e83ad0b72 0x116c04085b7024e 0xa422c802f0052)) (q (w 0xbc22c403d805e 0xaf410985aa809b 0x14f438882870b5a 0x134217843d0b76) (w 0x10c09681390b6a 0x16cc019803d09f2 0xce0148081005e 0xbc0148747031d))) (q (q (w 0xce0198081025e 0x5340a8880d0efd 0xcc38587ef005e 0x1d8201ec0290102) (w 0xfec2c2841306fa 0x8c42db85ad01a2 0xca4195819702fa 0x10c0648797048a)) (q (w 0x16e42df802f03ea 0xf4c3bc842f0076 0x204019870b0fde 0x10aa021c03d0052) (w 0x143c2d585490e06 0x104c0e081f10672 0x65c11a8321078e 0x1e5c122843f0eda))))) (q (q (q (q (w 0x16e401785b3024e 0xf4c3bc842f0076 0x204019870b0fde 0x8d2026c5bb0052) (w 0x13427c807d0486 0xcc38580810b66 0xdf422f403d807a 0x144406286e90b0a)) (q (w 0x65c00e8413075a 0x8b4118827503ee 0x16dc2d683fb007a 0xec2dc85bf005e) (w 0x1fbc1e98779085e 0xa404080330e16 0x4d427c40298086 0xec12282430eda))) (q (q (w 0xce040802f0b66 0x16b422c880b08ad 0x7d438581390b6a 0x1fe201ec02f0102) (w 0x109c22d852307a6 0xf421781e10f6e 0x1c2c09c85b50e22 0x8d438185bb0066)) (q (w 0x4b404b80710b56 0xa40e381f503ee 0x112014c081005e 0x16ac388870309d6) (w 0x22404b87230b6a 0x16ec2d685690272 0xbc38b81f503ee 0x10e04081c70b7a)))) (q (q (q (w 0x1161be85d90f45 0x10a026c07103ed 0x13411a40518052 0x15ec2d5404d838e) (w 0x4d4044809706fa 0x7dc2db85bb0b5a 0x71c017880d0e2e 0x90c27c82370102)) (q (w 0x16142df804d048a 0x71c028870b0082 0xa42de8081005e 0xf0427d87ba80a3) (w 0x28e1fd8222811b 0x16d405cc3d502c9 0x90c2dc84f9026a 0x8dc040803b048a))) (q (q (w 0x2e2066c431025a 0xa2c21340b98862 0x13f42b487250122 0x4b415d83c10406) (w 0x10c4017808103ea 0x1c442de85bb0b7e 0x122c01f83f6819f 0x1184165836b07fe)) (q (w 0x10c428386e90f46 0x14fc1e2403f8612 0xfc29584fd0896 0x16ac04885690406) (w 0x16c42d383030e06 0x7d409685ad0b6e 0x16fc218802f0102 0xfe38882530b76)))))) (q (q (q (q (q (w 0x161436d82490109 0x1e8c230837d07f2 0xfc21385490a76 0x2e42dc80cf07ae) (w 0x1c2c09c85b50e22 0xeb401680cd0b4a 0x16b4096801d0862 0x7dc2db85bf0b76)) (q (w 0x16cc11b822903ea 0xa42de8081005e 0x5c0f9408580a2 0x4dc0498195038a) (w 0xec3858081005e 0x8ec02285ac819b 0x31c11a8585016e 0x16ec01485bd038a))) (q (q (w 0xec2d28081010a 0x11602880cd075a 0x7c414c87450b55 0x4b411a83c50542) (w 0x2043f480930812 0xec38580850136 0x8ec01f40d180a2 0x31c2c285bf008a)) (q (w 0x16941eb8081038a 0x3341d6802d0076 0xa42de83d50b72 0x70428f403f80a2) (w 0x1024388823501a2 0x1c2c01f80458fd2 0x16f41ea85b90076 0x16ec028809b0052)))) (q (q (q (w 0x26c022403f810a 0x1c2c04285bb00a2 0x71406740458076 0x20401d85a5008a) (w 0x104a022c03f0052 0x9d435181970a1e 0x169409683fb0782 0x7d42db87110b7e)) (q (w 0x214014802f019e 0x9d42d240518102 0xfec111819704ca 0xbc2db84750b7e) (w 0x2142dd80290b7a 0x1142dc80510382 0x14e439c403f807e 0x1dcc2c2854b06fa))) (q (q (w 0x9dc0cb80c10646 0x16f4017870b04ea 0x16b404285bb0052 0x1162db85bf07f6) (w 0x1b240c7815107d1 0xa420680450272 0x20407d803f0b6a 0x24c0e281f4808b)) (q (w 0xbc01d870b0272 0x1142dc40518102 0x1c8c01f85b500a2 0x1f2014c0290b76) (w 0x4dc00c81f51022 0x10bc3fd8426807f 0x16d401e87030e22 0x4b409c80430b56))))) (q (q (q (q (w 0x71c0fa81f700ca 0x16cc1e9803f075a 0x5840ad8081005e 0xf62dd80290e16) (w 0x16ac2d682a10d61 0x7dc032812d0112 0x20401781c703ea 0xfe01485b702c2)) (q (w 0xeb409b822f03e9 0xf436485b5007e 0x16ec0b08081005e 0xf6014870b01f6) (w 0xf201fc09703ed 0x6240b140338066 0xcc021c27502ea 0xce01e8029005e))) (q (q (w 0xf4014802f0085 0x1adc38785288087 0xfc2d5827b0162 0x4d409985b5075a) (w 0x1c8c27c812f0292 0x16f402181770486 0x204017812d0066 0xf401d85b90052)) (q (w 0x2ec01340338b76 0x7d2013c1bf0ee6 0xce040802f0066 0xcc021c22f0051) (w 0x7e409a807c8067 0x2ac2df404583ee 0x55c04081350b6a 0xa401e803b0b72)))) (q (q (q (w 0x16fa028c5bb0886 0x14413a8277004e 0xbc02181f50456 0x58401e803b0102) (w 0x10e014803302be 0x1dfc13b8149004d 0x8bc11585bf03ea 0x57c0b0803b005e)) (q (w 0x16f404080290066 0x116a013c03d0086 0x9ea014c4570f6e 0x10a2017c21d020a) (w 0x442b540338a3a 0x15e40038579001a 0x3400384b0807b 0x452021c67b0022))) (q (q (w 0x1962028c011000e 0xee40e140658592 0x4400385d4810b 0xeba049c66b001a) (w 0x19e40068011000e 0x2ae00884988137 0x9a058c255004d 0xedc22a40bb84b6)) (q (w 0xc43d740c18776 0xb2434340318072 0xe617182e10542 0x17d2066c1270e7d) (w 0x3c43da40cf81e2 0x39e1b1845881a3 0x193a074c2ed09c1 0x1bbc0fa87fd0fce)))))))) (q (q (q (q (q (q (q (w 0x7643b640ed8272 0x54c3ae40ef86b2 0x7540ed81f481e7 0xbbc176856081eb) (w 0x20412c861c81ef 0xd0c34c4015802a 0x2061cc839705f2 0x146095800d00a1)) (q (w 0x7d2055c67f0155 0x1c006810b8226 0x1a6c1bb8662821b 0x159c1bb8558821f) (w 0x43604f810c8267 0x1752085c1170215 0x116209dc0c50186 0x44254413d8192))) (q (q (w 0x126a0a0c00d000e 0x51600680070022 0x51e34a83770cc1 0x52e15083a90e55) (w 0x43609580110219 0x174a0a6c0bb01c1 0x54e008800d000e 0x54a0a2c67d0289)) (q (w 0xd3c35041538cba 0xe0c2cc41558b06 0x54405041578d42 0x1a920acc20d0246) (w 0xe441cb839905da 0x58e10686d282bf 0x174433180eb0cc9 0x18e433385910cd2)))) (q (q (q (w 0x5963a6809e81d7 0x1b120b3c1b504e5 0x860fc833f0042 0xc4c14982c30f11) (w 0x8443a881c50142 0x4c435b86788143 0x7140a2882900fa 0x1d440a4827482d3)) (q (w 0x44c2d4416b83ea 0x10c43d840118022 0x40e081856482df 0x5ce09a81510795) (w 0x59a0a0c5950281 0xfec0684167848a 0x20a409885e682eb 0x19e43e14177807a))) (q (q (w 0x16e05d805a82f3 0x1aa078c0f10241 0x1c543b6406b81f2 0x3be38a80ee81f3) (w 0x1cba075c65b01d5 0x178c098814107f6 0x177a090c043028a 0x5f613b827b0a5e)) (q (w 0x6e1d9801b0c91 0x155c2ac86ad0ac9 0xe042cb417f8ac6 0x60634b86630ca2) (w 0x19ba0c3c1b90fe5 0x194251419987f6 0xef421340658cb2 0x1524354832d088e))))) (q (q (q (q (w 0xc3429d854109ae 0x2ce0598738833f 0x1020d2c4710fd5 0x93c4144041838e) (w 0x90c41441b3849a 0x3400841b5848a 0x5640958165000e 0x84438a84430486)) (q (w 0xf342fb400782f6 0x70404e8223003e 0x7d40fc874f038e 0x17fc2fc843107f6) (w 0x5442fe85fb01c2 0x65c0d486cb0292 0x4607d820d0246 0x384091c12f1019))) (q (q (w 0x83405d801104ea 0xce3d6803282cb 0x10c41fd83a9025a 0x17e430085f70172) (w 0x6ee2fe85fb0bfe 0x1cc0c680190139 0x4bc0fa81f9044e 0x8dc0b2802f0376)) (q (w 0x83405d801104ea 0x2ec00882750152 0x1aac35b4011841a 0x194336402f8fd6) (w 0x19632686730cde 0x7f4039c1770125 0x4841a1819e8153 0x173c09880ab02a6)))) (q (q (q (w 0x71433581a302f2 0x12020a9c1a300fa 0x5960bf80f70096 0x19c4337855b0165) (w 0x2240b286770ce6 0xad411a80b703ee 0x14540d7819702a6 0xbe401a4153804e)) (q (w 0x1a6434985650102 0x54c33a86550d42 0x36c0cb81af0a2a 0x1fdc0fb403584e2) (w 0x20615a804d03ea 0xe5c27886a902d2 0x28c33c41538aea 0x32c342867f0cfa))) (q (q (w 0x204051c1c100fa 0x32e0cb8153028e 0x19b41fd8431005d 0x19dc33986710cde) (w 0xbe0cb85750196 0x1a64349882d0ac9 0x15d401786750d42 0x9c40d7803501fa)) (q (w 0xbe06d81970346 0x3ac32986f90071 0x85c0c082ed09da 0x8d405b8065072e) (w 0xfb4147811f038e 0x18c02980550306 0x36c0ad8191008e 0xd62ba851503fa)))))) (q (q (q (q (q (w 0x1604333808b09b5 0x1a7433a86550b7a 0x145408480a9006a 0xd6107857501b6) (w 0x1cc434684310d11 0xe610b87c903a6 0x4c40a2806b0079 0x2074218882480cb)) (q (w 0x13c435a86a9089a 0x4cc087838b05f2 0xea432140398072 0x19b432c8431061a) (w 0x193433986710cde 0x1d6a01cc0390cee 0x199c186808b06ee 0x195435085bd0b02))) (q (q (w 0x3fc01c869d0cea 0x7f41078575006a 0x36c017864104ea 0xbe05d80e10022) (w 0xd603e80a30cf5 0x178c01e80f10281 0x6f401740398262 0x2ec070801101f6)) (q (w 0x14c40cb81a4805f 0xfec1a386b704ea 0x17dc2b6843100b6 0x17fc2fc86010bda) (w 0x202035c5fd0bf6 0x9d409f8197006a 0x4405d806b00b6 0x202051c02f020a)))) (q (q (q (w 0x1a0413a813f00fa 0x2ec03580a300b6 0x1ae01781050022 0x18042c483890bdd) (w 0x15b42ff85a10bfa 0x1ac07d81bd0bda 0x2ec0178101020a 0xd0c2fa402f8022)) (q (w 0x5042e781310bc6 0x91c12182450126 0x1fc2035c0db046e 0x1b443da879f0206) (w 0x55c2cc84650a8a 0x6cc350867501b6 0x1a8434c869307f6 0x4411b806b0caa))) (q (q (w 0x1adc04d406b805e 0xd1c23085410d52 0x178c0a2803d07f6 0x91402185cf0262) (w 0x6d4040c2370486 0x90c12285868137 0x4e438680ec8147 0x1ac082809b0146)) (q (w 0x44017826d04de 0x1e52008c03b0176 0xe4049402f81f6 0x7f4103882b00d7) (w 0x26c0d181a904ee 0xe441440a98352 0x9140fe820d0126 0x2a42b9827904f6))))) (q (q (q (q (w 0x15041a184be8153 0x484414813102f2 0x90c37581450126 0x9ec13b813f0352) (w 0x2a607080a9041e 0x3ec3f2853707d1 0x10a065c1390e1a 0x15d436581450d8e)) (q (w 0x20ac0cb81a3104e 0x191c0fe8207029e 0x2a4123827704f2 0x384008825f0196) (w 0x8dc3d140a98176 0x14ac02d86e904ee 0xd1c15f86b706ea 0x17dc2b6804f0862))) (q (q (w 0x17ec2ff86010bda 0x2a416b80bb0bfa 0xd1c36340eb8022 0x1b2c01e81450b9e) (w 0x81c41588270086 0x65c12f827703fa 0x6a404d81a30352 0x26e00880bb01d6)) (q (w 0x26c06587db009d 0x2a400880bb05ae 0x28c0c3817c809f 0x4410782770176) (w 0xfec2a687ea8137 0x8dc0cb81790086 0x5ec12181a9028a 0x6d409880cb01d7)))) (q (q (q (w 0x90c365809b0352 0x13c107827702f6 0x9da027c0110176 0x44027824700b6) (w 0x32c040404f8152 0x83c10687131052 0x15cc13c827b048a 0x13e00880bb009e)) (q (w 0x29c0d885730109 0x4402784f702c6 0x1dd40fa40118176 0x88c28781c10d46) (w 0x10c41d483fb0826 0x17dc2fe85f907aa 0x2ec2fd85ff0c02 0x19ba027c19704e2))) (q (q (w 0x19cc338867702de 0x21627f81ba8103 0x18422480a5088d 0x146c289847b0d52) (w 0x132204dc2f10f76 0x29621883850696 0xd7c24683870ec5 0x22406c40a78236)) (q (w 0x70402481f70002 0x130c24381d10df2 0x112420085350a52 0x29c100807f0972) (w 0x67413a8237014a 0xa0c04d81970336 0x16242a782f10096 0x17cc06d8101020e))))))) (q (q (q (q (q (q (w 0x10c41ea85e90b82 0x126025809a8003 0x16240c380dd0a9e 0x9dc0cb82470146) (w 0x3842d0800104f6 0x17f421885fb07aa 0x15b42fb805b0c02 0x605d80e10bfe)) (q (w 0x125424d83770165 0x18ec07b84b10c96 0x62411a813b018a 0xd4144803f03ea) (w 0x12c110407f832e 0x1a4c2b28667014b 0x1fc053c6a10d32 0x6a40d7826f0212))) (q (q (w 0x1fe09f8027032e 0x126c043c3fb010d 0x12a4258864b0ad6 0x4bc0c686ed00a6) (w 0x8dc0e38035044e 0xf404381408153 0x4bc02185e3028a 0x21e11b80a903ea)) (q (w 0x2041fd81a50a85 0x19c433686770cde 0x342040c237010e 0x15ac043c3fb069e) (w 0x63402984a90962 0x502054c12f0dda 0x21e021803d010e 0x7d40e382270151)))) (q (q (q (w 0x21e11b8087025e 0x1dc40d084350f35 0x1e94176814302e2 0x1a0c0aa881d0bc6) (w 0x97c043869f0bc2 0x1741238243030a 0x165c35280ce80bb 0x17434d81d30afe)) (q (w 0xca02ec247046e 0x10c41d483fb025e 0x19b433b866f0126 0x20402e86730ce2) (w 0xce1238243046e 0x55c39986cd02bd 0x19d435086990d26 0x8dc12381090066))) (q (q (w 0x4fc008807f04ea 0x158a019c0db0002 0x3641e083a90096 0x146c28784870d46) (w 0x197a02ec3d50fd6 0xfec02e855d014a 0x10c41ea804880bb 0x1a44343857d0abe)) (q (w 0xea4046404980ba 0x1a54346881d0ace 0x18fa024c0490d3e 0x1762b086630096) (w 0x12434d868f0b2e 0x4b40c48235016e 0xd40fb81f50112 0x9bc0538197004e))))) (q (q (q (q (w 0x4fc01381970352 0x40408380db0002 0x19e400640498066 0x10c055810b0172) (w 0x7d4096812f0256 0x8dc1148289007e 0x19a405e83de80ff 0x7e404482f10096)) (q (w 0x166c2b385e3025e 0x1fe013807f0d2a 0x1fe03f81230289 0x90c03f81230369) (w 0x41c080804904ea 0x4fc00880db0066 0x4c407540338002 0x90c0d486cb036a))) (q (q (w 0x4fc019827704f6 0x1b1a019c001030a 0x51401e8093069e 0x209c41586cb0086) (w 0x61412f81970346 0xf6106820703fa 0x1941bb80ff0ab1 0x36c04980730072)) (q (w 0x15c1f680308073 0x63c09b81ef0f52 0x83410381090082 0x56c0c8812904f2) (w 0xab41b487588063 0x60c1f68291052a 0x644018806300aa 0x7f413c803902b6)))) (q (q (q (w 0x16c01e820d040e 0x914123806a8073 0x1a3407485828083 0xe406d86770d36) (w 0x81c0fe804104f2 0xe602d803d041a 0x16640af86d705f5 0xc407f81e30cce)) (q (w 0x1a4c41480e504f2 0x19d43508581036a 0x83402d803d0072 0x440138033040e) (w 0x59c2ef40018002 0x65c0278149006a 0xce05d80848063 0x52413b80310369))) (q (q (w 0x2540fc8033009e 0x44000820f0122 0xf541d4806e8063 0x514098807d0cf2) (w 0x4bc41480430156 0x7140e08031027e 0x24404a81f9025a 0x60088001041e)) (q (w 0x862018c301074d 0x15541c28387047e 0x10c41fd80250166 0x8dc0db403385e2) (w 0x4d4019819704ea 0xbc421883fb0286 0x26c1ed8032806b 0xd40518275032e)))))) (q (q (q (q (q (w 0x15b42d0854f0096 0x17a43a781070862 0x16242fe85f30b82 0x36c05d85f901c2) (w 0xce033800101f6 0xd605d805b01c1 0x2ec2fd40338066 0x5cc07640338066)) (q (w 0x4e40de870d041a 0xce00080fb0066 0xaa419a811d0061 0x4d40a88045079a) (w 0x9ec0bd85df024a 0x38405181b904ee 0x3ec05d827b04ee 0xd401980110002))) (q (q (w 0x4600080330196 0x9da018c1010299 0x441238031006a 0x8340d480ec8023) (w 0xc407d81bc8063 0x4018c1390e1a 0x2ec2ff40118022 0xec00080310022)) (q (w 0x460e3803e8003 0x8d2018c15b00a1 0x131c31240338496 0xc743ff40358c5e) (w 0xf6201cc2870526 0xe4362403d80a6 0x6b4097818e8073 0x6540a78030807f)))) (q (q (q (w 0x1400d40318326 0x1c6c0ae800c8037 0x10e0cc86708083 0x142c022c2c90975) (w 0x25c08a404989ca 0x2fa027c1fb0512 0x3ec0794051802e 0x1bbc0fd80cd00fa)) (q (w 0x71c01540558272 0x35c18a80348057 0x35401a405781a6 0x136426886ff05ca) (w 0xd602b833309ba 0x15e15082c90b4a 0xa6418180bd06e5 0xcec312862f0b1a))) (q (q (w 0x8d412586330222 0x4e4316812d0b4a 0x82c2938525038e 0x188409b81130022) (w 0x16e0e4870b025e 0x44c02d80770675 0x724310870b026e 0x18c41ea83be80b7)) (q (w 0x18bc04784310752 0x1dc11a81890c6e 0xcec37982990606 0x8940ed86330222) (w 0xd0402d8635019a 0x71c09c862d025e 0x4dc089801100f2 0x18e0e486210e16))))) (q (q (q (q (w 0xa6431883a90d75 0x1bcc047862f0862 0x8d431981890222 0x18d4066822503b6) (w 0x1e409c862d00b6 0x71c31b80630022 0x4bc31081370226 0x1cf202dc70b0392)) (q (w 0xc0c31784310752 0x77431a807b0c66 0x7f40e481c70416 0x16340ba862e80cb) (w 0x189c11b824b0c62 0xd5c229823503ae 0x1494112852706aa 0x18ac31b805b00ca))) (q (q (w 0x71c09c862d025e 0x44c00880790ae2 0x724310870b026e 0x4e4362405b80c6) (w 0x4dc089805b00ee 0x16e0e486210e16 0x18e14c83cf0c21 0x1844031815101d9)) (q (w 0xb2401a40638c42 0xc342d280630c5e 0x72438586330c46 0xc6423340358c4a) (w 0x1054169802300da 0x17c030842d0852 0x11ec392850f01b2 0x135426686f9090e)))) (q (q (q (w 0xb24312402381c6 0xea4012802305c2 0x154c31682f101c6 0x65c0d58173008e) (w 0x1724314818f032a 0xb409785a50c3e 0x1c2c0b0803f0c62 0x15c431780fb0392)) (q (w 0x22404c80950b96 0x440fa81f90382 0x1c2c0978633006a 0x12c2a940238392) (w 0x18c4243803d01b2 0x1694151853309d2 0x8dc31b870b02c2 0x5b418882a6804b))) (q (q (w 0x11b41f8842d054a 0x14042858521078a 0x4b415184e509c6 0x1c1c0ca858d0c5a) (w 0x169430f8037018a 0x58401681c90176 0x154a016c2c90e16 0x14cc06f8631007a)) (q (w 0x31c2c680bd004a 0x8d411b86c10a4a 0x7242d2819503e2 0x96044870b02c2) (w 0x2f415180df0905 0xfe1108630806b 0x63c02fc197034e 0x1494125823503e2))))))))) (q (q (q (q (q (q (w 0x154c01a858d018e 0xb4012804700a6 0x7242d286370c4a 0x18cc38581610046) (w 0xcc29240258112 0xd2016c0c7018a 0x18c401e85530096 0xa8c272850b008a)) (q (w 0xb42c686370c4a 0x7242d280250382 0x22438581610046 0x18dc01f8624804b) (w 0x14c03e8553034e 0x1c1c0fa8197008e 0xea4316813901da 0x724310862b004a))) (q (q (w 0x18cc38581610046 0x12415140238c5e 0xc340108622804b 0x4b4311814b0606) (w 0x7e401c86250c5e 0x1bbc31681f70382 0xc0e486330046 0x15a010c70b0016)) (q (w 0xce3178023861a 0x172c31680110c46 0x72438581370272 0x172a01ec6330042) (w 0x18b2008c0110132 0x18bc07d802307a2 0x188c40f8633003e 0x724310803d0022)))) (q (q (q (w 0x8c31140118042 0x4401e81f8803f 0x176a008c6250392 0x19431b40218f06) (w 0x82c31a83470466 0x4403c85710a4e 0x1c2c09c862d025e 0xe242c640238392)) (q (w 0x76c01586330c4a 0x7242d28443044a 0xf600880790ae2 0x140429087370781) (w 0x176c27284e30682 0x1c2405e837d0502 0x18bc31983a90c4a 0xae125802a807f))) (q (q (w 0x1494015803f0b19 0x18dc01e86350416 0x18b4311808b0046 0x4e4097805b0226) (w 0x18840fd812d026e 0x15c40e4870b0b4a 0x1d02011c01100f2 0x15c317402b8dbe)) (q (w 0x189201ec7090c4a 0xce319862d0066 0x45c019802f0061 0x7140f581c70c42) (w 0x1c2c0e480110046 0x6c08b402f8c56 0x72401181c70c42 0x18ac018802f0c46))))) (q (q (q (q (w 0x440f581c50e16 0x7a00dc1c90046 0x15431686250072 0x2c00181c90c56) (w 0x4403c801b0e16 0x188a00fc62f0c66 0x4e43168039007a 0x1894317805f0ffa)) (q (w 0x82c10a85250c6e 0x11c0298553003e 0x2c00180110392 0x9200fc70b0036) (w 0x103c31886330752 0x1634383862d0b4a 0x6540f58637005a 0x4400f86cf0392))) (q (q (w 0x8e385801b02c2 0x18cc1c480390c45 0x8c006820b0c6a 0x15c42d2862b0c4a) (w 0x1c1c005800300f2 0x7ac31b802d0b1a 0x7c36781c9032a 0x1c2c00d81610022)) (q (w 0x5ec292400d8c5e 0x163401a85528037 0x1c2c2d2802d00a6 0x7b431b80470112) (w 0x7e00881c9001a 0x1c411a81db0035 0x63c312801f0b96 0x1c2c0288075032a)))) (q (q (q (w 0x72400681ed03de 0x1eaa00dc62f0022 0xd1c31287410dbe 0x18dc31a86330862) (w 0x15c40fe85270416 0x13c311808900f2 0x188400881ed03de 0x3438581610392)) (q (w 0xcbc218802a803f 0x7f438486330c6e 0x15c41a3800d0112 0x85431a801100f2) (w 0x7bc0278623003e 0x1884008800d03da 0x1c2c00d81610392 0x46103800d8162))) (q (q (w 0x6e06180c50935 0x200fc2050099 0x3bc0fb40238422 0x4e400680230002) (w 0x5ec0a2402583f2 0xae0ed818f0d4e 0x8e01280230019 0x440a2820d0019)) (q (w 0x6c01b82aa8023 0xc40158051046a 0x8c0f681ef0cfa 0x46008815b024e) (w 0x3200dc0010019 0x7840a240258f8a 0x7d4097840b003e 0x8c322864f0936)))))) (q (q (q (q (q (w 0xae008801b027e 0x1f1410f82270319 0x5c0fa81c500fa 0x4fc0158005003a) (w 0x44011867d0c8a 0x63a002c00d0036 0x2c33e8645004a 0x7d40e2800502c2)) (q (w 0x36c02e401d8022 0x165c0d7868f016e 0x31c3208235098a 0x4fc34d81450486) (w 0x740f8812f001a 0x6c00281610b72 0x1601180890022 0x844262800704f5))) (q (q (w 0xd5c073809c8023 0x7611482748037 0x8e3f781ed02a2 0x1e5c09f80b500b1) (w 0x1c540e28023013e 0x1a4050402383da 0x177c057809d066a 0x1e5c09f875f016a)) (q (w 0x7c40e281c7013e 0x8c0f68715002e 0x1edc00d814c804b 0x8c01d81ed038a) (w 0x87a00bc1c7002e 0x9400b81a90412 0x6e006801783e2 0xc4c14982c30279)))) (q (q (q (w 0x20a011c1c50052 0x8bc0ca4025838e 0x9600d81f1004a 0x1f140c6822704e9) (w 0xec38a814d0053 0x7c40e281c7001a 0x940f680190012 0x3241be80208057)) (q (w 0x17bc18680bd00ce 0x17f43c780270112 0x4042c480990bda 0xa405d8007098a) (w 0x2400c802b0e2a 0x7140f681f1004a 0x340f6801d038e 0x2601d800c800f))) (q (q (w 0x7140e380290019 0x7b438a800f03e2 0xa1a00cc01b000e 0x1e3c070401b8642) (w 0xd5c22c401d8192 0x240f680e1003a 0x71c04e80190e16 0x38200cc0070006)) (q (w 0x71c00b845d0052 0x1c00781f1038a 0x640f687150012 0x1162003c0bb001a) (w 0x432004c7a70036 0x5e22182110e9a 0x7dc09f812f00f9 0x3d413b401983f2))))) (q (q (q (q (w 0x564011401b840e 0x76108877f02d6 0x2404e82bd0a79 0x10f40c4804d015a) (w 0x4e408c82430c82 0x7d4097840b026e 0x117409f8019000e 0x7e2004c2110e2a)) (q (w 0x8442d48007800e 0x1e00381f48043 0x2011c0c10a79 0x440004017802e) (w 0x41c05d854e804b 0x8440038139004a 0x90c00b40258002 0xa6000859f0efe))) (q (q (w 0x17e402582210bdd 0x2ec01380670bf6 0x4e40128029032e 0x41088007026a) (w 0x4004801c804b 0x90c07c4009804a 0x84400380250012 0x760a680098002)) (q (w 0x9600081390041 0x8a010c0210001 0xa341fd87a10682 0x192c24d84b10026) (w 0x6bc00f81130baa 0x131413a80db032e 0xd6407c81e1087a 0x400480250422)))) (q (q (q (w 0x4e00e8021026e 0x19dc2ad80430ec5 0x2bc22d83d305ee 0x31c0cb81090a2a) (w 0x4fc09780170052 0x740b080050032 0x4400984430e9a 0x1c1ac842f0012)) (q (w 0xa2002c0010422 0x1c00e812f035e 0x1600280010422 0x62c0a481e10081) (w 0x110c3a683590e92 0x1f140a640038006 0x9ec00185a90036 0x1d3400280db098a))) (q (w 0x2400082110886 0x6009800b001e 0x401081390299 0x54006803b0012) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h31 h39 h55 h59 h61 h79 h93 h95 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s1326214 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1410,Z2767,(R Z4033 u126 126)⟩,⟨Z472,(R u34 (R u1 Z1668 1) 34),Z3460,Z4150⟩,⟨Z819,(R Z2060 u103 103),Z3789,Z819⟩,⟨(R u82 Z1120 82),Z2343,Z3938,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1439,(R (R Z2907 u119 119) u128 128),Z4066⟩,⟨(R Z563 u79 79),(R u39 Z1763 39),Z3542,(R Z4167 u126 126)⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3837,(R u82 Z906 82)⟩,⟨Z1203,(R (R Z2482 u111 111) u128 128),(R Z3963 u79 79),Z1203⟩⟩,⟨⟨Z262,(R Z1521 u29 29),(R (R Z3016 u121 121) u126 126),Z4092⟩,⟨Z627,(R u98 Z1837 98),Z3639,Z627⟩,⟨Z967,Z2223,Z3876,Z967⟩,⟨Z1235,(R (R Z2616 u55 55) u59 59),Z3981,Z1235⟩⟩,⟨⟨Z378,(R u31 Z1608 31),(R (R Z3199 u61 61) u64 64),(R (R Z4128 u109 109) u117 117)⟩,⟨Z781,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3735,Z781⟩,⟨(R u93 Z1063 93),Z2266,Z3914,(R u93 Z1063 93)⟩,⟨(R u82 Z1332 82),Z2680,(R Z4015 u126 126),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1423,(R (R Z2801 u117 117) u126 126),Z4039⟩,⟨Z512,(R u98 (R u65 Z1695 65) 98),Z3488,(R Z4155 u121 121)⟩,⟨(R Z825 u79 79),Z2070,Z3805,(R Z825 u79 79)⟩,⟨Z1156,Z2368,Z3943,Z1156⟩⟩,⟨⟨Z184,(R u125 (R u93 Z1480 93) 125),(R (R Z2934 u59 59) u61 61),Z4071⟩,⟨Z590,Z1780,Z3561,Z590⟩,⟨(R u82 Z912 82),(R u98 Z2160 98),Z3858,(R u82 Z912 82)⟩,⟨Z1213,Z2499,(R Z3968 u79 79),Z1213⟩⟩,⟨⟨(R u39 Z307 39),(R u93 Z1532 93),(R (R Z3093 u59 59) u64 64),Z4100⟩,⟨Z671,(R u39 Z1866 39),Z3675,Z671⟩,⟨(R u82 Z997 82),Z2235,Z3881,(R u82 Z997 82)⟩,⟨(R Z1285 u121 121),(R (R Z2641 u119 119) u123 123),Z3987,(R Z1285 u121 121)⟩⟩,⟨⟨Z399,(R Z1632 u64 64),Z3325,(R (R Z4132 u109 109) u126 126)⟩,⟨Z786,(R u39 Z2015 39),Z3741,Z786⟩,⟨(R u18 Z1081 18),Z2275,(R Z3919 u79 79),(R u18 Z1081 18)⟩,⟨(R u31 Z1342 31),Z2696,Z4020,(R u31 Z1342 31)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1427,(R (R Z2880 u55 55) u64 64),Z4043⟩,⟨Z542,(R u98 Z1735 98),Z3495,(R (R Z4159 u117 117) u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2083,Z3827,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2435,(R Z3951 u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z221 65),(R u125 (R u93 Z1492 93) 125),Z2966,Z4075⟩,⟨Z610,(R u34 Z1802 34),Z3609,Z610⟩,⟨Z949,(R (R Z2195 u47 47) u59 59),Z3862,Z949⟩,⟨Z1217,(R u34 (R u18 Z2557 18) 34),(R Z3973 u79 79),Z1217⟩⟩,⟨⟨(R u39 Z320 39),(R u63 (R u31 Z1560 31) 63),Z3112,Z4120⟩,⟨Z722,(R u34 Z1922 34),Z3684,Z722⟩,⟨(R u82 Z1009 82),Z2243,Z3901,(R u82 Z1009 82)⟩,⟨Z1311,(R (R Z2646 u119 119) u123 123),(R Z3997 u109 109),Z1311⟩⟩,⟨⟨(R u65 Z443 65),Z1649,Z3335,Z4137⟩,⟨Z790,(R u39 Z2021 39),Z3760,Z790⟩,⟨(R u18 Z1089 18),(R (R Z2300 u47 47) u61 61),Z3925,(R u18 Z1089 18)⟩,⟨Z1381,(R (R Z2721 u55 55) u61 61),Z4025,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1432,Z2897,(R Z4047 u121 121)⟩,⟨Z558,Z1746,Z3524,Z4163⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2125 34),Z3831,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,(R (R Z2459 u47 47) u64 64),Z3959,Z1192⟩⟩,⟨⟨(R u65 Z232 65),Z1513,Z2977,(R Z4083 u109 109)⟩,⟨Z619,(R u98 Z1826 98),Z3620,Z619⟩,⟨Z961,(R Z2218 u111 111),Z3868,Z961⟩,⟨Z1225,(R u98 (R u82 Z2586 82) 98),(R Z3977 u79 79),Z1225⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u63 (R u31 Z1572 31) 63),(R (R Z3120 u123 123) u128 128),(R Z4124 u109 109)⟩,⟨(R Z746 u47 47),(R u98 Z1943 98),Z3718,(R Z746 u47 47)⟩,⟨(R Z1044 u29 29),Z2257,(R Z3908 u109 109),(R Z1044 u29 29)⟩,⟨(R u82 Z1323 82),Z2664,(R Z4008 u117 117),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1656 u95 95) u128 128),Z3397,Z4142⟩,⟨Z795,Z2031,Z3774,Z795⟩,⟨(R u82 Z1109 82),Z2333,Z3933,(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2753,(R Z4029 u117 117),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1413,Z2768,Z4035⟩,⟨Z504,(R u34 (R u1 Z1669 1) 34),Z3462,(R Z4151 u126 126)⟩,⟨Z820,Z2064,Z3791,Z820⟩,⟨Z1126,Z2345,(R Z3939 u126 126),Z1126⟩⟩,⟨⟨Z146,Z1444,(R (R Z2909 u119 119) u128 128),Z4068⟩,⟨Z565,(R u39 Z1764 39),Z3543,Z565⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),Z3839,(R u82 Z907 82)⟩,⟨Z1210,(R (R Z2484 u111 111) u128 128),(R Z3964 u79 79),Z1210⟩⟩,⟨⟨Z287,(R u93 Z1527 93),Z3071,(R Z4094 u117 117)⟩,⟨(R u93 Z650 93),(R u98 Z1839 98),Z3641,(R u93 Z650 93)⟩,⟨Z970,Z2229,Z3877,Z970⟩,⟨(R Z1256 u29 29),(R (R Z2619 u55 55) u59 59),Z3982,(R Z1256 u29 29)⟩⟩,⟨⟨Z381,(R u31 Z1609 31),(R (R Z3200 u61 61) u64 64),(R Z4129 u109 109)⟩,⟨Z782,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3737,Z782⟩,⟨(R Z1072 u117 117),Z2268,(R Z3915 u121 121),(R Z1072 u117 117)⟩,⟨(R u82 Z1334 82),Z2682,(R Z4016 u126 126),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1424,(R (R Z2804 u117 117) u126 126),(R Z4040 u109 109)⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),Z3489,Z4156⟩,⟨(R Z827 u79 79),Z2074,Z3806,(R Z827 u79 79)⟩,⟨Z1161,(R (R Z2378 u109 109) u126 126),Z3944,Z1161⟩⟩,⟨⟨(R Z190 u66 66),(R u125 (R u93 Z1482 93) 125),(R (R Z2935 u59 59) u61 61),Z4072⟩,⟨Z595,(R Z1794 u103 103),Z3570,Z595⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2163 98),Z3859,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1214,Z2511,(R Z3970 u79 79),Z1214⟩⟩,⟨⟨(R u39 Z309 39),(R u93 Z1534 93),(R (R Z3094 u59 59) u64 64),(R Z4102 u126 126)⟩,⟨Z690,(R u34 Z1910 34),Z3680,Z690⟩,⟨(R u82 Z998 82),Z2239,(R Z3897 u79 79),(R u82 Z998 82)⟩,⟨Z1288,(R (R Z2642 u119 119) u123 123),Z3988,Z1288⟩⟩,⟨⟨Z406,Z1643,Z3327,Z4134⟩,⟨Z787,(R u39 Z2018 39),Z3756,Z787⟩,⟨(R u18 Z1082 18),Z2281,Z3921,(R u18 Z1082 18)⟩,⟨Z1369,Z2697,Z4021,Z1369⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1428,(R (R Z2881 u55 55) u64 64),Z4044⟩,⟨Z546,(R u98 Z1736 98),Z3496,(R Z4160 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2115 u109 109) u121 121),Z3828,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2453,Z3952,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u125 (R u93 Z1493 93) 125),Z2968,(R Z4076 u121 121)⟩,⟨Z614,(R u34 Z1803 34),Z3611,Z614⟩,⟨Z951,(R (R Z2196 u47 47) u59 59),Z3863,Z951⟩,⟨Z1218,(R u34 (R u18 Z2560 18) 34),(R Z3974 u79 79),Z1218⟩⟩,⟨⟨Z329,(R u63 (R u31 Z1562 31) 63),Z3117,(R Z4121 u121 121)⟩,⟨(R u31 Z736 31),(R u34 Z1924 34),Z3686,(R u31 Z736 31)⟩,⟨(R u82 Z1011 82),Z2250,Z3903,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2647,(R Z3998 u109 109),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1653 u95 95),Z3339,(R Z4138 u121 121)⟩,⟨Z791,Z2025,Z3761,Z791⟩,⟨(R u18 Z1093 18),(R (R Z2302 u47 47) u61 61),Z3927,(R u18 Z1093 18)⟩,⟨(R Z1388 u95 95),(R (R Z2722 u55 55) u61 61),Z4026,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1433,Z2898,Z4048⟩,⟨(R Z559 u79 79),(R u39 Z1751 39),Z3525,(R Z4164 u126 126)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2126 34),Z3832,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1198,(R (R Z2460 u47 47) u64 64),(R Z3960 u126 126),Z1198⟩⟩,⟨⟨(R u65 Z237 65),Z1516,Z2978,(R Z4084 u109 109)⟩,⟨Z620,(R u98 Z1827 98),Z3632,Z620⟩,⟨Z962,(R (R Z2219 u111 111) u123 123),Z3873,Z962⟩,⟨Z1226,(R u98 (R u82 Z2587 82) 98),(R (R Z3978 u79 79) u121 121),Z1226⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u63 (R u31 Z1573 31) 63),(R (R Z3122 u123 123) u128 128),(R Z4125 u109 109)⟩,⟨Z777,(R u98 Z1944 98),Z3719,Z777⟩,⟨(R u93 Z1051 93),Z2259,Z3909,(R u93 Z1051 93)⟩,⟨(R u82 Z1325 82),Z2665,Z4010,(R u82 Z1325 82)⟩⟩,⟨⟨Z455,(R (R Z1657 u95 95) u128 128),Z3399,(R Z4144 u117 117)⟩,⟨Z797,Z2051,Z3784,Z797⟩,⟨(R u82 Z1113 82),Z2337,Z3934,(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2755,Z4030,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1414,Z2795,Z4036⟩,⟨(R Z507 u66 66),(R u98 (R u65 Z1689 65) 98),Z3464,(R Z4152 u126 126)⟩,⟨Z822,Z2065,Z3801,Z822⟩,⟨Z1129,Z2348,(R Z3940 u79 79),Z1129⟩⟩,⟨⟨Z159,Z1446,(R (R Z2910 u119 119) u128 128),(R Z4069 u109 109)⟩,⟨Z585,(R u39 Z1765 39),Z3546,Z585⟩,⟨(R u82 Z909 82),(R u98 Z2157 98),Z3840,(R u82 Z909 82)⟩,⟨Z1211,(R (R Z2485 u111 111) u128 128),(R Z3966 u79 79),Z1211⟩⟩,⟨⟨(R Z295 u66 66),(R u93 Z1528 93),Z3085,Z4096⟩,⟨(R u93 Z652 93),(R u39 Z1855 39),Z3644,(R u93 Z652 93)⟩,⟨(R u18 Z981 18),Z2230,Z3878,(R u18 Z981 18)⟩,⟨(R u93 Z1262 93),(R (R Z2620 u55 55) u59 59),Z3983,(R u93 Z1262 93)⟩⟩,⟨⟨Z383,(R u31 Z1611 31),(R (R Z3201 u61 61) u64 64),(R (R Z4130 u109 109) u121 121)⟩,⟨Z784,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3738,Z784⟩,⟨Z1076,Z2271,Z3916,Z1076⟩,⟨Z1337,Z2690,Z4017,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1425,Z2859,Z4041⟩,⟨Z522,(R u98 Z1730 98),Z3491,(R Z4157 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,Z3823,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),(R (R Z2379 u109 109) u126 126),Z3946,(R Z1176 u95 95)⟩⟩,⟨⟨Z194,(R u125 (R u93 Z1483 93) 125),(R (R Z2938 u59 59) u61 61),Z4073⟩,⟨Z597,(R Z1795 u103 103),Z3601,Z597⟩,⟨Z917,(R (R Z2191 u47 47) u59 59),Z3860,Z917⟩,⟨Z1215,(R (R Z2539 u117 117) u121 121),(R (R Z3971 u79 79) u109 109),Z1215⟩⟩,⟨⟨(R u39 Z310 39),Z1538,(R (R Z3096 u59 59) u64 64),Z4115⟩,⟨Z694,(R u34 Z1912 34),Z3682,Z694⟩,⟨(R u82 Z1000 82),Z2240,Z3899,(R u82 Z1000 82)⟩,⟨(R u18 Z1299 18),(R Z2644 u123 123),Z3992,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z424 1),Z1644,Z3328,Z4135⟩,⟨Z788,(R u39 Z2019 39),Z3758,Z788⟩,⟨(R u18 Z1083 18),(R (R Z2297 u47 47) u61 61),Z3922,(R u18 Z1083 18)⟩,⟨Z1370,Z2699,Z4023,Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1429,(R (R Z2883 u55 55) u64 64),(R Z4045 u117 117)⟩,⟨Z548,(R u98 Z1739 98),Z3517,(R (R Z4161 u117 117) u126 126)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2117,Z3829,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2456 u47 47) u64 64),Z3954,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R (R u93 Z1494 93) u95 95),Z2969,Z4077⟩,⟨Z616,(R u34 Z1810 34),Z3613,Z616⟩,⟨Z952,Z2205,Z3864,Z952⟩,⟨Z1222,(R u98 (R u82 Z2577 82) 98),(R Z3975 u79 79),Z1222⟩⟩,⟨⟨Z332,(R u63 (R u31 Z1563 31) 63),(R (R Z3118 u123 123) u128 128),Z4122⟩,⟨(R u31 Z738 31),Z1929,Z3688,(R u31 Z738 31)⟩,⟨Z1021,Z2252,Z3905,Z1021⟩,⟨(R u82 Z1319 82),Z2652,Z4000,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1654 u95 95) u128 128),Z3341,Z4139⟩,⟨Z792,Z2027,Z3762,Z792⟩,⟨(R u82 Z1103 82),Z2329,Z3929,(R u82 Z1103 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z4027,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1437,Z2904,(R Z4049 u126 126)⟩,⟨(R Z560 u79 79),(R u39 Z1752 39),Z3538,(R Z4165 u121 121)⟩,⟨(R u82 Z901 82),(R u98 Z2145 98),Z3833,(R u82 Z901 82)⟩,⟨Z1201,(R Z2461 u64 64),(R Z3961 u79 79),Z1201⟩⟩,⟨⟨(R u65 Z238 65),Z1519,Z3007,Z4086⟩,⟨Z622,(R u98 Z1828 98),Z3633,Z622⟩,⟨Z963,(R (R Z2221 u111 111) u123 123),Z3874,Z963⟩,⟨Z1228,Z2597,(R Z3979 u79 79),Z1228⟩⟩,⟨⟨Z353,(R u31 (R Z1574 u29 29) 31),(R Z3123 u128 128),(R Z4126 u109 109)⟩,⟨Z778,Z1955,Z3721,Z778⟩,⟨Z1052,Z2261,Z3912,Z1052⟩,⟨(R u82 Z1328 82),Z2678,(R Z4012 u121 121),(R u82 Z1328 82)⟩⟩,⟨⟨Z460,(R u34 (R u1 Z1663 1) 34),Z3439,Z4146⟩,⟨Z815,Z2054,Z3786,Z815⟩,⟨(R u82 Z1114 82),Z2339,(R Z3935 u117 117),(R u82 Z1114 82)⟩,⟨Z1394,Z2761,(R Z4031 u121 121),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1421,(R (R Z2800 u117 117) u126 126),Z4037⟩,⟨(R Z510 u66 66),(R u98 (R u65 Z1694 65) 98),Z3467,(R Z4153 u117 117)⟩,⟨Z823,Z2067,Z3803,Z823⟩,⟨(R Z1152 u55 55),Z2349,Z3942,(R Z1152 u55 55)⟩⟩,⟨⟨Z173,(R u93 Z1478 93),(R (R Z2933 u59 59) u61 61),Z4070⟩,⟨Z588,Z1770,Z3553,Z588⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3854,(R u82 Z910 82)⟩,⟨Z1212,(R (R Z2486 u111 111) u128 128),(R Z3967 u79 79),Z1212⟩⟩,⟨⟨Z300,(R u93 Z1529 93),(R (R Z3092 u59 59) u64 64),(R Z4098 u121 121)⟩,⟨(R (R Z666 u79 79) u109 109),Z1860,Z3652,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z983 18),Z2233,Z3879,(R u18 Z983 18)⟩,⟨(R u93 Z1273 93),Z2630,Z3984,(R u93 Z1273 93)⟩⟩,⟨⟨Z388,(R u31 Z1614 31),Z3317,(R Z4131 u109 109)⟩,⟨Z785,Z2011,Z3739,Z785⟩,⟨(R u18 Z1077 18),Z2273,(R Z3917 u126 126),(R u18 Z1077 18)⟩,⟨Z1341,Z2691,Z4019,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1426,Z2872,Z4042⟩,⟨Z541,(R u98 Z1731 98),Z3493,(R Z4158 u117 117)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2077,Z3826,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2380 u109 109) u126 126),Z3948,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),(R u125 (R u93 Z1491 93) 125),Z2965,(R Z4074 u117 117)⟩,⟨Z598,(R u34 Z1800 34),Z3602,Z598⟩,⟨Z948,(R (R Z2193 u47 47) u59 59),Z3861,Z948⟩,⟨Z1216,(R u34 (R u18 Z2551 18) 34),(R Z3972 u79 79),Z1216⟩⟩,⟨⟨(R u39 Z315 39),Z1540,Z3111,Z4117⟩,⟨Z695,(R u34 Z1916 34),Z3683,Z695⟩,⟨(R u82 Z1007 82),Z2242,Z3900,(R u82 Z1007 82)⟩,⟨(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),Z3996,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z440 65),Z1646,Z3333,(R Z4136 u117 117)⟩,⟨Z789,(R u39 Z2020 39),Z3759,Z789⟩,⟨(R u18 Z1087 18),(R (R Z2299 u47 47) u61 61),Z3923,(R u18 Z1087 18)⟩,⟨Z1375,Z2706,(R Z4024 u109 109),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1430,(R (R Z2884 u55 55) u64 64),Z4046⟩,⟨Z554,(R u98 (R Z1745 u66 66) 98),Z3521,(R Z4162 u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2119 34),Z3830,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R (R Z2458 u47 47) u64 64),Z3957,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1500,Z2972,(R Z4078 u126 126)⟩,⟨Z618,Z1824,Z3619,Z618⟩,⟨Z960,(R (R Z2217 u111 111) u123 123),Z3866,Z960⟩,⟨Z1223,(R u98 (R u82 Z2583 82) 98),(R (R Z3976 u79 79) u117 117),Z1223⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u63 (R u31 Z1571 31) 63),(R (R Z3119 u123 123) u128 128),(R Z4123 u126 126)⟩,⟨(R u31 Z741 31),(R u98 Z1942 98),Z3716,(R u31 Z741 31)⟩,⟨Z1023,Z2255,Z3907,Z1023⟩,⟨(R u82 Z1322 82),Z2655,Z4006,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1655 u95 95) u128 128),Z3392,(R Z4140 u126 126)⟩,⟨Z793,Z2028,Z3763,Z793⟩,⟨(R u82 Z1107 82),Z2332,Z3931,(R u82 Z1107 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z4028,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1438,(R (R Z2906 u119 119) u128 128),Z4065⟩,⟨(R Z561 u79 79),Z1754,Z3539,(R (R Z4166 u121 121) u126 126)⟩,⟨(R u82 Z902 82),(R u98 Z2148 98),Z3835,(R u82 Z902 82)⟩,⟨Z1202,Z2479,(R Z3962 u79 79),Z1202⟩⟩,⟨⟨(R u65 Z239 65),Z1520,(R (R Z3012 u121 121) u126 126),Z4090⟩,⟨Z625,(R u98 Z1836 98),Z3635,Z625⟩,⟨Z966,(R (R Z2222 u111 111) u123 123),Z3875,Z966⟩,⟨Z1231,(R (R Z2615 u55 55) u59 59),(R (R Z3980 u79 79) u126 126),Z1231⟩⟩,⟨⟨Z377,Z1606,(R (R Z3198 u61 61) u64 64),(R Z4127 u109 109)⟩,⟨Z779,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3733,Z779⟩,⟨(R u93 Z1057 93),Z2262,(R Z3913 u117 117),(R u93 Z1057 93)⟩,⟨(R u82 Z1329 82),Z2679,Z4014,(R u82 Z1329 82)⟩⟩,⟨⟨Z471,(R u34 (R u1 Z1666 1) 34),Z3458,(R Z4148 u121 121)⟩,⟨Z817,Z2057,Z3787,Z817⟩,⟨(R u82 Z1115 82),Z2341,Z3936,(R u82 Z1115 82)⟩,⟨Z1404,Z2762,Z4032,Z1404⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
