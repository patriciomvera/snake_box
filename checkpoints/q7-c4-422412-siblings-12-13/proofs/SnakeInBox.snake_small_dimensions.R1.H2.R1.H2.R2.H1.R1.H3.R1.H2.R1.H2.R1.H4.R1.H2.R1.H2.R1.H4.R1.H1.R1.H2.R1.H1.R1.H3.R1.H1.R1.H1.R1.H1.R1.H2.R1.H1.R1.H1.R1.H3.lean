import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2570532 : Store4 := (node (node (node (node (node (lf 90119) (lf 166029477404710) (lf 12618104419557713690646) (lf 3506479)) (node (lf 7674566190327676371080) (lf 31339772796967) (lf 53332555702301) (lf 3359083)) (node (lf 6107127827) (lf 680003) (lf 131407546245323) (lf 102264782405656)) (node (lf 11745435815) (lf 15906611405) (lf 16443580633) (lf 119858981978166))) (node (node (lf 11208302727) (lf 4362477615) (lf 999917328870719638) (lf 3473729)) (node (lf 14161240211) (lf 12282380438) (lf 14967070935) (lf 3359091)) (node (lf 1279072873654468628) (lf 14430036103) (lf 139104127393965) (lf 105563585773596)) (node (lf 7046766601) (lf 6510223377) (lf 3129462) (lf 138550948364346))) (node (node (lf 5033385995) (lf 864788446778294416) (lf 14564270233) (lf 3457359)) (node (lf 5838921751) (lf 12550824107) (lf 1876195) (lf 3375485)) (node (lf 106113677893785) (lf 14027399305) (lf 64329148555315) (lf 12885426211)) (node (lf 90068884478223274941366282) (lf 133605092925651) (lf 3424519) (lf 119861129461846))) (node (node (lf 96216999387275) (lf 133603213598867) (lf 999920078253867210) (lf 3244381)) (node (lf 84122774184073) (lf 16980123821) (lf 130857454583974) (lf 95667175669776)) (node (lf 827445) (lf 128656552321162) (lf 68727329415253) (lf 100067235512366)) (node (lf 3288703019) (lf 14832804051) (lf 3522847) (lf 16241279072)))) (node (node (node (lf 1204359) (lf 792729753094504590) (lf 119311441748119) (lf 3326259)) (node (lf 7674638256168252833928) (lf 65424767508519) (lf 139103053766869) (lf 3539307)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 100617059360903) (lf 183623811153990) (lf 16376463576) (lf 128655075131446))) (node (node (lf 13355835527) (lf 35737416572945) (lf 53332287348809) (lf 3178821)) (node (lf 99516339658901) (lf 35737953558581) (lf 193520556802136) (lf 3195253)) (node (lf 14832345243) (lf 5973286983) (lf 1958123) (lf 10469769244)) (node (lf 11879653513) (lf 6510223377) (lf 3187075) (lf 12885688384))) (node (node (lf 13624270987) (lf 63225878454323) (lf 51133398212635) (lf 3277139)) (node (lf 100615582834823) (lf 12953542837) (lf 16040927459) (lf 3506557)) (node (lf 105563922071704) (lf 1663051) (lf 13651122103080490647602) (lf 14630469667)) (node (lf 129204361732267) (lf 133605092909203) (lf 3522833) (lf 128657222615126))) (node (node (lf 95667176464518) (lf 1482805) (lf 999919527894007962) (lf 3408225)) (node (lf 720660063086346376) (lf 864793395117523100) (lf 1908937) (lf 9664225296)) (node (lf 1417385) (lf 6241755211) (lf 16980549875) (lf 117659421818926)) (node (lf 7315234829) (lf 16443482325) (lf 3260709) (lf 16241279077)))) (node (node (node (lf 1335443) (lf 1071953480082833550) (lf 122609976631495) (lf 3359035)) (node (lf 5570256915) (lf 65424633258007) (lf 139103053766813) (lf 3285391)) (node (lf 120407060603019) (lf 1876181) (lf 7315742797) (lf 128653061865496)) (node (lf 6715398561535624495238) (lf 1712209) (lf 1711436585663037532) (lf 12482797626))) (node (node (lf 9740205152083657170950) (lf 97318524526737) (lf 53332287234073) (lf 3293509)) (node (lf 1677910035) (lf 35737953443865) (lf 13060772240729089523746) (lf 3162487)) (node (lf 14832345229) (lf 7047159881) (lf 202317388120112) (lf 133051376877596)) (node (lf 1400875) (lf 1728595) (lf 3293443) (lf 133053792796736))) (node (node (lf 7453250302387237781643) (lf 92487031301390908245950482) (lf 1558295504352788506) (lf 3178841)) (node (lf 118209782145159) (lf 12550840477) (lf 16040927399) (lf 3408255)) (node (lf 352291) (lf 6107521035) (lf 134706483716275) (lf 827427)) (node (lf 129205167055019) (lf 1089990970819895442) (lf 3391773) (lf 14630559834))) (node (node (lf 1225023080250834952) (lf 7852204085) (lf 68725987057755) (lf 3539297)) (node (lf 972865490711117960) (lf 175926222979120) (lf 59930565173323) (lf 15369109520)) (node (lf 1876149) (lf 7315628109) (lf 16980549845) (lf 15369355310)) (node (lf 1450157) (lf 48934106587159) (lf 3309863) (lf 133056611369066)))) (node (node (node (lf 4764917767) (lf 3288719405) (lf 999917878962176198) (lf 3522875)) (node (lf 10403111059) (lf 11437512781245968695318) (lf 995415378645057692) (lf 3457393)) (node (lf 981870491076804746) (lf 5839052807) (lf 110016824868412175078228012) (lf 10940022812)) (node (lf 3825606697) (lf 6510223433) (lf 16980549869) (lf 12483076154))) (node (node (lf 900812294652502150) (lf 106114751766673) (lf 14564384969) (lf 3244363)) (node (lf 3691175955) (lf 172627285393450) (lf 827491) (lf 3342711)) (node (lf 2342938) (lf 15638012103) (lf 1990771) (lf 12214255651)) (node (lf 32438747488267) (lf 102157552558725185994768402) (lf 3482023) (lf 786499))) (node (node (lf 112711552835723) (lf 133603213615283) (lf 121510733439179) (lf 3391835)) (node (lf 1253401) (lf 16980074653) (lf 16040648871) (lf 3539327)) (node (lf 1400995) (lf 129207314784459) (lf 134156727894194) (lf 16241279011)) (node (lf 8633913991695816810658) (lf 5973385237) (lf 3408159) (lf 138553095848026))) (node (node (lf 88520417992841) (lf 1482901) (lf 68725718605853) (lf 3178857)) (node (lf 6107144219) (lf 12953460897) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 30239724199943) (lf 15906480331) (lf 7986896983) (lf 102266795671606)) (node (lf 1433647) (lf 65426781003799) (lf 3309867) (lf 1433647))))) (node (node (node (node (lf 548871) (lf 166029410254886) (lf 12618104419007622332438) (lf 3522863)) (node (lf 7674638247921714299016) (lf 31339772796951) (lf 68725987057693) (lf 3391851)) (node (lf 3959644171) (lf 811075) (lf 1071986469458690250) (lf 105563317338136)) (node (lf 100616656707719) (lf 15906480269) (lf 16376463576) (lf 12214599734))) (node (node (lf 13355786375) (lf 3288719377) (lf 1777753) (lf 3506497)) (node (lf 14161436819) (lf 100617260679318) (lf 14967062742) (lf 3391859)) (node (lf 1279072873654468620) (lf 117661167575174) (lf 1135037413930598572) (lf 10469531676)) (node (lf 11879653543) (lf 663569) (lf 1958111) (lf 12885450816))) (node (node (lf 10403029131) (lf 1466419) (lf 977398781112287384) (lf 3490127)) (node (lf 84023517546404981246148614) (lf 12550824091) (lf 1908965) (lf 3391869)) (node (lf 106113677893777) (lf 15638143177) (lf 65428660183091) (lf 12886237248)) (node (lf 90068884532266470469812234) (lf 133605361361107) (lf 3211529) (lf 14362083414))) (node (node (lf 96216999387271) (lf 6863008549520194945170) (lf 999920078253867162) (lf 3342685)) (node (lf 119307280507029) (lf 16980123805) (lf 130857051930790) (lf 100065222246416)) (node (lf 10773348927599370633250) (lf 128657491845258) (lf 68727329415221) (lf 102266258800686)) (node (lf 7315234859) (lf 16443416787) (lf 3178789) (lf 16912449632)))) (node (node (node (lf 1335431) (lf 1071953480082866342) (lf 122610110881991) (lf 3424567)) (node (lf 1204243) (lf 65424767508503) (lf 121510733455517) (lf 3244397)) (node (lf 102814874558611) (lf 1876169) (lf 1071985919098699946) (lf 10201333784)) (node (lf 12282355879) (lf 22415016010) (lf 1900760) (lf 133053121708086))) (node (node (lf 11208417415) (lf 4362477609) (lf 53332287348761) (lf 3195205)) (node (lf 954862087250813074) (lf 35737953558569) (lf 193520556802128) (lf 3277173)) (node (lf 10805813397) (lf 7047028807) (lf 16040943791) (lf 10469810204)) (node (lf 15637815465) (lf 14027423944) (lf 3195139) (lf 12885729344))) (node (node (lf 11476885643) (lf 32439284424723) (lf 1558296054712647754) (lf 3359063)) (node (lf 118207768879239) (lf 12953542829) (lf 15638225095) (lf 3539325)) (node (lf 105563922071696) (lf 6107537483) (lf 13651122103080490516530) (lf 14631067738)) (node (lf 102815948431499) (lf 133605361344659) (lf 3211543) (lf 133055269191766))) (node (node (lf 95667109314694) (lf 3825639475) (lf 1810525) (lf 3473761)) (node (lf 7969714099905612644488) (lf 1135009372759752860) (lf 1908905) (lf 117657408552976)) (node (lf 1482921) (lf 6241787981) (lf 16443662549) (lf 119858445107246)) (node (lf 11879686315) (lf 16443416725) (lf 3309861) (lf 16242221170)))) (node (node (node (lf 89070240874630) (lf 1071952929991475342) (lf 122609976631447) (lf 3391803)) (node (lf 5570453523) (lf 65424633159703) (lf 139103053717661) (lf 3375473)) (node (lf 120409073885339) (lf 125358554317000) (lf 68726792478765) (lf 133051108442136)) (node (lf 3288670247) (lf 6510223437) (lf 208915598835820) (lf 117660227125306))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 12691760790363645214744) (lf 3342661)) (node (lf 1677910023) (lf 11511025036863824265240) (lf 13060808269526108487714) (lf 3211639)) (node (lf 8117288054694580748428) (lf 5973286921) (lf 1657384043480219696) (lf 138548935098396)) (node (lf 32438747504683) (lf 63228026200147) (lf 3326211) (lf 138551351017536))) (node (node (lf 9887797121271134789642) (lf 102816619602099) (lf 122610379350227) (lf 3211609)) (node (lf 819738705199775878) (lf 16980074677) (lf 15637995687) (lf 3441023)) (node (lf 417827) (lf 7181262859) (lf 134706483585203) (lf 1335397)) (node (lf 129204361715851) (lf 5973385299) (lf 3490077) (lf 15369715802))) (node (node (lf 1225023082331250700) (lf 1482931) (lf 53332555816989) (lf 3162467)) (node (lf 1269787) (lf 21475369016) (lf 59930565173291) (lf 128652524994576)) (node (lf 1026919682631073954) (lf 6241755149) (lf 16980549813) (lf 128654538260526)) (node (lf 15906250925) (lf 65426915254343) (lf 3326247) (lf 138554169589866)))) (node (node (node (lf 4765048839) (lf 35737416622121) (lf 999917878962176150) (lf 3350935)) (node (lf 12013723795) (lf 11437512780695877238806) (lf 1135028616763703452) (lf 3482023)) (node (lf 981886983751221386) (lf 12027664485213765386246) (lf 139104127639757) (lf 95667980976156)) (node (lf 3288670217) (lf 663625) (lf 16980549853) (lf 15369453626))) (node (node (lf 1138699) (lf 106114751733905) (lf 119311441666201) (lf 3342667)) (node (lf 5838659603) (lf 172627285393434) (lf 860261) (lf 3449251)) (node (lf 2342934) (lf 13490512009) (lf 65428794531939) (lf 12215148598)) (node (lf 58827831894059) (lf 102158438002440724053245970) (lf 3514795) (lf 15704342595))) (node (node (lf 95118293082253) (lf 102816619585683) (lf 121510733439131) (lf 3473755)) (node (lf 31337759301653) (lf 12953493661) (lf 130857454813382) (lf 83572547584016)) (node (lf 1466531) (lf 120410282221707) (lf 134156727763122) (lf 16241680498)) (node (lf 8633859947400709554314) (lf 7852499029) (lf 3440927) (lf 827488))) (node (node (lf 97316510998665) (lf 2007221) (lf 68725987057749) (lf 3211625)) (node (lf 32437539397651) (lf 12953452704) (lf 1630362445917470762) (lf 10200834072)) (node (lf 10846928731713944436742) (lf 13758980237) (lf 7986896951) (lf 105565330604086)) (node (lf 26941189349415) (lf 65426780905495) (lf 3359023) (lf 26941189349415))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524510351) (lf 122610110882003) (lf 3162419)) (node (lf 7674638256168252850316) (lf 65424767508531) (lf 68725718556701) (lf 3457387)) (node (lf 6107127819) (lf 11953940565911115726914) (lf 1071986469458690218) (lf 10201096216)) (node (lf 12282306727) (lf 8707854109071898132620) (lf 1999080) (lf 12214640694))) (node (node (lf 10134610055) (lf 35737416605713) (lf 53332287348821) (lf 3522881)) (node (lf 46731190542357) (lf 12282282134) (lf 53332555800657) (lf 3424627)) (node (lf 10805813403) (lf 1646665) (lf 1067481769849749676) (lf 117658213859356)) (node (lf 11342766217) (lf 6510223437) (lf 1949918) (lf 117660629778496))) (node (node (lf 10403045515) (lf 32439284441139) (lf 1794139) (lf 3539279)) (node (lf 100615582834835) (lf 12550758555) (lf 1941733) (lf 3416479)) (node (lf 106113677861009) (lf 14564270217) (lf 65428660052019) (lf 14362001443)) (node (lf 102816082665643) (lf 133605361377491) (lf 3195149) (lf 14362124374))) (node (node (lf 79174434898054) (lf 8929043885775664726162) (lf 999920078253801626) (lf 3318163)) (node (lf 119307817394327) (lf 16980025501) (lf 1908841) (lf 102264245534736)) (node (lf 1384611) (lf 1679437) (lf 13724904574675183108148) (lf 105564793733166)) (node (lf 3288702989) (lf 14832836821) (lf 3195173) (lf 15704342629)))) (node (node (node (lf 1204363) (lf 8781442908838841073806) (lf 122610110881943) (lf 3522871)) (node (lf 1812127763) (lf 30239992635415) (lf 139103053766861) (lf 3309933)) (node (lf 120407060603027) (lf 1745101) (lf 1941613) (lf 10201374744)) (node (lf 11745419399) (lf 22415016006) (lf 2072701) (lf 138550679928886))) (node (node (lf 13355901063) (lf 4362477585) (lf 48934106505241) (lf 3227973)) (node (lf 954862087519248530) (lf 35737953558553) (lf 193520556769360) (lf 3309941)) (node (lf 10805813389) (lf 5973352521) (lf 1958063) (lf 15369207836)) (node (lf 15637749897) (lf 14027423888) (lf 3227907) (lf 15369502784))) (node (node (lf 13624369291) (lf 63225878470707) (lf 1558296054712647706) (lf 3424599)) (node (lf 118209782161559) (lf 12953542813) (lf 15638225063) (lf 3359103)) (node (lf 105563922038928) (lf 7181279307) (lf 13651122102529593851954) (lf 786467)) (node (lf 129205167038635) (lf 981902380739747986) (lf 3244315) (lf 138552827412566))) (node (node (lf 1187857) (lf 7852171315) (lf 53332555817045) (lf 3490145)) (node (lf 972865490711134356) (lf 1135012671294636188) (lf 15638012073) (lf 119856431841296)) (node (lf 1876137) (lf 7315529805) (lf 16443662517) (lf 11677728814)) (node (lf 1417387) (lf 1761367) (lf 3326245) (lf 16912449637)))) (node (node (node (lf 1105927) (lf 1450033) (lf 118211661586583) (lf 3473723)) (node (lf 12013707411) (lf 11437233557518980268054) (lf 139103053652125) (lf 3408241)) (node (lf 120409073868947) (lf 1630279) (lf 8389501005) (lf 138548666662936)) (node (lf 3825541159) (lf 663629) (lf 208915598835804) (lf 119859250413626))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 14564384981) (lf 3211591)) (node (lf 3691192343) (lf 1531963) (lf 16309379299) (lf 3252619)) (node (lf 19193348118) (lf 7047028745) (lf 202317387923504) (lf 11677319203)) (node (lf 58827026571307) (lf 63228026216531) (lf 3350935) (lf 14362001475))) (node (node (lf 86321394720907) (lf 100617462112403) (lf 122610379350219) (lf 3277145)) (node (lf 963853893275631750) (lf 12550774941) (lf 16040878279) (lf 3473791)) (node (lf 811043) (lf 58829979607051) (lf 133605898215603) (lf 15704342563)) (node (lf 129205167022219) (lf 7852433491) (lf 3522845) (lf 128657491050586))) (node (node (lf 1225023082331250696) (lf 12148170901) (lf 68725718605909) (lf 3309923)) (node (lf 1946378251) (lf 21475369008) (lf 59930564976683) (lf 133050571571216)) (node (lf 1368103) (lf 14027432139) (lf 16443416757) (lf 133052584837166)) (node (lf 1417357) (lf 48934106488855) (lf 3162411) (lf 138554706460786)))) (node (node (node (lf 9666409167489918369799) (lf 3288719401) (lf 972895731106496662) (lf 3375425)) (node (lf 14161207443) (lf 100617327796375) (lf 1135028616763637916) (lf 3506545)) (node (lf 1286173) (lf 14430052551) (lf 139104127639725) (lf 100066027552796)) (node (lf 7046832169) (lf 5436416017) (lf 16980484317) (lf 128655343566906))) (node (node (lf 5033271307) (lf 864788446912544936) (lf 14564384921) (lf 3359055)) (node (lf 3691175943) (lf 172627285327898) (lf 893029) (lf 3187075)) (node (lf 19193348118) (lf 14564335817) (lf 65428794531923) (lf 12482723875)) (node (lf 58827026554891) (lf 102158438020455122562727954) (lf 3547567) (lf 16241279043))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 122610245066955) (lf 3490139)) (node (lf 48932092846103) (lf 16980123829) (lf 130857454813350) (lf 85771570872336)) (node (lf 1859747) (lf 129207314768011) (lf 133605831098546) (lf 16912449571)) (node (lf 8633913990596238000266) (lf 7852433429) (lf 3473695) (lf 1876064))) (node (node (lf 114910844559497) (lf 16443154581) (lf 53332555767837) (lf 3309929)) (node (lf 50031738724379) (lf 581699) (lf 1630362445917274154) (lf 10939990040)) (node (lf 100617059377319) (lf 14832771277) (lf 7986667575) (lf 12214362166)) (node (lf 1360113478899417126) (lf 12618104419557713788998) (lf 3408175) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 97318524477583) (lf 119311441748167) (lf 3277107)) (node (lf 7674638256168252850312) (lf 31339772698647) (lf 105181121517887267174711324) (lf 3506539)) (node (lf 6107389979) (lf 1679561) (lf 1071986469458493610) (lf 117657945423896)) (node (lf 11342766215) (lf 5436432455) (lf 1999064) (lf 15369420854))) (node (node (lf 11208351879) (lf 4362477613) (lf 48934106603545) (lf 3547567)) (node (lf 86321931657363) (lf 100617260679318) (lf 1585320401323098192) (lf 3539315)) (node (lf 10537361557) (lf 5436416071) (lf 1135037413527748780) (lf 119857237147676)) (node (lf 15637749927) (lf 6510223433) (lf 3162371) (lf 119859653066816))) (node (node (lf 11476787339) (lf 63225610018867) (lf 51133398278219) (lf 3162451)) (node (lf 118207768879251) (lf 102816283967642) (lf 2007269) (lf 3473789)) (node (lf 88521156264080) (lf 15638012041) (lf 13651122103080490647634) (lf 14362632278)) (node (lf 96218878664843) (lf 120410953375891) (lf 3457297) (lf 15369683030))) (node (node (lf 95667176464522) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3375457)) (node (lf 119307817394313) (lf 16979959965) (lf 1621353596925313064) (lf 105562780467216)) (node (lf 1417379) (lf 5436448843) (lf 13724936101521842143284) (lf 11677491246)) (node (lf 7315267629) (lf 16443449557) (lf 3227941) (lf 15705350250)))) (node (node (node (lf 1335435) (lf 1071953480082866318) (lf 119311441649815) (lf 3211577)) (node (lf 3422773267) (lf 65424633258023) (lf 121510733389981) (lf 3342701)) (node (lf 102814874558603) (lf 1876173) (lf 8389501035) (lf 15369175064)) (node (lf 12282290311) (lf 22414966854) (lf 68727329366109) (lf 105565599039546))) (node (node (lf 13356032135) (lf 106114751783085) (lf 53332287332377) (lf 3260741)) (node (lf 1237015) (lf 35737953542169) (lf 1859683) (lf 3342709)) (node (lf 14832378013) (lf 7047094345) (lf 202317388120144) (lf 128653330300956)) (node (lf 1044931881915957384) (lf 14027391120) (lf 3260675) (lf 128655746220096))) (node (node (lf 13624500363) (lf 92484965266054652776169490) (lf 1558296054712582170) (lf 3490135)) (node (lf 118209782145171) (lf 16980123835) (lf 16040927431) (lf 3383707)) (node (lf 319523) (lf 7181393995) (lf 134706483716307) (lf 1335392)) (node (lf 102816082649227) (lf 1089988771796639890) (lf 3375389) (lf 14630518874))) (node (node (lf 44533509398541) (lf 3825639445) (lf 53332555817037) (lf 3514795)) (node (lf 972861642219094152) (lf 1581121) (lf 1925227) (lf 9664462864)) (node (lf 1482925) (lf 5436448781) (lf 139104664576213) (lf 11677769774)) (node (lf 15906218155) (lf 65426915254355) (lf 3162407) (lf 16913309820)))) (node (node (node (lf 2617434119) (lf 35737416622125) (lf 122609976533143) (lf 3506491)) (node (lf 14161191059) (lf 11437512781245968695334) (lf 1135028616763703500) (lf 3441009)) (node (lf 120409073868939) (lf 5839069255) (lf 8389500973) (lf 10469269532)) (node (lf 7046766631) (lf 5436448785) (lf 208915598770268) (lf 12483035194))) (node (node (lf 900812294115631238) (lf 106114751783057) (lf 119311441764505) (lf 3342663)) (node (lf 5838675991) (lf 32439015923739) (lf 1089999767986790562) (lf 3277175)) (node (lf 19193348118) (lf 14564270279) (lf 202317119488048) (lf 11678277678)) (node (lf 58827831877675) (lf 63228026183699) (lf 3449251) (lf 14630469699))) (node (node (lf 112709673787531) (lf 133602945179827) (lf 122610379350171) (lf 3359067)) (node (lf 963870385950048390) (lf 16980074669) (lf 16040878247) (lf 3506559)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 134156727894226) (lf 15704809578)) (node (lf 6862972516324592599178) (lf 6241853525) (lf 3359007) (lf 133055537627226))) (node (node (lf 79724190736521) (lf 16443154611) (lf 68725718605901) (lf 3342691)) (node (lf 3959660571) (lf 175926222979120) (lf 58830516477995) (lf 138548129792016)) (node (lf 30239724216359) (lf 14832738507) (lf 9298262528114529304756) (lf 138550143057966)) (node (lf 1941677) (lf 65426915254295) (lf 3244331) (lf 1941677)))) (node (node (node (lf 9597689991) (lf 35737416622097) (lf 999917878962077846) (lf 3408193)) (node (lf 12013756563) (lf 12282380454) (lf 1135028616360984732) (lf 3539313)) (node (lf 1279038238836817932) (lf 13490512007) (lf 130307900154029) (lf 102265050841116)) (node (lf 7046897705) (lf 794705) (lf 139104597410012) (lf 133053390143546))) (node (node (lf 2885902347) (lf 797232803100295312) (lf 14564368537) (lf 3408207)) (node (lf 5838659591) (lf 1414162721943142426) (lf 958565) (lf 3219847)) (node (lf 88521223381137) (lf 15638077641) (lf 65428794531891) (lf 12483584058)) (node (lf 58827831861259) (lf 120410953392339) (lf 3383707) (lf 16912449603))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 122610245066907) (lf 3539291)) (node (lf 48932092846089) (lf 12953428125) (lf 127558517047462) (lf 10939924496)) (node (lf 434211) (lf 119860459298954) (lf 2007157) (lf 16912769148)) (node (lf 1417261) (lf 14564368595) (lf 3490079) (lf 15704342624))) (node (node (lf 6493974569610265067656) (lf 1499191) (lf 68725987057741) (lf 3342697)) (node (lf 3959644179) (lf 614467) (lf 1630361895557480490) (lf 100065759117336)) (node (lf 96218610196615) (lf 15906513101) (lf 1684411689229533238) (lf 117659958689846)) (node (lf 166029477404714) (lf 12618104419557713788950) (lf 3457327) (lf 166029477404714))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fde37782230ed9 0x1d923fcc4bd0a31 0x1b9a3fdc223045a 0x1b863fd86e10442) (w 0xc4a3fdc39f0711 0x1b3c2eb47fd867a 0x18723ffc61d0baf 0x16f431248018d9e)) (q (w 0xbdc2dd86228c4b 0x41c3cb48038bbe 0x201e25a84da900b 0x17ea21dc43b0625) (w 0x175c33348098d9e 0x1682406c13b1017 0x1b32407c5bf0d9a 0x20462d086670d9e))) (q (q (w 0x1b3c3084813895a 0x205640085fa8c23 0x1b3440bc6cf0d25 0x206e2de85e09033) (w 0x1ad4345481d8272 0x146618285190c5a 0xa92345c25d0541 0x1a4a40fc0c90312)) (q (w 0x88417b48219012 0x209636b85a09047 0x17842d085bd0db1 0x17fc34d85dc904f) (w 0x20ae05782a09053 0x4e2416c3a90959 0x6ec0ff482f820e 0x56c13080129063)))) (q (q (q (w 0x178c35e86049067 0xe2302c16304a2 0x12428348358042 0x136420f4837841e) (w 0x20a409c48398b4a 0x20f605a813a9077 0xae441fc6110c39 0x62c26e484185e6)) (q (w 0x211621e858a9087 0x4ea423c5690ab5 0x212e17a88498ffe 0x21363d982cd0f41) (w 0x213417182d90f1d 0x1b0c3628668909b 0x21463a38012909f 0x188c429c66f0cd9))) (q (q (w 0x190242bc4ab10ab 0x19bc32146418d36 0x182a42cc6010c87 0x202c25545b78b6e) (w 0x187a09ac1350c17 0x4a42dc6c30d8a 0x195a42ec10d0222 0x2186333885f8d9e)) (q (w 0x184a431c5bb0c2d 0x219e2ec88658d8a 0x1e52431c8630cb9 0x4a42ec73f10ba) (w 0x42c087874b8e96 0x1b02085c85d0226 0x1d7c009485d90be 0x1d0e3a1801290d3))))) (q (q (q (q (w 0x4a3a7c74f0025 0x16d4319473f8e7e 0x1682435c5ed060a 0x10dc21d46d38da6) (w 0x10ee0c5820a886f 0x17fa436c3c50831 0x188410085ff8b72 0x16fc2fd820090df)) (q (w 0x21c612182ba8bf7 0x21ce26284c70b3d 0x176c326c6bb0c99 0x192e367864a90eb) (w 0x1a7a43bc5b70bb5 0x1dea43cc5370b7a 0x4a43dc7a50afa 0x16f4301473b8e76))) (q (q (w 0x21fe0e3820e90fb 0xa9a440c57d0f19 0x123418948838316 0x221e3258666910b) (w 0x177a444c6c50d85 0x10f42c3488b8b76 0x223e0d38172911b 0x58c30786bf0bc9)) (q (w 0x224e11781729123 0x177c10085bb0c01 0x1f1c3a381728b77 0x225631483048e8f) (w 0x1d7e3f7875f02e5 0x16d60b185b50bd9 0x9be182826f0c66 0x224a2f6c5690b0d)))) (q (q (q (w 0x15b444747ef8466 0x55c2c3858b098e 0x224e42a82f4911f 0x225e3b681cf0e9d) (w 0x82a44cc3c70835 0x744283489b83a2 0x1e942bc87b0913b 0x22862b48558913f)) (q (w 0xbd2451c4b50a09 0x1b3c31e48a590de 0x1962454c667114f 0x19042ee48ab8d8a) (w 0xa7a457c38d115b 0x4ea458c15702b6 0x9cc14f48b3915e 0x22c40c587ef116b))) (q (q (w 0x62c29684e08fdf 0x22de0c582129163 0x168417a88010d99 0x22e6401813a9003) (w 0x4a448c8910565 0x9d405648bb8e6e 0x22f6247813284eb 0x22fe39480f90f9d)) (q (w 0x230626084c70aad 0x4ea461c1cf041d 0x1b5a462c2011052 0x177e2ef86d78cde) (w 0x1612463c8270275 0xa82464c4c3098e 0x1a62465c0c504b6 0x11e43e748cd8b72)))))) (q (q (q (q (q (w 0x141a467c7290fc6 0x1a02468c1ed03ee 0x6ec15e46818d9e 0x235610f82f691a7) (w 0x1a92437c86f05ed 0x1b3c35046a58d76 0x235e34086c08d43 0x2366179883f0575)) (q (w 0x178c46dc6bd0b4d 0x6f446ec163000a 0x1b1435148df836a 0x23860dd82028d47) (w 0x20560ff881505e9 0x169e2d485a70009 0x164a2d4c8890d29 0x7ac0ee48e38abe))) (q (q (w 0x184c36285fc91cb 0x239e41f82bc8c27 0x1b022dec5bd0c31 0x13428546198c22) (w 0x205c31e48e98096 0x1a642dc86208c7b 0x1a6624488848b73 0x58c32386bd0bc5)) (q (w 0x221608a8462902f 0x83a342c69b0d09 0xaea475c1ed03e2 0x6ec27e48ed849a) (w 0x1a0e362868289fb 0xae2477c3e3079d 0x20840ff48f18b7a 0x191e35e86469043)))) (q (q (q (w 0xce40d748f38c52 0x143c2cb48f58676 0x23e61e2846891ef 0xc4a47dc50f0a69) (w 0x157c2c148fd87ca 0x24060dd878e91ff 0x23fa174c27305d1 0x13942c5490389ca)) (q (w 0x241e0d5858a920b 0x180a484c5ff03fd 0x1bf4009460390f2 0x16fc36085968dfb) (w 0x1446d86288b7f 0x92c46e4879860a 0x59400948db848a 0x242e272858482cb))) (q (q (w 0x58a486c25d058d 0x7c417d486b90d6 0x244629487c8921f 0x1c92489c3e70b3d) (w 0xc8a48ac7c101fa 0x224c2544917866e 0x126c186849c9233 0x1276337869c8937)) (q (w 0x155a48dc3c50835 0x10e42c1491d87d2 0x14a445144ed89da 0x247e40584a89147) (w 0xddc2314921826e 0x9742ae492388d2 0x249e12a82a0924b 0x12a2494c6c50bb1))))) (q (q (q (q (w 0x22ac36848119022 0x24b62d0844b1257 0xd4443c492f88e2 0x219c15e43518696) (w 0x24ce0fb859e9263 0x118c230804d06c1 0xa6443b813a926b 0x112c2df865690ef)) (q (w 0xe2c45484a68b7f 0x13e249bc39f0caf 0xcec01c49398a1e 0x221c256433b8046) (w 0x4da49dc401110f 0x24a432c493d820e 0x41c227893d0cb3 0xd3c07c844e9253))) (q (q (w 0x4c0e38172927f 0x12b24a0c18d0302 0x251609c89439016 0x3dc09b49478742) (w 0xc4c1df835e9293 0x21400f80389297 0x11c4227401f8112 0x253e43084a8929b)) (q (w 0x177c09c4951889a 0x146c28145df8b42 0x127624e866c92a7 0xe22336c25d0ab1) (w 0x4ea4aac4ad1152 0x4da43ac3ff10ea 0xe7c29749579286 0x256e11d82fa92b3)))) (q (q (q (w 0x10042d086d70c9d 0x257633484a88daf 0x20424afc6d10b41 0x15ac2ab49618906) (w 0x259616c871a92c7 0x20424b3c1830549 0x1b14368496988e2 0x25ae2d086d18d86)) (q (w 0xe4c319c6330609 0x25be25a896292db 0x193a4b8c6670955 0x30436b464f8cde) (w 0x25ce0ea88328daf 0x25d6131800d03ad 0xafc4bbc5bd0db1 0x202c09b49798b42))) (q (q (w 0x19c431282f292f7 0x1836313860c92fb 0x25fe20c802d0835 0x1b462d086d10b25) (w 0x2606297849d094d 0xe7c3fd863d0a5d 0x2616211858a9307 0x14d2405c80b0271)) (q (w 0xe7c4c04987873e 0x6144b989749313 0x13ac26d84dd005e 0x1574285827702e6) (w 0x147c25a85290aae 0x1cdc4b7831306f2 0x2184255496f8ee2 0xe7c44383fc92eb))))))) (q (q (q (q (q (q (w 0x262e0608136910f 0x18a240cc8190b41 0x18a618286730d7a 0x16924c6c09d0541) (w 0x13ac2c5498f8a52 0xc4c28f81729323 0x161c4c9c3e30ada 0x75c28549959322)) (q (w 0xf341bc851f001a 0x13944c449978626 0x1a2a4c4c41109b6 0x12d41e68997013a) (w 0xf7c4ca49978a52 0x1da42be8761132e 0x1cdc22284711312 0x12d44b7850d0ee2))) (q (q (w 0x61426e49978a52 0x95c2ac499989d6 0x26640b9899b8ada 0xc4c2be851f0ec2) (w 0x1cdc1e283c30ed2 0x14a425a896f0ee2 0xc4c1ef85869333 0x26524cec51b0ad2)) (q (w 0x1db44cb89958846 0x26643b5899d0eee 0x25bc3b88737131e 0x1b0c362895c932f) (w 0x257623885910d87 0x2572316c62d0609 0x26743bb850d0abe 0x112a4aec77112de)))) (q (q (q (w 0x142c1a48999929e 0xf34186852703de 0x25742ac80a31312 0x14a425a83b10a1a) (w 0x1ddc2388445131e 0x26543b8896f133a 0x1db439b877112de 0x5cc139855892bb)) (q (w 0xc5426d84eb1326 0x14a425a83b1110e 0x265439b877112de 0x1da4189876d0a3e) (w 0x25743b583c50786 0x25bc3b88737132e 0x14bc2d48590910f 0x1374017832292bb))) (q (q (w 0x167a4c4c4db12df 0xd2428349938ad2 0x41c15f49958362 0x1b343678970932f) (w 0x1b3e23886cd8b42 0x25c62b682570ab5 0xc124cec107089d 0x79c28c46318c62)) (q (w 0x2bc2f0813a933f 0x22a425545e18c4e 0x1d8a4d0c38b1153 0x259608380f912ca) (w 0x1972479c8f30609 0x45c234465d8cde 0x25de4bb85a09347 0xd7a4bec97d0951))))) (q (q (q (q (w 0x26962828503009e 0x1dda4bbc9770575 0x269e23584710b3e 0xe324d4c3490a05) (w 0x24ac22649ab8c86 0x7b40eb492b8b42 0x228c2ae804f0582 0x221c25a85030e6e)) (q (w 0xc541c647378a52 0x26be15682f6935b 0x26c6150802b053d 0x20d24d9c8af0271) (w 0x25413a41a5834a 0x99e0ad826684eb 0x15da0c8c1570321 0x57425b4577898e))) (q (q (w 0x9960ad8264896f 0x7620ebc15903ad 0x5640ee41d982b2 0x76e0ac81da83bb) (w 0x1492131c15b04c5 0x13142934525898a 0x148e26285228a4f 0x1b8241ac4a111f1)) (q (w 0x56447248f985de 0x7060a881c091cb 0xd5a18dc2fd0635 0x5440e1435785fe) (w 0x139e25d84e68387 0x15922b3c4bf0acd 0x54c1284565897e 0x93e0a9824e84a3)))) (q (q (q (w 0xee21dec3010779 0xc041dd43b98602 0x5ee0a7817a8777 0x12c2259c1550965) (w 0x3244b344b182aa 0x18160a9860492cf 0x237a4a0c1591281 0xbfc1a848df82a2)) (q (w 0x1b5e2be86d686a3 0x122d8c5b10009 0x16ac00245b38b66 0x16b62d680048b57) (w 0x72002c5af0009 0x178c0b1401d8b82 0x17062f281628b5f 0x58a2f1c5e702c5))) (q (q (w 0x17ac0b145e58bd2 0x179e315830482c7 0x15fa182c62f0609 0x1acc2bf45e98d6e) (w 0x18ae35c857e8bd7 0x16822bfc6b10afd 0x1b542d0462f8db2 0x174636285d08b43)) (q (w 0x171a00ec6bb0039 0x19bc2e945c78d36 0x172631385c88ba7 0x19ca2eac6270ba9) (w 0x1af42f746278d7a 0x17d635e85f48bdf 0x17122bfc6bd0afd 0x1afc35445c58d7e)))))) (q (q (q (q (q (w 0x16ae35f85aa8cdf 0x179a2e0c6bf0b81 0x1ad42d645e78d7e 0x178e35a85e28b5b) (w 0x12316c6b50c59 0x1a442f240058d22 0xc1634883048bcb 0x18c22d8c6650b61)) (q (w 0x186c2f946318cca 0x182630d86088be7 0x4a2d9c61b0b65 0x574009415782ae) (w 0x5660ac801282bb 0x4a0adc15b0025 0x1d4c009416782ce 0x19963ad80128c37))) (q (q (w 0x4a339c7190025 0x1b7c00946918eae 0x2e00581728027 0x5ca007c00f02e5) (w 0xc0c25940118022 0x12c618184b082e7 0x12c20b9c4b902e5 0x130425b44b18972)) (q (w 0x1684320838e8967 0x1a6e455863e896f 0x56a354c81b1279 0x76a358c00f0016) (w 0x284359c2c703da 0x203c30e46b5801a 0x1ae640c85348d6f 0x4e235dc5b90a69)))) (q (q (q (w 0x5d415246bd8cb2 0x1b161f0891c8d7f 0x1b562ac83e30ab9 0xe3c36cc8ad0271) (w 0x1c660fb85248dbf 0x4ec05f80bb0b65 0x165c42e844e8ea7 0x21e23abc47901fa)) (q (w 0xbd23adc319062e 0x11e449f491d8b72 0x26de04e83cc936b 0xbd24dcc0a30799) (w 0x1adc17b46bb8d76 0x4400588ba9377 0xec42ad49bd801e 0xe2a4e0c243137f))) (q (q (w 0x270e1d186d98db2 0x1ae24e2c1b710d5 0x34445d46b98a1e 0xc8421049c7819e) (w 0x209444581369393 0x273644485949397 0x17624e7c3b706a1 0xd3c2df49cd939a)) (q (w 0x1adc17945bf8a1e 0x274632c844c8d6f 0x149a4e9c50d0a05 0x107a4eac50b03de) (w 0x143429749d7815e 0x9c0ab49d98b3e 0x2776121882a93b7 0x22ea4efc6310cf9))))) (q (q (q (q (w 0x278620d897f0132 0x118c04c804d1175 0x278e20d897f08c2 0x143c36849e5877e) (w 0xbec0f8823e93cf 0x206640c852e93d3 0x161a4f5c50f0a5d 0x1c642cf49ed8ae2)) (q (w 0x3cc23247198ae2 0x167a4f8c34913df 0xd2423049f38ae2 0x27de1d8841a93eb) (w 0x14da4fcc55f0b0d 0x11324fdc2f70b72 0x10824fec0f908f2 0x18d418d49ff8052))) (q (q (w 0x26f63b889bc9403 0x24b2479c8f30775 0xe1c253492d869e 0x22ac42983fd0896) (w 0x1b4c4af88250c9a 0xe7c1c54387876a 0x124c24a83129407 0x140c1a4844a8927)) (q (w 0x1cdc25a85290762 0x244e1f28912940b 0x217c503c965089d 0x1062504c4a70cce) (w 0xf42505c3150762 0x283620f8419013a 0x1522507c3b10899 0xc7426d4a118962)))) (q (q (q (w 0x201e29488069427 0x199c50ac8a70715 0x28661a78656942f 0x14a450dc4b50a05) (w 0x15bc1e08556943b 0x287e0c282a48adf 0x28861b583690711 0x288e1cc83170719)) (q (w 0x1dc418983c30e6d 0x18b43308486944b 0xf1c08888ba8cc3 0x289e250846108ca) (w 0x4e2514c2db001d 0xf142318a2b81e6 0x2722516c4a108d6 0xf1c45d4a2f81a2))) (q (q (w 0x6000831a9463 0x14bc29b8371133d 0xdc41b484f8933f 0x12841e289e29467) (w 0x19fe2da867e93c7 0x165251ac3591449 0xd0c20c4a378d86 0x28e639b831d100e)) (q (w 0x27d251dc1ed03ad 0xc5418e87fb0d32 0x119a51ec4a10832 0xe2a51fc11706ba) (w 0xc1c2934a418692 0x142c44381ef1487 0x291629484b51436 0x156218fc31f09c5)))))))) (q (q (q (q (q (q (q (w 0x63c18f4a478abe 0x14a425a825f1176 0x138c19c84dc863f 0xb1c16b81da8673) (w 0x292624184a883b7 0x12d450d83771349 0x2936190841e9497 0x293e23280a1079d)) (q (w 0x2946272831509b5 0x2942529c4e509b5 0x28842978a55895e 0xff2519c3951466) (w 0x28c35a43fd8762 0x295e1d8854a8d6b 0x119252cc34908c9 0x97414f4a5b86c2))) (q (q (w 0x291e2578a4694bb 0x12aa52fc9d1026d 0x122c1894a618906 0x17dc0e04a63891e) (w 0x277c2734a658bc6 0xcc423d847f13bf 0x14d425584ad033a 0x209446688530a5e)) (q (w 0x213c2cb4a678b42 0x29ae24184ab14d3 0x137426d802f0321 0x29b621184ac805f) (w 0x19a4537c88911ed 0x107a538c46b0956 0x161a539c31d0872 0x29de4088a758846)))) (q (q (q (w 0x11ac53cc39f0955 0xc4a53dc82510a6 0x284a53ec439086a 0x3445264a1389d2) (w 0x11ec21284a694ff 0x2a0e1cf8a409503 0x1dbc281850d14cd 0xfc42a34a858ece)) (q (w 0x12b425589cb0b1e 0x209442986d30d4a 0x1684466852f0af2 0x151a2c7c9050af2) (w 0x3cc23383b113f2 0x2a0c54284af0b1e 0x1b4c2d086a50c82 0x14a43bb876d073e))) (q (q (w 0x263c25087690af2 0x26222c7c7750ed6 0xc4a542c4db066e 0x12b2543c441087e) (w 0xe7c4094a8990a6 0x163c546c4231517 0x263c25087690af2 0x163e3b6876b0eea)) (q (w 0xdf61f2837d0ff9 0xaf23fec4e90b15 0xe7c3664a8f81ee 0x1da42bc8a7a9523) (w 0x1dd42c7898f0942 0x11822c7c76b0eda 0x24144cf4a4f949e 0x12ac25683d70852))))) (q (q (q (q (w 0x267e2c687670ede 0x214c4c784a10ed2 0x13bc2d08825119a 0x12844c74a93873e) (w 0x2a4c54ac5790ed2 0x2a545464a938eea 0x1dac3b687751526 0x1dbc533458f8b1e)) (q (w 0x28c420c4a938ece 0x260c189831506b6 0x162c1a484e509d2 0x12843b889e5144e) (w 0x6760ce89de9307 0x28c629785350662 0x12ac24189830e35 0x12842bd876114fe))) (q (q (w 0xe7c54985790ed2 0x14ba4c1c7750eee 0x19ac4668a93920a 0x118a4c1c39f1306) (w 0xd6c45d83c7021a 0x260a513c4a1144e 0x25524c1c7770a1e 0x108c18a840713ea)) (q (w 0x157c2c249f58942 0x1c6c2418591152b 0x27d426f818f144e 0x1d842978a7d09ca) (w 0x15ec46688890ed2 0x299c33586690af2 0x1d9c3b78771095a 0x143c1cf84230eee)))) (q (q (q (w 0x1dcc25987751306 0x163c3b6876b0eee 0x1d8c1fa89489307 0x26f41a482d70ff6) (w 0x19842b88573149e 0x14bc28685110b3e 0x1d9c3b784e509d6 0xf5c1cf876b0b1a)) (q (w 0x1dcc2c587690852 0xfd41c64a678eda 0xb5c3b18949152f 0x167c3308573137a) (w 0x1d9c3b7850d0a22 0x672288c3d70b1a 0x144429785351466 0x10a453385a31322))) (q (q (w 0x1a4c3b3876f0ed2 0x1a0c41286431116 0x12b425583d712be 0x203c3338983073e) (w 0x14463b6858f0ee6 0xb5c38d8a8f0ec5 0x151c4de84f305ce 0x14342cf855f0ae6)) (q (w 0x162c27284eb0a5e 0x1dc42888a3d0762 0x2094321880f0d26 0x257c43286d30d4a) (w 0x163c3b98983073e 0x14463b687750ed6 0x1184231835b13c1 0xe7c1c649e18942)))))) (q (q (q (q (q (w 0x52401c807e9467 0x28cc18a841f019a 0x1d8c07b881d0c8a 0xb840fa82d70dc2) (w 0x8542cf8573137a 0xe7c29785370a1a 0x169251ec71b0eda 0x2524057841f099e)) (q (w 0x45c34f87631036 0xd6c2328045147a 0x1c6c4f083c71176 0x13a42758313144e) (w 0x29fc4f2877109ca 0x1da43b0858b0942 0x1dd428885790af6 0x29b2288c76b1306))) (q (q (w 0x16044ec49e1873e 0x15cc2c249d989ca 0x1d8c07b881c93cb 0x1c6c4f289bd05ae) (w 0x137c0c78185144e 0x1d8453e89f513b2 0x23342bc857b0ed2 0x19c4333866b101e)) (q (w 0x14443b8839f13c2 0x1db43b587751306 0x29c2288c58f0966 0x260e3bb8773073e) (w 0x15e43b48a7d0ff9 0x260c34c848d14f6 0x1dd43b8858f0a22 0x254a288c76d0ed6)))) (q (q (q (w 0x26444de458f86b2 0x1b4c352854692a7 0x274e1a489d29307 0x23c1a883191465) (w 0x15e439a84b10a9a 0xd2c3188675076a 0x1a9422687670ede 0x1b4c49786430cba)) (q (w 0xe1c2148425104a 0x13bc3ba8579076a 0x1db4288877708e2 0xe1e269841c811f) (w 0x162c2c382a507c6 0x240c2974675819a 0x222433588cd0b22 0x14f42ca47358cd2))) (q (q (w 0x15d62ba8586925f 0x217c238892f0895 0x289e33488890cce 0x113405783b10839) (w 0xb444de4a3d826e 0x41c38d8763039a 0x140c2658a3d01f2 0x13ac51383490a0e)) (q (w 0x217c39a850d0b16 0x12ac33886671036 0xe7c36785a308e2 0x289e3ba87770a22) (w 0x1da2533c27b0aed 0x1db44c7808f144e 0xe7c277899e811f 0x15e440786670d26))))) (q (q (q (q (w 0x267e047876d0eea 0xb9c2c3857312a5 0x2a4a4a9c4730e36 0x132c2c54a278a1a) (w 0x28f422783490a06 0x19c440d852912ca 0x2334513866710be 0x1da44a984ab0cd6)) (q (w 0x1db41cf8511133e 0x247429b408f811e 0x143c39a84aa92a7 0x1dcc513c39f133f) (w 0x1ddc2888a3d88e2 0x26f2536c08f0eda 0x280a538c2e505ce 0x29c438d4a7b869e))) (q (q (w 0x2a4e2758a7188e6 0x2a6634988a71405 0xe7c5498975140d 0x14440478773069e) (w 0x23e2c58a6d0eda 0x20421d9c3b3139d 0x11c404789cf8846 0x2bc09b4a078a22)) (q (w 0x2a4e26682a494db 0x195e21184710cad 0x2a6e1a7898f0ee5 0xa840c282531379) (w 0x7540e689c7054a 0x141c2868596938f 0x14a40838763138e 0x1d8c497844c8ec7)))) (q (q (q (w 0x195c1a4834f0ee6 0x199c334885f1112 0x1da43b0839f094e 0x11c450385790af6) (w 0x23c21187750a22 0x1d8e544869c8caf 0x29c449b492f8a5e 0xec422849c789d6)) (q (w 0xc54057885f0842 0x12b44aa89570cce 0x108c2888965073e 0x15e43b486570eee) (w 0x281e3b6808f0eea 0x23344ec846b1411 0x108c1cf84ad0cd6 0x11cc173871a9413))) (q (q (w 0x12a4430844e9513 0x6144de89651512 0x102c50489e509c2 0x108c2888a070b46) (w 0x1d843b686570eee 0x1dd42bc87690af6 0x144454d8965811e 0x61446889bc940f)) (q (w 0x103454989e509c2 0x146c2818a070816 0xd241a787730a52 0x1da43b08a7d12ca) (w 0x1dd43b885790af6 0x195c3bb808f0a22 0x2a3404745118eda 0x195e0168916811f))))))) (q (q (q (q (q (q (w 0x23a4b2c40b09b5 0x2812047c76d0a22 0x2872288c887129e 0x101c39b4a0786b2) (w 0x12d42948337150a 0xe7c4ba4407900e 0x13a44438a050e6f 0x161a502c77708e2)) (q (w 0x28140474a098ada 0x2a264c8802e940b 0xc541a488a90ff5 0x28141cf8807148a) (w 0x22a63bb808f08e2 0x28162748a351489 0x28d61e284a11471 0xc7c51cc3cb0ab9))) (q (q (w 0x63c522835d1176 0x12d429484dd1312 0x28d43b4857d0ec2 0x1db4454876b140a) (w 0x269c288431f811e 0x101c2118343110e 0x292c4c945118ad2 0x160c29484e9110e)) (q (w 0x15a43b684450a22 0x22a634c89928a23 0x201a4d3c771110e 0x160a19bc3370686) (w 0x269c19b8a3589d2 0xc7c2b485110ed6 0xe7c50c431f811e 0x1dcc3b6877708e2)))) (q (q (q (w 0x1612288c423063e 0x108c3b9834f138e 0x1db4288808f0ad2 0x28f43bb4511863e) (w 0x1db404785110bda 0x29a42534511863e 0x4da4d3c39f0a1e 0xde423049c7816a)) (q (w 0x12344c94a198702 0x1ddc21189a6947b 0x269e3b6831f0ee6 0x264c1cf850d1301) (w 0x1dc427283430d32 0x15a44c0c5850846 0x14443b5876d134e 0x2bc21049a7811e))) (q (q (w 0x3cc21189f512ae 0xf141cf84a108c6 0x18a6314817293eb 0x324522c18f0549) (w 0x24ba549c8bb14d3 0x2a6e1cf842309ca 0xc7c3b9850f0eda 0x4345498442953b)) (q (w 0x24d423183070222 0xd842334a938ad6 0x354183800d021a 0x4440994a9f8886) (w 0x39418988bb00be 0x2a7c22080c501c6 0xa7c0c2818f137a 0x168c54285510542))))) (q (q (q (q (w 0x25c42c2856b1526 0x1da42be87610ee2 0x11ac241871b13ea 0xc7c288876b134e) (w 0x38e54e876d011e 0xd6c189844101a9 0x63c45d811108ca 0x2a142d182a1053e)) (q (w 0xf2c2c2854f0aa6 0x1d843b880e307be 0x1c6c4fa87690afa 0x1dac4d3846b0906) (w 0x2a743b6808f0a22 0x286453e40e38eee 0x2762288c3c50942 0x1614211839f0ec6))) (q (q (w 0x11ac07185690e37 0x38e047876d134e 0x22243b8c8e30b0d 0x1394287852f0d2a) (w 0x1dcc3bb858b073e 0x23c18f80e30bda 0x25a43b640e38eda 0x23a18fc42301c6)) (q (w 0x28b44084407880e 0x38c3b688251116 0x23c18f876b0846 0x221c5038a249177) (w 0xe7c4f548878ed6 0x1dcc4078693134f 0x1db42728343110e 0xc7e047831f01c6)))) (q (q (q (w 0x221e2b682590ab5 0x67218fc31f080d 0x2a0429a847f1446 0xe7c28789a71022) (w 0x190c40786930cce 0xc7c3b9819d904a 0x1dbc3bb88bb0ed2 0x108c071876d0ece)) (q (w 0x13ac5388810863f 0xc7c21180e30eda 0x23c18f85690b0a 0x29f42888a3c880f) (w 0x15a44c0876c8a23 0x101c3b5808f063e 0x101c235871a880f 0x23c18f85690eda))) (q (q (w 0x11c40718a90863f 0x1db2203c7770eda 0x38c407866714f2 0x22ee18a88068e37) (w 0x1db44d38a050ee5 0x38c40786930eee 0x139404784070ed6 0x22ee45d838c9303)) (q (w 0x1dcc2878a310339 0x1d9c3b7839f1176 0x2094321880f0d26 0x1ddc23f847b01c6) (w 0x11ac4f187690eda 0x23c203876b0e36 0x1262071c981063e 0x38a0cec99305b2)))))) (q (q (q (q (q (w 0x23e047831f0bda 0x38e2ab89b90ab1 0xc7e25a85291425 0x159a203c00701a5) (w 0x151e2a3854d04da 0xc4a38cc7190625 0x1d4a38dc69913e6 0x14d23b7c13901ea)) (q (w 0x298c2324773893a 0x89c11585b48eef 0x2606060813a9177 0x26e631886ad0ac9) (w 0x138247ec37711f9 0xf044b149bd89ca 0xf2c08a84688783 0x278e139826293b3))) (q (q (w 0xf42127c607049d 0x157c2a5460787be 0x27d60d1819093e7 0x14da502c4eb0b09) (w 0xea44168a07893a 0x2dc1da88749433 0x218c15e4a238af2 0x2896121829e90c7)) (q (w 0x24a2516c5730b0d 0xf9c2bb4929816a 0x20b251ec5851463 0x16123b9c3a90ee6) (w 0x6c427d4a7184f6 0x27e64fc85949527 0x2a76015809d02ad 0x7941b783d904dd)))) (q (q (q (w 0x79609181210332 0x2462137c48312f9 0x19c4255436f8906 0x11c442b82f487b3) (w 0x2a7e25a850a92fb 0x1e022dcc5b911f5 0x40c2d94aa1869e 0x9c42ca4aa381fe)) (q (w 0x86c2d74aa585e6 0xabc1794aa7842e 0x85c10d81629553 0x44007873a9557) (w 0x81c4fa4aad8f0e 0x11cc4a84207804e 0x2ab60058aac93eb 0x2abe1f383df0aad))) (q (q (w 0x2aba558c0630421 0x23941094ab3896a 0x28423048e58422 0x213c2c94ab588ca) (w 0x60426e4ab7895a 0x26de1ef89b69573 0x142c282837906bd 0x2ab63c38aac9577)) (q (w 0x20404281a90675 0xb7c16d8aac8677 0x6b41a3801e957b 0x120c38e43478112) (w 0x286c25a89d4957f 0x1cec4198a3893ab 0x2b062b685589437 0x6041054ac384b2))))) (q (q (q (q (w 0xb2c1648aac958b 0x2b2607c8138958f 0x2b2e156843d0e15 0x1866469861911ed) (w 0x21f4566c1750401 0x106454e841e959f 0x2b4e301820095a3 0x208647d81bb1041)) (q (w 0x2b5618983e508c5 0xbb2473c8e705e9 0x56a56bc1f104e6 0x9dc1314ad98136) (w 0x164a56dc55d0aae 0xf142ae4add8a26 0x155c13b855c95bf 0x98c2ae4ae1878a))) (q (q (w 0x2b52570c3c515c2 0x16e417a4ad59246 0x62c15245b9845a 0x5640ab821295c7) (w 0x138c0d3819095cb 0x2b2c3c1419189b6 0x2b9e19084e29597 0x2ba616382c904c9)) (q (w 0xc4a575c6130571 0x120c30c4aed863a 0x2bc611186e495df 0x2bce2af84230b05) (w 0x26ba57ac24d052d 0x12e446e49af8442 0x166c53348dd8606 0x2be60fb852695ef)))) (q (q (q (w 0x138a575caeb0405 0x2b5257dc0270052 0x2b56210841b063a 0x119257ec4e50a61) (w 0x2bfe4d183cf07c2 0xae4512c1751449 0x2c0643e85bd03fa 0x1f52581c2450571)) (q (w 0x15a43364b058a0e 0x14241608262960f 0x146c2cf837704e6 0x116416085089613) (w 0xd0c2c244598b3e 0x155c0518b090626 0x142655785690ab2 0x131413184590339))) (q (q (w 0x2c24557850902e2 0x15a42ac85570146 0x142a0cec5690b0e 0x14da22cc50506f2) (w 0xe7c49745098746 0xe7c50b84ac925f 0x1c48b8190942f 0x3dc3944b0983ae)) (q (w 0x1f0a585c92f0f2e 0x2c36272892f0dae 0x2c34587c92f0f05 0x56c0c684e3062a) (w 0x1ac412c8b0903a6 0x143428f84e509d6 0x27542858a85098a 0x1014071845d143a))))))))) (q (q (q (q (q (q (q (q (w 0x28c0ce898f0a52 0x2abc21185590aae 0x275605a88b88a3f 0x2c263c0857d0f81) (w 0x141228fc51f0b0d 0x18ba57cc45915f2 0x8dc3d848f191e2 0x2c3324b0d8dea)) (q (w 0x2a588c7eb001e 0x1ac2589c233045e 0x1cfa58ac233045e 0x1cfe3cd800f0016) (w 0x82a58bc69b0715 0x3c005815902ae 0x82c02289da9633 0x4439f49db841e))) (q (q (w 0x2c660088b188e7f 0x116e22d83e107a1 0x2c00780110e85 0x3241534b1b8f5a) (w 0x7b41634b1d8312 0x2c8619c8322963f 0x1372591c4b509c5 0x7244724b25896a)) (q (w 0x11cc3994b278426 0x11cc38f4b2988e2 0x19dc0b94b2b8f2e 0xd3c1c44b2d8b6a) (w 0x2cc61a7838a965f 0x2cce234892306c1 0x138259ac189054d 0x120c3ec4b378a52)))) (q (q (q (w 0x26fa59ccb290e4e 0x2ce446749bf8abe 0x5fe0bf8ab0919f 0x2cee012802b0421) (w 0xa9414f8ad90b46 0xd740888464967b 0xeb418383ae967f 0x84402381dc875b)) (q (w 0x2d061a7844e875f 0x20625a1c11308c5 0x12342cf48198a1e 0x2d1e0dd84fa968b) (w 0x8025a4c4eb09b9 0x13408d4b4b90b2 0x154c0518266969b 0xd3c3f94b4f84ee))) (q (q (w 0x2d4e13b829e96a3 0x2d563ef842b0e21 0x2d5e389842b0fc1 0x99a023c0470415) (w 0x2d66152829f0136 0x20da5adc52b0b49 0x11c108483783a6 0x13040c08b18808f)) (q (w 0x130c221858296bb 0x2d7e18584c70622 0x277a5b0c52d0b49 0x2d8e25d82fd062e) (w 0x17bc2f3800302f5 0x65c27386790cf6 0x8ec55640038976 0x2a40784b658472))))) (q (q (q (q (w 0x26de20489b696cf 0x116a57bc3e915ed 0x1284436445b8142 0x2276295889c90db) (w 0x2b12358c0110d61 0x34459a4ac58a5a 0x23760aa88dc966b 0x23ca41bc52b106d)) (q (w 0x12fc4dc48f38602 0x10d621a86749373 0x19e033800700d1 0x203a034c5291495) (w 0x1e6c39f46758af2 0x27fe01289fe8e7f 0x118a525c52d116d 0x12d44b74b6988d6))) (q (q (w 0xe8437b496f900e 0x2db61d086dc96d7 0x82c02381ef03b9 0x1d5e1a7875696df) (w 0xc3c4d2c4c51349 0x1f0c53587cc96e3 0x9cc1504b738e4a 0x2dde007815696eb)) (q (w 0x1414281804f03ad 0x296052886a83af 0x1bba33fc67f09cd 0x9dc1504b798746) (w 0x62c14f4b7b8b0a 0x149a5bfc25716fb 0x2b925c0c50508b2 0x2c4c0078b838022)))) (q (q (q (w 0x138a589c22f0466 0xd3c2284b219642 0x2e1e1a784fe970b 0x2c625c4c0990231) (w 0xa825c5c2cb0592 0x12842d24b8d819a 0x3c008815c971f 0x1ac25c8c4c10016)) (q (w 0x440ab4b9384a6 0x2e5e1f18576972b 0x1e225ccc3a30de9 0x2e6e286850f113a) (w 0x25fa5cec3c50aad 0x2cc2d94b9f878a 0x2e8e08984649743 0x29be334848314dd))) (q (q (w 0x23ea5d2c8cd0a6d 0x2e4a2d4c8f70b52 0x2ea61638ba785aa 0xd245d5c5290a0d) (w 0x2ebe5c989b0975b 0x97452e802b0541 0x2ece5c982a09763 0x3ba5dac02b0306)) (q (w 0x941524bb78192 0xcf42c54bb9804e 0x94c2bb433d867e 0x114475433f84ba) (w 0x6241094bbb858e 0x2ef60f880468313 0x2da25dfc0cf0541 0x6145c94b698762)))))) (q (q (q (q (q (w 0x23ea5e0c2a1054a 0x6145904bc38d26 0x11344df8594978b 0x28f651e858a937f) (w 0x28f25e3c11513b5 0x93414c4bc989d6 0x2f2e25083228533 0x1c3c00780110df9)) (q (w 0x4ea37ec70f0016 0x1a8c4af470f87f6 0x2c3484bcd8a96 0x2f3e3f38011001e) (w 0x5625e8c17d0549 0xa7a5e9c0110016 0x3240a34bd584aa 0x3dc3934147854a))) (q (q (w 0x2f6609c882f17af 0x161254ac4e51529 0xd3c3e74bdb8ad2 0x2f5e0838bd697bb) (w 0x2f7e06080b50e0d 0x2f863bc81bb0f11 0x19cc3a784730e95 0x2f8e00780110016)) (q (w 0x3c008800b0e9d 0x9c0ee820e97cb 0x2dc3c941dd800e 0x2dc3bf4be78e02) (w 0x1e225efcbdf0dfe 0x20a44174be99662 0x1f745f24beb83fe 0x2c460088b1097cb)))) (q (q (q (w 0x21660ff88590715 0x2b5625083c515a9 0xbd25f6c80d14f1 0xab41794bef8442) (w 0x234125829a97e3 0xaec01f81c08537 0xe0c29341c18572 0x65e0cb84e68707)) (q (w 0x12fc0ca827102c5 0x2fce11081fe832b 0x1f0a5fac24d11e1 0x1aba5fbc4a10182) (w 0x9b412885650c12 0x15ec2be87ca84a3 0x12a42af8a7484db 0x3dc4bb46098b2a))) (q (q (w 0x131c261858297f3 0x2fee2878b46898f 0x21404081a90479 0x2ffe12e855a97fb) (w 0x113a600c3a30d71 0x6ec5f5486390c6 0x301623d86309807 0x1aba5d7c967175d)) (q (w 0x8d43a34c079176 0x9c44dc4c098462 0x164c179847f08f6 0x18ca605c50f11ee) (w 0x1592606c47f08f6 0x11ec603c271180e 0x214c44484ab0b26 0x1a56297869d0d2a))))) (q (q (q (q (w 0x301234ec35d0a15 0x14e45ac4c0588fe 0x304645d8676981f 0x11ec29d83a70c51) (w 0x23dc2c988fb08fe 0x187c3108889119a 0xcc42564c1385ea 0x304a1d3c3a70a5e)) (q (w 0x78c3fc4c138a1e 0x78e29b8531074a 0x2c8260ac17d0e8d 0x2eea60bc4e3005a) (w 0xe7c47d4bbb839e 0x306617a8621119a 0x146260dc4b504d9 0x2bec191451986e2))) (q (q (w 0x230a191c33909c6 0x1a1427d48c380c2 0x16cc31b831a983b 0x25644e98a028c6f) (w 0x205e40b83b8983f 0x23dc610c4830e49 0x27c427f4c23859a 0x27c63088681057a)) (q (w 0x1562612c1030b4d 0x2d22613c7c9096a 0x14ac25a8b498302 0x15b4615c7471853) (w 0x309e3e481c9184e 0x309c3e5826d17e9 0x16825fac1b10efe 0x302a60ec50f183a)))) (q (q (q (w 0x214c34986c1074e 0x1a2434386810c4a 0x6c43da850f09f6 0x1e942ac84af0f86) (w 0x302e29c879317ea 0x1e4c5fa855f13cd 0x30441784c279816 0x2c0c27d828502e6)) (q (w 0x18942de86810572 0x143c2c986cb0d82 0x1f14605855f184e 0x6c43d2877f0e8a) (w 0x2fd629c879317ea 0x1e4c605c1b111e1 0x2fd43e5826d049a 0x1b425fac7930efe))) (q (q (w 0x12d4286851f0abe 0x1ff2368c7c91146 0x116436a8313066e 0x1dfc3e386d11836) (w 0x1e92368c7c90a56 0x30463bf826d0d6e 0x7842f185f70381 0x18bc47885bd1002)) (q (w 0xaa42f1c7450f8a 0x9b43d28c110556 0x1b443bf87cb049a 0x2bcc25645f783f2) (w 0xe7c2c986d189ca 0x214c579c50f134e 0x18843118889119a 0x1f0c1798c278c3e))))))) (q (q (q (q (q (q (w 0x161454d8586985b 0x89c33f89589537 0x233442982f5074e 0x1b2c36386c90c4a) (w 0x143c54d855f0b26 0xaac3a287c50f86 0x1e943bf8c2d0552 0x19241dc45f78bee)) (q (w 0x15242a685e50ac2 0x1a8c0db80ff020e 0x1b264af88f112ee 0x3fc46e80bd118d) (w 0x25dc36481bf036e 0x9343a287c511e2 0x1e4c5fa85f6837f 0x1f0408389768bef))) (q (q (w 0x237611685088d93 0xf362ae86d50799 0x120c36ac3a10d99 0x26e25fac7251537) (w 0x9141b383d3065a 0x11342ca84ab0952 0x222433382bb129a 0x17642eb88651156)) (q (w 0x22ac4df4c2d88e2 0xb7c3a349bf9112 0x8bc16d8746985f 0x50417d4c318466) (w 0x30d60a182fa9867 0xebc5624c378dd6 0x1d1c61481811873 0x30ee2d182db05be)))) (q (q (q (w 0x1e4c07b87251862 0x199c53c4c3d8bee 0x120c620c5d7187f 0x30c439281391887) (w 0xcb41ee89b8988b 0x12ac090859506da 0x1c9424184a90b2e 0x199c15d82451876)) (q (w 0x175c2e888651112 0x30f462281390bb2 0x1dfc3da8b610f86 0x30ee3c985f70a72) (w 0x30ca61ec27b05d5 0x20f43834c459862 0x3dc40d8725188a 0x93413689770c5e))) (q (q (w 0x311e3c9877f0f96 0x311a617c2db185d 0x4f22fbc5f71876 0x30ee15e886790ce) (w 0x1f0a623c4830d99 0x228c3e44a9b9536 0x2f42d34c498a1a 0x40c2d788c71897)) (q (w 0x6640f082a901fe 0x200447886b712ee 0x14d40d88c48989b 0x233442982b915e6) (w 0x188431186111112 0xe7c17a861d0c3e 0x306c541850a9893 0xae457981b10f92))))) (q (q (q (q (w 0x229c44488cd10a6 0x187c31086230c22 0x2bcc0e04c4f8c3a 0x219444488cd0cce) (w 0x7e42ec85dd0bae 0xa2c2d785f50276 0x8ac62782f30552 0x1ed46268c49044e)) (q (w 0x90c3bf87450f8a 0x187414582f28383 0x14b40e045f5927a 0x7063d287930bee) (w 0x185c308888b0be9 0x1f0436481070576 0x7060e087c28beb 0xaac15481bf0bc5))) (q (q (w 0x7043e5826d1822 0x17dc12181f90efe 0x4e20dfc7930f4a 0x3dc15d86171116) (w 0x6c45628c2e8383 0x20f42ec88650572 0x3114383877f1862 0x90c0df81c10e4a)) (q (w 0x4d20dfc7930bee 0x1d1a2f1c10708e2 0x2f6a2fbc2e505ce 0x1f342fb8af38356) (w 0x264c3e64c11837e 0x146c5b74c2f837e 0x161c5ed8a87034e 0x1f1c61785990a5a)))) (q (q (q (w 0x30440df87cd0bee 0xf4c1b388f29823 0x11344ce84a90956 0x2074125865f0ce2) (w 0xc943e181070bea 0x11ac24884930f82 0x1e4c3e387c51822 0x14e40df87cd0efe)) (q (w 0x175c09c43258f4a 0xbd407b83678c3a 0xc9439287a50beb 0x24fa479c2150f26) (w 0x13345b74c118cb2 0x167c4508bdb096a 0x2dbe0df87cd0a5a 0x30be0df85690f99))) (q (q (w 0x2dbc2358c410271 0x1c9407b87c3185e 0xc9619288f30f26 0x271a479c4530ab5) (w 0xbca4e3c61d0bae 0x2f7c3d28b6f9092 0x1dfc3d28707055a 0x1ffc1794325864a)) (q (w 0x30c62758bda985f 0x3cc08384650f81 0x9b440087a4988b 0x159a624c2150efe) (w 0x6c4562456787aa 0x9b44af88650572 0x31242fb87cb049a 0x1e4c3bf81bf0f9a)))))) (q (q (q (q (q (w 0x2fe2626c3251893 0x1dfc3e5824d04da 0xc94626872517f3 0x30c42fb4c4d8f26) (w 0x17de0df87cd1892 0x2fe44c981f705d1 0x31343e685f70e4a 0x1f2a174c793037e)) (q (w 0x1e4c121824d064a 0x21245f843258efe 0x21262af8a568bef 0x185c52bc88b105d) (w 0x1f0430bc1070576 0x3dc09c4bf98922 0x2fe40e087249893 0xd9e083836697f3))) (q (q (w 0x1e4c1928bf905d1 0xaea174c1bf0f9a 0xd5a192c2f3050a 0x3dc2ef40018002) (w 0x30c41364bf98f26 0xb8c3a3872517f2 0x1f343bf82dd05c2 0x1d1a0dfc2e9037e)) (q (w 0x304c5fd42e985c2 0xa3c15c4bf98442 0x6c440a4c1383fa 0x164c28688a3189b) (w 0x1f2460d851f0abe 0x9b4340888917f2 0xbd4400861d0c3e 0x1f143da87c30442)))) (q (q (q (w 0x1f343d287690efe 0x147c28688e297f3 0x2fe43c948e39146 0xa6c4bb4bf9837e) (w 0xa6e317860d0496 0x304e40486111825 0x1522471c4b511c5 0x19dc0b184b10ac6)) (q (w 0x5dc04685b30b62 0x93457a829902f2 0x313e143813a8533 0x92e07f824b12f1) (w 0x5dc2d382190b5d 0x40c0ff820302f2 0x31463a287c50f6a 0x25e4101828d0279))) (q (q (w 0x92c0df876918a2 0x2c0c43e88251116 0x1e4c3bf862f0b7a 0xae4148813a8497) (w 0x17f430088651116 0x1d1c16f8724851b 0x137461d84eb01ee 0xa3410181750526)) (q (w 0x147c2b685291836 0x6fc3b487931836 0x31463bf824b17f2 0x291e5a38a470b25) (w 0x19dc342817317f5 0x30ec15c8aa30c2a 0x80c0bc8293051e 0x1f343a287b5051a))))) (q (q (q (q (w 0x1da462887c90a72 0x1dfc1258793037e 0xa3654289908497 0x238a612c0ff1849) (w 0x1b040dd87c90362 0x1e4c12587cd101e 0x2a22471c1bf0ed2 0x116418984e9066e)) (q (w 0x306c28f85290ad6 0x6c40dd87c911c6 0x1dfc3c987c70496 0x30ca125c1bf0ed2) (w 0x1c9443e8201042a 0x18bc2de88ed01ee 0x19dc0ca8a1091c7 0x5e414c8aa30b62))) (q (q (w 0x3fc41e870711c6 0x1834412888b11da 0x1b4c352862f0b7a 0x23c40dd81b30372) (w 0x1ed43e28745049a 0x1dfc12587cb04da 0x1e4c3e681bf0ed2 0x2e4625424b97f2)) (q (w 0xa4c2ff82028533 0x238e15e8c3b0c2a 0x6e40bc817711b5 0x88c2d448db8366) (w 0x2846238859491db 0x90c544c1bb11e1 0x2fe60ce88a10f92 0x7f2619c1fb05e1)))) (q (q (q (w 0x1f240dd81fd8442 0x18bc43e8bf9096a 0x304c30e82f097f3 0x304e3e481bb0442) (w 0x90c14288a11836 0x1dfc60d819c9877 0x18542ff81fc9897 0x312c3e481bb0572)) (q (w 0x7f63bf8bf91876 0x2a1c3e4851b1145 0x17b43838a890362 0x219415682810572) (w 0x1dfc3e3895f0d6e 0x6fc3b4824b03fa 0xa2460942818f26 0x1e4c0fe82811896))) (q (q (w 0x92c0df87690efe 0x15242b3854c83fb 0x189c35784b10503 0xaac15485af0b6a) (w 0x12c461982968963 0x189430682b90366 0x257c31788650d46 0x1f2c136824d1512)) (q (w 0x1e4c3a287c503fa 0x16340df87690efe 0x12d40ce41fd8496 0x7f60fe87a4833b) (w 0x80214bc2dd05d1 0x51404342e9842a 0x15a450282968963 0x205a0fec24b03fa)))))))) (q (q (q (q (q (q (q (w 0x15242a6827107aa 0x1114541850b095e 0xa6c100821d0d92 0x190c3a287c515ea) (w 0x183443e86a3104a 0x6c454487c90c5e 0x257c43282b90366 0x242c0f1429b849a)) (q (w 0x157c04885b10d1a 0x1ed425785490a9a 0x2bf2048c58d0e8a 0x24428284dd0a1a) (w 0xa6c0ba817903f6 0xae429481b10372 0x219435186930f92 0x257c4078a8912ee))) (q (q (w 0x7f43e5826d049a 0x6fc3b4877f0f26 0x98a048c7c30496 0x87c43741b98146) (w 0x2cdc25984de837f 0x7ee41481fe83c7 0x7f62388107137d 0x7f214dc4b51641)) (q (w 0x25622b3c10710e2 0x233442985930da2 0x187c31086231112 0x214c53c460d873e) (w 0x141a364c6230c4f 0x223c59e46d19506 0x168c41b86d10392 0x21be18285e8902f)))) (q (q (q (w 0x205c10a85370662 0x1834256850d0846 0x9fc3e287b5073e 0x233430e88a70a72) (w 0x11fc31188530c42 0x1f2240bc6c908f6 0xbcc40bc817184e 0x1f0c04887cd0d6e)) (q (w 0x205c4074af596c2 0x10ca40bc0910c3a 0x2cf257ec5e70ca6 0x1a5428688370316) (w 0x12b4211858b09ca 0x24429c87450f8a 0x205c17a821515ea 0x1f0c1cf87cd16c2))) (q (q (w 0x2cf40e48c1497f3 0x304e2d188370da2 0x14344ac8a950b25 0x229c46688891826) (w 0x2fe4333866b0cd2 0x2d8440b82f5042a 0x2445bf87c30f9a 0x108c2af8ab6952b)) (q (w 0x1a54272858b0b0a 0xe7c54a87c90a1e 0x2d8457a881705ea 0x14e43e687450f8a) (w 0x88460c46958f86 0x29e42358c44902f 0x229c42981391506 0xbd430e86230bae))))) (q (q (q (q (w 0x1f0c34a87690442 0x2b341524a958f26 0x212c30e80af1012 0x14343684ab785ea) (w 0x18340d887c9114e 0xbd440a88210c3a 0x2a542d18221073e 0x1f343e186950ed2)) (q (w 0x6ec15c460d8f26 0x1b46057884a8d2b 0x214254ac09115c6 0x2d640238bd51676) (w 0x2a5410a818b15c6 0x183604887690c1a 0xa7c0238b3b15b1 0x24254ac18b15c6))) (q (q (w 0x1e943068221156e 0x1da440b89108c1b 0x1f343e1860d0a5a 0x11c59e460d8f4a) (w 0xddc41b835e9223 0x141c4c981f108aa 0x2dfc615851d0392 0x9cc5ac435f8b4a)) (q (w 0x2440c58b7d06be 0x1156211890486bf 0x108c2728a190dd5 0x2dfc2f68bdb1812) (w 0x12cc60b4837842a 0x62c5718a95106e 0x1f0c048876906be 0x2654227435f8c1a)))) (q (q (q (w 0x1874308885f057a 0x124c3e0891505ea 0x20de23587c70d32 0x205248ac0af01dd) (w 0xe7c25649958376 0x27864f0899095eb 0x188c42981f9047a 0x1f0c1af822105ea)) (q (w 0xd4375423d8f4a 0x244c47a882d0886 0x264427081af0846 0x23d63e184eb030a) (w 0x15cc27488370b3d 0x8f447a874713ca 0x88417a862310a6 0x1e4c3d2860d06be))) (q (q (w 0x242c298423d8122 0x233411e850d0b32 0x183411082f50c42 0x1e4a11ec7a506be) (w 0x234241bc72501ee 0x1874453823d1506 0x1e9411087c305ea 0x108c4c8423d86be)) (q (w 0x242e1cf853691eb 0x1f24489c2211329 0x14344974a838f26 0x2a16542858a9677) (w 0x1e941af823d1505 0x13a4220858a847b 0x2a0e296823c86bf 0x1e4c54189130ed1)))))) (q (q (q (q (q (w 0x1e9411e85290f92 0x2a0e4828536847b 0x141a59ec2211001 0xd3c27e4a419482) (w 0x2f560be8b5889fb 0xa925fcc57316b1 0x4ec0ba8c09815e 0x20c430982bc9827)) (q (w 0x203425646138376 0x305e31282f4982b 0xbb260cc0610e75 0x422613c2c703da) (w 0x80a084c5ad0b9a 0x6c42d6c13b1052 0xa841638175015e 0x202c25445cd853e))) (q (q (w 0x20a60c2829e9017 0x30ae16882d517ca 0x29da619c5cd112d 0x1b8a53bc5950abe) (w 0x8b43714c3b8752 0x203c30e82f51302 0x17644448608988b 0x3112304c5d70cce)) (q (w 0x25ac53b4827904e 0x311610f884a94ef 0x231a413c13f104d 0xff42334c4b8182) (w 0x255433383490c96 0xfe44bd43fd895a 0x297a325c9510952 0xfbe32583ef07ee)))) (q (q (q (w 0x206c453870f0719 0x22ca325c6710cce 0x192c25683f707e6 0x25462be8c3b1167) (w 0x1d2a413c13f104e 0x272a52fc8cb14d2 0x199c22684a907e2 0x11c42ec85d71156)) (q (w 0x314e571808e98a3 0x297e0798c5114bd 0x31462bc8a690cc9 0x9746288a5f1455) (w 0x31444e54a5f9196 0x32454e815d124a 0x297c150829f015e 0x232c079810f0226))) (q (q (w 0xa940d38ba694bf 0x23242c3858501ca 0x259c16a800a974f 0x82c47c884a98ab) (w 0x69c0d582a5015e 0x162c16a82c11726 0x9741298ba71462 0x56247cc8c9027e)) (q (w 0x3242c581a7001e 0xa7c16882d501ca 0x297c47c82c70542 0x297e41388cb1192) (w 0x21a262bc1a70b15 0x315c3af4c5994d2 0xa7c16882d501ca 0x209c52f88f90542))))) (q (q (q (q (w 0x23e625a8458904f 0x297e2be85790f15 0x276c62bc221011d 0xbb617682f503e2) (w 0x316e060857d1395 0x30462ec57d118d 0x664113889098bf 0x222417982f5154a)) (q (w 0x29e433886690c4a 0x1c7424187390f0a 0x209c06c8c5f1123 0x318e543858698c3) (w 0x2602632c8cf0d99 0xe6449d4c679882 0x1e3249dc3170852 0x177a630cc6118be))) (q (q (w 0x232c3398bb118a2 0x9746288a7698d3 0x182409b80af0542 0x31a424180f31196) (w 0x3cc1f684a3022e 0x27ce4f9858698a3 0x309c15080e51411 0xcc5db4c6984ba)) (q (w 0x161c19f83eb02b6 0x3942c340339196 0x309c150827b176f 0x1840e788b698d7) (w 0xe7c3258a78916f 0x22dc3394a7794ee 0x80a636c8cb103e 0xa940848175007e)))) (q (q (q (w 0x4e405780bf0176 0x21f4636808f118e 0x15e4412862f1116 0x120c39187170e62) (w 0x52c251844514ee 0x314463482b507da 0x1f641da892a8e47 0x9743fa857901e6)) (q (w 0x202e211880a9257 0x3cc49581170066 0x233c08b8c589257 0xbb2495c8cb1256) (w 0x161c2eb827b0c3a 0x2bc07282c5026e 0x24ac07988cb0542 0x2a42162c7230296))) (q (q (w 0x207c62b42ed8af2 0xff2495c8cb10d2 0x18cc18b84290732 0x2004495803b0ea6) (w 0x11f424088251116 0x1fb43df82ed119e 0x1fd42bc87330eba 0x318439182c518d2)) (q (w 0x312c3bd42c5904e 0xfb4413c87b07fb 0xe4c21288789257 0x24ae162892a94ef) (w 0x274607989d11455 0x152c35086c10b29 0x227c1da8ba70abe 0xfb4121825d0f62))))))) (q (q (q (q (q (q (w 0xb5458d454b8f66 0x162c2c381a704f6 0x1a86150829f01ca 0x1a843d984710a95) (w 0x28fc40c87ae8a97 0x162c62a84e50e86 0x2e9c51888ef0742 0x1ecc3d6854b0f4e)) (q (w 0x97444f82531196 0x24ac0a583ed0d42 0xca2a5c2c50dce 0xe6453b4033939e) (w 0x1b3440880bf0176 0x227c019803b118e 0x1d043d583ed04ba 0x4fc39084830f46))) (q (q (w 0x182409b40338f66 0xa8463580af01e6 0x4fc39084830066 0xb14495854b0f66) (w 0xb1601489168067 0xcc2a5cc5f0f05 0x15e410f88008d43 0x2442495c25d0fc2)) (q (w 0x2e9c0be8a31120e 0x1d3c44b810f1752 0x94c495808f103e 0x1f743d48c2b04ba) (w 0x52c35088cb0066 0x152244bc0330dde 0x70c138859309e6 0x80c2d885f91556)))) (q (q (q (w 0xbcc09c817501ea 0x21f43528217054a 0x2ec30e86c11116 0x1b4c40080af017e) (w 0x231c40788250c5e 0x1ee43a687db056a 0x9743f085790486 0x207c45b874e8387)) (q (w 0x232c3f181c3011e 0x222446785948387 0x1d3c2ec855f022e 0x32407981370b0e) (w 0xa8463580af01ca 0x4fc39488cb0386 0x225c0e1c7e30f52 0x2982019c6a10066))) (q (q (w 0x199c060871d1876 0x1e32138c80f118e 0x9c64a882711896 0x82a279c1450282) (w 0x13ac35845f98582 0x225e13d800e8d43 0x39445bc1a70549 0x16542af85870b0a)) (q (w 0x222446482cb1726 0x2a5a483ca790cd2 0x273e463892b8c86 0x120c3988579104a) (w 0x1cc42bc881304ba 0x504483848316da 0x204a483c25d028a 0x15e44e7c825139e))))) (q (q (q (q (w 0x9744838b6b0fea 0x225c0ab4907828a 0x3242c58587034e 0xa8414f82cb01ca) (w 0x13cc46488cb120e 0x28ae0578bc0920f 0x2482483c9070065 0x8cc2fc492181f2)) (q (w 0xb2c4648b9302fa 0x13742758be48bf3 0x152a51fc4b51586 0x88c1004a61920e) (w 0x168415285ff02ea 0x1f842bc88c7015e 0x17e62fc876d04ba 0x162c2c381a7112d))) (q (q (w 0xb2c07280c90e9e 0x232c2fc82a1053e 0x241c3ee86ef14c2 0x1382019c033028a) (w 0x4bc0a5476d89d6 0x1dea530c033120f 0x4fc06c8c5f1122 0x319c3c6489194c2)) (q (w 0x2246019846b1122 0xca1f4c3e9067d 0x1c8c4484a61825e 0x1c8c17687f48e47) (w 0x2984448825d08d6 0x115c63547238066 0xcc391812f0936 0x3945e047239122)))) (q (q (q (w 0xb2c1f485871192 0xfa639184f30066 0x3944478af70b0d 0xb2c1f482a1053e) (w 0xfa6019872309e6 0x317c3c181c3120d 0x152a0e1c03307d2 0x30ca279c6ef0bf2)) (q (w 0x2f942a588cb12ce 0x13cc16382c90596 0x5040a2849b08ae 0xce01983e90386) (w 0x16141f283430885 0x8c410741c38b0e 0x2f7c46343e9838a 0x17e605b88c688af))) (q (q (w 0x2bd2391c81b0275 0x2dc09d48918cce 0x298644885d7120f 0x29de11a817d0421) (w 0x3ba548c00f17a5 0x15c413282750136 0x28b401a85870bda 0xd62638a2d0d62)) (q (w 0xfc632e83f10899 0x15c6008800f0231 0x2aae16b82d317c9 0x23545d3c2890401) (w 0x30ae40d8ac897a7 0x16ac2e54c338c5e 0x30cc39740c38186 0x20941f889ca8b97)))))) (q (q (q (q (q (w 0x24821f7c3ef1022 0xb640a543f188e6 0xb5c50286b09243 0x966262856904b2) (w 0x9941bc80a308cd 0xb4c161859d0a4a 0x168c019825905ae 0x146c543803484b3)) (q (w 0x4fc26282590a3a 0x168c01983ed0946 0xd44608a8684b3 0x264c16b8453091a) (w 0x168c259819086f3 0x1a6423383590012 0x110448b88c9150e 0x45405182d7006a))) (q (q (w 0xb4c1bc82650012 0x128c490813f04b2 0xd62d1803307da 0x261a12ccc311721) (w 0x88417a8621119a 0xde6286808f04cb 0x149628d859918c5 0x16762b488f31325)) (q (w 0x2c42479ca5f1679 0xfd42564b118fd6 0x14121fac13b071a 0x31462d18b911522) (w 0xd41bc859d11e5 0xcc04783ed0946 0xd61f688270b46 0x15f41bccbf7118d)))) (q (q (q (w 0xfb425180350f06 0x11f43b78632806b 0x204c408881b0726 0x8844c3459d8c5e) (w 0x261e1ae850691e7 0x214c29b84550959 0xbd43108623119a 0x3156110839f08ab)) (q (w 0xa7a4c3c5a3130d 0x2c0078c5982ae 0x318e62a808e98c3 0x2eba633c39f139d) (w 0x227c6334baf9192 0x45c2e6825d18d3 0x318c16b8baf0e86 0x2ebe04788cb07da))) (q (q (w 0x1ea455bc221156d 0xfb42518035175e 0xd62d18033011e 0xc3c188849910e5) (w 0x23cc24e8a788623 0x29e424e895890e7 0x199c453838c893b 0xe7c5038a78975f)) (q (w 0x25361a7894c940f 0xe7c370860303fd 0x11c43764603811e 0x6c43014c638dee) (w 0x31ae16a814a8c07 0x9d2636c221140d 0x17843384c6f87d6 0x1c846208ac898e3))))) (q (q (q (q (w 0x23c639cc6d0f4e 0x31d609f884509ca 0x1f3c39489cd1591 0x161c2af8c750fc6) (w 0x4fc25188cf087a 0x31b62728c6c939b 0x8841b74c758b16 0x1c942418c750846)) (q (w 0x1f0c63ac7a50f9a 0x31ac09f89cd0942 0x208a4e6c08f006a 0x23a635ca7910aa) (w 0x2a441634c6d98da 0x24546224c778d62 0xb1c358812b035a 0x318c301827b024a))) (q (q (w 0x10f42c384c718da 0x496047884509ca 0x1ec44c8856d1635 0x11c41d086cd0af6) (w 0x1ecc3d386e70ef6 0x128c21e8587024a 0x313c1004125939a 0x189443e881b11aa)) (q (w 0xca457e412b843e 0x12ac256836908f6 0x1914338838b071a 0x1f3437583a10256) (w 0x1ed43e287a50efe 0xd406c81250942 0xb445f24125811e 0x4943e1843d1322)))) (q (q (q (w 0x4960a589cd006a 0x233c42284e518e5 0x128463a41ad8946 0x223c51f41ad835a) (w 0x15ec49f87e10fbe 0x176444588251156 0x22fc46787cf0272 0x1e0c394843d0942)) (q (w 0x49409f81ad0f86 0x23c01a85a3139a 0xf620d6c921024b 0x151a1ecc3a10256) (w 0x1fa43e8857b088e 0x194c182866f0972 0xf5c19484330caa 0xe3425682ff06d2))) (q (w 0x191433886a70716 0x23ca095c3a10256 0x26f2182c50d0d3e 0xe3429b8175062a) (w 0x202445388cd0402 0x88417a861d0c42 0x111e2d187a5073e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6694002338150520328914122431856711),(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,15532473782929555783687),(15,515043509127709532471063355532),(23,8781695138456325701800),(25,76171108290306255799656535),(26,67404698835508679593369687),(35,1071953480082833547),(51,11678122127),(52,1094504467595501786),(71,1425454),(72,117660227911766),(82,136125575894832257351907518491613175422997),(97,1744450650320982378149293051691014),(113,9003105606939157643476),(132,1825580289944514897476308764278790),(133,707150362641645626),(146,623989184498667171627670970521),(149,329429555157612550921210183864155715600401),(154,436899746758737942),(163,6752256017036995592327),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(185,23757471843),(189,1324087979945549830),(191,8781442908838773792903),(196,8781474434036232470663),(200,8781668101465398689926),(202,14905496164052754554914),(203,197919140020263),(206,139104530292918),(210,109962371203209),(214,552179292860523139173266432144),(220,950361788171845811),(223,292764765259087889),(224,3959832605),(225,134155251400856),(235,71939794188743396533059756),(236,1053944579064430763),(237,76473192009122789901680778),(238,589330187723269991831885373575),(241,133056477839526),(242,3166841946426044148032764345832170247262806042),(253,157783140196394),(254,126039482614154373964193851),(259,100067437764751),(286,117660630597718),(293,1135024766325276758),(295,14757656497436332810258),(296,4317051569788667977746),(300,1139544311622697132),(305,837769598330101906),(306,59380137992239),(307,1089973376486105234),(310,133055269232695),(311,4612122915974116999197),(312,9297978754053366882391),(314,116560246309013),(320,921139219441961295988102955058),(326,1071984269831356585),(331,1139528366422294614),(332,14351864157160289263626),(333,8966189605741135184006),(354,119311374540943),(372,166038134448166),(374,63228428910679),(386,1945685337662038063),(392,139103590629532),(397,1468220762355195910),(399,133606435119305),(401,1071980970490773647),(402,96725650660412717319774234),(411,133606435135689),(412,130857051955366),(413,62871485144761566481203340),(414,1712329),(415,9298262511619103187123),(419,70427603630808318149271692),(424,247615514018863101733507317766),(427,12175328519691929477130),(431,1646745),(435,21542690875),(439,4612122915974116933661),(444,1004423121346494519),(446,125359158403281),(449,138554371309709),(451,8597155634079757295766),(467,1657518184167383113),(470,1712272),(471,589330187723269991831885406374),(473,284756435538809090376894529542),(476,12470404365078758055954),(477,12470512451469814947858),(478,12470512453668838203410),(480,133605831139541),(486,8966135553199758000274),(492,3579082717203190374417),(500,8781492448434943303822),(503,436899747497435162),(504,436899197539819542),(506,12988012187403739127888),(510,864791191932821568),(515,819738705199775883),(538,118211795673241),(539,1026940026482163865),(541,1071957328440713386),(547,8228211732754343837743),(554,53331683188784),(555,117659959230582),(556,1071985919098724522),(557,133055739748507),(585,1139536064882999453),(589,138553297944732),(590,59380608016476),(600,62871263855890825760325768),(601,16242262243),(603,7919452230),(627,197919140020264),(630,134154848641193),(633,71938207552554434055372887),(638,13355929156955450859567),(644,202317119225873),(648,9335147001365508333783),(652,2515288693821595332952751874785324),(655,1099011915513610422),(657,138554371817644),(658,1139541013625077913),(659,138554371571884),(677,12214599767),(690,1675403390463148084),(691,126042102344546816499605563),(695,1139544311555875029),(696,68916815309192502525001883),(698,14497259701),(699,1135041812513849524),(703,1751965683640090678),(711,9335124487216131956941),(718,2393571950558452330545240273600541),(720,3473526),(723,14351864145614343323654),(724,563008783468068912),(725,14499438098204019736582),(726,25841342136342),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,3449143),(732,563008782662639633),(733,157783140196390),(734,3547451),(735,563008783468159058),(736,14499591230488700059682),(738,3219725),(739,3481873),(740,3547409),(741,1053928082631376987),(742,842273747578863663),(744,3416349),(745,3514653),(746,3547421),(747,3383583),(751,966682),(752,3547287),(753,4612122917624391098390),(754,14794739135668052885538),(755,14499591248083033849922),(756,1801505279541166134),(757,1765476482522202166),(758,16980533464),(759,3186983),(761,3350823),(762,35738087718941),(763,35737819095062),(764,7919558681),(765,227052372746278),(767,3481903),(770,282280554095039643588122443794),(771,1089990971155439762),(772,157788307988572),(773,157786428899408),(774,1135024766727962710),(776,3383611),(777,481917598943272986),(779,6107390002),(780,4612167954169011232794),(781,80273610948709),(786,3547457),(787,28790497372),(788,34458075653734221088358466),(789,1837534076560130102),(790,14647165200672710262850),(791,3539062),(792,14942313105852063088706),(793,15052993570294320398402),(795,212947450041573385342862573574),(798,3023183),(800,3481935),(801,3514703),(803,3187027),(805,194071788970064),(806,3449175),(807,3514711),(811,119311374540951),(812,2842911),(814,3514715),(816,2515266406971510306941989988876316),(818,1089951383434608754),(822,1099011914909311159),(825,702641815480746012),(826,27716902999),(831,31737992437986521172475938),(832,3383659),(833,3416427),(834,3481963),(837,133603213631638),(840,1053922586415644778),(842,1414189110826254383),(844,1139536064883155144),(845,2842959),(846,8781708649257690808459),(848,1049464069583954092),(849,3416435),(850,3449203),(852,238050374803478),(856,1026919683100868776),(857,8633918497494601515146),(858,1053958323832209555),(859,7919378488),(860,563014831788654640),(861,59378997141552),(862,2842650),(863,12282150951),(865,209463475404888),(866,133605831188693),(868,21542740060),(870,64877696352336),(871,563014831117656144),(872,10133970992),(873,3440758),(874,64877696352273),(875,48384350666807),(876,5369315354),(879,4966629402),(880,105564794388529),(894,810742502202212376),(903,157238149439559),(908,9335106468968929001672),(909,9335115476168116633800),(913,3547158),(922,13024374162285180715088),(923,23287570524),(925,819735405792378934),(927,837768498281513018),(929,864771402066083904),(931,963869287847886934),(933,981864992377716826),(935,80273610948704),(937,15090724729621026455562),(939,4612172466017123393565),(941,2028456387322249135360833805762570),(943,1135006073687965820),(945,202866405605456),(950,130855172645030),(951,15090724729621026455581),(952,208921705816172),(953,486442091975933969),(955,68916963058801972490772634),(1015,1026926830194925743),(1019,95667176079409),(1020,13429788191944845393964),(1021,183624952004678),(1022,1769673),(1023,2629919),(1024,7919378480),(1025,157784281120816),(1026,102261024579611),(1027,133606435258566),(1028,3383599),(1029,119303521927194),(1030,2891798),(1031,3383414),(1032,64877696352344),(1033,64877696319568),(1034,35737349513258),(1035,563008783803490351),(1036,563014831788851280),(1037,3547423),(1038,3547162),(1039,100617059246215),(1040,4612167947571941474351),(1041,175926222979119),(1042,3506294),(1043,963875885588078656),(1044,12282380457),(1045,12282380311),(1046,193520556769297),(1047,19193880635),(1048,1360145915297792047),(1049,1094477525801844870),(1050,1094495120404332698),(1051,963872585308356635),(1052,999917878961823894),(1053,2482202),(1054,19193585689),(1055,2629947),(1056,292766415130607658),(1057,1071984269831102639),(1058,15571017881),(1059,139104530088114),(1060,13651694112460170485810),(1061,4362469398),(1062,86319984803898),(1063,3121505),(1064,963850593868234838),(1065,3514721),(1066,2892097),(1067,176478126571600),(1068,360328655341477930),(1069,3121473),(1070,3121499),(1071,3383643),(1072,2892123),(1073,3394610777814538207258),(1074,3416379),(1075,21139505174),(1076,1134987379708313724),(1077,2028448957264014187371642338213922),(1078,1094495120471548102),(1079,2413889023389824555842962287247414),(1080,172635338530842),(1081,486442092244508719),(1082,531473140380483606),(1083,531455546046693398),(1084,2028448957264014187361744988487686),(1085,963875885588340800),(1086,3547439),(1087,8781442908839042203787),(1088,1135007169977966679),(1089,100617260753046),(1090,8191345281055680061587),(1091,133604757168309),(1092,3416445),(1093,3514655),(1094,16376324249),(1096,27649646680),(1097,23689961520),(1098,14315123807345938333762),(1099,1103507264575438987),(1100,8191340775807120490643),(1101,8781708627814328426662),(1102,1062978718233223343),(1103,1089988770453708864),(1104,139104530219186),(1105,133606502391978),(1106,35737349513254),(1107,3383631),(1108,9335147005764158841032),(1109,3416411),(1110,2744607),(1111,19260899398),(1112,127556637876399),(1113,65427452125264),(1114,12282405030),(1115,128105386942614),(1116,35737886392342),(1117,15089887047994768236578),(1118,66196252509633430609363084),(1119,119857237196827),(1120,16309330130),(1121,8781492448984833335435),(1122,26391433494550),(1123,966678),(1124,229),(1125,102816619372691),(1126,3481969),(1127,138553096110173),(1128,130857655943341),(1129,1414189110826229786),(1131,3121515),(1132,292766415130607642),(1133,2028404386284037923464322595741730),(1134,202317119365137),(1135,2170465435547780508135207559380998),(1136,1360145915297783846),(1137,4390590832160612368410),(1138,71939720181062681064751242),(1139,292766414593671194),(1140,1071985919098314891),(1141,130853629173902),(1142,4612167954170420518929),(1143,1103514963975757970),(1144,64875145871402),(1145,1657384043010334767),(1146,1384537),(1147,208915598762076),(1148,1094505567106998442),(1149,1657393389530382384),(1150,1026942225639629000),(1151,15571026037),(1152,7084387452663326171179),(1153,14496473193),(1154,1769577),(1155,19193847833),(1156,233649442512938),(1157,202317119627312),(1158,1094477526070542490),(1159,12953428128),(1160,8781654582419776725158),(1161,58828234645551),(1163,119311374540934),(1164,436899747295928368),(1165,8966117539351138853014),(1166,24763703344),(1167,157786428899416),(1169,999919527894032538),(1170,1094498968359362743),(1171,100617461874835),(1172,3394610777814538313753),(1173,1932093174248505367),(1174,531483586076565586),(1175,59380608016472),(1176,157783878352922),(1177,139104597278893),(1178,8634076146574324023500),(1179,53332488683594),(1180,1630371791766306890),(1181,531478088182734870),(1182,157236270161942),(1183,1558304301117038621),(1184,8412526041763226640530),(1185,157786428866640),(1186,53332220182554),(1187,53332219740177),(1188,157234122432534),(1189,68916704768357243251392650),(1190,12765709907790813421594),(1191,190771777732696),(1192,819734305005379671),(1193,57179973886000),(1194,436897547735875654),(1195,436897547735482390),(1196,202317388120161),(1197,106114214789265),(1198,4612208495364770857040),(1199,3407990),(1200,563014831117631517),(1201,133605831123154),(1202,8781695138459077517527),(1203,100616656593031),(1204,563014831117656152),(1205,3121270),(1206,123314123386402266510065730),(1207,8966189605742343536840),(1208,133604757135541),(1209,8966176068551625236614),(1210,190771777732688),(1211,64875145871386),(1212,531457194978525210),(1213,23689642006),(1214,4612122917624391147568),(1215,999917878962176135),(1216,19193847863),(1217,531488535422451794),(1218,1900633),(1219,8707921671313585160331),(1220,1071984269831356616),(1221,157236001693722),(1222,116010759110803),(1223,1925342),(1224,1769641),(1225,139104530301148),(1226,481920898216362031),(1227,1414180314733232170),(1228,3579082731499056414794),(1229,133605830877365),(1230,1558296054712582203),(1231,7969556448626330009680),(1232,53332488618058),(1233,8191340772507713495179),(1234,8781708650907428405452),(1235,1657393389530579041),(1236,1071986469458690123),(1237,28790358086),(1238,22415990864),(1239,1441187618577834009),(1240,12282380423),(1241,5369282586),(1242,1558314197728321565),(1243,119861331779735),(1244,35365286459720864111280180),(1245,64875548573744),(1247,126039482614154373628649498),(1248,134156726722611),(1249,4966268945),(1250,145657470096019569166547312004427082432546),(1251,176475307458585),(1252,999917328870326407),(1253,7919058966),(1255,64877696311376),(1256,85218325913682),(1257,1071985919097937995),(1258,292764765796040729),(1259,999917878962077719),(1260,8966117539350199099539),(1261,8781442908838840983698),(1262,12281339927),(1263,31737992492042912719716392),(1264,23623704673),(1265,102266796662930),(1266,16980443317),(1267,68727396532331),(1268,869290396869722256),(1269,1657393389530579024),(1270,16980312277),(1271,999920078253801499),(1272,1022605575950266458566918889514),(1273,13651563456943484452914),(1274,3579078226249758515226),(1275,999917878961684563),(1276,208921705816156),(1277,468418346074177584),(1278,1558314196654506013),(1279,999917328870269063),(1280,1765458337761648646),(1281,22415155274),(1282,1999017),(1283,57181114957872),(1284,16309223605),(1285,999917878961135687),(1286,73148203422957272563351750),(1287,1558361475721682970),(1288,1711436585662947419),(1289,130857052070089),(1290,27716616266),(1291,6510280778),(1292,468427693466451985),(1293,601707171482019217629267410998),(1294,133606502392010),(1295,12282306710),(1296,183624683593798),(1297,517963990832963609),(1298,12281339943),(1299,972846246170206300),(1300,8412584586908913606795),(1301,1026923531660001303),(1302,16980312245),(1303,999917328870596743),(1304,1135041812513890484),(1305,22415155270),(1306,16376332489),(1307,563013731606036568),(1308,1094498968963268755),(1309,102266259726474),(1310,138554707345588),(1312,12323497027707438710864),(1313,138554371547308),(1314,12282151047),(1315,7708211991424888521907279648743471),(1316,1585335794821431325),(1317,100617059385486),(1318,999917878961684615),(1319,73148203431966121018425546),(1320,130857051168839),(1321,130857051930729),(1322,130848930947143),(1323,28790448187),(1324,999920078253408331),(1325,70730351792736861997449354),(1326,133603213631654),(1327,133053121749079),(1328,53332220239897),(1329,1026942225773822109),(1330,2150183021712667094620374800023562),(1331,138554908754132),(1332,12282175623),(1333,563009333559427101),(1334,19194372122),(1335,1589839395119964189),(1336,1900725),(1337,122060220735638),(1338,1998937),(1339,8781474434036165386382),(1340,23623114844),(1341,183625623281755),(1342,125358889951436),(1343,999917878961954951),(1344,12987070831177098764368),(1345,202324635680816),(1346,130857454813398),(1347,125358889861273),(1348,531483583861637167),(1349,7919640664),(1350,14563590241),(1351,172627285327901),(1352,1026919682631098536),(1353,1630397080600928354),(1354,130854166069423),(1355,1504251209648308247),(1356,24763965514),(1357,7895769478378067042321),(1358,116009685147786),(1359,1094505567106973866),(1360,981884781506158646),(1361,15089733922307694616582),(1362,14020966716625669070901),(1363,117269494144196338226946082),(1364,175926222954521),(1365,139100771647584),(1366,819754099772031030),(1367,133605831155925),(1368,8781442908838572466311),(1369,133606435135701),(1370,999920078253801619),(1371,12281454639),(1372,1071984269831037097),(1373,8781708649257623699594),(1374,869294794916208694),(1375,6715317473098133643318),(1376,133605830860978),(1377,133605830910133),(1378,96768768688297),(1379,869297544634892342),(1380,19193880605),(1381,8006855301971831169081),(1382,166037463367727),(1383,238055474987055),(1384,8191327264457341853834),(1385,468418344933253158),(1386,8966144560948835467414),(1387,1135012671227568284),(1388,98416425255046),(1389,8966135548799832473746),(1390,1711436585663029293),(1391,1094498968963571890),(1392,73450582456316567458594962),(1393,12282355862),(1394,8781438389294415822982),(1395,1071980970557882503),(1396,73147133372170714242826386),(1397,265739868960014374),(1398,1026938926769209543),(1399,37782879903070538155925530),(1400,837748699420827695),(1401,139104529817769),(1402,23623114840),(1403,16443654365),(1404,1135037963753504938),(1405,130857051480199),(1406,247614909629780805311978291224),(1407,4908892835657731691631724427624587),(1408,15975704559003095130154),(1409,1414162722278776874),(1410,71939794112169007653929050),(1411,1139544311555645623),(1412,981902378725728346),(1413,6862891416342430941211),(1414,8929021365024385925136),(1415,819714512789372982),(1416,1089970077414260850),(1417,71939498851661743459262606),(1418,68915892971992665942253714),(1419,23287431242),(1420,71939498793112749145948328),(1421,864790096045736000),(1422,824256600088977543),(1423,102816283992218),(1424,1071980970490773638),(1425,1094505567106941094),(1426,1094505567107219622),(1427,71937949244090909535092874),(1428,1134992874514653275),(1429,837755298839748666),(1430,34458075653716626754568226),(1431,1504261105521393734),(1432,183625623232592),(1433,8634076146023963771018),(1434,968374537145409671),(1435,129208187142310),(1436,1135026963334570077),(1437,130299108008024),(1438,7919378479),(1439,8670969634721742692491),(1440,1558304301117038618),(1441,8191345281055680061597),(1442,1139544861982810317),(1443,13355929156955920621615),(1444,130857051742377),(1445,184171419263014),(1446,981896331680506002),(1447,134704335896755),(1448,1135035757280059467),(1449,134702456807590),(1450,1053925882802675799),(1451,1089954680358510679),(1452,1089973376687440038),(1453,15772401839),(1454,71939461899624601726845095),(1455,15369683096),(1456,1818799),(1457,3874208114831176294440),(1458,7121262966551994310710),(1459,7969808679346547925128),(1460,999919524135018579),(1461,1134986279256858705),(1462,702640713217220636),(1463,4362534934),(1464,1071985919300223194),(1465,9298122869239026729040),(1466,12282405014),(1467,68915413320611904489668742),(1468,9664462929),(1469,127555631227030),(1470,12282380463),(1471,133602945179823),(1472,9298230999068712468650),(1473,4827778040735130712100415426609286),(1474,1558304301049856026),(1475,1630361895557619754),(1476,981870491076845706),(1477,71939498851665591682850984),(1478,118209782366361),(1479,15973703895),(1480,124806650757288),(1481,8412557571359201657000),(1482,68915413320611904489603206),(1483,1135041812513841332),(1484,133050571571281),(1485,61057653792573688533327926),(1486,1099011914909573335),(1487,8966117539351138852999),(1488,123615100178949695544115210),(1489,8191345281055143190685),(1490,233653200879664),(1491,11142369380215999037487),(1492,68915671624569631903293594),(1493,129758144315562),(1494,129758144053323),(1495,23690084422),(1496,133603213631623),(1497,8412557571358731862166),(1498,8412557571358731853959),(1499,134151224369303),(1500,12282093703),(1501,8781492450084345192587),(1502,1071952930192801931),(1503,118209782366355),(1504,1026923531660001430),(1505,1855551773134684208),(1506,8781668110261558780038),(1507,71939166783244619765596315),(1508,138554706919593),(1509,1004423126850265222),(1510,531488535422320690),(1511,1053941280395296874),(1512,100617059377302),(1513,792372903432642134196573560849),(1514,8929061901823508865193),(1515,119857236893723),(1516,157244793782331),(1517,16980533480),(1518,119853948862539),(1519,117659959230487),(1520,8633913996085943459883),(1521,68916815309192502525001821),(1522,98967590600800),(1523,963872585039691799),(1524,12323478983612450865206),(1525,409860004905345066),(1526,6510313494),(1527,21475369007),(1528,175926222970905),(1529,166030618255402),(1530,64683287296548489344499729),(1531,1004423119869763607),(1532,9335156016259129598118),(1533,13356005718149585920047),(1534,515041091202301341315915432076),(1535,1099011913835569335),(1536,563014831788392465),(1537,481935191867523119),(1538,122408351372412926619615298),(1539,289712427268365154106437148706),(1540,12282282007),(1541,94016163504178),(1542,123315045737123898500644930),(1543,837770148085809267),(1544,1292591923102179357),(1545,19194634279),(1546,53332220182550),(1547,29058670640),(1548,55012581810496695578968118),(1549,1058470721364090935),(1550,563014831788802090),(1551,111233498901573041151344737),(1552,7895909093815544946774),(1553,940899114509523845893044576342),(1554,14351864159359312551942),(1555,76169411027718040785748122),(1556,133606434791593),(1557,29058883613),(1558,5821361075715815693972670966587418),(1559,19260776504),(1560,16980533417),(1561,7919591453),(1562,106114684526737),(1563,7896075755043330637840),(1564,589330187723269991831885389990),(1565,819734303528853558),(1566,1135041808755425436),(1567,27649646684),(1568,19261038684),(1569,157788307988509),(1570,35737282199569),(1571,563014831117565981),(1572,19193618461),(1573,7919558711),(1574,94012606644271),(1576,71335294353921087464898728),(1577,12282150958),(1578,6510092335),(1579,11677474865),(1580,824256598142697606),(1581,5838921754),(1582,5838921750),(1583,712759),(1584,68915524037110641659805842),(1586,9298140883638207389776),(1587,7919640663),(1588,8929188007555306807360),(1589,436899745752350767),(1591,134702188167317),(1592,2891927),(1595,8412557569709464420506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570532,get4 s2570532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc263cc111591 0x18844668a828a8f 0x180e1cf822105ea 0xb1a329c57b1865) (w 0x1ec22b8ca910ae2 0x1dec39087a70ca6 0x128421e85ed0c06 0x2092301c13f088e)) (q (w 0x1e0c1108823174e 0x18742ee85ff1116 0x128445f81390bae 0x4fc30187c30f52) (w 0x120423e86328c07 0x143427a8b048ca7 0x23cc53c83490892 0x233442981391406))) (q (q (w 0x188c0d885d7114e 0xbd440a861d0c42 0x6b232ac5a30442 0xd404781250c06) (w 0x6b623584aa824b 0x10f42c38435067d 0xf441c34603971a 0x211412e82a5086a)) (q (w 0x12845c6843d019a 0x1f0c62a87a48cdf 0x232c3378035011e 0x2b3c1524035824a) (w 0x19be05788c6824b 0xfba353c3151355 0x41c4e543ef820e 0x312c61d89ce8f8b)))) (q (q (q (w 0xd411e854b12a2 0x12ac212896c902b 0xaa42da86530952 0x212c17982170436) (w 0x24ec2eb861d0cce 0x1c7c2be80c11302 0x1de439e87910f32 0x235630e8bee911f)) (q (w 0x3dc09c89158bae 0x23c4478c5f0e3a 0x8f440a854b027e 0xd411e8827006a) (w 0x18bc0578124902b 0x10943194827918e 0xe4c44587530b3a 0x273c41280f50732))) (q (q (w 0x1e643c8873d0bbe 0xace30782b281eb 0x1824121882b1291 0x182632584ac8b3b) (w 0x1822307cab7011d 0x183c40a460987ee 0x192e2728a188c1f 0x2092415c18516b1)) (q (w 0x1b84413488f94ae 0x1ea437383a11166 0x24ee1cf88b29243 0x3dc09c888b104a) (w 0x23c490813f0e42 0x1e3c3d48815047a 0x1e82307c0350c1e 0xf64238812b0bda))))) (q (q (q (q (w 0x180240ac79501b2 0x2d3c100841d0d4e 0xa94150858702ea 0x10f440a8779019a) (w 0xe8410f84a107da 0xa4c0df46a78dca 0x1e044008c450516 0x2f4c41241bf843e)) (q (w 0x222c3c685ff0c3a 0x20bc4be85dd0bae 0x6fe1d0821f037e 0x16341ec85ed0255) (w 0x19041828a408257 0x177440d87890362 0x1e044178c0317d6 0x87c1d081bf0256))) (q (q (w 0x1bca095c0d90b46 0x1bdc0ce86e11062 0x20942bd86f5185a 0x20bc2ee888b0bfe) (w 0x1b8c37686e9020e 0x10f425083ed0256 0xa945a783868257 0x6fe5c688450b0e)) (q (w 0x23c21e812b019a 0x183c01a808f0d4e 0x1e0c46d82ba8257 0xc163dc874d0fb6) (w 0x5d418280cd0549 0x2fac43285ff0402 0x20bc10f85d90bba 0x1e5c3e786ef020e)))) (q (q (q (w 0x128401a808f0256 0x128432a412b8c1e 0xc16307821f811e 0xbcc1428b8d0f05) (w 0x187415d8243104a 0x17642eb888b10ca 0x1e5c3e788bf105e 0xd4095813f060a)) (q (w 0x2bf2095c60f0942 0x251c255832908da 0xe844d987a30f56 0x1b9c1d0838b0696) (w 0x1e9c3d483ed01b2 0x11cc53c43058942 0x199c182813f0e42 0x41c2ee85d70c82))) (q (q (w 0x1ea43c787a7105e 0xd430784a10256 0x1f040608780806b 0xc1608088788257) (w 0x46600380090231 0x168c0fb81cd0a09 0xe1e169800e8697 0x4ea1ecc6b10ae1)) (q (w 0x120c39845719456 0x111c49d8c668c1f 0x6ac51e4447811e 0x1c004811a8cab) (w 0x1ba608387788d4f 0x2fba379c9911721 0x69c5ac48158c4a 0x318243cc58b0bda)))))) (q (q (q (q (q (w 0x56c62c48db8d62 0x251e088810d1243 0x25b6144828b1189 0x22e430e82930bf5) (w 0xe2a2fdc96d05ee 0x26f636689ab8892 0x30a10fc21f088d 0xc8459b40c3802e)) (q (w 0x4040828636888f 0x40406149cd85fa 0x202409c8201020a 0xbd4425861d0bae) (w 0x28fe11085fa8187 0x4e44dec39f1379 0x2906412888b0c86 0x175c432861d0649))) (q (q (w 0x10f42f643258bb2 0x33421e81be94af 0x2b3e2a587c2837f 0x152a582c32f1371) (w 0x23c10f87c3156e 0xae451282028a97 0x168c25a8bc4944b 0x2f162fd8800974f)) (q (w 0x87c04782210f06 0x1d3406c80c297a7 0x12843e783ed0f72 0x152c10f827f011e) (w 0x30e047822117a6 0x87e2bd824d12ed 0xc8a2a5c39f0d71 0x168c55d43238b46)))) (q (q (q (w 0x143c1cf895c9577 0x113c1d9844c97a7 0xe7c2d487888767 0x300e52f857d1146) (w 0x19ca440c8810f99 0x19ce007800b0022 0x304617382e50e7d 0x1f443a487b710d5)) (q (w 0x1fcc23887d490d7 0x14964648524985b 0x168c28281ed03ad 0x155c0dc8558988b) (w 0x313e21e89908373 0x294e18a8a5312b1 0x12cc16982d704b1 0x15a416b81b884b3))) (q (q (w 0x19042d0857b0f62 0x28b458d877b1406 0x240427f4c559322 0x280c31f868304b2) (w 0x128c21e8c55095e 0x1ebc3d48445069e 0x1e9212cc0c30eca 0x312a62ac4a11302)) (q (w 0x1e9c25087a510f6 0x30c3bd825918b3 0x5d4174808684b3 0x6442718afb0042) (w 0xe8437382e98b46 0x269a630c3150722 0x10f42c584e51532 0x1ea4222834f0946))))) (q (q (q (q (w 0x2064528838c9533 0x21ec4128643073e 0x168c54c87a70942 0xe2a54cc0c30f52) (w 0x31863b2838f18c2 0x318e1a786431405 0x12bc63186871271 0x119a631c7a9069e)) (q (w 0xe2c253834908d6 0x2a646318c5898db 0x1ebc3bd82590f66 0x15b42c242598186) (w 0x31844e989589533 0x203c321887d0d26 0x274e2d188250c5e 0xd24501869b1339))) (q (q (w 0x14340e68a1d0f1e 0x11c44ae8b1b08b2 0x1ecc2af856d0626 0x1ec40ce851f0782) (w 0x1dec3d689d30af6 0x13941cf85a31426 0x128c21e89910b16 0x9643d48035088a)) (q (w 0x168c542469b8186 0x2a1427289d2950b 0x1a6c3d384a110f6 0x30c12c87a9006a) (w 0xd240f685068d37 0x28b458d851d1406 0x274e4c887a90b46 0x80c0bc89cd0765)))) (q (q (q (w 0xca428685070362 0x20444ac838d0692 0x2114272839f1406 0x10f44e987b308e2) (w 0x168c22284a307da 0x1d943d487410f56 0x21f4412865d0c86 0x15ec40786930c5e)) (q (w 0x96434d84b50f62 0x1e9a1d9c0c30ef6 0x209444583b318aa 0x1a6c25a87b10af6) (w 0x966061877b04b2 0x1e9a1d9c97308b1 0x161234dc7a50942 0x6ec4cb49738aa2))) (q (q (w 0x232c17380ac932f 0x6fc51680ed1782 0x10d621a843d019a 0x30c3d680350946) (w 0x180c0df49cd84b2 0x273612c89cd0946 0x256410184f51405 0x13940ba887d0c82)) (q (w 0x2c8431785a10d26 0x12cc44f8675150a 0x1ebc3b285a30f62 0x139459d46758f4a) (w 0x17b45ed88a90846 0x20624e9c7a90f5a 0x1e9454284e51166 0x2d8a59dc39f0942))))))) (q (q (q (q (q (q (w 0xe3454089a7069a 0x190c42986931406 0x2fec10e86870d02 0x225a540c39f1042) (w 0x45c2c282c70396 0x29743a18185099a 0x2a043c7825d1196 0x274c3d98b3b095e)) (q (w 0x273425087a50cea 0xd7c3b287a90f5a 0x30c3d7825914d2 0x19d623987208397) (w 0x6fe0df84350c05 0x168c54284e5183d 0x180e63487a4886b 0x168434986410869))) (q (q (w 0x12d41cf88b3101e 0x72c3d287a90c06 0xd406187ad037e 0x11cc49f403584b2) (w 0x4141aa84508187 0x72e42e8590837f 0x199212cc1eb1521 0x2c00780110af6)) (q (w 0x9344cb4355955a 0x180e25087c2886b 0x162c2c2843f14cd 0x206c417879c912f) (w 0x1e242bd89978c5e 0x12846258090939b 0x15ec4e687d513a7 0x10d438f49cd8f12)))) (q (q (q (w 0x23c01a82e30186 0x27344af88ab10ca 0xb8c061871c9503 0x27344af88ab1502) (w 0xb841aa4a81806a 0x1e1c21e8991145a 0x2a0452f857b0122 0x9345444a81806a)) (q (w 0x128407a8090950b 0xb8c542871f0f2a 0x23c5408035139a 0xb8c624871c939b) (w 0x206c01a89cd0ef2 0x12843c049cd8c5e 0x297c2bd80911677 0x23a4e6ca81139a))) (q (q (w 0xba43724435886a 0xc541c883a10282 0x26d41c7838b0e3e 0x10d43d0808f069e) (w 0x257c4558865006a 0x1684320862f10fa 0xd3c238899c886b 0x265c21a87790f1a)) (q (w 0x2734259895f1156 0x157c2728bd2886b 0x22344228471132f 0x15ec12587890f1a) (w 0x10d64e6843514be 0x1f542508c4b0495 0x2a140474a818f12 0x7c411d873e96c7))))) (q (q (q (q (w 0x2f4e0a082db05f6 0x1e5425089810495 0x2a04317881b16c6 0x30ea5b1c9cd086a) (w 0x8c1c683910962 0x138c5908323062a 0x7fc101821502ea 0x1de43c081bb0942)) (q (w 0x21f43208a8116c6 0xd42d1862f0b42 0x10d44e684b3011e 0x15ec59d824a8047) (w 0x273421a802314be 0xe2c0618b6c8047 0x22ac32085cb069e 0x270a125c95f0b42))) (q (q (w 0x1dfa191c34f01f2 0x10d652f857b1676 0x8c258c2cf0069 0xb2c5e48bce8b97) (w 0xc5417449cd8592 0xe2c1c7839116da 0x23c01a82cd0186 0x51412542e9869e)) (q (w 0x257c45582e90282 0x1684320862f10fa 0x12cc01185cb139a 0x265c422424b806a) (w 0x1e343bf82e9911a 0x2ce41258a5f0af6 0xb342e589cd088a 0x2a125c0350046)))) (q (q (q (w 0x137459084c30356 0x168c10a820102ea 0x265e16582c905f6 0x12843e98bc907b1) (w 0x23c16482cb132e 0x1f324cbc035059a 0x1bb24e6c6eb17ea 0x27342508b390daa)) (q (w 0x168c4cb81450066 0x18bc43e8035059a 0x8c2e5824b086a 0x30c39840238966) (w 0x1fc4455803505c6 0x5dc101424b92be 0x1fd458185130b6a 0x13fc0b986770496))) (q (q (w 0x1fa43c5834f09fa 0x1fc43cf81bb0eb2 0x257c3418865011e 0x1f5a0b9c62f10fa) (w 0x8c3c5817313a6 0x1f5c08388e282e7 0x6ec0b9826d0942 0x1fc43c5808f0f3e)) (q (w 0x22ac06141738046 0xb3439887f112be 0x128462587ca8497 0x92e3c5824b0fae) (w 0x1f5a21acc2b0cbd 0x92c13684a10a8e 0x1fc40b982cd0e62 0x8e01a80230f16)))))) (q (q (q (q (q (w 0x23c3ef8a850f2d 0x8c3f087830af6 0x92e564872882e7 0xb3412583790f9d) (w 0x15ec317881b02e6 0xd401187830fc2 0x1e74624872e8047 0x92e5ec879482e7)) (q (w 0xde617082dd1721 0xd416e85690371 0x182c56441b98046 0x13ac1bc44fd88e6) (w 0xd40dc8bdb0a8f 0x68c26e41b98046 0x172e2d182fb0356 0x6e601a82cf0371))) (q (q (w 0x2b0233bc6b10799 0x101407648e384e6 0x2b2412549978826 0x2f3c2a5875e93a7) (w 0x8544ad8b650afa 0x31b22a5c2fb03e2 0x203c2d086670c82 0x3a40938951073e)) (q (w 0x13842a78bcb005a 0x68c21184410b0a 0x172c4c884eb0352 0x244251854b13d2) (w 0xb6c0dc82fb0b46 0x17f2093c0350046 0x3c418874b03fa 0x1d7c008800b0d62)))) (q (q (q (w 0x21140d5873f179e 0x23c16d81270942 0x85446481b90046 0x49e01a82fb03e2) (w 0x1ee03e807b0709 0x22042be8abf1805 0x1ec07480af10ea 0x2a1c251845d08a6)) (q (w 0x156c04884230762 0x9e44f4888d0b0e 0xbac0b5856d04e6 0x8544648023024e) (w 0xbec0f8852303b2 0x24203dc1b9006a 0x20bc3d0407d84e2 0x13f45ec871e824f))) (q (q (w 0x12ac338881b0496 0xe7c03e84a1119e 0x1ec0a0814500fb 0x1d1a03dc1b9006a) (w 0xb1a0d4c3d90942 0x2a44358855d08be 0x25443bf41d99722 0x80409d88130526)) (q (w 0x12b4338887d1036 0x6ac1cf858b0846 0xb2425181d90476 0xb2c46482fb042a) (w 0x21140d583d883b3 0xb3416581d90942 0xd417d82c91192 0x76603d8023011e))))) (q (q (q (q (w 0x7f64e684a118c9 0x23242518c4f07b1 0x1f2424188ec84e3 0x128444087250dd6) (w 0xe7c0fe82c904e2 0x1a7c47d41fd8596 0x51401981fc84e3 0x6e403d81d90282)) (q (w 0x1ee04780350b46 0x1ca407b89310271 0xbea0ecc1bb0282 0x1f7c3cb81d915e6) (w 0x7f41708be483fb 0x15f43e141fd85ba 0x12bc2ad8c1d132e 0x9ec471827304f2))) (q (q (w 0x148e5bc882084f3 0x148c4ad823917c9 0x1f8c17d821504f2 0x1e5c0dd81d903fa) (w 0x1f7c011808f006a 0x233a011c07b0f06 0x30042d4857d0c06 0xb343778b790fee)) (q (w 0xd416787e312b6 0x7641658be483b3 0x1e0c3ef80350592 0x26d20ecc02300f6) (w 0x12843e781fd886a 0x6e43f180330f86 0x8c0ec81410e52 0xd42d1807b0fbe)))) (q (q (q (w 0x236c07b872c8047 0xae412182a1018a 0x242430a407b857a 0x2f3c39f81bb00f6) (w 0x85417082dd05c6 0x2f6c5ac407b85f6 0x1ec0d581a30373 0x236a0ecc2fb05ba)) (q (w 0x39450f42798022 0xb74464827910f2 0xd404781d905c2 0x310c0b940e58046) (w 0x9c20ecc7f30e5e 0x1d7c0dd8b01073e 0x256c16d8bd3179e 0x51417d821503e2))) (q (q (w 0x2dd405788c484e3 0x10d617588b502ea 0xbec0f8821504e2 0xd4011808f028a) (w 0x108c60a427181ca 0x68c15280af0b16 0x50417d89e90356 0x6ec512454b873e)) (q (w 0x17742ff85d910ca 0x180c45987928c07 0x2bc066813b118e 0x21d60dd8aea8c2b) (w 0xa94121817515e2 0x236e1cf86150542 0x21d44048bc30f41 0xa9412181750402)))))))) (q (q (q (q (q (q (q (w 0xe7c46d86150542 0x394138854b03b2 0x39601a8023011e 0xe7c2d441d98962) (w 0x1d7c5e7872d0906 0xbec165821504f2 0xb340a2895b0592 0x12c62418bec84e3)) (q (w 0x2bc06687cd0e4a 0x18563f38bc08a97 0x1bc611186f11781 0x233c2508c230f99) (w 0x180444488530956 0x185437882010bfa 0xcc2a582a502ea 0xe7c2d182fb0596))) (q (q (w 0x225a30ac2cd04e2 0x8fc0d581a314ba 0x76430a82710596 0xd4047802301ca) (w 0x504624872881cb 0x8fe17d860303b3 0x164c317853b0fc1 0x1a243658b47148e)) (q (w 0x9cc3f18b010a1e 0x256c11c8be500f6 0x8fc10a81bb028a 0x2a3a03dc7df0f2e) (w 0xb8c2fe872910ca 0x1ec29187e31062 0x1e5c0dd823f042a 0x23c01187df006a)))) (q (q (q (w 0x1284467407b81ca 0x1f0c5bc87f70b52 0xbec3f18033028a 0xd416685a3059e) (w 0x8e41648be4847f 0xa7a138c14512b6 0x168c4f481a309e6 0xca279c03504e2)) (q (w 0x12843e184f3059e 0x9c437783230f9e 0x1ec1668729047e 0x168c01180e50fbe) (w 0x14946224023806a 0x1ee01a895b06f2 0x21140488951139d 0x2cda072c2fb0356))) (q (q (w 0x190411fc38d062a 0x392138cc490bba 0x8c03d89e9073e 0x2de4138407b806a) (w 0x1ca44ad81ab0346 0xb7403d879717ca 0xbec0f8802305c6 0x12d4471407b806a)) (q (w 0x8fa138ca5f01cb 0x2a4211fc8250c86 0x2e446228b81098a 0x30425844f38b46) (w 0x2441388c668963 0xe7c4a8823e84e3 0x13cc4ad81ab0346 0x7c4011809104e2))))) (q (q (q (q (w 0x8fe03d803505f6 0x2112138c27b1119 0x8fc13884f30356 0xd417d81f10046) (w 0x15243f0423f80f6 0x2e040ca84af096a 0x6cc0bc85b110ee 0x40c07f82b70362)) (q (w 0x1a9409e81ff0402 0x18bc369888b10fa 0x2445fb857d104a 0x1ee43a685a30946) (w 0x13ca09ec7970f06 0x1f8425a88e30b96 0x12843e78107043e 0x8fc3c18797027a))) (q (q (w 0xbec0f8821500f6 0x1ee01a808f0046 0x161c4c8859918a1 0xe7c40988c90846) (w 0x142209ec2dd05c2 0x254409e41798446 0x1ec0a280230122 0x313c5f1413d806a)) (q (w 0xb842eb86670956 0x1284188803505ba 0x8fe4e9871e832b 0xe7c0a0819517b2) (w 0x4f4250803500f6 0x3dc1a489c2827b 0x50409e807c832b 0x1f601a807b028a)))) (q (q (q (w 0x143459b84e50a65 0x6c40ba83150a0e 0x7fc10089b30692 0x17fc3fb8b791386) (w 0x76407b85dd119a 0x1f43cb87290dde 0x168c03d8141028a 0x1ee01a808f0046)) (q (w 0x19cc28581950025 0x2a440058011001e 0x1cfc5c881d7098a 0x2dc41ec40138b46) (w 0x1cb203ecb910b46 0x128454887470962 0x2f943af807d1702 0xb241658ac71722))) (q (q (w 0x8c16685a3059e 0x256a09ec07b006a 0x313c2514195828a 0x25bc5184271827a) (w 0x6ac2c585850882 0x6ba15bc16b0b46 0x162c10080e702ea 0x281c33884e510fa)) (q (w 0x1bac24182230956 0xbec01987250f9a 0xb341cf85a3056e 0x120c53c4033832a) (w 0x2b3c167803281cf 0x23c01182710942 0xce01a813d00f6 0xde462284c504f1)))))) (q (q (q (q (q (w 0x2314047407b85ba 0x5d415080af042a 0x1ec27988b504e6 0x7c401a80230066) (w 0x1ee170807a827b 0x9ec1398bb70541 0x26c4062815684e3 0x2b620abc2a1053e)) (q (w 0x1b720a3c2a5028e 0xade11186e501ee 0x1b6415b8b4b0715 0xd240ab814702ea) (w 0x7dc0f688d1130e 0x168c1cf827109e6 0x4f417d81450282 0xcc251807b011e))) (q (q (w 0x2cda03dc0350046 0x14dc10084e502ea 0x26cc46685ff062a 0x2de40ec80f70bba) (w 0x1ec3cb87290fee 0x4f417d81450282 0x1ee04780350046 0x270a0a3c39f1341)) (q (w 0x233c0a386ef117e 0x4c46882e10692 0x1ec2508b8d04e6 0x4f417d8141028a) (w 0xd401180330b46 0x130c5c789888027 0x9e45c8807d0616 0xb342d182c90596)))) (q (q (q (w 0xd401980230026 0x1ee0668a1e8027 0x1f601980130946 0x59209ecba716b1) (w 0x5ac09e414786ba 0x1f4250818512ce 0x1f600980230066 0x7544c3838300a1)) (q (w 0x5a41678165022e 0x232c03d84a3028e 0x654033807d12ce 0xd401180330026) (w 0xb8416e82788027 0xce05789488047 0x1c9c3ec859d0381 0x25944c840358f2a))) (q (q (w 0x2e4433b40678b46 0x2c3a5407b8022 0x6e203ec011001e 0xb7409ec18509d6) (w 0x2512011c023059e 0x1be4380839f01ee 0x55e41b8138828f 0x7e40098b5f0045)) (q (w 0x1284188802282cb 0x1f4c03e402382ca 0x206c609820080fb 0xb8c011416590fa) (w 0x65625087a48047 0xb443d3882f0f1d 0x6e648387a50942 0x199c57a84231459))))) (q (q (q (q (w 0x8c38181b90bae 0x2132138c1f90026 0x1e9425087a7105e 0x2782185c81b120e) (w 0x9c458d830b0ce2 0x8c381858d05ce 0x652138c1f90026 0x65625687a70856)) (q (w 0xc2e4838ac90d35 0x199c1cf84fd0329 0x9c4390830b0bae 0x7e400980230e06) (w 0x2a7c0f78a1c8047 0x92c2508156832b 0x128461087cc82af 0x206c0ab424b919e))) (q (q (w 0x9c612584a90ce2 0x12b4254847116d5 0xe0e272890a8617 0x29e20a3ca61028d) (w 0x233c01a44b18496 0x13ce40d882e806b 0x2ca453c45078ce2 0x1c5421587cc8a4b)) (q (w 0x6ac52e8a3c8a67 0x75c1b0453b8346 0x3404c852708ce 0x3540e1830d07be) (w 0x13a420684430946 0x26c42c38585099a 0x9cc13d88b50542 0x9c20ebc5a302de)))) (q (q (q (w 0x51e0fc8013028e 0x12c2073c0e70df1 0x39e29980e70856 0xd40fc80130942) (w 0x3dc3804035828e 0x55c09c89070df2 0x4c01a86711036 0x5ca01ac2df03f2)) (q (w 0x113c0dd834911a2 0x217c11f8107057a 0x19c4333881b0b7a 0xd42228b290a4a) (w 0x23240eb827905be 0xd60fc80130b46 0xb2c0a3c8c904f1 0xd601a81578592))) (q (q (w 0x285a0ebc23b1869 0x1f5211fc4670692 0x29f40d881bb08b2 0x8fc25187950572) (w 0xbec5a78551025e 0x90c2c58585147a 0xa9415081a70346 0x4e409d80f3015e)) (q (w 0xb340b6816b0b46 0x2bd4338881b0b7a 0x8fe01a88f5006a 0x161c2c2840d116d) (w 0x2224508812684e3 0x49e33886691036 0x157c09388f50615 0x8fc22284a304e2))))))) (q (q (q (q (q (q (w 0x49e166803503ae 0x29720ebc16b0a75 0x9745e4423f830a 0x206c09c80f30b9a) (w 0x49c1758af50ce2 0x9c601a816902d6 0x69c0738c710549 0x4c2508271130a)) (q (w 0x39e01a812703f2 0x39c4678a2b17d9 0x5ac09382eb02da 0x1cca01ac03502d2) (w 0x22d45ac40e79592 0x5b60578bec824f 0x1c0c2508a610c19 0x12a2138c1f90026))) (q (q (w 0x9c43d384710a0e 0x20ba138c78f0f66 0x1e9c185c4711882 0x9c421587a50942) (w 0x4c3d9878f0e06 0x9c6011803503f2 0xd241a781950f5d 0x120c168872086c3)) (q (w 0x10ac48f89068963 0x4c38184a10f4a 0x2b24390452583f2 0x29d425441b98372) (w 0x1e9c0dc85d70cce 0x1ecc13d84b10a4a 0x4c01180350e06 0xb5439041b983f2)))) (q (q (q (w 0x14ee3d984830963 0x7fc101819302f5 0x206c56484b08327 0x14ec3d384a90ce2) (w 0xe2a258c023006a 0x16cc1a886330726 0x4e404680b3020a 0x199c40d88a70276)) (q (w 0x10bc2188a790ce2 0x14ec29287a70962 0x4c38181b91636 0x1eac3d1874103f2) (w 0x6e61388023006a 0x1c0c1a8c42b14c1 0x4c01180350963 0x206c2b8452583f2))) (q (q (w 0x11c43d684a90ce2 0xa9229dc7b30f4e 0x108c2c581a702da 0x12843d384710a76) (w 0xd43d985250f4a 0x9c40dc81690046 0xa840c780d48047 0x23243584035853e)) (q (w 0x6e61cf8c1482db 0xde4138c6b11141 0x14962b4893305ba 0xd426b899b0021) (w 0x232412e8a5d0596 0xde455740358b4a 0x2f6c2f683430886 0xbbc011898e86f3))))) (q (q (q (q (w 0x15c60b5882a8a77 0x166614f84d70ab9 0x21b22cec4c912e5 0x10822e5c58b099e) (w 0x137a26cc2a509b2 0x160414e85cd881e 0x16642ce8b9d0b96 0x180e26c85cb878a)) (q (w 0x2dcc10a8223186d 0x14ec3e4850f1042 0xd443e68793073e 0xf1430185a48c1b) (w 0x180e30682ef0046 0x18361d482231041 0x1f043e6830b0f25 0x1856268858a8617))) (q (q (w 0x19ce150829f136e 0x161420484d10549 0x16943398b4f0b0e 0x162c26784188cef) (w 0x1a6c2c085cc8d37 0x166414e859d0aae 0xc2c2d2867709b2 0xbbc01183510c06)) (q (w 0x17365a785848617 0x180e3d081070fb1 0x19de16f82db16ed 0xd42e586730b31) (w 0xd634585a504ba 0x19ce06780d102b9 0xc2c12e88290069 0xd606c82ef0046)))) (q (q (q (w 0x16942688a711479 0xc2e14f82ef0046 0x186624180f70c31 0x99a185c0350615) (w 0xd4185809b04e6 0x1a6e16f8a288617 0x1bd2378cb7b1479 0x13442d2472d8742)) (q (w 0x8c15286f10ebf 0x6ec3f947d385de 0xc2c3e947e78f42 0xb2c5c9430b806a) (w 0xb242688a3c8fa7 0x2bc0dc482b8b4a 0x20dc41582a4906f 0x1f4a426c2ef0046))) (q (q (w 0x225e15088779192 0x213618580351099 0x2f223e9c7d3053d 0xe8450a48b782d6) (w 0x20ac3e948db8cce 0xd417780231192 0xd642688f50616 0xc2e007800b1729)) (q (w 0xa942ab85cb136d 0x13ac26884c906f2 0x16942b48bdb0bda 0x64a1bcc2ef0046) (w 0x19c42d8887d0be2 0xe7c50b84ad06a6 0x1f2405880b30376 0x1d143da81b90f26)))))) (q (q (q (q (q (w 0xd406c83788327 0x16c641c82a486a7 0x162c2c384d117f1 0x136426885cc8b97) (w 0x9fc4c781930b4a 0xa841a882ef0046 0x16920c9c837054a 0x8c0c984230b96)) (q (w 0x64e1a9803505de 0x64a1a9cb2b0f29 0x1bf201ac035059e 0x186437c82df05b6) (w 0x64e38087150e22 0x186436e44d9806a 0x172e28787730dca 0x173616d82df179d))) (q (q (w 0x19c4150881b0065 0x120c0e084a90486 0x1e743f985cd0e5e 0xb6c16f82788067) (w 0x22d43af85848b9b 0x2bbc36e45f18ada 0x172c11182b70dca 0x3dc1118612856f)) (q (w 0xadc3d087330dee 0x7c417d8145056f 0xcc2e685f105d6 0x8c4c788c909b2) (w 0x103c48b42eb85de 0x154426f84d9805a 0x13ac152829f0b0a 0xbac2e5c1851322)))) (q (q (q (w 0x17c607c879485d7 0x10d22e6c8c90b99 0x51417d82150472 0x64c2e68033056e) (w 0xbac2b880350a76 0x8e606289268067 0x41c0dd8931105d 0xbec0f88c3c856f)) (q (w 0x22cc46342eb828a 0x3022309c39f086b 0x162c2d2861309a2 0xbbc01180330846) (w 0x1f34306879289a3 0x16c2306c7c90dd6 0x134430645b1819a 0x14ec4c881930b62))) (q (q (w 0x8c0198423006a 0x64c2e682eb05de 0x108c01a89910b0e 0x16c2019c53b0066) (w 0xb8c0194193887a 0xde61bc803285d7 0x15c417082dd0df9 0xde601a83790066)) (q (w 0x10f407186990a49 0x13ac27484c9087e 0x23245ed85ed0ad2 0xbbc01185a506f2) (w 0x5d447044c98066 0x222c43e82a502e6 0x231c412862f015e 0x13461118a1882e7))))) (q (q (q (q (w 0x24ec0c98571052d 0x5ca14bc2ef0046 0xbbc011898f05d6 0x64c07a879282e7) (w 0x8c14b81730e3e 0xbac1bc84c905de 0xb2c37e40338066 0xca07ac5cb0592)) (q (w 0x22dc44b4173859a 0xcc07a8bed015e 0x1c540b986f90906 0x3c54e4035806a) (w 0x169416582c90b32 0x61412e82a11192 0xb2c5e040f594ba 0xcc166893b0a96))) (q (q (w 0x20ac33782a482e7 0xbbc011803302e6 0xcc01a80f51192 0x137201ac2ef0046) (w 0x7fa07ac1850356 0xb3c01941739076 0x2d543e44033806a 0x1be42158724806b)) (q (w 0xe2175c483052f 0x21603f80850682 0x1b821a0c4a1173d 0x14a40ca437983f2) (w 0x132616c8c10832b 0x19a292c52d1085 0x14b454a406789d6 0x152e2d189108a77)))) (q (q (q (w 0x2d722ccc4bb0cfd 0x12f428c45cb8a5a 0x17360b588788a33 0xe2a09ec16b0279) (w 0xc3452d460d8742 0xf8659983cf07c2 0x27d20f7c1ef1521 0x143c3ef461381fa)) (q (w 0xb2c1648b108c33 0x19fe16d8be48cdf 0x232416481d704f1 0x5ac32a41d783e2) (w 0x1b861d188208cab 0x93a3a2c25b02b5 0x14ac282424f800a 0x1e4e18a89d68ebf))) (q (q (w 0x1b823e9c16b17a9 0xf1423046e18446 0x20de07b82ba9057 0x148e3cb85230fbd) (w 0x27da339c0470ce5 0xebc10548398846 0x20ee11982fa875f 0x11cc53c88611681)) (q (w 0x94c58a484381fa 0x62c14f853b04b6 0x21e60ac8b80909b 0x20a44bc0cf1131) (w 0x2842043c087025a 0x2cba096c4710d86 0xb5c1c34899873e 0x238e62682c6870f))))))))) (q (q (q (q (q (q (q (q (w 0x3a2476c7630a6d 0x1a72074c0a7027e 0x19d43d3469d83a6 0x23d624884628ceb) (w 0x3aa484c25f1471 0x28c4c640eb8296 0x1ecc24187208147 0x244623584609217)) (q (w 0x27e04f80a10ab9 0xb1a48fc6c5092d 0x21fc0074927839e 0x96c0ed487f9626) (w 0x3408b8afe83b7 0x24ce1ad84609263 0x24ee1ad811708c9 0x24d2442c3c71109))) (q (q (w 0x88429849339266 0x254605a8710926b 0x13fa4b2c0af1391 0x59c43c49678376) (w 0x2bb4436487982ba 0x1f2447b87cc92df 0x26262dc86e2930f 0x2aa4cbc0f30575)) (q (w 0x2d043ec40ab812e 0x23dc3ea49b18fe6 0x22ac4d8844d1367 0x6642f249c39112) (w 0x2a940f084bf0c92 0x16541ea83bb05ea 0x143c3ab43bb85e6 0x1c843d387af0f66)))) (q (q (q (w 0x24e04983ba8eaf 0x1f7c3858bdd1251 0x2d446343bb8f06 0x267442e88f69253) (w 0x27363e787df17ba 0x2f744ce84f30cbd 0x218a279c7cf0fbe 0x1b0c4d949cf81fa)) (q (w 0x271e4e38bf08d87 0x26fa4d2c4c11349 0x236c255487190e2 0x19645a048db8742) (w 0x12d41c0891e937f 0x1844438491f80d2 0x2cba308c61d0c3e 0x1b0420c88a7062a))) (q (q (w 0xe7c2df88f70762 0xaf404982ba8b7f 0x19c433485bd1386 0x184453c884f14f2) (w 0x14e43aa87af020e 0x13e452a89a68127 0x229c34088cd165e 0x143c1cf86c10d8e)) (q (w 0x168c308c34f11ee 0x247c4e680930b7e 0x2d02049c46b07da 0x2d020e5c50f0396) (w 0x159a2dfc8f710ba 0x213e2ec86c790ca 0x21762c184cb0aad 0x2f3a438c0b517d9))))) (q (q (q (q (w 0x15b408382df0396 0x126c48f85870abe 0x24e049846b1322 0x11ac48f899f0fa9) (w 0x24e04987cf073e 0x41c48f87371361 0x11ac04987d90fc6 0x17162e2867a8127)) (q (w 0x26ca4cfcb61011d 0x2e424e1c6691112 0x50416d82df1076 0x274e1a78938939b) (w 0x19c433485bd0acd 0x129e279839f094e 0x129c23586c30f9d 0x129e049846b0846))) (q (q (w 0x129a279c82f0f9d 0x253c4ce44a7923e 0x1f643f9834f08d6 0x129c3f1891f0846) (w 0x26c2ae40938126 0x136a253c41b15b6 0x130426188c10822 0x15bc24c44c38b46)) (q (w 0x1a603484b50702 0x256224cc5ed0125 0x41c15d456789ca 0x156c2028b608adf) (w 0x16f404782bb0486 0x2d04431865f0376 0x1f7c3948bdd01fa 0x270422646c38ad2)))) (q (q (q (w 0x19c42de81070ade 0x108c254866710be 0x24c24c85690d86 0x14ec04746c388d6) (w 0xab43c0822110c7 0x854338862505e6 0x11ac3d389190952 0x1f3c21e87090846)) (q (w 0x1f2460c4990d86 0x230416e82e11862 0x124a361c0930d86 0x10e404986c31192) (w 0x88448c46c38932 0x1b0c03480929183 0x23c46087ac9233 0x1f744d2852b05c6))) (q (q (w 0x1b0c48c84950926 0x24c24c84230872 0x216c5f7409388d6 0x1b0e1a788da8933) (w 0x1b9a3eec18d1561 0x4e242dc7af0d86 0x20cc35948c1937e 0x253e4db82a09233)) (q (w 0x269632d868513a5 0x1e5a313c6270d0d 0x14b43ce87a10c22 0x274c46b88f68c23) (w 0x1bca46bc7e30fbe 0x161a379c88705aa 0x1db22a7c6f30a9e 0x2e42379c52d0302)))))) (q (q (q (q (q (w 0x102c44386f305aa 0x18445b0854f080a 0x634271454f88d6 0x2d220c6c52d0642) (w 0xb5463b876d8a5a 0x2b0c24b830f0252 0x11ac308854f0d8a 0x274a2a7c49b0126)) (q (w 0x1e843cb86118c4e 0x1af422646278f3a 0x26fe23589d08d7b 0x5ca4e0c6190fc5) (w 0x28dc3f949d186f2 0x156c0d8855f170e 0x12a43338681058e 0x108418a8a3293af))) (q (q (w 0x229c4eb826101a6 0x1eba4f0c4a90cce 0xec44cc834f17de 0x12a4338862513c2) (w 0x2fbc3d949e1895e 0x10144b989d693d3 0x108c21e88d713c2 0x23c27581291322)) (q (w 0xb541688b91047e 0x24c24d84af0c4e 0x216a4ebc54f08d6 0x2ff405783791096) (w 0x25fc4ff842106fa 0x168c35988d70aaa 0x1c190818709c2 0x2e44275808f13ae)))) (q (q (q (w 0xb4409882d5025e 0x12bc26086270252 0x153c24d809308d6 0x4c62878872825f) (w 0x1e843c78797011e 0x126447b437d8f3a 0x189e2a985868933 0x2b0c48c8991001d)) (q (w 0x13ac26f485b85aa 0x1c190800b15a2 0xc3c09482d510b6 0x216e235837d1586) (w 0x1aca46bc2d5001d 0x10741d88553137e 0xc8427185870056 0x24622a9c46b06fa))) (q (q (w 0x19c46b85530252 0x2b0c187885b0b46 0x2752094c46b06fa 0x1e0c565870b0442) (w 0x23dc3d7430f8f52 0x189444489e917de 0xc3c25486710cd2 0xc3e21e8423011e)) (q (w 0xc3c12e894f1249 0x1b1424b837d0252 0x24c235854f025e 0x12bc54941298936) (w 0x6043b686810416 0x16a403e86c1042a 0x14b416882d51366 0x4be1cf87d50a1e))))) (q (q (q (q (w 0x1f3c09788730ed5 0x1e543d387d50a1e 0x24c23581290fb2 0x1a4c2b341298936) (w 0x24dc45384230b16 0x1e5c1a7850f1406 0x11ac166879d0f42 0x4bc1668794825f)) (q (w 0x4a624d80930252 0x4be1c083771139 0x4a2187c2ad18d5 0x1cdc0614129923e) (w 0x1e5c3ca846b0e3e 0x124c53e8a3486fb 0x4a42b4837d092a 0xdf6049879d0f36))) (q (q (w 0x1eba24bc129033a 0x22e22a7c721098e 0xc8c3774553845a 0xc8e3e787290fbe) (w 0x1bf22d4c54f0f4d 0x2c6c5558aad061e 0x11ac61882d705a6 0x2d840478129092e)) (q (w 0x9c65c88270861f 0xc3e0948a57061d 0xb4c16b8c310351 0x125c187831107da) (w 0x4a424b82cf0252 0x6a6094849705b2 0xc3e1a78b170895 0x1a6094806906f9)))) (q (q (q (w 0x29f42768a090e7d 0x15a424a82e70926 0x4a404980690f36 0xb5c11f8b9080d3) (w 0x6a40348b0705a6 0x33c0ac40698252 0x2eca049c2a7166a 0x940c4412997a2)) (q (w 0x6262d18bbc804b 0x9cc0b682cb04c5 0x5b612b816c8353 0x1c7a153c479139d) (w 0xc463ca879d098e 0x1c4a1becb8f0fad 0x112e0a287e110e2 0x5d427a8b370fe1))) (q (q (w 0x12560ff853509ca 0x85411082fb0f61 0x131e13d8354892f 0x9fc4c88587121e) (w 0x22e2276c26d087a 0x133c20f80af12da 0x168c136843d0b16 0x1ec42968775092e)) (q (w 0x9b2276c7eb09da 0x5e437a4681908a 0x233451f87b1028a 0x107c057813b0bba) (w 0x13b434084e5099e 0x10f42d1852d0eea 0x1c8c34f417984da 0x2b4c29b829309db))))))) (q (q (q (q (q (q (w 0x1bd45cc82230d03 0x1dae1cf87e08d67 0x5143b584970d01 0x10f42c584e50d66) (w 0x8bc263449784da 0x161c13f899105f6 0xdf2263c26d087a 0x2e643f0873109fa)) (q (w 0x23c26381450282 0x5e413687eb092e 0x1a7c1458722892f 0x2e6411688dd13f6) (w 0x131e24b87b10dea 0x4ea1bec47306f9 0x206c179879b8516 0xdf453c86710c4a))) (q (q (w 0x131c09f87310fc2 0x139424b87b102f2 0x131e136843d0b16 0x2524148828b11b1) (w 0x1e7c39880f7064a 0x22763c9838c90b7 0x1e6e241860b0f35 0x223413e83eb0aed)) (q (w 0x131c136843d01da 0x1b2417945778b1a 0x298c02a81328d93 0x9ec2c484e9006e) (w 0xb443cf85e30fae 0x31c33280af0fd6 0x5ac1cf85770196 0x10f42638b670152)))) (q (q (q (w 0x11c43eb48d984da 0x23640798111026a 0x32c0638665015e 0x2366136839f0aee) (w 0xe7c241879b0d91 0x19a444489f88d93 0x9b421e8a790f37 0x8c411a835491bb)) (q (w 0x18409980e100fe 0x8b4425405580aa 0x1f5c08880550dea 0x236446e846b08e2) (w 0x28fc04786c90e62 0x2bc06380cb0cca 0x1ec413687eb0aee 0x1f8413f84c7092e))) (q (q (w 0x9b421e87fc80ab 0x32e16b885a80ff 0x1ec43f58a2d06aa 0x1fd413f8991092e) (w 0x124c136843d00aa 0x1fac02a87f500fe 0xd5417380ca80ff 0x9fc3f5859f04f6)) (q (w 0x1fc24b87b10197 0x10f402a87f51322 0x147438c40e184da 0xd5403f80e10a42) (w 0x1543fa8991145a 0x1fac136843d04fe 0x12cc28e80ca81c3 0x1ec40bc80e11426))))) (q (q (q (q (w 0x28b41aa807f092e 0x9fc02a87f51322 0x1563f5826d087a 0x1fe30e85d71079) (w 0x32e21784310c65 0x12b4338881b1079 0x1c4c03f8bf081c3 0x18d4000407f80aa)) (q (w 0x10c431685e70c72 0x29e4256847b08e2 0x199c4d3838d0716 0x17742eb88cd0c82) (w 0x183c22540018276 0x43f041798286 0x162c27283ab06ca 0x1ef43f48391067a))) (q (q (w 0x15438980b50afa 0x2c3417d40018fea 0x162a249c08f067b 0xcf43d84347868e) (w 0x1f842418870867b 0x161a24bc05b0e62 0x125c1aa857514ce 0x15438987eb068e)) (q (w 0xd1e3fa827f1322 0x8542c584e50d01 0x23a1a3c76b068e 0xcf637a8347067a) (w 0x419e81790fc1 0x1bd403f87b10fea 0x18d400a831a8003 0x107c55a85e701a6)))) (q (q (q (w 0x12b418a83490862 0x1904333838d0716 0x128409d85dd0bae 0x11cc23e839f0fae) (w 0x1f84398846b0902 0x1ef43f481430896 0x1c4c05a857d04da 0x9fc03f87b100aa)) (q (w 0x256427a87f882f3 0x16b410e821909ce 0xc6c00d8493118a 0x179c33e868d0c6a) (w 0xda421784310c62 0xe341c58a79095a 0x175c46686410cce 0x1dac3f0883d0bba))) (q (q (w 0x1fa4000858d02f2 0x1c4c05a857d0f7a 0x1bd403f87b100aa 0x1f841cf80e08003) (w 0x15438980010846 0xb7c16d83548003 0x1f8453c837d0e62 0x9b43f5852d0de6)) (q (w 0xe3418a85d70cce 0x2d409d85dd0c82 0x41d180550e26 0x6e13f807f0f62) (w 0x88c35984951189 0xe2c18a801b0eea 0x23342ff8641071a 0x1b41d1813b0bba)))))) (q (q (q (q (q (w 0x15438980b50002 0xd3c0dd88588003 0x85402180848037 0x1fe10a886280ab) (w 0x21610a822310c5 0x1fe17a8bef00fd 0x38611080b71095 0x4ea0bccb530b0d)) (q (w 0x175c453833d913a 0xcc11087b0868f 0xdf63f080010f16 0x12ac1b881a113bd) (w 0x199c29a853700ea 0x17742eb88cd0b8e 0x1bd404283a90276 0x1e2c3f087bd0fd2))) (q (q (w 0x5e45ac40858002 0xbec3f7808e8343 0x1fa225c1450066 0x124e2eb847d8c3a) (w 0x112c3d884958276 0x1fac000878b0fc2 0x1f842128429010a 0x1942042cb5707ee)) (q (w 0x21406c84330afe 0x23543d844338002 0x1f84000878b0066 0x65c1d28ba48897) (w 0xbdc33c88950c42 0x2cc06e803f0b4e 0x80409c81ff0162 0x112c2eb88090276)))) (q (q (q (w 0x1ef43f484330e26 0x1e2c01987b10eb2 0x12aa1d2c7e10002 0x682219c39308de) (w 0x16120d0c18b109a 0x2c345ac82770c96 0x14ec426829f042a 0xcc04787eb0316)) (q (w 0x43c587b10fc2 0x1fac0d042778846 0x1ec43f08033011e 0x68613b80010f16) (w 0x199c03a80df0959 0x175c11685530b8e 0x4ec37a872d0bba 0x37e0d087e100c2))) (q (q (w 0x1e2a13bc8ad1405 0x2a225c0010a76 0x9437981eb116a 0x62c14f8ad9005a) (w 0x43c587eb0a5a 0x1cb44a1444b8896 0x74c52580610276 0x14b40c58b210966)) (q (w 0x43c587cb010a 0x5e224bc0070fc2 0x99c25984e3081e 0x37c52581cf03a6) (w 0x34296818b053e 0x112c24b80cd0e26 0x2b8c000878b015e 0x16ca06fc0010f16))))) (q (q (q (q (w 0x44c5d4440f8162 0x7ee0fd813a8897 0x125e003800d01a9 0x1f8405780850371) (w 0x10bc1d244c78f96 0x37c3ba87e10862 0x10c4217886e874b 0xe2c25684ab06d2)) (q (w 0x1f843de87e9073e 0x131c066871307da 0x177432080010f16 0x2bc09d85d70cce) (w 0x5c01f85b2898f 0x4e410081ff011a 0x5e2eb88090276 0xd1c0ffc61d05e9))) (q (q (w 0xe9438980130a43 0x2143e584230342 0xdf4100408581be 0x21f435f80df0eea) (w 0x43c584ad0ce2 0x1662000c4c70fc2 0xe7c000419f833e 0xe7c04240018fc2)) (q (w 0x37c3ba837d0fc2 0xdfc5d540018002 0x37e28d8a7c810b 0x6861cf8baf0959) (w 0xdf611088930959 0x2bc571437f873e 0xe7c3b18534874b 0x154e03083e8898f)))) (q (q (q (w 0xa8412d8099058d 0x27459942c784b6 0x26944da409d822a 0x15de0c58a5c8aeb) (w 0xe2a2ccc0d10e85 0x62c27145c78c7a 0x8e01187a88c1f 0x1d1a316c8cd134d)) (q (w 0x192e11e863985a6 0x23a328c65908a1 0x2c5c146598402 0xc541c74679801e) (w 0x1a3604c87428d03 0x1e0c38588bf138d 0x5f42a546b38f52 0x1afe11089fa82fb))) (q (q (w 0x1b262d18b130421 0x4da426c5a311f1 0x6fc18243f987f2 0x22ac23b847508a2) (w 0x257c4968319062e 0x156a0dfc34f096e 0x260a182c27b04e6 0x13fa18bc4bf0972)) (q (w 0x6fa18cc15102aa 0xed425b831705fa 0xd3c4af86830632 0xc5e48386f8837f) (w 0xc6615286570b15 0x4ca23bc4710951 0x2bd43e144ff814e 0xd4e1a983108caf)))))))) (q (q (q (q (q (q (w 0x21663e4857d0f11 0x1f3242dc4cb0b05 0x1dfa431c50f05ae 0x2b0c3a345fb8bf6) (w 0x1f2425a8c290696 0x21be4498a788697 0x23ec1a5489d8f86 0x14d428689931102)) (q (w 0x2445b0839f08d6 0x227448e877f04da 0xd2e2fd808f0f86 0x143c43186390f99) (w 0x264416286c88bf7 0xb2c3a381810de6 0x1f0a162c7c716c2 0x108c440850f098e))) (q (q (w 0x1dfc136899117b6 0x1f0c2fd84c68c73 0x162c31c80910846 0xb241658746898f) (w 0x24426384eb0bf7 0xc4a263c34b0f4a 0x1d1c27481cd109a 0x14a44c787c7005e)) (q (w 0xd2c3d28ac3058a 0x12d428f856b0122 0x1dfc13684c70f92 0xb160098442805f) (w 0x14a401784eb0519 0x9b426387c9096a 0x2f7c0dc402f8efe 0xbec0a289850f86)))) (q (q (q (w 0x88411187a50dd6 0x13ac0178215011e 0xa448b89908697 0x1db42e586f30422) (w 0x5ac0b4834b0a5a 0x16fa014c02f042a 0x45442c8b0908f2 0x309c451888101e6)) (q (w 0xb5c42888330e4a 0xfa403082d503ee 0x1f745388747038a 0xbc10a822d0dd6) (w 0xa42fd87a50a5a 0xd2e048877f04da 0x220458485750e49 0x56416983cb05a2))) (q (q (w 0x133442c80470416 0x221c56184af1836 0x8b437587dd0696 0x9b401485fb0f4a) (w 0xbc10a80910efe 0x27c61344c78a5a 0xb5c26688511066 0xfa4105806105aa)) (q (w 0x1f742638747038a 0x1e94116834b0dd6 0x1dfc136852d0bf6 0xa401782150122) (w 0x92e1258bec84db 0x23c11085fb0f49 0x244017802904da 0xbe3b6808e8053))))) (q (q (q (q (w 0x2b140d589ad09c1 0x17ea136c1810a5a 0x29e211dc2fb0476 0x2a6c392434b88e2) (w 0x1bac0488029059a 0x131c16787cc898f 0x51422b44c78122 0xa404884c70476)) (q (w 0x88401488008477 0x115e3b4823b0f4a 0x203a263c4230cad 0x9ec3a340298052) (w 0x162a2fdc9910b0e 0x82c2828639899a 0x14ac2fd81f103ee 0x115e048845703a2))) (q (q (w 0x115c3e4850f0ee1 0x131c3e680290d82 0x192a22bc0290cce 0x131c04882d71322) (w 0xa6014866708ae 0xa2048c473089d 0x120c4c340298476 0x209211dc7250f9a)) (q (w 0xb4458c444f8c86 0x25ac2cb445785aa 0x10942148632898f 0xe6c1ca86328a0b) (w 0x24607e80908bf7 0x1b62325c4b51575 0x2bec5254657869e 0x18412046c98a5a)))) (q (q (q (w 0x73c023c0470426 0x264426c86f28427 0x1c962eb81368dd7 0x1da6393899d0e3d) (w 0x1dc62bd824d12f1 0x219a0ebc1d705f5 0xef23bfc83701ee 0xef6200840307a6)) (q (w 0x131c2c983db0ac9 0x1cc21e9c80f0d82 0x171c29a440181ee 0x45435a8b328807) (w 0x215425645c7801a 0x1f1e15689d48d6b 0x1e6077807901d9 0x22da428ca030fc5))) (q (q (w 0x215612e8877059e 0x2eac19f830d0a4d 0x13ac25984d90b12 0x9740b4876d0de6) (w 0x84a431c049039e 0x218c296853b03e2 0xb12109c855053a 0x3442514863881a)) (q (w 0x21de2bc88c690cf 0x92a443c7e10f86 0x221c46380010af2 0x73416b88670896) (w 0x78c27584b31722 0x9742d188c909c6 0x34414e80af04a6 0x8ea0f1c745005a)))))) (q (q (q (q (q (w 0x1b044e580010af2 0xf8407981130e4a 0x96c2d280af0a52 0x78c3a280d104ba) (w 0x92e21586da8477 0x119447785010b3d 0x166c0e1450188c6 0xf820e1c2c30a02)) (q (w 0x169411d81c30586 0x344064825b04ba 0xffa0e1c74503c6 0x1b4c326881116d2) (w 0xf8611088fa8477 0x221a1ffc5790001 0x1d14068825d015e 0x190453d41c38386))) (q (q (w 0x4ec1ff85dd0f92 0x3843d34501918e 0x14a428087090f82 0x78c0e180c90b4a) (w 0x974057874501a2 0x14061ff88c681c3 0x34405780e1110d 0x78c4cf874504ba)) (q (w 0x2c54160820881c3 0x108c35189f283c7 0xffc09d8a230bb2 0x1f0c38587cf076a) (w 0x90c04780330fc2 0x34412e81c3015e 0x38446481e30192 0x94c14e87451772)))) (q (q (q (w 0xdd404240e184b6 0x29f454380d4810b 0x43e0878ba88387 0x78e3d489c11269) (w 0x1f243d284990f99 0xf9c1a2844286eb 0x6be2c58585035e 0x292a1a2c3e307a1)) (q (w 0x84e07081cf0426 0x38446486eb070d 0xe1a109c08f0426 0x10244d143b59322) (w 0x2c8420b84e287a3 0x8843d943e38b46 0x126c1e8893087cf 0x218c2758387021e))) (q (q (w 0x70c1f2834306ee 0x1c57b85870b0a 0x128406a410f9192 0xe1c5cb43438026) (w 0x118c0e189910b0e 0x232400383431276 0x181c1a285868687 0xb2c2808374868b)) (q (w 0x264426786b10832 0x162c1a288c9015e 0x43c1a188cf0b4a 0x84c0fc82c30582) (w 0x97412d825301c2 0x232407083b5131e 0xde4425802286eb 0x7c40fa8149003e))))) (q (q (q (w 0xeac4c886b10596 0xed419f8309061a 0x2bc2c383750026 0x38410981f91192) (w 0x884425401f84a6 0x2bc4c785a9067f 0x70c186830710c6 0x233c003801f1192)) (q (w 0xb0c160810f0686 0x96c070821303f2 0x1a82070c25304ba 0x232451e80e10596) (w 0x1ea2070c25d04a6 0x4ec0dc85d711aa 0x7c21180e1059e 0x2ea200fc213015e))) (q (q (w 0x94c00f82d91792 0x97416082c31192 0x4ec456838e803f 0x43e1cf8b7881c3) (w 0x70e2d181d515f1 0x4a20eac18b0311 0x75600f81d51192 0x2f02109c01f0549)) (w 0xd0e00f82c39192 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16241320050),(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,14966702233),(11,15238852613418789494818),(13,3948013103324359688239),(14,15532473782929555783687),(15,102816619585687),(17,1004408282301333551),(18,8781474434036232544391),(20,14362787926),(23,15167987758),(25,106115153797167),(26,1053959970750283865),(35,589317493596317651456383828107),(42,3407841001077535926276414782881841),(51,124259780976809),(52,133605495619799),(60,7969682573058819367055),(61,73450656238788712510881960),(62,981883686357368922),(63,21476335681),(66,129206643695786),(67,7674638254518985408648),(71,1425454),(72,12765583798203610259485),(73,64986515114354248252702858),(78,70730351788215666627207306),(79,133605830647955),(81,14161469587),(82,136125575894832257351907518491613175422997),(85,954879131560116373),(97,1558304301452582941),(101,123314123386405014953541657),(111,9335119983616638787799),(112,4966629398),(113,9003105606939157643476),(114,16309379253),(115,1288168042363060315),(116,5792966772361025167496),(117,534848131166699065170480726152),(122,1071980968410489001),(132,1825580289944514897476308764278790),(133,707150362641645626),(135,1179729),(140,119857237680263),(146,1950159254032089135),(147,133053390708902),(148,8412557571358933221526),(149,981902378725490711),(150,563013731606028376),(151,1058467422225785007),(152,4612167956920005042223),(154,436899746758737942),(158,139100704661673),(163,100617394946216),(171,106115422937256),(172,94018043199622),(173,98416089710726),(174,124804368777350),(177,14905419600110310195234),(178,238056548728879),(179,95117554827398),(182,1094475326778867880),(185,26391433527322),(188,118759538204838),(189,1324087979945549830),(190,1004403334030155945),(191,8781442908838773792903),(196,1004398935782244491),(198,124259243778183),(200,8781668101465398689926),(201,122060220588185),(202,133606435012781),(203,197919140020263),(206,139104530292918),(207,3874140545991747928098),(208,6510280774),(210,109962371203209),(212,869294795654496402),(214,193528878342224),(215,8560253117289855238296),(220,6510280726),(223,4612217506412517613655),(224,3959832605),(225,9298217483321826828427),(229,4612208494814209728538),(234,8228090130622106165387),(235,1135013221520302240),(236,10552406893410900508731),(237,626468388938756412872705859722),(238,589330187723269991831885373575),(241,111230473617506906588053551),(242,3166841946426044148032764345832170247262806042),(247,1067478468093370536),(253,26391433527318),(254,68726658129949),(255,27649384496),(259,100067437764751),(265,102816619585702),(271,63225878470682),(284,100617461899411),(285,549711571813461395793318174742),(286,117660630597718),(287,133603213631657),(293,5608458770086332391440),(295,1338782651207984607975840436797446),(296,4317051569788667977746),(300,1026919682966642856),(305,837769598330101906),(306,59380137992239),(307,1089973376486105234),(310,1504298494219067472),(311,4612122915974116999197),(312,9335147001362890719400),(314,116560246309013),(315,19261038666),(316,1026921332435419304),(320,921139219441961295988102955058),(326,1071984269831356585),(331,7895909108658951888924),(332,14351864157160289263626),(333,8966189605741135184006),(339,4612095886679368613917),(345,14462504088657352523800),(347,58829979476015),(353,102816619528342),(354,8228225255655572308142),(355,102816619511955),(372,7932789071164753059932),(373,64683287418149527574257753),(374,63228428910679),(386,16309174453),(389,1026919682631073959),(391,481935743771099216),(392,8634058113479888044090),(395,1288115265536188444),(396,1044952774650290342),(397,1468220762355195910),(399,133606435119305),(401,1053962170042286176),(402,10588967062403027492890),(411,133606435135689),(412,130857051955366),(413,62871485144761566481203340),(414,12323713192791696400464),(415,4362461206),(416,1094495120471548039),(417,102816619585708),(418,133055538421906),(419,1860108706391973968),(421,193522435891291),(424,6510272537),(425,1053962172055650362),(426,73148424621736776397291639),(427,12175328519691929477130),(431,1646745),(432,73451025056554050428428352),(435,21542690875),(439,4612122915974116933661),(446,436897547735801903),(447,53332220059695),(449,202325776670768),(451,1139536062601035915),(466,12282355735),(467,1657518184167383113),(470,1712272),(471,71939720181063231424790694),(473,601710798849949524908637053062),(476,12470404365078758055954),(477,579421831558026408699181621307),(478,6937420967582946143707958096347154),(480,133605831139541),(486,8966135553199758000274),(489,13724940605672165048372),(492,68916815340722098231640220),(496,13577366647032892629039),(497,1017936122473537670),(499,1135012667535532079),(500,8781492448434943303822),(503,436899747497435195),(504,436899197539819542),(506,12988012187403739127888),(508,1288094920208965658),(510,864791191932821568),(511,16241320023),(512,1089956879381520411),(513,59378997215280),(515,819738705199775883),(519,123615100178949695544049670),(537,193520556793933),(538,53332153073686),(539,1026940026482163865),(541,1071957328440713386),(547,1058473470210654343),(549,68916852234211894783967389),(551,2744438),(554,53331683188784),(555,71939498824637946537509021),(556,1071985919098724522),(557,133055739748507),(571,1585335794821455960),(574,27650351169),(585,19261743169),(586,12281454614),(587,117657945956491),(588,563008783467946031),(589,138553297944732),(590,59380608016476),(595,601707171592830304607492587702),(600,864774697849118784),(601,16242262243),(603,7919452230),(609,133606032531671),(611,68727396466780),(612,139099496489018),(616,468427693466443793),(620,14564253847),(627,197919140020264),(630,3022870),(633,157244793290811),(638,53332421509149),(639,66496823744058005826723980),(642,123314123386405015691821122),(643,23690174523),(644,202317119225873),(648,9335147001365508333783),(652,307042076882487431396084695084),(655,1099011915513610422),(656,8191327264449422172208),(657,70729023284838298934444079),(658,127558516924591),(659,138554371571884),(665,9298122867041077305433),(669,12282364079),(675,139103859138753),(677,1004403334030155942),(679,8633941003392607019072),(681,8781492448434943303819),(690,1675403390463148084),(691,202325776760929),(695,172629432950834),(696,133053390708905),(698,563008783870812189),(699,133603213631663),(703,1751965683640090678),(711,9335124487216131956941),(716,64986847178252377344000064),(718,133606703653043),(720,3473526),(723,14351864145614343323654),(725,14499438098204019736582),(726,25841342136342),(727,14315123789751604543522),(728,999917878961954969),(729,15089733908562725388294),(730,15089887040847405711394),(731,3449143),(732,563008782662639633),(733,157783140196390),(734,3547451),(735,563008783468159002),(736,14499591230488700059682),(738,2957581),(739,8634076146022420430995),(740,3547409),(741,8375632554165831827623),(742,1139529465464283305),(744,3416349),(745,3514653),(746,3547421),(747,3383583),(751,966682),(752,3547287),(753,4612122917624391098390),(754,14794739135668052885538),(755,14499591248083033849922),(756,1801505279541166134),(757,1765476482522202166),(758,16980533464),(759,3186983),(760,981886977240703003),(761,3350823),(762,35738087718941),(763,35737819095062),(764,7919558681),(765,1837523629186359362),(767,3481903),(769,1135026965348057115),(770,282280554095039643588122443794),(772,535981687810162711),(773,157786428899408),(774,183624952004625),(775,1071980969417171119),(776,4612167957470096621659),(777,3579078226249758760989),(778,16040788135),(779,6107390002),(780,128651249950816),(781,80273610948709),(786,3547457),(787,133605160018099),(788,34458075653734221088358466),(789,1837534076560130102),(790,1914098568290697313),(791,3539062),(792,14942313105852063088706),(793,15052993570294320398402),(795,212947450041573385342862573574),(796,15235481767),(798,3023183),(800,3481935),(801,3514703),(803,3187027),(805,8966176088345451774090),(807,3514711),(808,1292583126337929242),(809,123314123386407213708361757),(810,138554706895017),(811,58829979648026),(812,166037933129766),(814,3514715),(816,2515266406971510306941989988876316),(818,1089951383434608754),(822,1099011914909311159),(823,1089977225246474354),(825,589328073173028348253332357271),(826,8043645193034236928064),(827,68915892917942872001626246),(828,71939498793112199188775054),(831,869289297358069856),(832,22415990858),(833,3416427),(834,3481963),(837,133603213631638),(838,7084247865269100265536),(840,1053922586415644778),(842,1414189110826254383),(844,1139536064883155144),(845,1026926829188128907),(846,8781708649257690849419),(850,3449203),(851,119859250946183),(852,238050374803478),(856,1026919683100868776),(857,8043645207331847995488),(858,176478126538832),(859,7919378488),(860,563014831788654640),(861,59378997141552),(862,50583642456090),(863,468418346074177583),(865,481938492617351185),(866,133605831188693),(867,15385679000909204119611),(868,1017914132845117575),(870,64877696352336),(871,563014831117656144),(872,10133970992),(873,3440758),(874,64877696352273),(875,48384350666807),(876,5369315354),(879,4966629402),(880,563008781253206033),(884,837769592356388891),(888,1135040162575081622),(889,13288988841),(894,810742502202212376),(903,157238149439559),(908,9335106468968929001672),(909,9335115476168116633800),(913,3547158),(918,1089950282312065105),(922,13024374162285180715088),(923,23287570524),(925,819735405792378934),(927,837768498281513018),(929,864771402066083904),(930,842273747645841542),(931,963869287847886934),(933,981864992377716826),(935,80273610948704),(937,15090724729621026455562),(939,76170960693838416429187131),(941,2028456387322249135360833805762570),(943,1062978719843737770),(945,202866405605456),(948,104580127014836859749089308),(949,16241279057),(950,15168037033),(951,15090724729621026455581),(952,517946396431958042),(953,486442091975933969),(955,68916963058801972490772634),(959,32438948700182),(969,999917878961037335),(973,194078298841180),(994,64877293428758),(995,35737819283481),(1001,1089973376687399081),(1006,1071953480082661511),(1011,9298212957725321977899),(1015,1026926830194925743),(1019,95667176079409),(1020,13429788191944845393964),(1021,183624952004678),(1022,1769673),(1023,2629919),(1024,7919378480),(1025,157784281120816),(1026,102261024579611),(1027,133606435258566),(1028,3383599),(1029,119303521927194),(1030,2891798),(1031,3383414),(1032,64877696352344),(1033,64877696319568),(1034,29058670639),(1035,563008783803490351),(1036,563014831788851280),(1037,3547423),(1038,3547162),(1039,100617059246215),(1040,4612167947571941474351),(1041,175926222979119),(1042,3506294),(1043,100613233180719),(1044,12282380457),(1045,8966117539901095993546),(1046,193520556769297),(1047,19193880635),(1048,1360145915297792047),(1049,1094477525801844870),(1050,1094495120404332698),(1051,172627285393437),(1052,999917324843294803),(1053,106114617516192),(1054,19193585689),(1055,2629947),(1056,292766415130607658),(1057,481938492549980189),(1058,15571017881),(1059,139104530088114),(1060,13651694112460170485810),(1062,1094503917034250410),(1063,10589525541744720699451),(1064,183635354288202),(1065,3514721),(1066,106115422937267),(1067,176478126571600),(1068,1053959972763656298),(1069,134155654070471),(1070,1099011914238410951),(1071,3383643),(1072,2892123),(1074,3416379),(1076,1134987379708313724),(1077,539769061058762446553242501160),(1078,1094495120471548102),(1079,53332488495152),(1080,53332488413209),(1081,486442092244508719),(1082,481917599077490726),(1083,7718232086),(1084,9298230999063343480966),(1085,963875885588340800),(1086,3547439),(1087,589328374592813001318297878667),(1088,1135024766056366199),(1089,100617260753046),(1090,8191345281056015605907),(1091,133055269044246),(1092,3416445),(1093,3514655),(1094,16376324249),(1095,7919591483),(1096,27649646680),(1097,23689961520),(1098,14315123807345938333762),(1099,8191340775807120760979),(1100,1504261105924137030),(1101,8781708627814328426662),(1103,1089988770453708864),(1104,139104530219186),(1105,133606502391978),(1106,35737349513254),(1107,3383631),(1108,9335147005764158841032),(1109,3416411),(1111,19260899398),(1112,127556637876399),(1113,65427452125264),(1115,16913416361),(1116,35737886392342),(1117,15089887047994768236578),(1118,66196252509633430609363084),(1119,119857237196827),(1120,58830046847002),(1121,8781492448984833335435),(1122,26391433494550),(1123,966678),(1124,229),(1125,102816619372691),(1126,3481969),(1127,138553096110173),(1128,130857655943341),(1129,1414189110826229786),(1131,8412557569709195894923),(1133,53332488568849),(1135,2170465435547780508135207559380998),(1136,1360145915297783846),(1137,6899884008967802060847),(1138,71939720181062681064751242),(1139,292766414593671194),(1140,1071985919098314891),(1141,130853629173902),(1142,468427693466714160),(1144,64875145871402),(1145,1657384043010334767),(1146,9335052420824926757018),(1147,208915598762076),(1150,1026942225639629000),(1151,15571026037),(1152,7084387452663326171179),(1153,14496473193),(1154,1769577),(1155,19193847833),(1156,1094498968963309715),(1157,9298023790046486437952),(1158,1094477526070542490),(1159,12953428128),(1160,999919527894007901),(1161,58828234645551),(1162,19260776495),(1165,8966117539351138853014),(1166,24763703344),(1168,100615112966278),(1169,999919527894032538),(1170,1094498968359362743),(1171,842270998598467723),(1172,7919296537),(1173,1932093174248505367),(1175,59380608016472),(1177,8634076146574324023435),(1180,1630371791766306890),(1181,8191345281055344517259),(1182,157236270161942),(1183,1558304301117038621),(1184,8412526041763226640530),(1185,157786428866640),(1186,53332220182554),(1187,986388934245441670),(1188,157234122432534),(1189,68916704768357243251392650),(1190,12765709907790813421594),(1192,1053925882802397207),(1193,57179973886000),(1194,436897547735875654),(1195,436897547735482390),(1196,202317388120161),(1197,106114214789265),(1198,4612208495364770857040),(1199,3407990),(1200,563014831117631517),(1201,133605831123154),(1202,999917328870203415),(1203,13355924648406880313391),(1204,563014831117656152),(1205,3121270),(1207,73450656243293413999018188),(1208,133604757135541),(1209,133606233890995),(1210,190771777732688),(1211,64875145871386),(1213,23689642006),(1214,4612122917624391147568),(1215,999917878962176135),(1216,19193847863),(1217,531488535422451794),(1220,55011438017767638462636086),(1221,157236001693722),(1222,116010759110803),(1223,1925342),(1224,1769641),(1225,139104530301148),(1226,481920898216362031),(1227,172633727918130),(1228,3579082731499056414794),(1229,133605830877365),(1231,1818670),(1232,53332488618058),(1233,8191340772507713495179),(1235,1657393389530579041),(1236,1071986469458690123),(1237,1504253408939999259),(1238,22415990864),(1239,1441187618577834009),(1240,104581381609640741120475162),(1241,14020579458187220713562),(1243,119861331779735),(1244,35365286459720864111280180),(1245,64875548573744),(1246,1504267153238089755),(1248,138554169466976),(1249,13024455278206904926298),(1250,145657470096019569166547312004427082432546),(1251,35737819103257),(1252,999917328870326407),(1253,7919058966),(1254,1022423230030520473),(1256,864770296446795802),(1257,1630371791766306907),(1260,8966117539350199099539),(1261,8781442908838840983698),(1262,12281339927),(1265,102266796662930),(1266,16980443317),(1267,68727396532331),(1269,1657393389530579024),(1270,16980312277),(1271,999920078253801499),(1272,1022605575950266458566918889514),(1276,208921705816156),(1278,1558314196654506013),(1280,1765458337761648646),(1281,22415155274),(1282,1999017),(1283,57181114957872),(1284,16309223605),(1285,999917878961135687),(1286,73148203422957272563351750),(1287,1558361475721682970),(1289,130857052070089),(1291,6510280778),(1293,601707171482019217629267410998),(1294,133606502392010),(1295,12282306710),(1296,183624683593798),(1299,972846246170206300),(1302,16980312245),(1303,999917328870596743),(1304,1135041812513890484),(1305,22415155270),(1307,563013731606036568),(1309,102266259726474),(1310,138554707345588),(1311,65425304379439),(1312,7919640667),(1313,138554371547308),(1314,12282151047),(1316,1585335794821431325),(1317,100617059385486),(1318,999917878961684615),(1319,73148203431966121018425546),(1320,130857051168839),(1321,13577875619213606658119),(1324,999920078253408331),(1326,133603213631654),(1328,53332220239897),(1329,1026942225773822109),(1330,2150183021712667094620374800023562),(1332,12282175623),(1333,563009333559427101),(1334,19194372122),(1335,1589839395119964189),(1337,122060220735638),(1338,1998937),(1339,8781474434036165386382),(1340,23623114844),(1341,183625623281755),(1342,125358889951436),(1343,999917878961954951),(1345,202324635680816),(1346,4353949574180433748015),(1347,125358889861273),(1348,531483583861637167),(1349,7919640664),(1350,14563590241),(1352,1026919682631098536),(1355,1504251209648308247),(1356,16309354677),(1360,981884781506158646),(1361,15089733922307694616582),(1362,14020966716625669070901),(1363,117269494144196338226946082),(1364,175926222954521),(1365,139100771647584),(1366,819754099772031030),(1369,133606435135701),(1371,12281454639),(1372,1071984269831037097),(1374,869294794916208694),(1378,96768768688297),(1379,869297544634892342),(1380,19193880605),(1381,8006855301971831169081),(1382,166037463367727),(1383,14362787936),(1385,468418344933253158),(1386,8966144560948835467414),(1387,1135012671227568284),(1388,98416425255046),(1389,8966135548799832473746),(1390,1711436585663029293),(1391,1094498968963571890),(1392,73450582456316567458594962),(1393,12282355862),(1394,8781438389294415822982),(1395,1071980970557882503),(1396,73147133372170714242826386),(1402,23623114840),(1404,1135037963753504938),(1405,130857051480199),(1406,247614909629780805311978291224),(1409,1414162722278776874),(1410,289712427452832603640900894772),(1412,981902378725728346),(1413,6862891416342430941211),(1415,819714512789372982),(1416,1089970077414260850),(1421,864790096045736000),(1422,824256600088977543),(1423,102816283992218),(1424,1071980970490773638),(1425,1094505567106941094),(1426,1094505567107219622),(1427,71937949244090909535092874),(1429,837755298839748666),(1430,34458075653716626754568226),(1431,1504261105521393734),(1432,183625623232592),(1433,8634076146023963771018),(1434,968374537145409671),(1438,7919378479),(1439,8670969634721742692491),(1440,1558304301117038618),(1441,8191345281055680061597),(1442,1139544861982810317),(1443,13355929156955920621615),(1446,981896331680506002),(1447,134704335896755),(1448,1135035757280059467),(1452,1089973376687440038),(1453,15772401839),(1456,1818799),(1458,7121262966551994310710),(1462,702640713217220636),(1463,4362534934),(1466,12282405014),(1468,9664462929),(1470,12282380463),(1471,133602945179823),(1474,1558304301049856026),(1475,1630361895557619754),(1476,981870491076845706),(1477,71939498851665591682850984),(1478,118209782366361),(1479,15973703895),(1480,124806650757288),(1481,8412557571359201657000),(1485,61057653792573688533327926),(1488,123615100178949695544115210),(1489,8191345281055143190685),(1492,68915671624569631903293594),(1493,129758144315562),(1494,129758144053323),(1496,133603213631623),(1498,8412557571358731853959),(1500,12282093703),(1501,8781492450084345192587),(1503,118209782366355),(1506,35737819283503),(1507,71939166783244619765596315),(1509,1004423126850265222),(1510,531488535422320690),(1511,1053941280395296874),(1515,119857236893723),(1516,157244793782331),(1517,16980533480),(1518,119853948862539),(1519,117659959230487),(1520,8633913996085943459883),(1522,98967590600800),(1523,963872585039691799),(1524,12323478983612450865206),(1525,409860004905345066),(1526,6510313494),(1527,21475369007),(1528,175926222970905),(1529,166030618255402),(1533,13356005718149585920047),(1535,1099011913835569335),(1538,122408351372412926619615298),(1539,289712427268365154106437148706),(1541,94016163504178),(1542,123315045737123898500644930),(1543,837770148085809267),(1547,29058670640),(1548,55012581810496695578968118),(1550,563014831788802090),(1554,14351864159359312551942),(1555,76169411027718040785748122),(1557,29058883613),(1558,9298212975316300472413),(1559,19260776504),(1560,16980533417),(1561,7919591453),(1564,589330187723269991831885389990),(1567,27649646684),(1570,8707921672963121168558),(1571,563014831117565981),(1572,19193618461),(1573,7919558711),(1575,14429790361),(1577,12282150958),(1579,11677474865),(1581,5838921754),(1582,5838921750),(1583,712759),(1587,7919640663),(1591,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4c34f839f03c5 0x8c0478221024a 0x28f400f808f09ca 0x70c165825304ba) (w 0x9740ba8a3d099a 0xa940ea834304a6 0x133451e401f803e 0x7560e8875e8387)) (q (w 0x61446482c904f1 0x78e42a829f0596 0x94e2d18b8f00d1 0x1b142ab845301c5) (w 0xd0e119817c81c7 0x1cca1bac3f30719 0x14ea1bcc7a11892 0x195c3ef43ab845e))) (q (q (w 0xf4623886c2876b 0x5c629d81710fdd 0x9e20bcc40d02f1 0x5c41d588c90686) (w 0xc34162858a82e3 0xa7c29381a7060e 0x5c400980d50136 0x15ac5218442858b)) (q (w 0x69c2c58585147a 0x5c400982c5054a 0x1e5a162c8c904f2 0x311401987df10ea) (w 0x69c2c28a3d0aa2 0xa84152824302ea 0xd0e0f18171011e 0xd0c06a809b1051)))) (q (q (q (w 0x232413c8013058a 0x13ac0d742c582e2 0x5c400982c50306 0x3d20c1c8c904f2) (w 0x195414f85850aa2 0x168c0c181a30356 0x26420c1c8c904f2 0x232413c81af881a)) (q (w 0x232413c8a1f0306 0x23240f18279027a 0xb7c3bf87288307 0x1c2c25087c3016e) (w 0x78c3cb81710026 0x9e430b87ce84f3 0x231213cc1e30f2e 0x228c0e142c58fee))) (q (q (w 0x219446987df188a 0x7dc07b89490bb2 0xb7c39482e103da 0x5c40f18797011e) (w 0x90c15080af053e 0x23c019818304f2 0x143c3d7418382e2 0x14bc1f382210387)) (q (w 0xfe44fe42798a6e 0xd0e42f85d701f2 0x1fc39c43ab8c3a 0x12fc2b286ab0bca) (w 0x2a942cb81e907ba 0x1b0409181210b2a 0x15f407c83430b9e 0xbd40cc84790af2))))) (q (q (q (q (w 0xa9c3c7412385e6 0x12d40d883490cda 0x157c0e188a3143a 0x11e42cb85950a1a) (w 0x48c3bd83430d82 0x48e1ff857d0756 0xfba0e1c3150dbd 0xa9e3d481e988e2)) (q (w 0x8fc16a82d11635 0x1c843bd82a70f1e 0x8fe09183ff0afa 0x14b44418bbb1711) (w 0xa842eb8a6c854f 0xa9c0478bef0c3a 0x111416a8c2701e6 0x9740b7823f0b1a))) (q (q (w 0x19c453c42a787fe 0xb5438e434388e2 0x48c2be82a70757 0xa9e1d1838c8247) (w 0x67e298832f033d 0x4ec38783f70341 0x15f43c183431036 0x24944c683cc8687)) (q (w 0x26dc2c443dd84ba 0x1ec13d8b7512e2 0xfb452e8185099a 0xffc1ee84c107fe) (w 0x1114091834307da 0x48e26c84e080f7 0x1de2151c9730545 0x161a1a1c57d053e)))) (q (q (q (w 0x14c21eec3ff0aa2 0xf9629d821509da 0x13941f2833f011d 0x2bc091857d0ef2) (w 0x88448e85308247 0xa8c04784e507cb 0x143c1ee812315c6 0x15f43bc83430b3a)) (q (w 0x1ec1ff84b50f3a 0x305c3444123847e 0x1e74257822113a6 0x62c04783ff096a) (w 0x15f43bc823f0246 0xd2c3cb412380f6 0x23c1108c170ce2 0xa8e2be87790a4a))) (q (q (w 0x2c840038afb164d 0x6521a1c18b0a5a 0xfec3ce838f0692 0x305c19f850f0c8a) (w 0xd0c047822107ca 0xa8c27284eb0e7e 0x1ec3bc81231336 0x8fc1ff857d07da)) (q (w 0xc9c195852e80f7 0x65616781d68247 0xbec09381f102d9 0x23da093c29f12b6) (w 0x27744bb416d919e 0x84c14f41d79396 0x8fe0688a448427 0x23a151c11503b5)))))) (q (q (q (q (q (w 0x3415143278a5a 0xcfe0c282128547 0x84a1eec4a116c1 0x13140f743e5831e) (w 0xf9e5be801283df 0x225a1fcc52b0d39 0x128441544098942 0x11e62b4855688a7)) (q (w 0x2212262c5291649 0x94c07144ed8942 0x140629687dc81c7 0x272293c52d1571) (w 0x340ed409d801a 0x7560fb81d483b7 0x2992093c195024d 0xeec3e7419582a2))) (q (q (w 0x137c26c858a8777 0x137e2758185054a 0xd020dfc579037d 0x29f44b74565887a) (w 0xb5c1698b908b37 0x167e08b89268b3b 0x4ea078c14b01e1 0x6ec2d6414b84ee)) (q (w 0x16a65eb85f084ef 0x161a0a3c13d028d 0xb840a345cf84f6 0x17c63fb8200828f) (w 0x51e16782dd028d 0x1b843778143024d 0xb6c0c1898f0fbe 0x1e5c057877f0e52)))) (q (q (q (w 0xa7c10982a50486 0x51c04780330fc6 0xb7c41b8728824f 0x1f0c1ff895f10ca) (w 0x60c00884d30842 0x96c12a86f10f2e 0x2324121829d04be 0x28c0a3808f0066)) (q (w 0x263c13481828147 0x6ec41b87df0c0a 0x21940a187970e52 0x176429c82fb02ae) (w 0x16b410a8219043a 0xb14462813b110e 0x28c1508bbf015e 0x6140c7874f0116))) (q (q (w 0xcc3ed812702ea 0x29aa045c27f011e 0x55e1cf80a38a1e 0x22c0b8c17116c1) (w 0x49e0b881268117 0xc5413d88071461 0x13941c685850b16 0x17c43008ad30c86)) (q (w 0x5d43fb8b790a46 0x62c04780330fc6 0x31220b8c147024e 0x61433b87290b76) (w 0x2324045800d000e 0x62c04780330f2e 0x173a13dc12702ea 0x125c4c78183081a))))) (q (q (q (q (w 0x219441b82430542 0xbec0a28c490bb2 0x1ca43cb827b042a 0x1c0c281710cee) (w 0xcc464808b001a 0x5c6093818b011e 0x3ec242854104a1 0x1a545fd88f70b26)) (q (w 0x2194341888911a6 0x3ec2fe820281f7 0x5c430c87df0376 0x9fc3cb86770e52) (w 0x22c00680071192 0xcc3f1818502ea 0x51c093818b011e 0x33c0b3403383c6))) (q (q (w 0x15ac42e408b81a2 0xd4c48a8bd881a3 0x1ea433a854e81f7 0x26e42ca41278f4e) (w 0xe4c21781c1048a 0x1edc38487270f02 0x12ac25486c7065a 0x22ac44486671362)) (q (w 0xcc2ec85d70776 0x233c29c812717b2 0x1e220a3c31117ae 0x5c649f83f112a2) (w 0x60e384883d0f01 0x217c338881b02e2 0x270a0b8c4a90cce 0x36c09041c18942)))) (q (q (q (w 0xfc438887af04de 0xcc0e0893f01f2 0x19c42ea84a102e2 0x36e254866710be) (w 0x2f6a090cc2b0ce1 0x1f644c9850d0ace 0x233412984a10242 0x36e25480db0cd6)) (q (w 0xec45ff883d0e39 0x1c9c1a787691332 0x128406d872f0df2 0x199c42f86711036) (w 0x213c41740db8952 0x1c2405a87808243 0xbbc250814682e3 0x3b40a28036828f))) (q (q (w 0x168c1d940ed81de 0x155c2c0841c81df 0x70420286268383 0x97406985a309b6) (w 0x88409341e384c2 0xb2c04788cf140e 0x162c27284d30312 0x78c205841108f2)) (q (w 0x20cc18988d701de 0x168c0338a130d62 0x3be26183c10942 0x3c2075c03701d5) (w 0x235c2a98c6f006e 0x1ac400982cb0b46 0xe7c238895c806f 0x1a443a588690a1e))))))) (q (q (q (q (q (q (w 0x157c42284e5006e 0x984250855708f2 0x75421e85a31426 0x4c26180670d62) (w 0x9d4075403781de 0x20cc16588d70aa6 0x10f435880370826 0xf042d180671426)) (q (w 0xde07780130986 0x3ae29381ab1589 0x235c0ea85530645 0x4c0e780eb0d62) (w 0x1d3c26184a10b46 0x1ea2075c261006e 0x175c30e82cb17e2 0x1ac446b88bf026e))) (q (q (w 0x9843a784c30942 0x1e0c075870b016a 0xde033803704ba 0x1ea2075c83d0e15) (w 0x16dc14a82ad0596 0x1c2c05a80eb0bb6 0xd8450140eb8f06 0xa5415681a90f4e)) (q (w 0x176c2ee85b70c82 0x128405a82430276 0x138c0ba826104ba 0x16c04140ef8b46) (w 0x30c371871d0107 0x2fa43c483910742 0x80c10a81b10c96 0x22ac2ff86410402)))) (q (q (q (w 0x3c63c085d90bba 0x1e040788ac90755 0x5d412e84a101de 0x1be2077c5a309c6) (w 0x1b6a078c2d51592 0x183437c83910106 0x1c441a780c30716 0x80c10a81b10c96)) (q (w 0x22ac2ff86410402 0x1c2407885d90bba 0x8457d800701de 0x130c0c386b101d6) (w 0x168c19084e302ea 0xdc0c68013011e 0x86250824304ba 0x196c32089a710a1))) (q (q (w 0x3cc272834f08a2 0x269c3ec4037963e 0x113201bc4e5006e 0xdc3ea8c2d0e6e) (w 0x1a7a01bcb1f01e6 0x3cc4508037103a 0x168c20884db163e 0xde250855d0762)) (q (w 0x168c47481cd0c95 0x72c16a88ce8107 0xdc3e787e30fbe 0x2c7c07982d70106) (w 0x136c27181a70616 0x15742ac84110abe 0x130c25085a30042 0x7cc1d683848043))))) (q (q (q (q (w 0x71c02189db0462 0x1a9c5a6811b0322 0x1bdc4be86ec806f 0x143c20140438dce) (w 0x1b6446d8603185a 0x854118839f0086 0xd24024887f041e 0xeb40fb83848107)) (q (w 0x644041805100c2 0x69c185800700b2 0x2142028c4e309b6 0x30b42388641069e) (w 0x16609c86bd0bba 0x17743ea862d0fb1 0x2284272813900b2 0x1e540b8827680b3))) (q (q (w 0xc3c3ce40838faa 0xe7c041810708e2 0x16645080590c06 0x6344a0805102cd) (w 0x104c15080371142 0xc2c1e08a130626 0x138c26184db034e 0x842ae83c90822)) (q (w 0xde2d184a104a6 0xdc0098059011d 0x104c15081750762 0x157420884e309b6) (w 0xde2d184a10042 0xdc028c1ed1099 0xc2c1e08a130626 0x138c26184db034e)))) (q (q (q (w 0xde2d1855d0822 0x14bc4e9839b0c51 0x11d432d88cd0d0a 0x1f7c5ee81cb08a2) (w 0x1f8c08380510c32 0x1f6c3dc87cf0f2e 0x22841898365006e 0xf0425085391426)) (q (w 0x15642af83b10042 0x136c0d3830b09ca 0x157420884e30986 0x41c5c240378b46) (w 0x166202858680a3 0x30e0108037169e 0x168c27184170549 0x3be269858a81d7))) (q (q (w 0x70426d40f18816 0x3ac14e80f10237 0x3ae06180370b46 0x46a093c0c308f1) (w 0x233c0a3411b8b46 0x72a0c3c4a105be 0x1e843ce871f01f2 0x7b410541918f2a)) (q (w 0x239403282310353 0x3ec3ab41c18b46 0x233c0a388cf0322 0x1a4c13c40fb8942) (w 0x21c1c8838d114e 0x4cc16f814d03e2 0x1ac01c80fb00be 0x94c0e08013011e)))))) (q (q (q (q (q (w 0xe40f6864a8073 0xc5407884dd09ca 0x284c35883130236 0x25404d812700ce) (w 0x2b6c004800d013e 0x30c2ab855f01d6 0x168c2618021006e 0x1f8a010c3c10942)) (q (w 0x2224333859114f2 0xa9201bc5d90bae 0x4843ce40398346 0x1241b1405f8faa) (w 0x199c53c89c080cf 0x6a201bc5d7006e 0x1ae2d18013045e 0x26004800d00c9))) (q (q (w 0x2144032cb510fb1 0x264c0fb86b0810f 0xe7c36c40959142 0x3ae1da87ce8187) (w 0x1f7c1a78b790db1 0x12d401040f18f9e 0x36e53a80da81f7 0x46e25088cf0d66)) (q (w 0xeb41c284370b05 0x9c266815d0aa6 0x4c475820b00ce 0x98426085a30236) (w 0x7d456b82c104ba 0x15442ce84a103ee 0x2e4416582d504a6 0x9e01084b50042)))) (q (q (q (w 0x19e2af80370271 0x3ec079801301b6 0x2c7c25082d7119e 0x36e0108b91004e) (w 0x5741e480670ab5 0x3cc2d180db1776 0x46416b88cf01f6 0x2e440138b1f0942)) (q (w 0x845c882d50042 0xb5446785be80cf 0x12843e78b1f01e6 0x19c3ef82d70fc6) (w 0x3ec01380211722 0x845c88187004f 0x10f431c806a80cf 0x12d40108b9100ce))) (q (q (w 0x1a0c5c340678042 0x1f7c27981bb0bb2 0x19a035c7cf0f2e 0x19e0108b9105c2) (w 0x2e4406dc1f71325 0x17a08cc2530042 0x10e1cf80430b72 0x1f3c3cb810701e1)) (q (w 0x1ebc083865681e3 0x1fca08dc78f0f4e 0x10c3ec86030cae 0x8c4078839f0236) (w 0xaa445d4043842a 0x189431982f505e6 0xe542df868908ea 0x1f6c4e084f90736))))) (q (q (q (q (w 0x1f7c1a7874d0f72 0x1ea408380eb0fc6 0x3c63e787830f2e 0x211208dc9c30955) (w 0x10c0f6820b099a 0x2e4425085a30232 0x4c03380270042 0x1c2a08cc021096a)) (q (w 0x19406141278f8e 0x17dc3d340c38c06 0x51e3c081710e12 0x51c0a6c4710c21) (w 0x12bc07880c300be 0x12d408c8067004e 0x1e7202fc4a10042 0x1a22078c795029a))) (q (q (w 0x1c545c380b50d52 0x1f643c687a10fe6 0x36c02f41198fce 0x17e0108b9104a6) (w 0x1fa0a3c25301b5 0x26cc365814d8c4a 0x41c46041218242 0x48609087a70f5e)) (q (w 0x12840c580430a95 0x61c40b808e830f 0x48461684710f4e 0x12bc25080f10942) (w 0x12d425080c3096a 0x62c02186728187 0x30c035808f15c6 0x12842d18147096a)))) (q (q (q (w 0x9c033805f095e 0x5fa013c0211722 0x1e0a021c2350b46 0x1ea4110805f824e) (w 0x6bc50f802680cf 0xd3c0a540c3804e 0x1e9c3d78703016a 0x1bcc205858a81e3)) (q (w 0x1dea090c02709d6 0x8845e240f181e2 0x2fa460b8644824f 0xe7c11081270f02) (w 0x3ec250806701e2 0x30c0908013011e 0x30e627802680cf 0x5a42d185cb1871))) (q (q (w 0x30c401340f18466 0x5d4096808281f7 0x108c205855f09c2 0x46427589910b0a) (w 0x23c03580330b46 0x3c406184af0942 0x3ec0338021004e 0x15d4166872880d7)) (q (w 0x12bc3e787df0fc6 0xdc07387d88107 0x157c16688cf146e 0x13ac4c885850846) (w 0x19c07d806b0106 0x12d42508021004e 0x1642ad40218042 0x1ea2013c0210ada)))))))) (q (q (q (q (q (q (q (w 0x9cc0134037938e 0x7bc28540218042 0x207c49040278a06 0x37c5d540598472) (w 0x11941ef804b149e 0x2eaa033c35d08c2 0x19c1ac851b1476 0xcc0144067891a)) (q (w 0x232434c406b847a 0x11e0e980468107 0x12a425683991819 0x2a940f385ae8187) (w 0xbd417981990b2e 0xfc0f0819481bf 0x792073c2bb0572 0x1ba43c040f1865a))) (q (q (w 0xffc109806a81f7 0x23ac5ba86788233 0x20d403441218b46 0x1ea42fa8796828f) (w 0x14a4591417f8e52 0x6463a98504830f 0x4ec3bd80af0d15 0xcdc18941959302)) (q (w 0x41c22841a39566 0x6be11088ec8353 0x20c410c821d1659 0x151c2c241c197f6) (w 0x14dc0cb8200838f 0xf244f141978446 0x72e2b484790ab2 0x21a434888170e85)))) (q (q (q (w 0x78e01085a483ab 0x10620f2c85b0831 0x8453e831301a2 0x7be296860e83cf) (w 0x14220fac2f91715 0x1abc1e941f78c7a 0x23c445d85410473 0x1a142878b0309f6)) (q (w 0x279c31785bd0b42 0x8e645d8238847b 0x8f42a08b050a61 0x233458184fb11e2) (w 0x18bc2de85a10d0a 0x131c1b589e707b6 0xcbc4e2423d8a1e 0x14c4155836b047a))) (q (q (w 0x168446682f10d72 0x279c1ed862f0c4a 0x2be211ec50f098e 0x19ba128c1d10a56) (w 0x231a129c2cf116e 0x42ef42618002 0xda4194889484df 0x280c53c838d07ae)) (q (w 0x4e4612839f1516 0x222c3218853017a 0x1ef43ac8825118e 0xcc3c580010fd2) (w 0x94e3f082530f3e 0x204c23683990c65 0x214c21980cb1022 0x459e4273904a))))) (q (q (q (q (w 0x94e12987b10eea 0x118c1a4846b1341 0x6b4230427588d2 0x1b642eb83490cce) (w 0x6b613a80f30272 0x311c35b85d301e1 0x3c6241882512c2 0x204213ac39f188d)) (q (w 0x1dc211813308d6 0x405780e900f2 0x4fc3f0826f01e6 0x18c0308665014e) (w 0x83c463807784a6 0x1e62d182530002 0x94c3f58a770241 0x29ec3f840e98b46))) (q (q (w 0x1f5c447879f03a2 0x1e2c06087cb0942 0x1dc2d0864101d2 0x403c8261015e) (w 0x1de37a87e104a6 0x232c03ccc4b0f15 0x230c00080430cca 0x12843e585a304a6)) (q (w 0x3dc3cf80f90fae 0x16403c40e984de 0x230c3e580e91622 0x3dc3eb879f0942) (w 0x1bd403b873101f2 0x9bc2d182530002 0x183422486d480b3 0x3043e584a10fae)))) (q (q (q (w 0x1684320826f04c2 0x4ea03bc0010fc2 0x1dc3c58129015e 0x222c02c82530fd6) (w 0x1f2a03bc001104a 0x1f5c250872d07ea 0x222c03b879f020e 0x168441286670c82)) (q (w 0x1f841378001101e 0x2a0a02cc05900da 0x108c4078693042a 0x1643f080011026) (w 0x20f43c540598ed6 0x1c4c3d8803300db 0x200400088251116 0x1de10a80590002))) (q (q (w 0x1f5c25085f90f95 0xdb44dc407988e2 0x16542cb832d085e 0x1c4c3de86cd1022) (w 0x43f0880f0d82 0x1c4c3f0800100f2 0x1e613480590fea 0xb4c17284010f3d)) (q (w 0x1b203cc26f00f2 0x4412888b02fa 0x1dc02c871304a6 0x1e7a02cc0791622) (w 0x3e4083873108ae 0x1e2a036c2530fd6 0x12843e580c10316 0x82c463806d0fae)))))) (q (q (q (q (q (w 0x94c00081f103da 0x1640b4826f0b46 0x1661cf8a968003 0x94a036c40f0195) (w 0x84a000c00116c2 0x11434640778316 0x62c12a8b5880f3 0x92074c07716fa)) (q (w 0x5bc02387431816 0x3a413382a502d6 0x90c3c7852d0316 0xcc44f807716fa) (w 0x228a012c0330eca 0x6ac12c8b1b03e6 0x1eb426282570a76 0x3a65be818b0066))) (q (q (w 0xa945dc804715b1 0xcc5be852d0316 0x8c40048266808f 0x2df4525804702de) (w 0x11e03b80e90fa6 0x96412a85990549 0x1eb43e9804703a6 0x2df403b818b0066)) (q (w 0x3a4012853b01d2 0x14ea012c0330eca 0x11e0198765040a 0x11a41cf85e30f4d) (w 0x105451687b30f52 0xcc59083e309b2 0x2bc0f7852d0316 0xcc3b280250966)))) (q (q (q (w 0x12c02782a5000e 0x11c10888e504b2 0x62c3d6878f0ae2 0xcc3b280250a5a) (w 0xcc3b28b7d0582 0x62c0678b20808f 0x7dc153404b8a5a 0x12c3a180610dce)) (q (w 0x7bc18a852509ca 0x292c01284b30d92 0x62c023820b042a 0x2b8c01987650a5a) (w 0x1912023c0330eca 0x2bc1d1826d0e46 0x1b9c29d820515c6 0x1e92025c0330eca))) (q (q (w 0x20d4153882d07e6 0x175c3d386410cce 0x231c09d83610bba 0x12c58d87a90296) (w 0x95c05780790092 0x2df45718bb91242 0x11c3b2852d0012 0x1622004c0330dce)) (q (w 0x22c45be855109b2 0x90407a80390356 0x84452581eb008e 0x1d94296818b0012) (w 0x2dfc58d40098066 0xcc3b28231046a 0x1d9429d8009008e 0x14a414d40098066))))) (q (q (q (q (w 0x11e2278b2e8073 0x2252025c1870001 0x70203bc46d08de 0x21f4342824d048a) (w 0x1e631785a11512 0x33e247848b0b35 0x2074cadf0001 0x206c4a440f58aba)) (q (w 0x486423800081f3 0x2034c0691325 0x222c0ca4129833a 0x177c07b878f104a) (w 0x61e01087a50e42 0x21ec0cac0230011 0x61e0108187033b 0x10ea0d5c23705f5))) (q (q (w 0xaa407341c18b46 0x2073c199049a 0x95c00041d1878a 0x7be2b6800083d7) (w 0x20f9c5590001 0x156c00041f78aae 0x82e25a8000840b 0x12ca107c8330001)) (q (w 0x155400042118a72 0x9062b48000846f 0xf3a122c3c30001 0xf2c00042538a72) (w 0x95e1e4800084ab 0x212ec25d0001 0x97c00042618ad6 0x99e29c889e84bf)))) (q (q (q (w 0x2832136c9250001 0x201c000426f8a72 0x9e6362800084ef 0x213dc3c10001) (w 0x21b40004295863e 0xa7628880008537 0x2153ca090001 0x2b8400042c193b2)) (q (w 0xb5628f8000858b 0x2177c53915d1 0x14e422d42f19436 0xc3e1a0800085f3) (w 0x2188cbb10001 0x14e445b431f94ba 0xcb65ed80008647 0x2197c8a90001))) (q (q (w 0x17b4000433795aa 0xd4e4cd80008683 0xd521b0c3cd0001 0x242400043558a72) (w 0x27e04f800086c7 0x21b5c4a70001 0x25bc000436d88a6 0xe6e4868000872b)) (q (w 0x21d1c4790001 0x131400043ab8aee 0xece54c8000875b 0x2182c3050001) (w 0x14e451e40e381c6 0xd1629c8344876b 0x21ddc68b0001 0x34400043c18aca))))))) (q (q (q (q (q (q (w 0xf0e4b1800081a3 0x208cc5390231 0x9c400040db81b6 0x51e0a3800084e3) (w 0x204ac0950001 0x14e403340218042 0x72e0e5800080cf 0x20d1c1a30001)) (q (w 0x79c00041e383c6 0xf1648d800083cf 0x201cc0390001 0x1a400040cf819e) (w 0x61e0c3800080d3 0x22f2000c0e50001 0x74459940e5827e 0xf2e1d880508793))) (q (q (w 0x2a2a0cfc19f0a69 0xf363cb87790af6 0x2eaa1e7c8990f11 0x23dc3c443d38362) (w 0x126c3c684a1131e 0x11ac25486691112 0x1e221f1c7830846 0x12a4333885f127e)) (q (w 0xb3c3bd43f18846 0x2eac04781b117e6 0x12343c083f1025e 0x12a4338887d07c6) (w 0x29f41c083770f06 0x1c743c3842308d6 0x1bcc16b8aac825f 0x14b416985a50816)))) (q (q (q (w 0x1cec27687808703 0x217c461850113fa 0x28dc33386e30a7a 0x120c5248215045a) (w 0x14b41c0878d06de 0x4bc38e8423151a 0xc8c563412f8f06 0x4bc3bd82cf07c7)) (q (w 0xfc61bf877a825f 0x1e0c0478423059e 0xf8c3bd43f3825e 0x2924338862517de) (w 0x108c3c183f30f1a 0x4be097808f0e3a 0xae21f1ca8d0f05 0x199c2de89f10a86))) (q (q (w 0x23c5f08af50ce2 0x108c3c3869916c2 0xfce25087890ef2 0xfcc3c68a6f1491) (w 0x1c743c1812f0846 0xfce3c483e30872 0x1e241f988430f01 0x1c743c1812f0ef2)) (q (w 0x1e041cf84fc87e7 0xfd638e8b610942 0x2441ffc1b11759 0x199c2de885f057e) (w 0x11cc2a284a90ce2 0x19a048c0fd0c26 0xfd404887810942 0x4bc3bc84230a36))))) (q (q (q (q (w 0x1e1c53e871d0f06 0x20da033c3f307c6 0x19c451b85bd0a7e 0x19c3c68a490906) (w 0x1de438e842307c6 0x2a32033c783025e 0x1e0c03380290af2 0x2f7c2bc823a80cf)) (q (w 0xdec53e40918052 0xf7c16880ab0266 0x44c3c38ba31686 0x10e453140ab80ce) (w 0x108c3c380910156 0x24603381130f06 0xdec27f40ab887a 0x248c247877704a6))) (q (q (w 0x2ac5438441087e 0x19c3c381130122 0x2ae16c80668123 0xd245f78b9b011d) (w 0x165c3bd853d1332 0x189423882cd025a 0x11dc33488890ce2 0x2ac3c680fd92d2)) (q (w 0x19c21180910f02 0x10ac4a140918f06 0x6c3c440ab920e 0x143c1a784028037) (w 0x4be1218204825b 0x187c102c8890b25 0x90e10582508477 0x1062128c6930a61)))) (q (q (q (w 0xb745f242538942 0x2b404b80f485b3 0x2b61f5827d18de 0x3a404f809b066d) (w 0x7441d1409b858a 0x1e344bd8a48813f 0x118c38e80f3013e 0x8421080af1686)) (q (w 0xa6c3c1842303a2 0xe5204fc7870136 0x744010892314fa 0x202c187427d8f0e) (w 0x9f4079811705e2 0x9e423587870136 0xe7c4aa42798f06 0xbc418784230f06))) (q (q (w 0x27c1a48117062a 0x26c13c836d08c6 0x27e0e880210f0e 0x9e60e880211391) (w 0x4dc2eb88910f05 0xc3c2118279015e 0x840e8846301e6 0x2640e1842084f3)) (q (w 0x3cc02682790e76 0x841b684630692 0x157c097404d83a2 0x1e343bc8a370576) (w 0x5744b28134825f 0x3cc09782c1022e 0x8434c88fd028e 0xe7c235809f03a2)))))) (q (q (q (q (q (w 0x1e0c57a86710b7a 0x10e42118787009a 0x51e105809e825f 0x11ac2ca80f90d95) (w 0x1c7401083c5015e 0xc7434c878d14c6 0x1343c3812f0536 0x27c265877911fe)) (q (w 0x382026c12f0536 0x27439d89a30692 0xc3c0e88147009a 0xf14057829b062a) (w 0xa2026c021025e 0xf8c3c3857914fa 0x3e61cf8782813f 0xf8a097ca8b0f05))) (q (q (w 0xfc20a3c0290af2 0x1e0c033842305c6 0x12b20e1c78d0ec2 0x1dea07cc0f90a0e) (w 0x139427581af157a 0x6c404242798846 0x1d8427081750406 0x2bd4338887d0a52)) (q (w 0x27c0338279135a 0x199c453839f0ec2 0x216211878315ea 0xcec04081a509c1) (w 0x81c0d280888103 0x2040d0831509c2 0x50c40a877a8103 0xc1c02e82790102)))) (q (q (q (w 0x108c57a8671073e 0x14c2e281968103 0x183419a8517007a 0x88c3b9807300ea) (w 0x21404086e309a2 0x21f42e488a7119a 0x2bd433886670cd6 0x19c08e8423073e)) (q (w 0x1d8404f83650f06 0x15e4014843d0386 0x2af201ec3e30a52 0x23341f0877b0646) (w 0x2bd401e866b0f12 0x1e0c0338423073e 0xf60e1858d0ec2 0x1e32029c0fd0f01))) (q (q (w 0x108c25080530702 0x14e01e878300ce 0xc34183844316c2 0x204a03ac03d013e) (w 0x10f401485790752 0x108c03a813f0dc6 0x51a033c78300ce 0x14e033809100a6)) (q (w 0x19e08681110e75 0x1de43c1842301f1 0xf740a3405380a6 0xf60298781007a) (w 0x2b9459081d30421 0x1d612586ee80a7 0x87a040c96b11ed 0x41c328408581ee))))) (q (q (q (q (w 0x2263ec87a1127a 0x1ea43d780a30f65 0x178c3c640918e42 0x27e3c187810ef2) (w 0x1c069843d01ad 0x232434d40d78066 0xc4a06bc0d71322 0x23244a540f99192)) (q (w 0x46464801081fb 0x2a007c8c9001d 0x232438d400b9192 0x50e4648a7c821b) (w 0xa720a3c8c90e31 0x232453141979192 0x70e4648a86834b 0x2ea2103c8c91725))) (q (q (w 0x23245da42239192 0x9e6464832e8497 0x2a4213ec8c9066d 0x23241aa429d9192) (w 0xb1646487768583 0x235a16ec8c9070d 0x23241ca42f19192 0xcbe46483d88627)) (q (w 0x115a19ac8c90895 0x232412c43379192 0xc2e464830a84b3 0x252138c8c904e1) (w 0x23240d140959192 0x79e46481e68347 0x33a0fac8c903e9 0x232404d40cf9192)))) (q (q (q (w 0xbec11982d88137 0x8cc33f42d985c2 0xa2170c2df05f6 0x15ec2be852d03c6) (w 0x1e0c349880f0677 0x2e3c3e743558066 0xecc042879686f7 0x14c45f284e50592)) (q (w 0x854119822f0e52 0x27041aa82fb05c2 0x21616c80330f06 0x214108876d03e9) (w 0x8be4c0802883eb 0x222c0fa85a50042 0x7d60198783104a 0x1e0c0fa80330675))) (q (q (w 0xcc56741f58066 0x1e5c3e2837a8467 0x2d40ec870a85b3 0x1e0c41282d91116) (w 0x78a0ecc7970066 0x7d411981d90af6 0x14b404280330f06 0x20041ed8c06810b)) (q (w 0x2064f380810d6e 0x1ea41a08acb159d 0xbcc3ff894883b3 0x74401441e38182) (w 0x8ce211834083eb 0x26ea125c24b0425 0x1ed216cc293050e 0xb862bd857d0042))))))))) (q (q (q (q (q (q (q (q (w 0x6a618082ff0351 0xc0617f82fd096d 0xcee17f82fd071d 0xe7c3dc4355914e) (w 0xdee42284e50a6e 0xdec3da80c101c1 0xbfc17e89af0e0a 0xd54349861d0442)) (q (w 0x1eea1aac7a30ece 0x18fc34189390a52 0xcee19d830305fe 0xcee19d82cf0f7d) (w 0xc04170c2e10b49 0x1eea19dc3550676 0x1edc04d820b12ce 0x18fc45586830352))) (q (q (w 0xc0c17f82fd071e 0x1d9c19d857b0f22 0xc020d4c30104fe 0x6a60d487b50afa) (w 0xb82121c1290485 0x6a60d483010a5a 0xf0a170c489028d 0x65c1a04301848a)) (q (w 0x4961108124832f 0x3f61ac80fd08c5 0x29cc16281a506ba 0xe3c09286448607) (w 0xcc3d182ff05fa 0x382092c1a90efa 0x49405782ff05fa 0xbf432287fa81c3)))) (q (q (q (w 0x4ea092c7b905fe 0x6a43be82fd874a 0x49440d80e10ece 0x15ec010819c81c3) (w 0x4940ca877a824b 0x4160828138824b 0x67607080b11741 0xed20d4c105118e)) (q (w 0x8c4c742ff89d6 0x10431b4023804a 0x251404680190656 0xe7c50b81b90342) (w 0x2d44e5402581c2 0x84251433b8e16 0xdee617813686ab 0x3e21c0c8030271))) (q (q (w 0x13ac1d64387877e 0xe8e2d1889a872b 0x168c0c2831909c1 0x160416a431989d6) (w 0xc8413b804b031e 0x9de1058021149a 0x30b216ac021131d 0xd9407c43a58682)) (q (w 0xeb63fe80f88753 0x242a582150be9 0x7e42be87830316 0x128403585df0026) (w 0xece394879701ee 0xdd625683750c5d 0xdd21ecc645021e 0xf6403543758c8a))))) (q (q (q (q (w 0x1b921ecc3b30942 0xf6e5b683a11892 0x4e408181910959 0x11fc395871f0e2e) (w 0xf6c25583790906 0x206c1d984a100d6 0xc20c8c0e107b2 0x1c42d5819b0b86)) (q (w 0x23408180bf00e6 0x198409c813b06e6 0x1cac38f87170dba 0x172440d80d9088a) (w 0x12ac0c8858d07b2 0xecc25684250852 0xc607084a100d6 0x1e6439e876f0a09))) (q (q (w 0xc424080e11892 0x128403584ad0956 0xe7c1ec881b0766 0x2b8c3bc40318766) (w 0x4ec4c08c49015e 0xc4338881b0026 0x1c72038c4a100d6 0x4ec4c080af15c6)) (q (w 0xc4338881b00e2 0xc6250806b0026 0xc5c09d8c4917cd 0x1c601884a100d6) (w 0x1e0a039c42b0959 0x5fa0c8c03318b6 0x3dc0c887a9045a 0x5fe03580730f2e)))) (q (q (q (w 0x89411480a5023d 0x174417a8aa900de 0x3842eb861d0bb2 0x1bc0c887a880df) (w 0x1d343ed879701ee 0x5fc1d0839d072e 0x1be2eb866700d6 0x1bc38583a106e9)) (q (w 0x1c42eb86671036 0x1be250806b0062 0x1ca45b680730df1 0x1c42eb866700de) (w 0x1be01884a100d6 0x3dc05b810f12ad 0x1d436d86e50dba 0x1ac018806f0dde))) (q (q (w 0x15f4409406f8942 0x1ce0a281aa80e3 0xe64082829900ed 0x209440988111116) (w 0x69c109407581c2 0xe6450040a58b16 0x2f41c5838f0b56 0x38441288c70c86)) (q (w 0x5fe070875a823f 0x9dc01583210095 0x646227838c8057 0x177a00fc01f0e89) (w 0x12841e4419b8af6 0x6ae21c8312834f 0xbca112c88b1301 0x106a114c47110ae)))))) (q (q (q (q (q (w 0x38446f4277818e 0x160708004862f 0x19821b9c0e10b65 0x384318437981c2) (w 0xe660708894872f 0x179a1cec0e10c65 0x3842d343b381c2 0xf660708aa28793)) (q (w 0x30321edc0e11809 0x38414c43dd81c2 0xf7e0708c248533 0x194a1f1c0e10a31) (w 0x38408443eb81c2 0xfc6070876e8213 0x5a065c0e10195 0x38457e401781c2))) (q (q (w 0xfd607085fa87e7 0x8f2061c0e10185 0x384139423d81c2 0x93e070824e84e7) (w 0x1da078c0e101e1 0x384036407781c2 0x3862f285e880db 0x16a2200c03316c9)) (q (w 0x12841e2411d823a 0x6560198194878b 0xbba006c00d01ad 0x7741d740d78066) (w 0xbbe010836a83bb 0x21ec42c89891101 0x1e321b5c0290afa 0x100e3c4877b1312)))) (q (q (q (w 0x1c743c680a30f05 0x14c0f540a38f12 0x14ec1f380c504b2 0x62c18c8a6915c6) (w 0x4c25085a31496 0x96617e801280a7 0x177445888cd0705 0x14ec12c8bcb042a)) (q (w 0x4c3f1881f06be 0x30444088c685fb 0x12843e6878d0707 0x1c542998a60880b) (w 0x12843e6840505fa 0x74423142fd8fc6 0xec405a8088880b 0xc8421e84210e2a))) (q (q (w 0x28ba205c78d149a 0x2cd40c68021046e 0x744032840a881f 0x8420783210842) (w 0x74403280888643 0x2ccc301440b8762 0x1f8c1cf895701e6 0xb420584190846)) (q (w 0x840038321015e 0xfc15d40078056 0xa0c4e540218572 0x15ec447402b92ee) (w 0xfe445883c805b 0x6b2141c9010f5d 0x182c41742b9873e 0x3c4400432188e2))))) (q (q (q (q (w 0x102e0c58c0e81e3 0x7140e782070125 0x22a049c1c10316 0x9ca045c2a50312) (w 0x2c439c878506e6 0x414463883d0166 0x60c058c8251116 0x60e412888b01b2)) (q (w 0xa940c4c179181d 0xe2c1b486cc839f 0x81e41286430726 0x1b4207c0411405) (w 0x2bd405987490fa2 0x190c4078667040e 0x4e446384a1104a 0x6a2036c8251116))) (q (q (w 0xa020d4c8251116 0x54c0aa815f0696 0x9cc1cb86ad0352 0x199c21986d30d4a) (w 0x57e218842f101e 0x231c059882f049d 0x1d442a48983076e 0x57c25f84b902c2)) (q (w 0x41413f86d30d4a 0x1b457a88251116 0xd5440786670306 0xcfc09e406d8942) (w 0x19c20afc2ff027b 0x58657a814d829a 0x1b4019807f0249 0x60e57a86710c4a)))) (q (q (q (w 0x206c09d80dd05e5 0xf8c4ac41a98c4a 0xbd4115822709ce 0x19ec09c85d70c3a) (w 0x12ac1d984710892 0x1a7c1c58b310866 0x10bc0d486450ce2 0x4da0d4c39f0862)) (q (w 0x60a127c105033a 0x1b401981250352 0x11c43cd84aa8307 0xe7c2bd803d0f1a) (w 0xb9c27e871c84e7 0xbfe5168aad0503 0xe7c2c584eb04e6 0x1b42bd8183007a))) (q (q (w 0xf8a0c1c4a106aa 0x12ac479842f0862 0x305c338869f15ea 0x70219fc39f0442) (w 0xcfc04781c903e2 0x7060ef858d09de 0x14da045c18b0115 0x191434f838d14a2)) (q (w 0x22c0478221182e 0x6542d181c10422 0x1b42bd81830f02 0x7061cf84a106aa) (w 0x139457181af011d 0x28b44f28423081a 0x6541cf81c100fa 0x60c2bd8781027a))))))) (q (q (q (q (q (q (w 0x706250835500da 0x12840e083b506a9 0x8844a941c182de 0x704272839f0393) (w 0x60c3c08195011e 0x12841aa806d0af6 0x1b42bd87810116 0x22e0c184a106aa)) (q (w 0x62c57182130311 0xa920c4c4a106aa 0x884452417982f2 0x23c0ca817902ea) (w 0x57c03e41798312 0x60c3c0808b02f2 0x12841aa806d0af6 0x3c005861a8117))) (q (q (w 0x21ca007c15f0022 0x10345ba401188e2 0x23c00887ed145a 0x6543e884bd0312) (w 0x1b42bd808b0f0a 0x1caa008c4a106aa 0x1f441cf84fd05ce 0x15ec3c28011001e)) (q (w 0x12841aa808b00da 0x1fb4238849c801f 0x12ec25e87d1001e 0x4a007c4a10116) (w 0x88443740118312 0x1284384819508e2 0x624047800f0022 0xb9417386fc80db)))) (q (q (q (w 0x1c241cf84fd0df2 0x1c5409e800f0942 0x46007801100da 0x1e3a036c0a50b99) (w 0x2902045c7a7020e 0x4f637f87090af6 0x2e41ce804106e5 0x231c103838b017a)) (q (w 0x204c412864307ae 0xca41c640418d9a 0x190c409804102f3 0x20944458139104a) (w 0x1e044d581388083 0x222c25080110082 0x10636688250c86 0x5542a4855f1119))) (q (q (w 0x54e250835502a6 0x60e25d84bd12b1 0x1a4c35281530082 0x4409e880f0da6) (w 0x3e2508355001e 0x1e0401e899105fd 0x12841aa800f0af6 0x15ec3c082730022)) (q (w 0x12841aa8011001e 0x6243c1400f873e 0xd543e78797005a 0x73a008c00f0942) (w 0xb43c1820102ea 0x23c27985dd0bfe 0xd543e787970022 0x23c110800f0942))))) (q (q (q (q (w 0x1e0c01987a90022 0x1f3c1aa8797005a 0x315a008c4a1001e 0x440af80418126) (w 0x12841aa80330f52 0x5ac0204093801e 0xcc3d480110126 0x7141114041801e)) (q (w 0x63c573409397ca 0xbc40e6874f0422 0x96c0af8be50446 0x1ea41aa85a311c6) (w 0x3c45f82d10066 0x4f600880f30942 0x4f4047817d0125 0x128407988bf05a2))) (q (q (w 0x24e020800f0022 0x84c29d81750cb1 0x24c09c85dd0bfe 0xcda020c0110082) (w 0x1a02049c5a30302 0x8443ef84e3069e 0x1ca42d180930746 0x2094321808f1866)) (q (w 0x24e3e787830af6 0x7e441e80130e15 0x15ec412888b0126 0x12841aa80410f06) (w 0x24a2020c011001e 0x2b3410940938af6 0x4f409c85dd0bfe 0x4c38580930f06)))) (q (q (q (w 0x12840078355011e 0x62402082150022 0x24c0cd87828127 0x4f62508355001e) (w 0x22fc16688010f51 0x10410a8011027a 0x3c04987830af6 0x28b2007c4a106aa)) (q (w 0xc7407c4011887a 0x24e1ad82c48083 0x2cbc31f88ab00a1 0x54e21e8340827b) (w 0x30fa0afc00f0b61 0x50439783470906 0x2f3c3f9839f121e 0x10f44c882a70682))) (q (q (w 0x15ec42c816b801e 0x16520bec0330f12 0x1b042af87f30906 0x1cbc167817d101e) (w 0x1cba0c4c88d059a 0x31c4a48691001a 0xec420d897f015e 0x6243ce824d179a)) (q (w 0x157c0b588251116 0xcc3c4843d111a 0x231a006c00f02fa 0x343e480c102fa) (w 0x24ca006c0330f12 0xd454540c788d6 0xd6006803310b2 0x1c4401989290f11)))))) (q (q (q (q (q (w 0x74415c416b801a 0xd4007816b0af6 0xe9201ac0330f12 0xd443881b90846) (w 0x1c440198789016a 0xcc3c4857b001a 0xcc01a87d50162 0x1c2a006c00d0e22)) (q (w 0x15e43664035873e 0x2c6385800f0e0e 0x2c423982e70df1 0x90401a870b0e12) (w 0x1c3410383788163 0x5ac1f883ea82d7 0x111441286cd1116 0x1bec38680350162))) (q (q (w 0x9042bc8429084a 0x3c383870b0a66 0x2c600784a2806b 0x1bf40368bdf10ed) (w 0x108c1208573006a 0x1c2c00785330e0e 0x1c1a01ac4230b0e 0x1b6007870b05da)) (q (w 0x1b42528a97118d 0x1c1c2bc88250c86 0x1252036c00f0e16 0x1c0c007870707ee) (w 0x191c1de416b8066 0x12941cc817f152e 0x40c07f89f908fe 0x75c321864f0d82)))) (q (q (q (w 0x108c0b58825101e 0x10a421286fb0e1a 0x111401a87070e16 0x1c04007806d0162) (w 0x1bfc5ef8c5c81ff 0x3c38380ff02d7 0x44c175813481ff 0xe7c37e8b1f01e6)) (q (w 0x1c2c38383f71322 0x108c15380b1006a 0x5f6036825d001e 0x3cc08980f1052d) (w 0x3c612e800f163e 0x5f407880a50df9 0x108c01982a70e06 0xd438586fb0e1a))) (q (q (w 0x5ac07f806d0162 0x1d1a01ac00f0e0e 0x108c05285cf05ae 0x10ac014806b0a66) (w 0x59a036c00f006a 0x7c58f8115022e 0x1634078c3e5003f 0x2943a380b100da)) (q (w 0xa403584230b9e 0x1b600780350856 0x3c3e185f90069 0x1b400787c30af2) (w 0x7e188801e814b 0x13a413083a9072d 0xabc2c5858702c6 0x2f940ef8b6f0562))))) (q (q (q (q (w 0x108c01982a70f52 0x10b43ed874d014a 0x1f0c01a80b7084e 0x3172052c06d001e) (w 0x3fe00787c3016e 0x3fc3c189910149 0xd603680350846 0x6e2036c4910e51)) (q (w 0x15e43e180a5806a 0xb0c01440ff801e 0xb5c035411580d6 0x15e407f80af022a) (w 0x3c40584163801e 0x3fc057811502c6 0x3c2bc802900d6 0x1f0c01a8a8a81e3))) (q (q (w 0x3c42fc80f1001e 0xeec12580d481e3 0x974090825505ae 0x3fe007802900d6) (w 0x6c41d585ad011d 0xa840ba80d5058e 0x1ac12e824b0426 0x3fc00f800f0052)) (q (w 0x3c014806b0162 0x7c05783ba803f 0x3c4007802900d6 0x68c1e183ac803f) (w 0x125206ac35908ba 0x2de092801f016e 0x1e0a052c0a50f05 0x2dc00f857d06a2)))) (q (q (q (w 0x13ac105828c816f 0x17e2078c00f0b46 0x9a00fc01f016e 0x168c078820b01aa) (w 0x15f401980a4816f 0xcc0078bdf0052 0x3c5ef88c7003e 0x1f7a00fc01f0066)) (q (w 0x25a438a400d801a 0x1c2c01a8160814b 0x1c1c0b5801f0e06 0x1bfa01ac01f001e) (w 0x3c5ef870718ba 0x7e00f80350066 0x464412888b04b2 0x7c009800f0316))) (q (q (w 0x35643b8028806b 0x20943218059001e 0x16600780290af2 0x222c02c89810f05) (w 0xd40148579104a 0x20143e74059801e 0x3c01a80d481e3 0x354060812e81ab)) (q (w 0x3c01a80290af2 0x39c179403580b2 0x2194407861d1002 0x6fc3c0405992be) (w 0x2cf402c40d58f12 0x5440a7820281cf 0x2c1858b2081ff 0x5044e6883b0017)))))))) (q (q (q (q (q (q (w 0x3c2d182db05be 0x168c0054115803e 0x7ac14f400b801e 0xfba08cc0350316) (w 0x1e0c3bc871d08e6 0x486035857d1612 0x1f8c3ef857d0101 0x1ea43a687db0f06)) (q (w 0x43c1b58812824b 0x2c3c5858c5a8283 0x15f438e414f89ca 0x28a0b0c36f1002) (w 0x15c1c2839100e2 0x38c22e825502b6 0x77426681f703e6 0xbf40b08215075e))) (q (q (w 0x16140a7850d04f2 0x7bc21184410386 0x5bc08c8001054e 0x3c03580130b46) (w 0xd40c3801f0062 0x2e4400540578162 0x36c24681c28017 0x1c601a801f0682)) (q (w 0x36e38e81570f11 0x3c071cc5f00d5 0x14ec03882fd01b6 0x15c0058231016e) (w 0xd400f80310026 0xe41d740578162 0x5a40c082350086 0x4c01a800f0b46)))) (q (q (q (w 0x7640924039803e 0x4643c1800103c6 0x61c007806b0026 0x15c3948797006a) (w 0x2c400f80310072 0x14ec03881248087 0x10c5f28231016e 0xd4018803900ae)) (q (w 0x1ac058801f0026 0x117c1824031801e 0xb940a0805d01ca 0x415384230386) (w 0xc405480b1001e 0xd400f80130232 0xbf411c82508087 0xb944e0880f09ca))) (q (q (w 0x15f400081ef0b0a 0x1ea43a687db0f06 0xd413481190086 0x1ac058801f0026) (w 0x119a000c031001e 0x56c11b89470092 0x14c1f381a504be 0x3c534835f0686)) (q (w 0x2c400f8013006a 0x209411284028087 0x3c035810f06d6 0xd402182e7016e) (w 0x2c4000800b0062 0x12ac0e187348093 0x14e00f846b091e 0x4cc47580a71831))))) (q (q (q (q (w 0x19c287839f00a6 0x3c2d1857d10b2 0x16c00f813f0026 0x2043c440538162) (w 0x26043bd87850e72 0x140402988251116 0x3c03580490462 0xbf400f8013016e)) (q (w 0xc401a804305ce 0x12605880010016 0xb9c02480350249 0x400580b70086) (w 0x3c03580b1006a 0x1b5c20140018062 0xcb418a8423021e 0xc6427586f31322))) (q (q (w 0x40c08039072a 0x1ac00f8013006a 0xe8421a4001801e 0x9b422f839a8017) (w 0xc601a815d02b2 0x2c7401880c50775 0x4c01a825d0b3e 0x1b8a018c0b1003e)) (q (w 0xa2005c57d0016 0x3c01880399896 0xa400588c68087 0x126000800f0062) (w 0x18c5e3820f163d 0x7142a983e90462 0x7c00980350b46 0x264455640538162)))) (q (q (q (w 0x6e202bc035054e 0x15f402980570846 0x231c00780310052 0x204a024c0010092) (w 0x182402dc8251256 0x17606086e30742 0x108c097839f0c11 0x30402e805300ae)) (q (w 0x3c01880290092 0x15f402140498002 0xc401480490f06 0x2a000c00f0002) (w 0x10c38e400b8c12 0xbf4042800b188e 0x1bc08782cf0486 0x4c01a811500e6))) (q (q (w 0xcc01480b1003e 0x106a000c00f0002 0x401e87890796 0x1e5c4a6879c801f) (w 0x30416a806a8027 0xc614c85ae803f 0x314a01ac4931279 0x11fc2554043856e)) (q (w 0x32c06140498726 0x12415785b500a7 0x2cfc07e82c480af 0x24c1c3405d8002) (w 0x18e000811108c6 0x1be1b88a531441 0x187407b802b05e5 0xc9409b402b901e)))))) (q (q (q (q (q (w 0x24e00082b880e3 0x4ea053c00116c1 0x12bc0f940a9817a 0x2b74289855f09f6) (w 0x2e41b940b1836e 0x16ba05bc8c7017a 0x30e08383df0fa2 0x22a06dc23b05e5)) (q (w 0x39600080f308ca 0x3f61cf89ab14f1 0x44600088f50e51 0x4563c08b850f11) (w 0x407a893302b5 0x46610285d881eb 0x199c226883908ed 0x11c42ec85d71156))) (q (q (w 0x44c7412f8002 0x204c078833a8267 0x13ca09fc03d0af6 0xb43c14141922a) (w 0xe7c0a08796829f 0x1f3a0a0c0a7011e 0xdfa0a7c797029e 0x55e3cc87010352)) (q (w 0xe3418a89ed04dd 0x55c41785dd0c82 0x7ea0abc00102be 0x88419f80dd0376) (w 0x1c240ef81af0d7e 0x16340ab879500fa 0x24140af8a2d1322 0xd241e98bea81bb)))) (q (q (q (w 0x3ac36c82210a3a 0x1e5c3e780f117ca 0x28b4205808f01ba 0x108c1be40dd9322) (w 0x2fac28d83fe82af 0x50c07586d90442 0x55c3cb87cf01e2 0x37606e80a7011e)) (q (w 0x267c03585791679 0x37600080dd01d7 0x15ec36684c91655 0x121a0acc7950ef2) (w 0x56e1eb8663040e 0x1d2440986cd016e 0x3ec08181070af6 0xa04160411d823a))) (q (q (w 0x15ec0d486ff0022 0x203a008c88f09d6 0x60c3c286930af6 0x132c4d4845082c3) (w 0x106c20f800f0762 0x199c057850d10be 0x12b44ab892f0af6 0x139429680111026)) (q (w 0x1e02007c00102c2 0x56408e800f043e 0x162c06e858d09d6 0x6c3bc400f8282) (w 0x263c400857b0f02 0x53c007808f0442 0x3e000814101ba 0x3c211843d027d))))) (q (q (q (w 0x262a007c14101ba 0x463ca877901fa 0x15e400dc88f0f01 0x4fc08e898a827f) (w 0x222c40786670022 0x53c2bc88250c86 0x50406e800f00d6 0xd9c03f400f8b1a)) (q (w 0x3763cb87cf0023 0x12aa08ec22b05ed 0x4fe3d08471029a 0x67409d41418f2a) (w 0x29b4571414d8206 0x57c38480cb029a 0x53621187d10e92 0xe344a9832b07b9))) (q (w 0x5340478221002e 0x214c25684ab0092 0x187431185d7114e 0x1d243e887d900fe) (w 0x8c1410022 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,3874194599633979097127),(2,1805962143481282566),(3,76170259573439080132739186),(4,12281446446),(5,6715263426604070264912),(6,15705055338),(7,1139530564975353921),(8,623987674189938377676802359361),(9,104580717310630175957270554),(13,981884782244225078),(14,15532473782929555783687),(15,1058448174664310807),(16,172627285393419),(17,129205502664768),(18,472931293094133794),(19,8781708649256550039720),(20,14362787926),(21,531460494117494813),(22,63228025987127),(23,15167987758),(24,247604632505755320172889169930),(25,1581239),(26,824208763950424086),(27,864743908704469017),(28,117659958951991),(30,119309226369078),(31,28790153241),(32,118211728736455),(33,824241202362277947),(35,531483586009366598),(36,193522435891277),(37,129205905178738),(38,986406528108871734),(40,1558304301049856059),(41,123323420671525002857250841),(42,3407841001077535926276414782881841),(43,58488567363354081573105672748999655449),(44,292188609799823804792215887918),(45,531478088182792215),(46,71032509456158425533882522),(47,819738701508124720),(49,8117553798961519894667),(50,1135035763588563019),(51,8080493645739030790198),(52,1139540462728306802),(53,14362820694),(54,1139532216457232412),(55,111233498901568084691886157),(56,4390617855957936586774),(57,106114617385105),(58,292184075995918336853507588119),(59,14315123814493904920648),(60,309520677081077324461300375586),(61,7084112739684938604602),(62,981883686357368922),(63,21476335681),(64,37783285808027745267490850),(65,139103053766856),(66,128655813894240),(67,1504340829712105596),(68,76170370253875481286361110),(69,981890284365807643),(71,1425454),(72,9298212961026004615232),(73,14698561633),(74,9335070435771178877042),(77,8338914727845095194738),(78,8634076146022420242579),(79,76170370253907366989185046),(81,9298212955528446476342),(82,76167934977398134161473560),(83,175),(84,19193585671),(85,53332153073689),(86,1103506163989913714),(88,940943844211168035737010921517),(91,1842037122471837706),(97,539759690702924679678257225734),(99,8634076146023963648093),(101,15052993577442018426905),(103,995415928601813106),(104,972894631594877042),(106,70730204047595803461214262),(107,7121285479051029528691),(109,563013732344012856),(110,981886985629859905),(111,960756330244797695202607767586),(112,2413889023389824420721777447338018),(113,14362820663),(114,8117477225122530590747),(115,35667554907205054295924791),(116,1017933926738837618),(117,999916777503612993),(118,534850550383464911527149207686),(119,14497144999),(120,119859250462747),(122,579424250811919991410277793906),(124,14228750536),(125,981886985562406939),(126,1585450693786558491),(127,20267261987),(130,19193880587),(132,222846737750257574251306500102),(133,707150362641645626),(134,1139540462795325640),(135,1179729),(136,9335038905074483724316),(138,104580717454776699510505498),(140,157788308144236),(141,70730203790875229994827856),(142,175926222979113),(143,292183168895648676922999848970),(144,8043744288724418265207),(145,202317387866183),(146,76170960576739325741105239),(147,4362526767),(148,139103992987762),(149,981902378725490711),(150,563008783400960048),(151,86748360332910008484978714),(152,4612167956920005042223),(153,235),(154,436899746758737942),(158,3948013104425280782395),(159,623978001602388968980481581114),(161,14564384972),(163,1139539363350806728),(165,6510166038),(167,981886985562906720),(169,139102650572914),(171,977334450822586415),(173,1010196553111146859514741596188),(174,124804368777350),(176,100063276474465),(178,238056548728879),(179,95117554827398),(182,14020660522982594027627),(184,981884784526180375),(185,26391433527322),(188,183624415182921),(189,1324087979945549830),(193,24696889441),(198,124259243778183),(200,7919501382),(201,122060220588185),(203,139102919516274),(206,1841990940970115082),(207,111225160157999574620143650),(208,6510280774),(209,129207180558450),(210,121510733349021),(211,8634062633022300176498),(213,8080642294766592663666),(214,999919527893147728),(220,6510280726),(225,14564294809),(227,139104597336257),(228,57179973885999),(229,9335070433022802575474),(232,120410953375858),(234,623992509044486440081238532143),(237,76473192009125538680750227),(242,9003033547145962250450),(243,968389382297419890),(244,563003285842878523),(250,986404329085616214),(253,26391433527318),(254,68726658129949),(255,27649384496),(259,7919640653),(261,15772442738),(263,842271545871089778),(264,15705333875),(265,12550856870),(271,63225878470682),(276,4612122917624391147576),(279,157244525559863),(281,16979476569),(286,20771581023421935362136227850628759586),(287,14429905031),(288,16980549746),(290,120410819158130),(295,15090724731817902161945),(297,986407080080064710),(299,118211661160562),(302,102816619585650),(304,16443416690),(305,837769598330101906),(306,59380137992239),(307,963875881360449600),(312,1139509673315336306),(314,68727396376605),(315,8191327264458147045523),(317,124259244089458),(318,986406526230118514),(320,76471273484644193533558838),(321,8633941019883402027051),(330,129207046316146),(333,986407080079966322),(334,98967590625448),(337,76473192153242926384005267),(339,14496997490),(345,14462504088657352523800),(347,58829979476015),(352,6715425585332478730355),(362,15772344434),(364,292764215570391063),(366,139100771647627),(368,9335106464020656914632),(372,7932789071164753059932),(375,68312278770055771986509938),(380,121510196109427),(384,124259512524914),(385,71032583243134717486383254),(391,986407080079450226),(393,8080646800016024371314),(395,264949393471234821048244518918),(397,1468220762355195910),(399,102816619479154),(400,563003285842821179),(401,16912818291),(402,10588967062403027492890),(403,1957934),(407,8043622688235273388188),(410,8080516178031825715357),(412,130857051955366),(414,12323713192791696400464),(416,16980312178),(418,119860928594035),(421,193522435891291),(425,124257096343666),(427,12175328519691929477130),(432,8338910223695174844530),(433,1017933924591100018),(438,990912328974811250),(442,1945748559580815440),(445,35737886212118),(448,35737886392346),(449,9298122883533751640119),(461,842273747041992818),(462,1837523629186318408),(467,1657518184167383113),(473,1769969634775760968),(476,12470404365078758055954),(477,102816619348082),(480,986406526162886770),(482,986407080079573106),(484,1751918947952836614),(486,837769593967280186),(487,100953939833756496760979510),(488,563008783803703313),(492,1842004685469474822),(493,14942425704640249831496),(496,13577366647032892629039),(505,30226429398166602210934808),(506,224307083640913),(508,1058470171944280203),(510,864791191932821568),(512,869293696008462390),(514,8191345281056015335538),(515,819738705199775883),(516,986407080079843475),(519,183624951619595),(547,1058473470210654343),(554,53331683188784),(556,1071985919098724522),(571,1585335794821455960),(574,27650351169),(588,563008783467946031),(600,864774697849118784),(623,15168102569),(627,197919140020264),(630,990912328974688403),(633,157244793290811),(656,8191327264449422172208),(658,127558516924591),(695,172629432950834),(703,1751965683640090678),(711,9335124487216131956941),(718,139103456157864),(726,25841342136342),(730,15089887040847405711394),(732,563008782662639633),(734,3547451),(735,563008783468159002),(736,14499591230488700059682),(739,8634076146022420430995),(747,3383583),(751,966682),(752,3547287),(753,4612122917624391098390),(757,1765476482522202166),(759,3186983),(761,3350823),(767,3481903),(772,535981687810162711),(778,16040788135),(780,128651249950816),(786,3547457),(789,1837534076560130102),(791,3539062),(800,3481935),(801,3514703),(811,58829979648026),(814,3514715),(833,3416427),(842,1414189110826254383),(850,3449203),(858,176478126538832),(859,7919378488),(861,59378997141552),(870,64877696352336),(871,563014831117656144),(872,10133970992),(873,3440758),(879,4966629402),(925,819735405792378934),(929,864771402066083904),(933,981864992377716826),(935,80273610948704),(945,202866405605456),(950,15168037033),(952,517946396431958042),(959,32438948700182),(969,999917878961037335),(994,64877293428758),(1020,13429788191944845393964),(1021,183624952004678),(1022,1769673),(1024,7919378480),(1028,3383599),(1030,2891798),(1031,3383414),(1033,64877696319568),(1035,563008783803490351),(1036,563014831788851280),(1037,3547423),(1040,4612167947571941474351),(1041,175926222979119),(1042,3506294),(1043,100613233180719),(1047,19193880635),(1048,1360145915297792047),(1054,19193585689),(1055,2629947),(1056,292766415130607658),(1060,13651694112460170485810),(1065,3514721),(1068,1053959972763656298),(1071,3383643),(1072,2892123),(1074,3416379),(1076,1134987379708313724),(1077,539769061058762446553242501160),(1080,53332488413209),(1083,7718232086),(1084,9298230999063343480966),(1085,963875885588340800),(1086,3547439),(1088,1135024766056366199),(1092,3416445),(1093,3514655),(1094,16376324249),(1095,7919591483),(1097,23689961520),(1106,35737349513254),(1107,3383631),(1111,19260899398),(1113,65427452125264),(1116,35737886392342),(1117,15089887047994768236578),(1119,119857237196827),(1123,966678),(1126,3481969),(1127,138553096110173),(1128,130857655943341),(1136,1360145915297783846),(1139,292766414593671194),(1147,208915598762076),(1153,14496473193),(1157,9298023790046486437952),(1160,999919527894007901),(1161,58828234645551),(1168,100615112966278),(1169,999919527894032538),(1175,59380608016472),(1181,8191345281055344517259),(1182,157236270161942),(1195,436897547735482390),(1196,202317388120161),(1197,106114214789265),(1210,190771777732688),(1216,19193847863),(1223,1925342),(1224,1769641),(1226,481920898216362031),(1227,172633727918130),(1231,1818670),(1233,8191340772507713495179),(1235,1657393389530579041),(1238,22415990864),(1246,1504267153238089755),(1248,138554169466976),(1251,35737819103257),(1253,7919058966),(1256,864770296446795802),(1267,68727396532331),(1269,1657393389530579024),(1270,16980312277),(1271,999920078253801499),(1281,22415155274),(1282,1999017),(1285,999917878961135687),(1287,1558361475721682970),(1289,130857052070089),(1299,972846246170206300),(1302,16980312245),(1305,22415155270),(1311,65425304379439),(1318,999917878961684615),(1324,999920078253408331),(1337,122060220735638),(1340,23623114844),(1343,999917878961954951),(1346,4353949574180433748015),(1349,7919640664),(1360,981884781506158646),(1363,117269494144196338226946082),(1364,175926222954521),(1365,139100771647584),(1366,819754099772031030),(1371,12281454639),(1381,8006855301971831169081),(1402,23623114840),(1409,1414162722278776874),(1412,981902378725728346),(1432,183625623232592),(1438,7919378479),(1439,8670969634721742692491),(1440,1558304301117038618),(1442,1139544861982810317),(1443,13355929156955920621615),(1453,15772401839),(1456,1818799),(1478,118209782366361),(1480,124806650757288),(1489,8191345281055143190685),(1518,119853948862539),(1519,117659959230487),(1522,98967590600800),(1526,6510313494),(1528,175926222970905),(1547,29058670640),(1550,563014831788802090),(1572,19193618461),(1581,5838921754),(1582,5838921750),(1583,712759),(1587,7919640663)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ac2bc880f08f9 0x4606e839f0022 0x1e843bc857b0d9d 0xb43c640178f2a) (w 0x217c50741418fb2 0x2bc01e86670836 0x178c10f806b0956 0x408381e908e2)) (q (w 0x56615480c2829b 0x1adc1158227017a 0x15ec10f8801118e 0x5040a687490f02) (w 0x440a7839f002e 0x55c1a04011801e 0x23c06e8017873e 0x316c0354141814e))) (q (q (w 0x1e0c4e3870b02a6 0xfc343414d81e2 0x143438084af09f2 0x1de403481530396) (w 0x1e740718795069e 0x1e14070403f8ef2 0xa2c0a881e104d6 0xbcc15e82bb0332)) (q (w 0x19c431285bd05ea 0x108c40984ad12ae 0xf3a034c3ed0682 0x15f433383fb114e) (w 0x108c40984ad12ae 0x41c034806b0682 0x1ad45f8403f807e 0x54c1a087090846)))) (q (q (q (w 0x2c2409588c680d3 0xfc3c0806901c3 0x504094814d073e 0x1fb42188076807f) (w 0x178c4ab81350e2a 0x1a608380af019a 0xb5402183210fe5 0x9fc2ef857f00d2)) (q (w 0x1aa021c3ed020e 0x177c02180350c12 0xeca01ac13f020e 0xdd42f5404382f2) (w 0x12ac024847b0086 0x229c4078853095a 0x1fc30e86230c4a 0xe7c01a87d10fb2))) (q (q (w 0x4401f827f01ba 0x1a6155811c806b 0x1de08083c901bd 0x1dc009801f0269) (w 0x217c44481050152 0x199c33486251036 0x1de423884ab0ce2 0x4e3cc873d0f42)) (q (w 0x16fc03582d50f11 0x41c3c681e908e2 0x8a414585e280ef 0x74c43440cd8d9e) (w 0xbbc07c825708b2 0x14b4105829504f6 0x224505838881bb 0x23c00380dd00ca))))) (q (q (q (q (w 0x17742118a3f0c82 0x41c49e89570f8a 0x4f2003c001019a 0x106c20f83b1062a) (w 0x2d43f98715087a 0x33400380af003e 0xe0c03540078002 0x4c03b80cd000e)) (q (w 0x1a5a003c03f073e 0xca419983a7003a 0xaa414483f30186 0xe72009c2f317e2) (w 0x233405483a707b2 0x4c30e86210bae 0x2a40ac4013895a 0x19c4312881b05e6))) (q (q (w 0x11fc23d80710026 0x1aec11582270236 0x231c16a87d50a1e 0xfb43ca87d10e92) (w 0x82426985828027 0x1d2c2af81b100c2 0x95c10a80db1082 0x23c376828b0522)) (q (w 0x293420d841f0d76 0x143c40b85b90102 0x7c0b887d5087a 0x1f443a48013015e) (w 0x38400087950f02 0xfc1cf80070fb2 0x1f12003c0350022 0x15ba009c93d064a)))) (q (q (q (w 0xa2c14882f3107e 0x4c00f87df0102 0x1f3c07887e30f06 0x1c3cb874d0fb6) (w 0x1e008803f006a 0x279a008c00116b5 0xcf2009c8191206 0x199c45386711036)) (q (w 0x63c223401d8002 0x23c1108454806b 0xfe1cf800116c2 0x2d12032c35d11a1) (w 0x1c60a185810a36 0x28b40ae80651721 0x13ac0388a7f0812 0x1692032c0010a52))) (q (q (w 0x10e42c540718002 0x226053808e80ef 0x108c32285e10835 0x41cf81a1071a) (w 0x1ac2bc8c668187 0x3760e88092819b 0x37e18383090355 0xce407c824501a1)) (q (w 0xd0443c818f0096 0x9c1ac835d0346 0x82c26f836306a6 0x2cfc3a740278a52) (w 0x444394806d078e 0x12e00080f301ee 0x50c34783650ff1 0xac42c585b5033e)))))) (q (q (q (q (q (w 0x5cc1c081b3055e 0x16343a680350096 0x1f6c1108c170d3e 0x42778b61011e) (w 0x163c286810c806b 0x139427480650a62 0x305c34f8529006a 0x45b0808f0442)) (q (w 0xd44ca87de806b 0x23c0c982210e16 0xfd201ac00116c2 0x158c4f585311176) (w 0x14942c984e50ac2 0x443ef82111382 0x187c44487db0e9a 0x1f8c03f8621119a))) (q (q (w 0xfc3cb8007006a 0x1ca418187de8023 0x312441880af01e6 0x23c110813b0272) (w 0x18742eb88090022 0xfc3cb800700fe 0x2cf44cf40118002 0x400880ea806b)) (q (w 0x12e489808e8023 0x1e5c01387df014e 0x46003803f0022 0x222013c7e500b1) (w 0x1de42bd803f967a 0x8b429040598022 0x27b407c40658002 0x44c7821080db)))) (q (q (q (w 0x163c509806c80ff 0x1e4c3fd406d8a52 0x175c45384f5026e 0x40ff86bb11ce) (w 0x170406582b281a3 0xdec4ab82491176 0x38611580f70efe 0x1cec03080ef0419)) (q (w 0x2bc20d841f078e 0x1c7407b80d101c2 0x77c11882e703da 0x51c1b28a2d0582) (w 0x1db40c68a130106 0x19437187850a5a 0x1fc03687890e72 0x12c000857b007a))) (q (q (w 0xe7c03f806d0f12 0x401a857b007a 0x12e00081e4806b 0x222c05483d90271) (w 0xd402c4061904a 0xd606680070022 0x2a2c53c806102b5 0x186015880f0cce)) (q (w 0x29e4198847b0005 0x7401288a50a2a 0xfb40e4822104ca 0x21e41e380928007) (w 0xf1c39d406587f2 0x694033806308c6 0x284c0c680650146 0xc047852d00fe))))) (q (q (q (q (w 0x1ce401e878d073e 0x40088035000e 0x272c0578a4c8007 0x1ff402e80f30216) (w 0x108c53c871f08d6 0x11143d083cd04ea 0x15ec108880f0cce 0xd64488405d8002)) (q (w 0x12c21181430952 0x15242a6855f0762 0x1a944078667049a 0x844257857b0da6) (w 0x139a025c05d0002 0x1943ce88190662 0x14b40c680430cf6 0x1a453c808f08f6))) (q (q (w 0xf341cf8b3d0092 0x199c30e87990f42 0x12c4128643101e 0x15ec0038011006a) (w 0x58407340438006 0x9a025c57b09de 0x15ec59e80610026 0x30743ae4013873e)) (q (w 0x1760a881550eaa 0x2a2c02e84230025 0x15ec22280430096 0x1c00880350006) (w 0x31c0ae4003819a 0x248c0798099026a 0x132c2c482610626 0x7441e2829b015e)))) (q (q (q (w 0x4e18780010416 0xa1449185bd132d 0x164c06d83130d96 0x132c2c4855f04c2) (w 0xd600081d10536 0x10e00180dd000d 0x319c1cf88b300d5 0x10e021804b80d6)) (q (w 0x12ac1eb832910d5 0x2cc41a680b1095a 0x106412b826317ba 0x41c6838b062a) (w 0xafc1cf80f080bb 0x2c0c147817700ba 0x21c00681bb11c2 0x22242ff86410cce))) (q (q (w 0x17742eb88650d06 0x2d84047813b0bb2 0xb5400082a70066 0x2194147869480bb) (w 0x4ec0dd85d90b5a 0x23c0dc808480c3 0x108c16a800d00c2 0x71c0e5405d80ba)) (q (w 0x13ca030c0330482 0x180444586431466 0x107c18a899f11c2 0x196000800d015e) (w 0x11c45a0886115e9 0x5c43858715020e 0xcc0328423087a 0x7c05a8293001a))))))) (q (q (q (q (q (q (w 0x11da02ec06100ba 0x345138423101a 0x1843d0879508e2 0x196000898f0f2e) (w 0x2d400682e90e01 0x1e842388065003e 0x19603087970f2a 0x223416f84cb0159)) (q (w 0x5c403e858b01da 0x293420f83b100a2 0xcc15389910836 0x2bc53988250cba) (w 0x29438540518002 0x144211843d02e2 0x231c00f80b5001a 0xcc030806500ba))) (q (q (w 0xe7c04f401f81c6 0xadc04740518f06 0x1440948b610f12 0x401987790f02) (w 0x1b8c03986fe80a3 0x4bc1e8808f049e 0x1843c4878d056e 0x1e041f682d50c56)) (q (w 0xcc39c877901f6 0x7a4171878c80bb 0x1e0c02e806b0242 0x2bc01987790f02) (w 0x1de4447801f00a2 0x7e019801f0f02 0xe7c21e89ad083d 0xb43e7817100a3)))) (q (q (q (w 0x2bc41286430066 0x30403580010af6 0xb600f857b118e 0x293407680970689) (w 0x108c53989910836 0x2d403a806b0e02 0x1e5446380af0182 0xb43cc873d0f2e)) (q (w 0xb6000801f0af6 0x6e019801b0ef1 0xc541cf88af105d 0xcc01e8781083e) (w 0xb94556405d8002 0x4d4239871d0502 0x174057839f013e 0x264400d857900d6))) (q (q (w 0x1e0407d8779007a 0xcc00f802d0f06 0x29e41eb84868037 0xd5c0b080791516) (w 0x40c31d8663023e 0x177c1038c4907b2 0x20c52c401f81fe 0x418a831d071e)) (q (w 0x107c1df8040805b 0x106a020c0010836 0x93421e888d1092 0x42bd87970e16) (w 0x29c00f808e80bb 0x203c33384450066 0x222c054862f10fa 0x1c0200fc57b104a))))) (q (q (q (q (w 0x1ac02e801f00a2 0x2bc06080b9016a 0x1a9441286430036 0x231c000857b0da6) (w 0x30c385401f8af6 0xf14210843d062a 0x30405a806b03a2 0x400f801b015e)) (q (w 0x1f8c30c8b4680a3 0x82c00680930f2e 0x74404d8197095e 0x15f42ec806b0d06) (w 0xcc02888c70276 0x7c00d8b61011e 0x27bc09c401f8002 0x1914255881b08d6))) (q (q (w 0x1cec1ad838d003a 0x107c20d8315078e 0xe7c0198a4d0082 0x15e402d40518002) (w 0x6c057805100d6 0xcc3c1839f007a 0x54069405b803e 0xf1c31a80d90636)) (q (w 0xda412983b307e6 0xe341c583150652 0x12ac256864107ae 0x14409d801d0bba) (w 0xf43c2801b07da 0x7c0198783073e 0x21dc035405180b6 0x12a028c05b00a2)))) (q (q (q (w 0x7c3c18051009a 0xee200dc0330036 0x7e2a6854907aa 0x9da025c40f0271) (w 0x2a2a028c001078e 0x135414d405b8466 0x186000841e80bb 0x11a2032c00108c9)) (q (w 0x420d40678002 0x1b6000892280d3 0x29fa039c0011499 0x44d140758002) (w 0x1f6000893a80f3 0x27203fc0011745 0x42e340858002 0x26600081ac812f))) (q (q (w 0x101204ec0010325 0x63404740018002 0x27e0fc81da811f 0xa8a04bc1f9012d) (w 0x25d45a040a383f2 0x12fc25c8548814b 0x6c02c878e814f 0x3cc1d8806680b3)) (q (w 0x1a9412687710a9a 0x2da033c57b0da6 0x190c317881b0096 0x10c3cb40a9904a) (w 0xb82056c01b0f1e 0x10f402840b18612 0x13c403387a6816f 0x1fec023834909ea)))))) (q (q (q (q (q (w 0x1a4c198832912b2 0x15ec4128643101e 0x11c054839c808f 0x2bd453c83d700de) (w 0x1d0419387a9073e 0x203c34986670f56 0x8442bd88250c86 0x4cc00d87af0f1e)) (q (w 0x18c0b38be4808f 0x1c2c3948a2d00a2 0xc01580831596 0xab42bd827f001e) (w 0x1adc1938a13011e 0x4cc108802f0af6 0x9fc117804700b2 0x3e2bd862f1036))) (q (q (w 0x231c11380210061 0x10c3a687e3047a 0x934053862f0b7a 0xaa42bd86d30d4a) (w 0x3c09980270556 0x164023857b0d6e 0x1e3c54287ae801f 0x4cc2bd800f0036)) (q (w 0x3e2bd800f167a 0x255a010c05b0f51 0x1c0c1a080b50846 0x65c045839f02a6) (w 0x6c3d4802110f6 0xe2010c00f04fe 0x3c13f8007032e 0x65c00340278042)))) (q (q (q (w 0x84013857d0052 0xe72010c00f04fe 0x124054847b0662 0x1d045458a79134e) (w 0x1ea43d987af0f56 0x8440786930cce 0x255a013c01b0266 0x10f40798703016a)) (q (w 0x33c00980010846 0x4e00d827f0136 0x1e9c04584710149 0x21ec1cf80910026) (w 0x1ebc007827f004e 0x1ea401087b30266 0x9e02180138036 0x1c2c03680f3006d))) (q (q (w 0x74401a843d0286 0x20401480070136 0x1f7c4e087e3024a 0x6c013874d0fb6) (w 0x84056800f04fe 0x2c2003c0130266 0x6c141400f861a 0x860ea874e8027)) (q (w 0x6c3bd80030f05 0x10c3c14003800e 0x1e003801b0ef6 0x1aa011c01b0045) (w 0x2bc211831500c2 0x231c545819118ce 0x440118006804f 0x13a403b4023800e))))) (q (q (q (q (w 0x274402280548057 0x524072806502e6 0x4c3a1806306b6 0x20c3d48093078e) (w 0x6c011800f01f2 0xac04e84df047e 0x241cf802704ce 0x84400d80030f52)) (q (w 0x195c3d3400f8046 0x462009c01b0116 0x6742da813b0ac6 0x32c00e8048805f) (w 0x9449740318846 0xec0178030804b 0x27403a80210e06 0x86401284230812))) (q (q (w 0x1ecc2878821043a 0x22cc1338013001e 0x1ebc1cf8009004e 0x6c3a087ab0f52) (w 0x4401180590006 0x37403540038006 0xe7c01388b30026 0x6c00887a90f5e)) (q (w 0xe00180070046 0xa003c04900a5 0xb240014009856a 0x461698002801f) (w 0xa009c20f0005 0x44c001401b822e 0x8e16680028043 0xa013c25d0005)))) (q (q (q (w 0xb2c001402f859e 0xd616b80028063 0xa01bc0790005 0xc7c001403981ae) (w 0x10e00481088077 0xa022caab0005 0x1f4001404785ba 0x14603f80028093)) (q (w 0xa029c39b0005 0x2140014055865e 0x16e19a800280b3 0xa031c09f0005) (w 0x2403d4067812e 0x1ae27680028013 0xa036c2130005 0x28c001406f8776))) (q (q (w 0xe2ce800280ef 0x1e61a4846b00a1 0x1ee41286431379 0x2c2203ec0d50f19) (w 0x1e0a004c8810012 0xa203fc57d0016 0x5b400640098012 0x91c27b801e8103)) (q (w 0x1ea418b8a0301fa 0x203c33387ab043a 0x1b4c35288250c86 0x192440d81390182) (w 0x3fc05c81bd000a 0x2f4044862f10fa 0x804110857b118e 0x15ec317887d0406)))))))) (q (q (q (q (q (q (w 0x1943d340058112 0x29e407e834908d6 0x203c33387a91406 0x4e407988250c86) (w 0x208c2bd862f1036 0x203c30e8005050e 0x162bd8089118e 0x15ec0028b3d0f5d)) (q (w 0x802002c02f0112 0x2a841c7401f85b2 0xb60308315005a 0x2cf4032c02f0ef5) (w 0x1240a340838112 0xbe407981150e76 0x1a401683b10142 0xac3c4803d00e6))) (q (q (w 0x305c368865f0c8a 0x15e401480890442 0x4cc00280650106 0x1842678070800b) (w 0xae38a843d0b16 0xc540c8839f0f51 0xb6381843d00c2 0xa7200fc221003d)) (q (w 0x19c01c800f0062 0x1b0401180808073 0xb41918039101e 0xac09c80f3003e) (w 0x209444589810052 0x21f446380af016a 0x142bd81330c5e 0x12c021401f8112)))) (q (q (q (w 0x190c445827500f6 0xc5c101402b904a 0x11ac028871c805b 0x280c53c84830692) (w 0xe3201cc6710c8a 0x209401586430032 0x11ac0244019811a 0x10400e873b0956)) (q (w 0x15e401483c700e6 0x4ec09c80af0032 0xe7c04980391036 0x663c18739007a) (w 0xe7c01cc01d0695 0x1e0403e80290f06 0x4cc3c6803d0032 0x1b2002c005003e))) (q (q (w 0x319c3d24019830a 0x1d43a1401f8f52 0x1e9c2118077008e 0x19143388b3115ea) (w 0x1d0a01ec0330f5e 0x3cc0318047047e 0xcc01e881b0272 0x106133801e807b)) (q (w 0xe7c02080190079 0x1b201ec0330f52 0x10e57a84230c2a 0x84426f8671008a) (w 0x224110816500e2 0x4cc0448005007a 0x1f0c4498042807b 0x10e11088270af2))))) (q (q (q (q (w 0x14402d804f0e85 0x11ac48587a700d6 0x1d400e8a790696 0xe7c28780250846) (w 0x1ecc3a087af0f52 0x6455b83ed0066 0x10402180708033 0x22400280330032)) (q (w 0xbca002c03d0266 0x199c10b821b00ae 0x6f410140198c3a 0x2cc2f9819d02f6) (w 0x17bc0bd802c807b 0x1894554821b154e 0x86c01e80070ce2 0x4e409d808d0166))) (q (q (w 0x6440480190bae 0x662418498800f 0x1409d80af00dd 0xf625887a8805b) (w 0xc54211829b0f4d 0xe7c1c684ad1662 0x4cc3d78041800a 0x175c33385dd0c82)) (q (w 0x10e381877b107a 0x1ea4021803d0051 0x88400b805e8087 0x252022c089000a) (w 0x11402140038006 0xe7c0968780808b 0x1e243c68783009a 0x2240028221147e)))) (q (q (q (w 0x164203403f807e 0xfa023c27d034e 0xfe02280430266 0x199c15881b500ad) (w 0x1c2eb88b903f6 0x1e1437f87830276 0x220442c857d0e72 0xfc0148bdf118e)) (q (w 0x10c0448133008a 0x17743208040800f 0xfe01685d70cce 0x1ebc01f803d0f49) (w 0xf600381330f52 0x88410081750075 0x17fc01e80050112 0x1e003802d0bba))) (q (q (w 0x1a016c76307c1 0x11ac47b402f805e 0x1436f834906da 0xecc24288f68077) (w 0xec091831b0c6a 0x1f6c3f189c1002a 0x24c394874f06ca 0x3cc010801b03ce)) (q (w 0x11c03380df03a2 0x23342ec88890066 0xfb4006813b0bba 0x1c01781330112) (w 0x8742734015800a 0xe9c1ed85350cfa 0x21c40c1839f134e 0x175c33385dd119a)))))) (q (q (q (q (q (w 0xee28780b50276 0x1f3c0fe80230e51 0xbc00a80870076 0x22409d85dd0c82) (w 0x1c099800d016a 0x3462e8028801b 0x3605a80070066 0x741a580dd0e11)) (q (w 0x141f680250846 0x319a00ac39f0df6 0xcc00a80290afa 0x1c44287870b000e) (w 0x4cc017800d0e2a 0x108c01c8780801b 0x2ac0148025009a 0x1e0c39c8005073e))) (q (q (w 0x1bfc3c687890a1e 0x4cc0178033001a 0x242c5f64007800e 0x28142468002801b) (w 0x441a082410386 0x262001c007000a 0x341cf80c103ea 0x2006c003000a)) (q (w 0x60108005019e 0x34000887b003e 0x49c04440018f52 0x2fb403c814a801b) (w 0xdc1bb849e802b 0x2dc074801301ea 0xc0400383c103a2 0x340004013800a)))) (q (q (q (w 0x6400a871c8003 0xe7c016400d8112 0x1e3459e800d07ee 0xa404487890006) (w 0x1e0c3bd8005009a 0x9c2000c1330002 0x441208a05006a 0x742554003800a)) (q (w 0x36003843d073e 0x34014800907f9 0x1ea43d387b308e2 0x22400181270002) (w 0x22400280168013 0x1e342388130801b 0x1e243c0877b001a 0x243c180890266))) (q (q (w 0x6c02940018002 0x5d42d689210362 0xa8403680af0192 0x140448027000e) (w 0x1c2004c08900ce 0x2e34062836109ae 0x9c00382a100da 0x4cc00080050012)) (q (w 0x10f402e80128003 0x1c002802300e2 0x1002004c0030002 0x51400782fb18be) (w 0x2401480070002 0x3600081330066 0xa4087807f0bbd 0x1e32008c0010066))))) (q (q (w 0x2ec39c87830056 0x1fc46380c1017e 0xcc00480290022 0x3408781330006) (w 0xc402a40098002 0x8c4ad800f001b 0x3e0038001028a 0x3a009c8bf0bbd)) (q (w 0x1b34009400f8012 0x26440064013919e 0x14011843d054e 0x22fa002c0070002) (w 0x1401480110016 0x401980230026 0x3c08780030012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h56 h61 h64 h79 h92 h94 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2570532 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2195 u47 47),Z3542⟩,⟨Z401,Z1343,Z2344,Z3801⟩,⟨(R u15 Z631 15),(R u34 (R u1 Z1668 1) 34),Z2729,Z3924⟩,⟨(R u115 Z950 115),(R u98 Z1948 98),(R u124 Z3111 124),Z4040⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1191 56),(R Z2222 u123 123),Z3617⟩,⟨(R u65 Z450 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u127 Z2420 127),Z3833⟩,⟨(R (R Z694 u16 16) u30 30),(R u115 Z1792 115),Z2799,Z3946⟩,⟨(R u18 Z986 18),(R u39 Z2020 39),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64),Z4064⟩⟩,⟨⟨(R u1 Z212 1),(R Z1234 u120 120),(R u124 Z2269 124),Z3684⟩,⟨(R u15 Z531 15),(R u94 Z1478 94),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z815,(R u98 Z1838 98),Z2921,Z3987⟩,⟨Z1046,Z2093,Z3343,Z4114⟩⟩,⟨⟨Z329,Z1280,(R Z2323 u125 125),Z3745⟩,⟨Z593,(R u94 Z1541 94),(R (R u115 Z2645 115) u123 123),Z3900⟩,⟨(R u18 Z898 18),(R (R Z1901 u97 97) u103 103),Z2971,Z4017⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3467,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1176 u95 95),Z2200,Z3561⟩,⟨Z405,Z1350,Z2361,Z3809⟩,⟨Z643,(R u98 Z1736 98),(R Z2751 u125 125),Z3930⟩,⟨Z960,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u124 (R (R Z3121 u92 92) u123 123) 124),Z4045⟩⟩,⟨⟨(R u65 Z127 65),Z1199,Z2228,Z3632⟩,⟨Z497,Z1395,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3843⟩,⟨(R u94 Z707 94),(R u34 Z1801 34),(R u127 (R u115 Z2843 115) 127),(R Z3952 u112 112)⟩,⟨(R u82 Z1008 82),(R u56 Z2031 56),Z3318,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1242,Z2285,Z3703⟩,⟨Z546,(R u94 Z1527 94),(R u115 Z2621 115),Z3878⟩,⟨(R (R Z826 u79 79) u112 112),Z1852,(R Z2934 u61 61),Z3997⟩,⟨Z1053,Z2106,Z3399,Z4119⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1288,(R Z2328 u125 125),Z3759⟩,⟨(R Z612 u92 92),(R u94 Z1547 94),(R u124 (R u115 Z2681 115) 124),Z3904⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),(R u124 Z2992 124),Z4023⟩,⟨(R u18 Z1095 18),(R u98 Z2160 98),Z3493,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1180 u95 95),Z2207,Z3589⟩,⟨(R u1 Z424 1),Z1357,Z2365,Z3823⟩,⟨Z653,(R u98 Z1742 98),(R u56 Z2756 56),Z3935⟩,⟨Z964,Z2011,(R (R Z3198 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R Z165 u2 2),Z1211,Z2241,Z3639⟩,⟨(R u15 Z513 15),Z1411,(R Z2511 u51 51),Z3850⟩,⟨(R u94 Z717 94),(R u34 Z1813 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3958⟩,⟨Z1023,Z2064,Z3325,Z4076⟩⟩,⟨⟨Z244,Z1259,(R (R Z2302 u47 47) u61 61),Z3725⟩,⟨Z558,(R u94 Z1532 94),(R u115 Z2627 115),Z3882⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1867 39),Z2947,Z4001⟩,⟨Z1064,(R Z2115 u97 97),Z3452,Z4125⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),(R u18 Z1303 18),Z2332,Z3764⟩,⟨(R Z617 u92 92),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2706,Z3911⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R u124 Z3003 124),Z4027⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2174,Z3505,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u56 Z1186 56),(R Z2217 u123 123),Z3596⟩,⟨(R u65 Z443 65),(R Z1364 u31 31),(R Z2377 u112 112),Z3829⟩,⟨(R Z666 u79 79),(R u39 Z1764 39),Z2778,Z3942⟩,⟨(R u18 Z981 18),(R u39 Z2016 39),(R u94 Z3221 94),Z4057⟩⟩,⟨⟨(R Z191 u66 66),Z1222,(R u124 Z2257 124),Z3665⟩,⟨(R u15 Z524 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3857⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1828 98),Z2912,Z3983⟩,⟨Z1037,Z2086,Z3335,(R Z4085 u112 112)⟩⟩,⟨⟨Z283,Z1268,Z2307,Z3735⟩,⟨Z565,(R u94 Z1536 94),(R u115 Z2639 115),Z3886⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,(R (R Z2960 u123 123) u125 125),Z4011⟩,⟨Z1071,(R u34 Z2132 34),Z3462,Z4132⟩⟩,⟨⟨Z384,(R u94 (R u82 Z1331 82) 94),Z2339,Z3793⟩,⟨(R u15 Z622 15),(R u94 Z1646 94),(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨Z934,(R u98 Z1937 98),(R u63 Z3030 63),Z4034⟩,⟨Z1129,Z2186,Z3524,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2196 u47 47),Z3543⟩,⟨Z402,Z1344,Z2345,Z3803⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1669 1) 34),(R Z2747 u125 125),Z3925⟩,⟨Z951,(R u98 Z1950 98),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1192 56),Z2223,Z3618⟩,⟨(R u65 Z452 65),(R (R Z1391 u92 92) u123 123),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3835⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z1794 u97 97) u103 103),(R Z2801 u120 120),Z3947⟩,⟨(R u82 Z997 82),(R u56 (R u39 Z2021 39) 56),(R u127 Z3260 127),Z4065⟩⟩,⟨⟨(R u65 Z225 65),Z1235,(R Z2271 u112 112),Z3686⟩,⟨Z536,(R u94 Z1479 94),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z817,(R u98 Z1839 98),Z2927,Z3988⟩,⟨Z1048,Z2096,Z3352,(R Z4115 u112 112)⟩⟩,⟨⟨Z332,Z1282,(R Z2325 u125 125),Z3749⟩,⟨Z595,(R u94 Z1542 94),(R (R u115 Z2646 115) u123 123),Z3901⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1904 u97 97) u103 103),Z2972,Z4018⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3488,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1177 u95 95),Z2201,Z3575⟩,⟨Z406,Z1351,Z2362,Z3813⟩,⟨Z650,(R u98 Z1737 98),(R Z2752 u125 125),(R Z3931 u112 112)⟩,⟨(R u115 Z961 115),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4047⟩⟩,⟨⟨(R u65 Z128 65),(R u56 Z1200 56),Z2230,Z3633⟩,⟨(R Z509 u66 66),Z1399,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3847⟩,⟨(R u94 Z709 94),(R u34 Z1802 34),(R u127 Z2847 127),Z3953⟩,⟨(R u82 Z1009 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3319,Z4071⟩⟩,⟨⟨(R u65 Z237 65),Z1247,(R (R Z2297 u47 47) u61 61),Z3716⟩,⟨Z547,(R u94 Z1528 94),(R u115 Z2623 115),Z3879⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z1854 39),(R Z2935 u61 61),Z3998⟩,⟨Z1057,Z2109,Z3424,Z4121⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u18 Z1290 18),Z2329,Z3761⟩,⟨Z613,(R u94 Z1551 94),(R u124 (R u115 Z2682 115) 124),Z3907⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R u124 Z2994 124),Z4024⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),Z3495,Z4148⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1181 u95 95),Z2209,Z3591⟩,⟨(R u1 Z426 1),Z1361,Z2374,Z3826⟩,⟨Z654,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2762,Z3937⟩,⟨(R u18 Z971 18),(R u39 Z2013 39),(R (R (R Z3199 u30 30) u61 61) u64 64),Z4054⟩⟩,⟨⟨Z172,Z1213,(R Z2247 u60 60),Z3641⟩,⟨(R u15 Z517 15),(R Z1418 u60 60),(R Z2512 u51 51),Z3852⟩,⟨Z719,(R u34 Z1814 34),(R u56 (R Z2882 u55 55) 56),Z3960⟩,⟨Z1025,Z2070,Z3327,Z4078⟩⟩,⟨⟨(R Z272 u2 2),Z1262,Z2303,Z3726⟩,⟨(R Z559 u79 79),(R u94 Z1533 94),(R u115 Z2630 115),Z3883⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1868 39),Z2948,Z4003⟩,⟨Z1065,(R u34 Z2119 34),Z3456,Z4126⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R u94 (R u82 Z1319 82) 94),Z2333,Z3765⟩,⟨Z618,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2707,Z3913⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1923 34),(R u124 Z3004 124),Z4029⟩,⟨(R u82 Z1115 82),Z2178,Z3506,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1187,(R Z2219 u123 123),Z3613⟩,⟨(R u65 Z446 65),(R Z1367 u31 31),(R Z2378 u112 112),Z3830⟩,⟨(R Z670 u79 79),(R Z1770 u51 51),Z2787,Z3943⟩,⟨(R u18 Z982 18),(R u56 (R u39 Z2017 39) 56),(R u94 Z3222 94),Z4058⟩⟩,⟨⟨Z194,Z1225,Z2258,Z3670⟩,⟨(R u15 Z525 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u98 Z1829 98),Z2914,Z3984⟩,⟨Z1038,Z2088,Z3337,Z4093⟩⟩,⟨⟨Z287,Z1273,Z2309,Z3738⟩,⟨Z568,(R u94 Z1538 94),(R (R u115 Z2641 115) u123 123),Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨Z1072,(R u34 Z2134 34),Z3463,(R Z4133 u112 112)⟩⟩,⟨⟨Z391,(R u94 (R u82 Z1332 82) 94),Z2341,Z3794⟩,⟨Z624,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R Z941 u51 51),(R u98 Z1938 98),(R u63 Z3031 63),Z4035⟩,⟨Z1130,Z2190,Z3536,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1158,Z2197,Z3553⟩,⟨Z403,Z1345,Z2348,Z3806⟩,⟨(R u15 Z633 15),(R u34 (R Z1729 u2 2) 34),(R Z2748 u125 125),Z3926⟩,⟨(R u115 Z952 115),Z1955,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4042⟩⟩,⟨⟨(R u65 Z125 65),Z1196,Z2224,Z3619⟩,⟨Z472,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2446,Z3837⟩,⟨(R u94 Z700 94),Z1799,(R Z2802 u120 120),Z3950⟩,⟨(R u82 Z999 82),(R u56 Z2025 56),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4068⟩⟩,⟨⟨(R u65 Z231 65),Z1236,Z2276,Z3688⟩,⟨Z541,(R u94 Z1481 94),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z820,(R u98 Z1840 98),Z2928,Z3995⟩,⟨Z1051,Z2102,Z3373,Z4116⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1285,(R Z2326 u125 125),Z3756⟩,⟨Z598,(R u94 Z1545 94),Z2647,Z3902⟩,⟨(R u82 Z901 82),Z1905,(R Z2989 u60 60),Z4019⟩,⟨(R u18 Z1088 18),(R u98 Z2154 98),Z3489,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1178,Z2203,Z3579⟩,⟨(R u1 Z417 1),Z1355,Z2363,Z3816⟩,⟨Z651,(R u98 Z1739 98),Z2753,Z3932⟩,⟨(R u115 Z962 115),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3177,Z4049⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1202 56),Z2232,Z3635⟩,⟨(R Z510 u66 66),Z1400,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3848⟩,⟨(R u94 Z711 94),(R u34 Z1810 34),(R u127 (R u115 Z2850 115) 127),Z3954⟩,⟨(R u82 Z1012 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3321,Z4072⟩⟩,⟨⟨(R u65 Z238 65),Z1248,(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z548,(R u94 Z1529 94),(R u115 Z2624 115),Z3880⟩,⟨(R (R Z828 u79 79) u112 112),(R u39 Z1855 39),(R Z2938 u61 61),(R Z3999 u112 112)⟩,⟨Z1058,(R Z2112 u97 97),Z3445,Z4123⟩⟩,⟨⟨Z353,(R u18 Z1297 18),Z2330,Z3762⟩,⟨(R Z614 u92 92),(R u94 Z1552 94),(R u124 Z2693 124),Z3908⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),(R u124 Z2995 124),(R Z4025 u112 112)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2170,Z3496,Z4151⟩⟩⟩,⟨⟨⟨Z88,Z1182,Z2211,Z3594⟩,⟨(R u65 Z440 65),(R Z1362 u31 31),Z2375,Z3827⟩,⟨Z663,Z1746,(R u56 Z2767 56),Z3939⟩,⟨(R u18 Z972 18),(R u56 (R u39 Z2014 39) 56),(R (R (R Z3200 u30 30) u61 61) u64 64),Z4055⟩⟩,⟨⟨Z184,Z1214,(R u124 Z2252 124),Z3644⟩,⟨(R u15 Z518 15),Z1447,(R u115 Z2525 115),Z3854⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u34 Z1815 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3981⟩,⟨Z1027,Z2076,Z3328,Z4081⟩⟩,⟨⟨Z275,Z1264,Z2304,Z3729⟩,⟨(R Z560 u79 79),(R u94 Z1534 94),(R u115 Z2632 115),Z3884⟩,⟨(R u18 (R u1 Z840 1) 18),Z1872,Z2958,Z4007⟩,⟨Z1069,(R u34 Z2125 34),Z3458,Z4128⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),(R u82 Z1322 82),Z2335,Z3773⟩,⟨(R u15 Z620 15),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2710,Z3915⟩,⟨Z917,(R u98 Z1932 98),(R u124 Z3007 124),Z4031⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2179,Z3517,Z4166⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),(R u56 Z1189 56),(R Z2220 u123 123),Z3614⟩,⟨(R u65 Z447 65),Z1381,(R Z2379 u112 112),Z3831⟩,⟨Z671,(R u115 Z1780 115),Z2788,Z3944⟩,⟨(R u18 Z983 18),(R u39 Z2018 39),(R u94 Z3223 94),Z4060⟩⟩,⟨⟨(R u1 Z201 1),(R Z1230 u120 120),(R u124 Z2259 124),Z3680⟩,⟨(R u15 Z529 15),(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z1836 98),Z2915,Z3985⟩,⟨Z1039,Z2089,Z3339,Z4097⟩⟩,⟨⟨Z288,Z1274,Z2313,Z3739⟩,⟨Z575,(R u94 Z1539 94),(R (R u115 Z2642 115) u123 123),Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R (R Z2964 u123 123) u125 125),Z4015⟩,⟨Z1074,(R u34 Z2137 34),Z3464,(R Z4134 u112 112)⟩⟩,⟨⟨Z398,(R u82 Z1334 82),Z2342,Z3799⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨Z948,(R u98 Z1942 98),(R u63 Z3037 63),Z4036⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2191 u47 47),Z3538,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1161,Z2198,Z3559⟩,⟨Z404,Z1349,Z2354,Z3808⟩,⟨(R u15 Z634 15),(R u98 Z1735 98),(R Z2750 u125 125),Z3929⟩,⟨(R u115 Z953 115),(R u39 Z1959 39),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z4043⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1197 56),Z2227,Z3620⟩,⟨Z486,(R (R Z1393 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3841⟩,⟨(R u94 Z703 94),(R u34 Z1800 34),(R Z2805 u120 120),Z3951⟩,⟨(R u82 Z1000 82),(R u56 Z2028 56),Z3317,Z4069⟩⟩,⟨⟨(R u65 Z232 65),Z1239,Z2281,Z3697⟩,⟨Z542,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1841 98),(R Z2933 u61 61),Z3996⟩,⟨Z1052,Z2103,Z3395,Z4117⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1286,(R Z2327 u125 125),Z3758⟩,⟨Z609,(R u94 Z1546 94),(R (R Z2671 u51 51) u60 60),Z3903⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),(R Z2991 u60 60),Z4020⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3491,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1179 u95 95),Z2205,Z3582⟩,⟨(R u1 Z423 1),Z1356,Z2364,Z3817⟩,⟨Z652,(R u98 Z1740 98),(R u56 Z2755 56),Z3933⟩,⟨(R u115 Z963 115),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3194,Z4050⟩⟩,⟨⟨(R u65 Z130 65),Z1210,Z2236,Z3637⟩,⟨Z512,Z1406,Z2488,Z3849⟩,⟨(R u94 Z713 94),(R u34 Z1811 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3956⟩,⟨(R Z1021 u92 92),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3323,Z4074⟩⟩,⟨⟨(R u65 Z239 65),Z1256,(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z554,(R u94 Z1530 94),(R u115 Z2626 115),Z3881⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1866 39),Z2946,(R Z4000 u112 112)⟩,⟨Z1063,(R Z2114 u97 97),Z3451,(R Z4124 u112 112)⟩⟩,⟨⟨Z369,(R u18 Z1302 18),Z2331,Z3763⟩,⟨(R Z615 u92 92),Z1606,Z2700,(R Z3909 u112 112)⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z2997,Z4026⟩,⟨(R u82 Z1109 82),Z2173,Z3498,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1184,Z2214,Z3595⟩,⟨(R u65 Z441 65),(R Z1363 u31 31),(R Z2376 u112 112),Z3828⟩,⟨Z664,(R u39 Z1751 39),(R u56 Z2768 56),Z3941⟩,⟨(R u18 Z974 18),(R u39 Z2015 39),(R (R (R Z3201 u30 30) u61 61) u64 64),(R Z4056 u112 112)⟩⟩,⟨⟨(R Z190 u66 66),Z1216,Z2253,Z3651⟩,⟨(R u15 Z519 15),Z1464,(R Z2539 u97 97),Z3855⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1827 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3982⟩,⟨Z1032,Z2083,Z3333,Z4083⟩⟩,⟨⟨Z277,Z1265,Z2306,Z3733⟩,⟨(R Z564 u79 79),(R u94 Z1535 94),(R u115 Z2633 115),Z3885⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,(R (R Z2959 u123 123) u125 125),Z4008⟩,⟨Z1070,(R u34 Z2128 34),Z3460,Z4130⟩⟩,⟨⟨Z380,(R u82 Z1323 82),Z2337,Z3774⟩,⟨(R u15 Z621 15),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2719,Z3917⟩,⟨Z922,(R u98 Z1936 98),Z3016,Z4033⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2180,Z3521,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1190,(R Z2221 u123 123),Z3615⟩,⟨(R u65 Z449 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2381 u112 112),Z3832⟩,⟨(R (R Z692 u16 16) u30 30),(R u115 Z1782 115),Z2789,Z3945⟩,⟨(R u18 Z985 18),(R u56 (R u39 Z2019 39) 56),(R (R Z3224 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u1 Z211 1),(R Z1231 u120 120),(R u124 Z2265 124),Z3682⟩,⟨(R u15 Z530 15),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z814,(R u98 Z1837 98),Z2916,Z3986⟩,⟨Z1043,Z2091,Z3341,Z4101⟩⟩,⟨⟨Z293,Z1277,Z2315,Z3741⟩,⟨Z585,(R u94 Z1540 94),(R (R u115 Z2644 115) u123 123),Z3899⟩,⟨(R u18 Z887 18),(R (R Z1900 u97 97) u103 103),Z2965,Z4016⟩,⟨Z1076,(R u98 Z2145 98),Z3465,(R Z4136 u112 112)⟩⟩,⟨⟨Z400,Z1341,Z2343,Z3800⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3923⟩,⟨Z949,(R u98 Z1943 98),(R (R Z3042 u51 51) u60 60),Z4039⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2193 u47 47),Z3540,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
