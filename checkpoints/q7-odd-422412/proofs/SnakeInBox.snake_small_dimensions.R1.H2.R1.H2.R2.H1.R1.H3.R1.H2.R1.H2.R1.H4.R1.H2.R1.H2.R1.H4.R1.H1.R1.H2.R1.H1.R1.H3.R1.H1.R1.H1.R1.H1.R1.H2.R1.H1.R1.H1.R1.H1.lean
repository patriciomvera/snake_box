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
private def s2559923 : Store4 := (node (node (node (node (node (lf 90119) (lf 1433647) (lf 122609976631447) (lf 3359063)) (node (lf 114909770817679) (lf 65424767508531) (lf 1135028616763703452) (lf 102264782405656)) (node (lf 720660063086346376) (lf 7084401006900703232156) (lf 134706483716307) (lf 720660063086346376)) (node (lf 12081004712) (lf 14832738507) (lf 3211543) (lf 12081004712))) (node (node (lf 13355786375) (lf 35737416572945) (lf 14564384969) (lf 3539297)) (node (lf 12013707411) (lf 35737953558569) (lf 15638225095) (lf 1425454)) (node (lf 85232590957988797898440714) (lf 1679561) (lf 16980549845) (lf 85232590957988797898440714)) (node (lf 3288670247) (lf 14027423944) (lf 3260709) (lf 3288670247))) (node (node (lf 2885902347) (lf 11289920813158069854226) (lf 121510733373595) (lf 3342709)) (node (lf 1237015) (lf 103366643826842) (lf 15638012073) (lf 128655746220096)) (node (lf 103914386186389) (lf 5973352521) (lf 1711436585662906428) (lf 103914386186389)) (node (lf 10994520702001000833034) (lf 1089990970819895442) (lf 3326259) (lf 10994520702001000833034))) (node (node (lf 112710479093899) (lf 3557187605) (lf 68725718605853) (lf 3473791)) (node (lf 118209782161559) (lf 106115557187765) (lf 139104127639757) (lf 138554706460786)) (node (lf 2342934) (lf 12175328519691929477130) (lf 3227907) (lf 2342934)) (node (lf 4094042157) (lf 1761367) (lf 3178821) (lf 4094042157)))) (node (node (node (lf 1204359) (lf 166029477404710) (lf 972895731106496662) (lf 3277145)) (node (lf 7674566190327676371080) (lf 65424633258023) (lf 14967062742) (lf 1245208)) (node (lf 972865490711134344) (lf 1581121) (lf 134156727894226) (lf 972865490711134344)) (node (lf 100617059377319) (lf 15906611405) (lf 3375389) (lf 100617059377319))) (node (node (lf 11208417415) (lf 97318524526737) (lf 14564270233) (lf 3359083)) (node (lf 14161207443) (lf 35737953443865) (lf 15637995687) (lf 119858981978166)) (node (lf 120407060603019) (lf 1630279) (lf 7986896983) (lf 120407060603019)) (node (lf 3825541129) (lf 63228026216531) (lf 3211559) (lf 3825541129))) (node (node (lf 10403045515) (lf 133603213615283) (lf 999920078253867210) (lf 3449251)) (node (lf 5838675991) (lf 1548349) (lf 130307900137643) (lf 119861129461846)) (node (lf 121508719763613) (lf 14564335817) (lf 139104664395965) (lf 121508719763613)) (node (lf 102815948431499) (lf 7852466261) (lf 3359035) (lf 102815948431499))) (node (node (lf 112711552966797) (lf 7852204085) (lf 6241755165) (lf 85771570872336)) (node (lf 963853893275631750) (lf 103916399665309) (lf 138554371817644) (lf 963853893275631750)) (node (lf 106113677893777) (lf 129207314768011) (lf 3416479) (lf 106113677893777)) (node (lf 7315365933) (lf 48934106488855) (lf 3293509) (lf 7315365933)))) (node (node (node (lf 2617319431) (lf 1071953480082866318) (lf 5973401685) (lf 3490139)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 23623073872) (lf 102265050841116)) (node (lf 3959660571) (lf 175926222979120) (lf 2007157) (lf 3959660571)) (node (lf 12282306727) (lf 183623811153990) (lf 3408159) (lf 12282306727))) (node (node (lf 22541666164743) (lf 106114751766673) (lf 51133398212635) (lf 3539307)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 16040648871) (lf 138550679928886)) (node (lf 837755303000948874) (lf 14430052551) (lf 16443580633) (lf 837755303000948874)) (node (lf 11879653513) (lf 133605361361107) (lf 3408175) (lf 11879653513))) (node (node (lf 13624369291) (lf 133603213598867) (lf 999919527894007962) (lf 3391869)) (node (lf 3691175943) (lf 68723839311931) (lf 1071986469458690218) (lf 128657491050586)) (node (lf 8117414157133615939732) (lf 14564270217) (lf 139104597278908) (lf 8117414157133615939732)) (node (lf 129204361715851) (lf 14832804051) (lf 3326269) (lf 129204361715851))) (node (node (lf 783705509597364358) (lf 12148170901) (lf 121510733455517) (lf 117657408552976)) (node (lf 10330428896601853558792) (lf 139100906021021) (lf 16040943791) (lf 10330428896601853558792)) (node (lf 105563922071696) (lf 1679437) (lf 3547567) (lf 105563922071696)) (node (lf 11611234445) (lf 12618104419557713788950) (lf 3342663) (lf 11611234445)))) (node (node (node (lf 4765048839) (lf 35737416622125) (lf 5973286937) (lf 3375457)) (node (lf 5570224147) (lf 12282282134) (lf 23757471843) (lf 128653330300956)) (node (lf 6107127827) (lf 106115489988768) (lf 16980549875) (lf 6107127827)) (node (lf 11745419399) (lf 1712209) (lf 3522847) (lf 11745419399))) (node (node (lf 110511187435657) (lf 864788446778294416) (lf 1558296054712582170) (lf 3482023)) (node (lf 99516339658901) (lf 103916399648923) (lf 130857454583974) (lf 1523770)) (node (lf 10478164998020038606868) (lf 117661167575174) (lf 16376463576) (lf 10478164998020038606868)) (node (lf 1400875) (lf 133605092909203) (lf 3178801) (lf 1400875))) (node (node (lf 86321394720907) (lf 1089973376486105234) (lf 8389369947) (lf 3359103)) (node (lf 100615582834835) (lf 68723839311901) (lf 1941613) (lf 1917034)) (node (lf 19193348118) (lf 7181393995) (lf 1949918) (lf 19193348118)) (node (lf 1053944578930204810) (lf 14564368533) (lf 3473729) (lf 1053944578930204810))) (node (node (lf 95667109314694) (lf 16443154581) (lf 139103053717661) (lf 133050571571216)) (node (lf 119307817394327) (lf 139101174472877) (lf 65428794531891) (lf 119307817394327)) (node (lf 160532187676712) (lf 5436448781) (lf 3326221) (lf 160532187676712)) (node (lf 15906250925) (lf 122610110881991) (lf 3490127) (lf 15906250925))))) (node (node (node (node (lf 155655) (lf 26941189349415) (lf 122609976533143) (lf 3424599)) (node (lf 97316510998665) (lf 31339772698647) (lf 1135028616763637916) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 9298023808194401697964) (lf 134706483716275) (lf 7969714099905612644488)) (node (lf 1368103) (lf 15906480331) (lf 3424537) (lf 1368103))) (node (node (lf 10134610055) (lf 11215841098488869093392) (lf 119311441666201) (lf 3162467)) (node (lf 14161191059) (lf 35737953558553) (lf 15638225063) (lf 102266795671606)) (node (lf 102814874558611) (lf 1745097) (lf 16980549813) (lf 102814874558611)) (node (lf 3825541159) (lf 14027423888) (lf 3309861) (lf 3825541159))) (node (node (lf 5033385995) (lf 102816619602099) (lf 122610245066955) (lf 3162487)) (node (lf 1677910035) (lf 103366643761306) (lf 1925227) (lf 1572928)) (node (lf 121508719730843) (lf 5973286921) (lf 1711436585126035516) (lf 121508719730843)) (node (lf 10994736881380184383498) (lf 5973385299) (lf 3424567) (lf 10994736881380184383498))) (node (node (lf 95118293082253) (lf 7852171315) (lf 8389369941) (lf 3506559)) (node (lf 118209782145171) (lf 106115557187757) (lf 139104127639725) (lf 118209782145171)) (node (lf 19193348118) (lf 129207314784459) (lf 3293443) (lf 19193348118)) (node (lf 3288702989) (lf 65426915254355) (lf 3195205) (lf 3288702989)))) (node (node (node (lf 1204363) (lf 166029410254886) (lf 999917878962077846) (lf 3359067)) (node (lf 7674638247921714299016) (lf 65424633159703) (lf 6241853521) (lf 133051108442136)) (node (lf 972865490711117960) (lf 35738222010417) (lf 134156727894194) (lf 972865490711117960)) (node (lf 96218610196615) (lf 14832738445) (lf 3391773) (lf 96218610196615))) (node (node (lf 13355901063) (lf 106114751783081) (lf 977398781112287384) (lf 3391851)) (node (lf 12013756563) (lf 11511025036863824265240) (lf 16040878279) (lf 128655075131446)) (node (lf 120409073885339) (lf 5839069255) (lf 7986896951) (lf 120409073885339)) (node (lf 11879653543) (lf 12470512451469814947858) (lf 3162411) (lf 11879653543))) (node (node (lf 11476787339) (lf 102816619585683) (lf 999920078253867162) (lf 3187075)) (node (lf 47832447000599) (lf 35738222026805) (lf 131407411962027) (lf 128657222615126)) (node (lf 121508719730829) (lf 15638077641) (lf 139104127525053) (lf 121508719730829)) (node (lf 129205167038635) (lf 5973385237) (lf 3391803) (lf 129205167038635))) (node (node (lf 918828891648401546) (lf 4094074901) (lf 8389369885) (lf 100065222246416)) (node (lf 963870385950048390) (lf 139100906021045) (lf 130307833036972) (lf 963870385950048390)) (node (lf 106113677861009) (lf 119860459298954) (lf 3449251) (lf 106113677861009)) (node (lf 7315234829) (lf 65426915254295) (lf 3342661) (lf 7315234829)))) (node (node (node (lf 4764803079) (lf 1071953480082833550) (lf 5973401673) (lf 3539291)) (node (lf 1204243) (lf 12282380454) (lf 23623041104) (lf 105563585773596)) (node (lf 6107144219) (lf 106115557105825) (lf 68727329415221) (lf 6107144219)) (node (lf 11342766215) (lf 22415016010) (lf 3440927) (lf 11342766215))) (node (node (lf 9740205152083657170950) (lf 106114751733905) (lf 1558296054712647754) (lf 3244397)) (node (lf 1220629) (lf 1414163272302936090) (lf 130857454813382) (lf 117660227125306)) (node (lf 981870491076804746) (lf 118210990497927) (lf 16376463576) (lf 981870491076804746)) (node (lf 15637815465) (lf 120410819158163) (lf 3457327) (lf 15637815465))) (node (node (lf 13624500363) (lf 837769598330101906) (lf 1810525) (lf 3416479)) (node (lf 5838659591) (lf 68723570860061) (lf 1071986469458493610) (lf 1785946)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 139104060407996) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 16443416787) (lf 3350935) (lf 129205167022219))) (node (node (lf 79174434898054) (lf 16443154611) (lf 139103053766861) (lf 119856431841296)) (node (lf 10330573028832560988180) (lf 106115557138589) (lf 1958063) (lf 10330573028832560988180)) (node (lf 105563922038928) (lf 5436448843) (lf 3383707) (lf 105563922038928)) (node (lf 15906218155) (lf 12618104419557713690646) (lf 3342667) (lf 15906218155)))) (node (node (node (lf 9597689991) (lf 35737416622121) (lf 12691760790363645214744) (lf 3408225)) (node (lf 3422773267) (lf 100617260679318) (lf 16309379299) (lf 1277980)) (node (lf 3959644171) (lf 12953452704) (lf 16443662549) (lf 3959644171)) (node (lf 12282290311) (lf 663629) (lf 3178789) (lf 12282290311))) (node (node (lf 900812294115631238) (lf 1466419) (lf 1558295504352788506) (lf 3391859)) (node (lf 117108525703317) (lf 102816351084699) (lf 130857051930790) (lf 138550948364346)) (node (lf 10478164998020038606860) (lf 1646665) (lf 1900760) (lf 10478164998020038606860)) (node (lf 58827831877675) (lf 133605361344659) (lf 3244337) (lf 58827831877675))) (node (node (lf 95117487743115) (lf 1482805) (lf 6241869853) (lf 3383707)) (node (lf 118207768879251) (lf 68723570810909) (lf 68726792478797) (lf 138554169589866)) (node (lf 19193348118) (lf 6107521035) (lf 3162371) (lf 19193348118)) (node (lf 1417261) (lf 16443482325) (lf 3506497) (lf 1417261))) (node (node (lf 1225023080250834952) (lf 1098981675319574676) (lf 139103053652125) (lf 138548129792016)) (node (lf 119307280507017) (lf 139101174472861) (lf 64329148424243) (lf 119307280507017)) (node (lf 1417385) (lf 6241755149) (lf 3457297) (lf 1417385)) (node (lf 12684992653) (lf 122610110881943) (lf 3539279) (lf 12684992653))))) (node (node (node (node (lf 141838208024582) (lf 1360113478899417126) (lf 999917878962176198) (lf 3490135)) (node (lf 114910844559497) (lf 65424767508519) (lf 1135028616360984732) (lf 119856968712216)) (node (lf 972865490711134356) (lf 9298010295745849426076) (lf 134706483585203) (lf 972865490711134356)) (node (lf 30239724216359) (lf 13758980237) (lf 3244315) (lf 30239724216359))) (node (node (lf 11208351879) (lf 11215908654132547092496) (lf 14564384921) (lf 3309923)) (node (lf 10403111059) (lf 31339772715033) (lf 16040927431) (lf 105565330604086)) (node (lf 120407060603027) (lf 1745101) (lf 16443416757) (lf 120407060603027)) (node (lf 3825606697) (lf 14027391120) (lf 3326245) (lf 3825606697))) (node (node (lf 10403029131) (lf 100617462112403) (lf 122610245066907) (lf 3252619)) (node (lf 1677910023) (lf 846779546229620890) (lf 1630362445917274154) (lf 133053792796736)) (node (lf 103914654638229) (lf 14564270279) (lf 139104664527069) (lf 103914654638229)) (node (lf 102816082665643) (lf 7852433491) (lf 3178809) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 4094107701) (lf 6241820701) (lf 3539327)) (node (lf 118209782145159) (lf 106115557187741) (lf 130307900154029) (lf 118209782145159)) (node (lf 88521223381137) (lf 120410282221707) (lf 3326211) (lf 88521223381137)) (node (lf 7315267629) (lf 48934106587159) (lf 3227973) (lf 7315267629)))) (node (node (node (lf 9799024774) (lf 97318524510375) (lf 999917328870719638) (lf 3391835)) (node (lf 7674638256168252850316) (lf 11437233557518980268054) (lf 193520221225040) (lf 138548666662936)) (node (lf 1269787) (lf 175926223011896) (lf 134156727763122) (lf 1269787)) (node (lf 11745435815) (lf 15906480269) (lf 3522845) (lf 11745435815))) (node (node (lf 13356032135) (lf 97318524493969) (lf 1794139) (lf 3457387)) (node (lf 14161240211) (lf 1531963) (lf 16040878247) (lf 1490998)) (node (lf 120409073868947) (lf 5839052807) (lf 7986667575) (lf 120409073868947)) (node (lf 11342766217) (lf 120410953392339) (lf 3326251) (lf 11342766217))) (node (node (lf 13624270987) (lf 133603213631667) (lf 999920078253801626) (lf 3219847)) (node (lf 3691175955) (lf 35738222026797) (lf 129207851638955) (lf 1753174)) (node (lf 6936696433977169445004) (lf 14027399305) (lf 139104597410012) (lf 6936696433977169445004)) (node (lf 102816082649227) (lf 7852433429) (lf 3506491) (lf 102816082649227))) (node (node (lf 96216999387275) (lf 7852236853) (lf 105181121517887267174711324) (lf 102264245534736)) (node (lf 1253401) (lf 103916399599773) (lf 138554371571884) (lf 1253401)) (node (lf 88521156264080) (lf 128656552321162) (lf 3482023) (lf 88521156264080)) (node (lf 11879686315) (lf 65426781003799) (lf 3162439) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 1071952929991475342) (lf 5973401625) (lf 3244381)) (node (lf 1812127763) (lf 12282380438) (lf 1859683) (lf 117658213859356)) (node (lf 50031738724379) (lf 12953551024) (lf 1675403390463148084) (lf 50031738724379)) (node (lf 100617059360903) (lf 22415016006) (lf 3473695) (lf 100617059360903))) (node (node (lf 84122371432583) (lf 864788446912544936) (lf 12765561280206010400794) (lf 3309933)) (node (lf 10182981059645553156114) (lf 1414162721943142426) (lf 130857454813350) (lf 119859250413626)) (node (lf 1286173) (lf 13490512007) (lf 1999080) (lf 1286173)) (node (lf 15637749897) (lf 133605361377491) (lf 3506479) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 1089973376620331187) (lf 6241869909) (lf 3506557)) (node (lf 5838921751) (lf 68723839311925) (lf 1062978719843958954) (lf 133055537627226)) (node (lf 8117414155484147122316) (lf 1663051) (lf 3129462) (lf 8117414155484147122316)) (node (lf 837765199746654346) (lf 14832836821) (lf 3375425) (lf 837765199746654346))) (node (node (lf 95667176464522) (lf 12685058197) (lf 121510733389981) (lf 128652524994576)) (node (lf 119307280507029) (lf 139101174472885) (lf 1990771) (lf 119307280507029)) (node (lf 434217) (lf 6241755211) (lf 3211529) (lf 434217)) (node (lf 12685025453) (lf 122610110882003) (lf 3359055) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 35737416622097) (lf 14564384981) (lf 3490145)) (node (lf 5570453523) (lf 35737953558581) (lf 16242262243) (lf 133051376877596)) (node (lf 6107127819) (lf 106115489988768) (lf 16443662517) (lf 6107127819)) (node (lf 819750800968704134) (lf 663625) (lf 3195173) (lf 819750800968704134))) (node (node (lf 900812294652502150) (lf 32439284441139) (lf 122610379350227) (lf 3277173)) (node (lf 954862087250813074) (lf 846779546229620890) (lf 1908937) (lf 117660629778496)) (node (lf 88521223397525) (lf 5436416071) (lf 2072701) (lf 88521223397525)) (node (lf 58827831894059) (lf 981902380739747986) (lf 3326257) (lf 58827831894059))) (node (node (lf 112709673787531) (lf 3825639475) (lf 68725718605909) (lf 3408255)) (node (lf 100615582834823) (lf 68723570745373) (lf 68726792478765) (lf 1982578)) (node (lf 19193348118) (lf 7181262859) (lf 3187075) (lf 19193348118)) (node (lf 3288703019) (lf 14832803989) (lf 3522881) (lf 3288703019))) (node (node (lf 1225023082331250700) (lf 1499191) (lf 1135028616763703500) (lf 85772107743256)) (node (lf 119307817394325) (lf 139100905971869) (lf 65428660052019) (lf 119307817394325)) (node (lf 1482921) (lf 7315496973) (lf 3522833) (lf 1482921)) (node (lf 15906349229) (lf 119311441649815) (lf 3162451) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 166029477404714) (lf 999917878962176150) (lf 3211609)) (node (lf 6493974569610265067656) (lf 65424767508503) (lf 14967070935) (lf 128653061865496)) (node (lf 972861642219094152) (lf 9298023808193998979228) (lf 133605898215603) (lf 972861642219094152)) (node (lf 1324087979945549830) (lf 14832771277) (lf 3293467) (lf 1324087979945549830))) (node (node (lf 13355835527) (lf 106114751783085) (lf 14564368537) (lf 3342691)) (node (lf 12013723795) (lf 35737953542169) (lf 16040927399) (lf 117659958689846)) (node (lf 102814874558603) (lf 14228750536) (lf 1135041812513849524) (lf 102814874558603)) (node (lf 3288670217) (lf 1728595) (lf 3162407) (lf 3288670217))) (node (node (lf 11476770955) (lf 133602945179827) (lf 122610245001371) (lf 3277175)) (node (lf 3691192343) (lf 102816283967642) (lf 1630361895557480490) (lf 138551351017536)) (node (lf 103914654638221) (lf 15638012103) (lf 139104664527037) (lf 103914654638221)) (node (lf 129204361732267) (lf 6241853525) (lf 3211577) (lf 129204361732267))) (node (node (lf 112711552868493) (lf 3825639445) (lf 8389369933) (lf 83572547584016)) (node (lf 819738705199775878) (lf 139101174472891) (lf 139104127393965) (lf 819738705199775878)) (node (lf 106113677893785) (lf 129206375243915) (lf 3350935) (lf 106113677893785)) (node (lf 4094009357) (lf 65426915254343) (lf 3260741) (lf 4094009357)))) (node (node (node (lf 1105927) (lf 1071953480082866342) (lf 1777753) (lf 3473755)) (node (lf 7674638256168252850312) (lf 11437512780695877238806) (lf 23623073880) (lf 100066027552796)) (node (lf 1946378251) (lf 175926223011888) (lf 133605831098546) (lf 1946378251)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 3359007) (lf 100616656707719))) (node (node (lf 13745036271623) (lf 106114751783057) (lf 51133398278219) (lf 3506539)) (node (lf 14161436819) (lf 1414163272303001642) (lf 15235342503) (lf 133053121708086)) (node (lf 120409073868939) (lf 1468220762355195910) (lf 1684411689229533238) (lf 120409073868939)) (node (lf 15637749927) (lf 133605092925651) (lf 3359023) (lf 15637749927))) (node (node (lf 11476885643) (lf 133602945163411) (lf 990912328639266970) (lf 3375485)) (node (lf 5838659603) (lf 35738222026781) (lf 1071986469458690250) (lf 138552827412566)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 139104597409980) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 14564368595) (lf 3522875) (lf 129205167055019))) (node (node (lf 96216999387271) (lf 12685058227) (lf 139103053766869) (lf 105562780467216)) (node (lf 48929945346057) (lf 139100906021037) (lf 1958123) (lf 48929945346057)) (node (lf 105563922071704) (lf 128657491845258) (lf 3514795) (lf 105563922071704)) (node (lf 12684992683) (lf 65426780905495) (lf 3211591) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 1450033) (lf 5973385241) (lf 3318163)) (node (lf 3422740499) (lf 100617260679318) (lf 23757406307) (lf 119857237147676)) (node (lf 3959644179) (lf 12953551008) (lf 1675407238955171892) (lf 3959644179)) (node (lf 12282355879) (lf 22414966854) (lf 3490079) (lf 12282355879))) (node (node (lf 92919001391241) (lf 797232803100295312) (lf 1558296054712647706) (lf 3285391)) (node (lf 86321931657363) (lf 103916399648939) (lf 127558517047462) (lf 128655343566906)) (node (lf 51131384569877) (lf 14430036103) (lf 1999064) (lf 51131384569877)) (node (lf 1044931881915957384) (lf 120410953375891) (lf 3522863) (lf 1044931881915957384))) (node (node (lf 9887797121271134789642) (lf 1089971177462849682) (lf 6241869901) (lf 3539325)) (node (lf 84023517546404981246148614) (lf 68723839311917) (lf 1071985919098699946) (lf 138553095848026)) (node (lf 8117414157133615890572) (lf 7181279307) (lf 1958111) (lf 8117414157133615890572)) (node (lf 1053937981860438154) (lf 16443449557) (lf 3408193) (lf 1053937981860438154))) (node (node (lf 95667176464518) (lf 16443220149) (lf 139103053766813) (lf 1179664)) (node (lf 88520954929289) (lf 106115557073053) (lf 65428794531923) (lf 88520954929289)) (node (lf 434221) (lf 7315529805) (lf 3260681) (lf 434221)) (node (lf 11879686285) (lf 119311441748119) (lf 3457359) (lf 11879686285)))) (node (node (node (lf 11208302727) (lf 35737416605713) (lf 119311441764505) (lf 3514795)) (node (lf 10403094675) (lf 31339772813337) (lf 16040927459) (lf 138548935098396)) (node (lf 6107389979) (lf 178126521466952) (lf 139104664576181) (lf 6107389979)) (node (lf 1384489) (lf 663569) (lf 3227941) (lf 1384489))) (node (node (lf 1138699) (lf 63225878470707) (lf 122610379350171) (lf 3309941)) (node (lf 954862087519248530) (lf 103366643826858) (lf 1908905) (lf 119859653066816)) (node (lf 121506840682651) (lf 5973286983) (lf 1711436585663037532) (lf 121506840682651)) (node (lf 58827831861259) (lf 1089988771796639890) (lf 3162419) (lf 58827831861259))) (node (node (lf 95118293049483) (lf 4094074931) (lf 68725718605901) (lf 3441023)) (node (lf 118207768879239) (lf 95509714816837451367415836) (lf 1639370194860736556) (lf 2064508)) (node (lf 2342938) (lf 58829979607051) (lf 3195139) (lf 2342938)) (node (lf 4094009387) (lf 16443416725) (lf 3547567) (lf 4094009387))) (node (node (lf 1225023082331250696) (lf 31339772796951) (lf 995415378645057692) (lf 100065759117336)) (node (lf 119307280490633) (lf 139100905906333) (lf 13651113095330339110962) (lf 119307280490633)) (node (lf 1482925) (lf 14027432139) (lf 3326229) (lf 1482925)) (node (lf 8707709976289488486540) (lf 122609976631495) (lf 3277139) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163a371c349064d 0x1b9e2ea86e58cb6 0x1772374c65b0ba9 0x15bc2ed45dd8ae2) (w 0x12ca375c5970622 0x108c19346ed8936 0x1bbe32d85ae8847 0x584378c6e50c31)) (q (w 0x15cc32c85548de7 0x186432d86588deb 0x1be624986f78aaa 0x16ba2e4c65b0b91) (w 0xe3c19346fb8dd2 0x1bfe2b885988dfb 0xb0a380c1cf0429 0x81c08687038372))) (q (q (w 0x15cc2c785af02be 0x1c1e12682948e0b 0x1c2606e81950531 0x1c2e369845b0d35) (w 0x1992386c6630aa9 0x16662cc85550ae2 0x1c3e2d986390b29 0xa52388c2cf0d35)) (q (w 0x47c0af47138182 0x1c5e0c886ac8e2b 0x3238cc1bd040d 0x192c2df471b84a2) (w 0x16fe0bc82410b36 0x102a38ec01f0079 0x57a38fc5590962 0x31c0b047218e1e)))) (q (q (q (w 0x7bc0f9854e8e47 0x1c9e0cb84b48e4b 0x1432394c4250a75 0x1b9c0b0472b8a32) (w 0x193a397c30f0e5b 0x187c30e47318ae6 0x1244399c5db0c3b 0x17de31c85f68e6b)) (q (w 0x170a2fcc61f0bf1 0x1cc42c7456b8ad6 0x170e37884908b1f 0x194c2eb415b82b6) (w 0x4a400647318ca2 0x196c3054737824a 0x172a39cc6190c17 0x1cf62c8873b8ca6))) (q (q (w 0x1cfe09181270019 0x169418f85670bd5 0x197e32f85548e83 0x83a20fc41f0845) (w 0xed42024423832e 0x15b62b685b28e87 0x8222d9c5d90412 0xac22b9c5730b5e)) (q (w 0x192430145af8476 0x1802301c5930bb3 0x14b435246018cb6 0x15c42db47458d7a) (w 0x1d1e0cb829a8b6f 0x18623a4c473064d 0x194c32846018c02 0x15be2b785968e97))))) (q (q (q (q (w 0x6023a6c4250a6d 0x19342ce474f835e 0x6022e3c1790b8e 0x178418f4751844e) (w 0x5e42b385a48ea7 0xc7c13385eb0acf 0x1696024821484cf 0x1d423aac5190a6d)) (q (w 0x7b415f47518456 0x1d3a3abc2e3062a 0x1d6629b853b0a3a 0x1d6e160804f057d) (w 0x8243aec6ef0c31 0x1ccc187475f8922 0x1af429486c48e67 0x1d8e28c850a8ec3))) (q (q (w 0xc3a3b2c49b09a1 0x196c2fa45b38b66 0x18323b3c6190beb 0x126c28747698ca6) (w 0x1db628c85328ed7 0xe543b7c5f70b29 0xa4a3b9c1610ee3 0x65c3a8877584de)) (q (w 0x65c27984b88ea3 0x1de60cb82148eef 0x1dee16882cf0d3d 0x155418786e90cb1) (w 0x1df637581608dd3 0xb0a2e3c5c70555 0x16962ab81cd0b4a 0x53a3bfc271017d)))) (q (q (q (w 0x1c3c0b0478188ea 0x187c33147838412 0x5822cbc5970cc7 0x90c15f47858b32) (w 0x92c14a478785c2 0x7f4269478981b2 0x196c314478b83de 0xb4c0de82b28c53)) (q (w 0x1e3e10e83108f1b 0x1e46023804b010d 0x156a398c7310619 0x142cd87938c96) (w 0x194c31d479582f2 0x1e5e0de820a8c77 0xc3a3ccc3510075 0x1237dc2070df6))) (q (q (w 0x7622adc55d0ab6 0x194c2d8455d83da 0xc1418a45b18b96 0x1c0e16487028f37) (w 0x135a2b8c5710b9d 0x11fa2e7c04f00a2 0x11bc3a4479d87b6 0x18b23cfc4490e93)) (q (w 0x7d410847a18c72 0x8fc15847a383de 0x13160de84c48f4b 0xefa315c6530c55) (w 0x172c15947a787a6 0xaba2b4c5690592 0x192c2fe45cb8ae2 0x87433b45fd8bc2)))))) (q (q (q (q (q (w 0x11423d5c6a10f53 0xb420647ad876a 0xf5419347af8052 0x1ece0fa83008f63) (w 0xb1a3dac23b0535 0x6cc29d47b78476 0x143c985e08f73 0x93414d45e1863e)) (q (w 0x1eee12682c68f27 0x5e23dec2e30585 0x7d418b47418e82 0xd1419c47bf8636) (w 0x1cce399848e8f83 0x120624083250905 0x1422241c3b5080d 0xd1420347c387b6))) (q (q (w 0x13bc3b247c5881a 0x574378848e8ecb 0x112408684530f8f 0x11441c0844a8f93) (w 0x1f36064815c8f97 0x16423e7c24d0a1d 0x1bdc24747d18ca6 0x10cc3b4865c8def)) (q (w 0x7f42a647d38aaa 0x1124028836c8fab 0xb6418647d78896 0xfcc30084928fb3) (w 0x1f6e08f815c8c03 0x18323eec167062d 0x10e43ed860d8fa2 0x44c21c47d1823e)))) (q (q (q (w 0x18e430747df86b2 0xd6426384330c5a 0x9cc13b82be8c5b 0x1f8e37884928fc3) (w 0x1f9e1cf87e582be 0xdaa3f4c11102b9 0xf23f5c327075a 0x6e048808d0036)) (q (w 0x123a3f6c4590871 0x1fc621b87ef8e72 0x165e2aa859702bd 0x1fce1f8860302c1) (w 0xc6a3f1c7e302b9 0x198c30247f58466 0x123a1f9c3f30aaa 0x19742aa46058c36))) (q (q (w 0x1fde28d85088cc7 0x1bda3fcc18f0531 0xb943ee47fb88b2 0x1944329865c8ffb) (w 0x17ac18f465d8aaa 0x1ffe17d87dc8bd7 0xfca400c6190921 0x74c38d43f381aa)) (q (w 0x20162b886649007 0x101a403c6f102b9 0x14ea404c4050056 0x1bc40af480b881e) (w 0x572406c4910de3 0x2a414a480f81aa 0x204e27785589023 0x12d240ac4bf0a75))))) (q (q (q (q (w 0x142a40bc4bf0322 0x181240cc51d048e 0xc7a302c6510ca6 0x1fbc21945e58bca) (w 0x12d401683388ca3 0x153240dc4b3005b 0x47c15a481d8a32 0x20861948408903f)) (q (w 0x155432c865b1001 0x143232dc4590cb3 0x10e2400c51d048e 0x17a418f4823823e) (w 0xe4c3b384908bd3 0x17f62fe831e8ecf 0x1142308c61f0c21 0x20142aa461f825e))) (q (q (w 0x133c029836a900b 0x2014158482589a2 0x209e1648314900b 0xb02414c5f90729) (w 0xa4149482b85ca 0x1dc40af482d852a 0x1c760d6871c8ee3 0x1eb23bfc0a10efd)) (q (w 0x3743fc47ad890e 0xfce29683f28ff3 0x122b1c5630009 0x157c00245658aca) (w 0x162b080048abf 0x5e22b0c59b02f1 0x167c0bc459b8b3a 0x167e2d081788b3b)))) (q (q (q (w 0xc7a0bcc5a302f1 0x179c18f45a18bc6 0x168e323852e863f 0x1552297c6430a5d) (w 0x19842aa45e38cca 0x162e329858a8aab 0x15ea2c1c6490b05 0x177c2be457b8c72)) (q (w 0x16362ef858c8afb 0x17b22efc64b0c45 0x192c2d345e78c96 0x16ae32585aa8b4f) (w 0x157a297c64b0a5d 0x19342cd455f8c9a 0x168632685a08b37 0x1672002c6450009))) (q (q (w 0x19142f2459d8c8a 0x15de31b85768bcb 0xc7a2cfc6370b3d 0x185c2c3431f8c6e) (w 0x158e30b85628b0f 0x15e22f4c6170bd1 0x174c2bf45798ba6 0x16b62e985ac8aff)) (q (w 0x17022dec5d30b79 0x174c2e845c18ba6 0x15962e985648ba3 0x15542e9c5f7072d) (w 0x185e37f87da8bdb 0x75a311c2cf0619 0x7bc0eb4637809e 0x2b431cc2c70582))))))) (q (q (q (q (q (q (w 0x1bd42ea46438016 0x191e306815e8c8b 0x143a324c3d10f85 0x57a325c50b07a6) (w 0x194e1cb864d8ede 0x19862a881fd09d5 0x58406980cf0ac9 0x1f0e16b85668ccb)) (q (w 0x20be196832b0bc1 0xef2418c4610fbd 0x2bc1de48338152 0x20de3228310906b) (w 0x8ec41cc3a70a19 0x193632683929077 0x20f629a84a30525 0x3241fc2e70aa5))) (q (q (w 0x1032420c0e301ca 0x15bc0ae4843866e 0x1d2c2a048458e1a 0x1916322830c908f) (w 0x1542424c60d086d 0x7cc276484b85e2 0x102a427c4d7109b 0x9400648518182)) (q (w 0x137c2f4863490a7 0x7d411b41e983d2 0x14da31ac31b062e 0x19842a648558a42) (w 0x43422646618a42 0x144429b485786aa 0x44c230843690b3 0x2176013840c90b7)))) (q (q (q (w 0xeaa42fc5ef065d 0xd6421945fd8bfa 0x1f4e1ac87d290c3 0x11e623c847b064d) (w 0x2a41e048638aa6 0x137a432c40b080a 0x9cc16044df8c66 0x219e19884b28c67)) (q (w 0xe4a376c4ef0dd9 0x21ae30c88698bea 0x13bc436c49b099d 0x21c60c8829890df) (w 0x11b2439c38306d9 0x222236c5e50c2a 0x4340af45e5870a 0x21d607288428c2b))) (q (q (w 0x156a43bc6050a81 0xd1c25a4879807e 0xb9c161487b8976 0x21fe235848e90fb) (w 0x126c43683811049 0x220619b840a904b 0xb0c441c26f04ad 0x49c1614885858e)) (q (w 0x1ba2444c1d3110f 0x2bc321488b85a2 0x22360e582c28c87 0xd54226488f85c6) (w 0x224e1b6844c9123 0x57244ac24d0525 0x159c32048979092 0x11d423883269133))))) (q (q (q (q (w 0x135c1c4884c9137 0xccc205484d899e 0xcc4210840a8667 0x227e2078536913b) (w 0x107419348a18dee 0x12f443348a38842 0x12cc1a2881a90cf 0x10a421383269037)) (q (w 0xf541c386e2914b 0x1fc07781608dc7 0x229e168830c81df 0xc3a454c1250895) (w 0xfa41ca48ab85a2 0x22b6291853487d3 0x22be29182eb0aa1 0x22c616180ab04ad))) (q (q (w 0x92c14d48b3857e 0x22de2548408916b 0x14ec29b829907a6 0x90c16048b981c2) (w 0x9dc29348bb85d2 0x138c17f8552917b 0x2306250853a917f 0xa62461c4e70aa5)) (q (w 0xb4439948c58946 0x232608f8436918f 0x644465c2430301 0x2104466c299052a) (w 0x1f02467c1d30396 0xfe425948d18056 0x235628e853691a7 0x143a398c7310a81)))) (q (q (q (w 0x1d2440e48d78776 0xd141a786ec91b3 0x236e25e8532868b 0x112246ec0c702b9) (w 0x207246fc3890706 0x66c14c48e188e6 0x228a472c0dd11c7 0x237e1da848711be)) (q (w 0x1432473c24d0581 0x2382474c51d0492 0x142a46fc8a311be 0xc5241ac509106a) (w 0x198419348e185c6 0x57c08786648cc3 0x23b644d844c91d7 0x16fa477c0d502c1))) (q (q (w 0x5a418b48f184ba 0x17a431f851491e7 0x226644c85148c7f 0x9b613683c90c7d) (w 0x23d61dc80e3080d 0x14fa3fbc3af0fed 0xb1a136c54304da 0x6fc26348f784a2)) (q (w 0x22a61dd88a891f3 0x1e5247dc3cf0781 0x12fc29a48fd837e 0x240638d82c091ff) (w 0x14da481c23b0525 0x148c2a849058a46 0x24260fc854e920f 0x14d4485c3d70a4d)))))) (q (q (q (q (q (w 0x45608a8436921b 0x99a463c459118d 0x6940f183790796 0x12420f1c13b0272) (w 0x73c16342678c42 0xf2e24d84d686f3 0x243e08b811b0ac9 0xb5418682690a81)) (q (w 0x86410d856084d3 0x46408e85629223 0x124439c84349227 0xb2c153830c886b) (w 0x86410d81788e73 0xb0c13782c6922b 0x246609582c2922f 0xf5e1eb83cf0a11))) (q (q (w 0xf5a48dc06f0425 0x9bc2a8491d8936 0x84c2ae8214923f 0x113405684488abb) (w 0x20ce1e788329243 0x135c268838306d5 0x248e12882c086d7 0x55a492c2f3062d)) (q (w 0x6a493c153013e 0x24a604881b506a6 0x24ae0fa81f90aa5 0x213e436849b109d) (w 0x21b6124851d0a15 0x602496c18d041d 0xafa497c2e305c2 0x57a498c2c30156)))) (q (q (q (w 0x1d2422549338226 0x24de0c18208926b 0x16dc10349398b6e 0xc9c1ea844a9277) (w 0x7d41378306927b 0x2506053800c927f 0x143c284827304a5 0x25161da850e9287)) (q (w 0xed428482730a1d 0x25260ef8794928f 0xed44a382530a1d 0x252e0e68884928f) (w 0xa6249ec7cb1279 0x6bc0ce494d832e 0x12ea4a7c4b30976 0xb8412b4951866e))) (q (q (w 0xaba4a9c2c3058e 0xcc419349558b62 0x11fe1c4847e92af 0x1eda4acc5510a9e) (w 0x22f2147c28f0372 0x7f427645498a92 0x25564aa820a8f6f 0x9e01280270975)) (q (w 0x103420383311279 0xefc1e8844c927b 0x60c481495b8c3e 0x25761e883be9207) (w 0x1ed2102c1830409 0xadc129495f8306 0x153c1c0826f09aa 0x14d226ac4e10a9a))))) (q (q (q (q (w 0x2bc26a8327069e 0xf5c28c850b0a12 0x135a26ac5190a6e 0xc1a4b0c4d10706) (w 0x124a4b1c14f0636 0x14b41f8486b90d6 0x44434d496581aa 0x180c40749678d72)) (q (w 0x1ab44b386cd12ca 0x9bc124827102aa 0xe3427284bf0302 0x10f4437884f1036) (w 0xfd441a8443088a 0xe9c26a881309de 0xf5c207850b0a12 0x180e063877c87af))) (q (q (w 0xb0a1ebc3d70a6d 0x1ede4b084d10f6e 0xb442e5c5cb0bc5 0x83c0248852909f) (w 0x214e16189310422 0x25960ca80dd0535 0x25a616381ef0581 0x12ea4b5c87b0671)) (q (w 0x146412b496d8936 0x153c1c484ea92df 0x71c2ae49718aa2 0x116c34f4973842a) (w 0x116c348497588b2 0xe461ac839092ef 0xdb24bcc3590725 0x183a4bdc4510f96)))) (q (q (q (w 0x174e21983290ba6 0x1b5a4bec4ef0971 0x25fe4ba869708d6 0xc5a4c0c5190a9d) (w 0x13c4380498385c2 0x20e628888388e03 0x2616203880901cd 0x84a0c5c18b1235)) (q (w 0x155c48dc0230052 0x261e14c82931282 0x26261b481290899 0xe8e1d183210749) (w 0x9dc3f0804f0581 0x7e410743a584e6 0x7624c5c55703e6 0x40a0ecc2130096))) (q (q (w 0xbc448c498d8072 0x263e17383149233 0xe541a180130065 0x26461cf807f0926) (w 0x153a4c9c0510261 0x10e24cac52305d6 0x4ac225499786b2 0x266e17e85509333)) (q (w 0xc9a4cec4bf0969 0x2bc12c499f897a 0xa4a4d0c2730a0a 0x12c10749a384e6) (w 0xa4c05382588097 0x12c10949a58532 0x1141c6806a8097 0x84e0a881570aa6)))))))) (q (q (q (q (q (q (q (w 0xd1e20283470a75 0x25024d3c18d0301 0x26a616082c3039a 0xc5a4d5c4f30ab1) (w 0x147c4cd49ad85ca 0x26be088868e9337 0x602292c525064d 0x26ce11889b18466)) (q (w 0x9ea4dac0b90215 0x1504059823b0a22 0x1cec3a581390562 0x26d2059c2d30b16) (w 0xc042a9427b914a 0x10aa180c38d00ca 0x20ca4dac321064a 0xf6c2a4483387ee))) (q (q (w 0x1d0e24387428a93 0xd1a496c4f31259 0x107445c43478842 0xc0603383009173) (w 0x1d603a800700ed 0x209203bc00b1295 0xe2c180482589de 0x252e243893c8603)) (q (w 0x21724dbc5290de9 0x13cc3bc485d8046 0x26ee229844a9373 0xb6376849b0059) (w 0x26f6235861d091d 0x19a24dfc39f0cf5 0x9bc14a49c1873e 0x133c02981d49387)))) (q (q (q (w 0x6ac4d241d589a2 0x14d41398294938b 0x27260cb8292938f 0x10ea4b5c96b0975) (w 0xd6426349cb86b2 0x273e0528132939b 0xb024e8c0a50581 0x5fc3c386378c6e)) (q (w 0x38414a49d385c2 0x275e243855893ab 0x23824ecc1f3057d 0xf4c29349db844e) (w 0x277e115831493bb 0x24c416180510265 0x278e1da850893c3 0x15924f2c3b51011))) (q (q (w 0xbb446549e7818a 0x8524f4c2c70586 0x13bc269406f80de 0x8c411988ca93d7) (w 0x27be12682be93db 0x20b215ec1230579 0xa414a49f19196 0xa524f9c24d112a)) (q (w 0xff407449f59196 0x27e616482be93ef 0x27ee27983370971 0x14da220c44113c1) (w 0x41a4fec52107aa 0x8c14c49ff81ba 0xd2429d4a01804a 0x90c29343498696))))) (q (q (q (q (w 0x1243d14a03849a 0x65410a4a05858e 0x281650282be832b 0xa52503c1f50095) (w 0xe9c4dd4a0981c6 0x282e0c8896a9377 0xa6407c83fb01d1 0x232c0d981ab0a76)) (q (w 0x28361608315062e 0x20e621b88390a81 0x12fc486c90d0a75 0x284617582c0941f) (w 0x1eb219cc4870671 0x582509c04f00a6 0x1f542a843ef87de 0xd0c20887408fab))) (q (q (w 0x12441bd81e70352 0x1fc18783110926 0x15ec2ea861900fa 0xa620d4c5950dca) (w 0x91414941e78312 0xa6406e816c8687 0x285e0888696942b 0x14d250cc15f0e2a)) (q (w 0x47c50b4a1b8a32 0x28761ac87d0942f 0x1a0e06a80c70d05 0x287e34080c90d65) (w 0x1a0c33f80c90d4d 0x1a0e4bc86aa8cff 0x2886103870f0e29 0xc5a3aec75d040d)))) (q (q (q (w 0xed449e4a2385ea 0x44446e493d890e 0x289e151830c944b 0x1e0a1c6c38d09d9) (w 0x1902514c315042e 0x98c12085150b82 0x123c288889e8483 0x1ea436142638a82)) (q (w 0x2240d882348a2b 0x93428645c1811a 0x1ea605384068c83 0x132e27984cb03ad) (w 0x2882515c2310631 0x118c2f44a21837a 0x1f0e16a87c2945b 0x17aa4f8c7f913e1))) (q (q (w 0x28b2517c46708c6 0x13d44d24a2d88ce 0x28ce05d83be9463 0x28d625d802b12d5) (w 0x1bc2502c1cd1409 0xcba378c491021a 0x215c26345f18be2 0x17262e486290566)) (q (w 0x267242bc11b0ab5 0x167426f499d831a 0x143c32583bc89bf 0x192e1cf8658877b) (w 0x18fa51bc69508d6 0x8f41b983c30682 0x10dc2a08491091e 0x1d2c30c82b10fda)))))) (q (q (q (q (q (w 0x1644372873b0ed2 0x1da441c4a3988b2 0xbdc0c048398e96 0x28f617987dc9477) (w 0x24b251fc1690635 0xbc03d4a4183b2 0x291651681789487 0x28ea523c2770609)) (q (w 0x1cf40b14a4985e6 0x17aa525c2b302c7 0x3442ad4a4d921e 0x17342b7815e949f) (w 0x294616981110562 0x294e08f845902b5 0xc4252ac5190aa1 0x18343ef47358e6a))) (q (q (w 0x296624d876294af 0x237252dc43d0a19 0xc3252ec5d50dca 0x286a396c2c90e5a) (w 0x116c08a4a5f897e 0x29862b78714822b 0x15bc531c11102bd 0x6ec47e4a658b9a)) (q (w 0xc3414082b08377 0x299e088859691fb 0x582534c2f90301 0x45c42b4a6b8506) (w 0x293a536c56110af 0x11642a04a4f819a 0x172e0de85ca94df 0x29a226ac49b09a9)))) (q (q (q (w 0x85c1044a6985ea 0x29ce47f8a6894e3 0x12da53ac5b70415 0x81a53bc97d093a) (w 0x47c41c4a798e1e 0x126c4b54a7b88b2 0x47c2d78a7a94fb 0x29ee1ac88228b5f)) (q (w 0x181e2d086070835 0x29fe0f681f909a5 0x1bbc49bc9370531 0xc3c39785d50182) (w 0xabc04d88f09503 0x246c4a0409b8566 0x65c4a682930096 0x246e025898691e3))) (q (q (w 0x286c52a834f08f1 0xe408349878eaa 0x2a1606081069507 0x2a1e34a81110d65) (w 0x123c544c40f1029 0x12f4214853a9517 0x13161ac84c4951b 0xa62547c5231349)) (q (w 0x2a4e0c18a918182 0x16c41594a9582c2 0xc0a2d8c1bd0e32 0x1c0c1034a978172) (w 0x1bcc2494703861e 0xa640dc82049533 0xb2408680c10586 0x1bfc187815f02c2))))) (q (q (q (q (w 0x81610e85dd0b6e 0x1222443c1cd110d 0x7c40aa4a9b87c2 0x2a7e17689e9153b) (w 0xb0416381ef060d 0x142c281209543 0x17a41bb8542800b 0x82a2c2c29d122a)) (q (w 0x6e4387c1610e1e 0xa5416381830182 0x158c48a4aa38526 0x2a9e0f982c2954b) (w 0x2282554c1910525 0x1ab2450c5410a22 0x1d2c1314aab91de 0x98e37286190b22))) (q (q (w 0x22822ccc5991555 0x87437d48a18cba 0x2abe10e872e955b 0x178a558c0d50f09) (w 0x4342cb493b9276 0x2a7654e82c29567 0x1fc424783ed100d 0xf8c1f58896900f)) (q (w 0xfbc1ca43e3900e 0x188430c86ff0bea 0xfac1f3877287df 0x1ab23b9c3ef0926) (w 0x2ad62cc88078a5a 0x1e2455bc8e50019 0x2aee4a686a09573 0x2af63c48127156d)))) (q (q (q (w 0xa640d78a9f1195 0x14dc29a80f901fa 0x1fe454f8180957f 0xb0c0238154953f) (w 0x83c3d5872e9583 0x6bc0d982990182 0xb2417682b71196 0x14ec54f800d1582)) (q (w 0x2afc501890b0176 0x1e240b2824d0486 0x3e43a7853a953f 0xa5414982e905da) (w 0x2ad455e8a9f0582 0x14b429486ae953f 0x197632e85408d5f 0x211255ec0d51089))) (q (q (w 0x3255fc0d50a5a 0x14b43c24ac1839a 0x73c0374ac381aa 0x104c1ce860080df) (w 0x4bc55c46018656 0x2b0255cc3e10912 0x2352560c7890e12 0x934550829501f2)) (q (w 0x3401a89fe958b 0x1e2429b8a0307be 0x2b1e07c853693ff 0x2a84160829504ee) (w 0x1e14549820a9543 0x14a435085e30b6e 0xb0c34e81b91582 0x1de2549c2c905b2))))))) (q (q (q (q (q (q (w 0x1b723bcc06d039a 0x2b264508ac18a52 0x1e2438487790019 0x60c020820a8e13) (w 0x34c0678299000a 0x1a843c2815f0182 0x178c2b785b70e12 0x11ac34e85290e1a)) (q (w 0x5c4244842d1592 0x2b1415683e11526 0x4bc55b47099572 0x2ad438486de8ef3) (w 0x10442f04a93953e 0x212430a4a9f8736 0x2a4c3614849821a 0x27fc20786f69527))) (q (q (w 0x33c1ce8a9e9573 0x1e1432c86f701a6 0x9343b08ab9007e 0x594349846b07c2) (w 0x27e413140cf8d8e 0x434006815d009e 0xa5455080c101ba 0x1a4c2358789019e)) (q (w 0x1ab2067c6c702ca 0xd4c01d476181aa 0x2a7e1cf867693f3 0x12fc0c04ab98922) (w 0x1b9430c8ab8958b 0x23840f687bc9593 0xe961d281809597 0x3e4566c1af0531)))) (q (q (q (w 0x150428885370a6a 0x232c3fc8a0d0592 0x1d2c30a87891596 0x2ae4310861b0dfe) (w 0x17e41f44ab982d6 0x14a438683e98f0a 0x1be4126846b0d3a 0x11ac4e0869d0a52)) (q (w 0x9340b581671572 0x1c341f486f89573 0x1b84567c52907d3 0x5ac1268ab9137e) (w 0x6bc1d2800c8dc3 0x3e406e853b0a6e 0x1b8414a82930eae 0x23321d2cab50f12))) (q (q (w 0xe9454946e18182 0x1f1e08987c6874b 0xb02549c4bf0971 0x280a55cc149027e) (w 0x72455b4ad187b6 0x3e414c81af1196 0x2b4412585370a6a 0x4fc0a482c3156a)) (q (w 0x1c240674ab7874a 0x2adc36f8171156a 0x120421f8aa0819f 0x2ad41d280cf1572) (w 0x14dc07c88cc819f 0x120421f8acb15a2 0x33c55a83a502ce 0x1d642a485368e13))))) (q (q (q (q (w 0xa5414982c101f2 0x120421f8acb0e12 0xe940678167156a 0xf541a7842a819f) (w 0xc9a1d2c5370a6a 0x8a410847098982 0x19fc3c24759838a 0x206e281881a9543)) (q (w 0x1bca55bc0c90f09 0x93436e4ad38192 0x2b5e064816095ab 0x4fc4578a5504ad) (w 0x1aa56cc2f10246 0x2dc0eb815509c2 0x154c12b81f30016 0x29c0834adb94aa))) (q (q (w 0x1d5429082570efe 0x60448280370a6e 0xf9421b4add920a 0xbbc0c043e58c22) (w 0x24ca570c75b15bf 0x2b962f18ae38dfe 0x35e06b855f0b01 0x1a622c0c7f90301)) (q (w 0xbbc4ec4ae795ca 0x1c341f2884493b3 0x1f1a1f1c3e30dee 0x2b6c16043e588b6) (w 0xbc409588af0f8f 0x5c456dc91908ee 0x1f5421f82c295d3 0x602575c2ef03e6)))) (q (q (q (w 0x14641248aeb11fe 0x5fc0f988b095d7 0x2c0eb89309163 0x22c44b8852304ae) (w 0xe0c057844e9163 0xae42a584eb04ae 0x2bac45882ef05d6 0x2b722a5c557019e)) (q (w 0x138c27088b1914a 0xf8424481650a96 0x22c22a5c557019e 0x260440e82ef08e6) (w 0x1d244528a829163 0x2bae177855308e6 0x242ab849d129d 0x22943a4844f06c6))) (q (q (w 0x2bac56e84290f82 0x4b405080a7015e 0x265445882570012 0x122457481650a96) (w 0x152e2ab80cf07c2 0x11145088a5f0301 0x22c64ec85190a1a 0x166231bc637057d)) (q (w 0x12244588add8d5e 0x152c2ab80cf07c2 0x154c21f82c09163 0x146452d881c95d7) (w 0x12242a588b115ba 0x152e2ab80cf07c2 0x2a9a446c2ef1119 0x138445248b185de)))))) (q (q (q (q (q (w 0x2a9e3ae849094b7 0xe6c23288eb0bd5 0x178c37c86f70dfe 0x14c264887288cb) (w 0x29542a987a7089e 0x11dc178812b0aa2 0x160400644c99232 0x1e2421f812f115e)) (q (w 0x11cc3d3844e8b03 0x74c02984eb12e2 0x90c0c087f9001a 0x160416182c1049a) (w 0x1de445844eb8f12 0x13ae1f084eb0f12 0x14d407c874f0531 0xbbc17585470a6e))) (q (q (w 0x7244a0458189d6 0x130408388cb01ba 0x2294193853b0072 0x11cc1ed82c3017e) (w 0x154c2a78aeb087e 0x26541f087890992 0x13061b484d2887f 0xae43a7c82d0019)) (q (w 0x127440b4779825e 0x13062ab84c08f4f 0x6043fc800d0f4e 0x1de4551824d056e) (w 0xbbc3bcc7890aae 0x1a842c08995087e 0x152c3c484c902e2 0x155c06783e10912)))) (q (q (q (w 0x149c28084ba8a97 0x7c010840907a6 0x155c08383530076 0x14dc394817b02fe) (w 0x32010c489084a 0x4f4244802101be 0x5c409581270246 0x1b641ac86528043)) (q (w 0xf7c05f413d8da6 0x140424e409f813e 0x4f419484090976 0x155c0838035033a) (w 0x14dc04f810d02f6 0x27e0bf8165084a 0x155c12b8503129d 0x56a09ec53702fe))) (q (q (w 0x1d6c0fa808b0732 0x4cc02d8049027a 0x37c06d80f70806 0x594086809f0182) (w 0x140c26b405b884a 0xafc49889e104ae 0x1284204409f8aae 0x134409980ad01b6)) (q (w 0x27c3c581fd00a2 0x5fc0b285570396 0x1094394853700b6 0x840b2848912fe) (w 0x11ac131815e80b7 0x1b3c34a82d9013f 0x59402d84870d7a 0x862a5810d0042))))) (q (q (q (q (w 0x124436f84590da5 0x145410385b50c3a 0x19ca02dc6a1153e 0x16a07bc67b08b2) (w 0x121c366405b8372 0xbb4161805b027b 0x860b880210a96 0x24cc36f82d904c5)) (q (w 0x1dfa0cec6d30d36 0x674361425787be 0x4f40b2897f02ca 0x862a58021033b) (w 0xd4e0868a9f1019 0x1a8454f8515154d 0xd4e1a982c30372 0x134634d82d90dbd))) (q (q (w 0x44c3694581861a 0xa1c32d48178d36 0x2a7c36f86d30d5a 0x18ce17486328cb7) (w 0x196e564865b02c1 0x1a8454f85150e69 0x15dc304465b8cb6 0x186420d819f1322)) (q (w 0xcfc0c0857b0bee 0x1dc42ca86e5078e 0xe7c086815f0fce 0x6d45428aae8837) (w 0xb0c0c082c9028a 0x87407687e10836 0x14dc32d80f700b6 0x16e3508729084a)))) (q (q (q (w 0x1b1440a851d0301 0x11641cf86590a56 0x1b1c35f866f0d4a 0x1224212853700b6) (w 0x822010c0210a96 0x16dc37f878f14d6 0x181a02dc21d0bba 0xdd42318145867e)) (q (w 0xe4c1ca84910926 0xe7c02d85fb0c42 0x106e35386cf0ce2 0x3b401084870d7a) (w 0x6740b886a10a96 0x2ba424440218a96 0x16c133419d8042 0xf1c0a24267873e))) (q (q (w 0xe4c1ca849306ea 0xe7c02d85fb0c42 0xbc43e382c280b7 0x13843848728828b) (w 0x2b644ec86370302 0x15442a98521028a 0x5c4178835308a6 0x840ce8425120a)) (q (w 0x67638285d4828b 0x116c2bbca571265 0x1b742958ae48c13 0x1d5434d86ad0da6) (w 0x5943668487084a 0x6760ce83108cb7 0x152c010865b0289 0x51622984908043))))))))) (q (q (q (q (q (q (q (q (w 0x22da32dc1830ebd 0xa6445c86bd8782 0x10940708729049a 0x1b32362c48713aa) (w 0x843c486c50a96 0x152e49c82988043 0x20a2362c0c10f09 0x47c1f146c78652)) (q (w 0x1c2655a86cc8e0b 0x1e142f180c10a95 0x119420885ea8a97 0xe741cd856f0cca) (w 0x165c1f4870d021e 0x119601086b8821f 0x1fa239ac5290a95 0x1d7e131823b0e26))) (q (q (w 0x2a043c7c2d10dbd 0xe74526815e8f8f 0x15bc231846701a6 0x1c34450878507d2) (w 0x1eac3e343e985a2 0x1b7c4b3809e8f8f 0x98c36f409f8d36 0xfbe1f784928fc3)) (q (w 0x59404fc77b013d 0xfba3e3c6a10f8e 0x6a40b0854b07d6 0xb2c52a8679073e) (w 0x1eac54087350592 0x1a84244817108ee 0x1b3438484650f8e 0x296436c41a98042)))) (q (q (q (w 0x14a40de823b0dba 0x1cec38682b30562 0xb3c0af85910ade 0xb2e350869b12ce) (w 0x1b343e381a902ca 0x6a623287090042 0x26921f7c5290d39 0x298438644658322)) (q (w 0x1dcc28a854a8f8f 0x6a60d486c28a97 0x3b402dc05b04cd 0x102436385b484cf) (w 0x14dc0c189a10412 0x1a8c0708299052a 0x8741f0842504ce 0x1ab2133c66d073e))) (q (q (w 0x28e202dc0ed00b6 0x1c6433a46c785a2 0x1b1c33d84d50a2a 0x15b4386852b0cf2) (w 0x47c38a85950ade 0xf8402d866b0ce6 0x268445b405b890e 0x275439485370532)) (q (w 0x16c3f4c0e10cf3 0x1a8413386a1084a 0x1b4a02dc1a90042 0x1d5434f4267890e) (w 0x1a3c295869d0d8e 0x13f414085be8d8f 0x27410c821b04c2 0xc3c18682b10272))))) (q (q (q (q (w 0x1b1c167845b022a 0x16443b4873b0b16 0x1c343f486e50baa 0x15bc2128267023e) (w 0x1ae424386a11432 0x16c0b281a90042 0x16542b689368043 0x8601086c280b7)) (q (w 0x178208ac21d1501 0xddc0f441a98232 0x22920f4c53f0a82 0x5440a685370716) (w 0x98605c82e90c66 0xdde3b483730871 0x1b5434e811307c5 0x17860e482c287c7))) (q (q (w 0x24099463385de 0xf643bf469d800e 0x2842363c1090202 0x21a3f4c1811196) (w 0x27c44f4806303da 0x20a601a87f91402 0x1b862b786e102c1 0x7c40a9845306a5)) (q (w 0x6041a9c2ed0586 0x532439c12b04c2 0x22c617682c303e2 0x106a2f0c2ed0bc1) (w 0x106e35080ed156a 0x106a1a9c12b06a5 0x24220dc48915b6 0x54c0f6889b0692)))) (q (q (q (w 0x60417680630586 0x3245bc12b006a 0x60445885e1016e 0x6da45bc12b116e) (w 0x82a0dbc183097e 0x1c0c10b81b7051e 0x1b942b5856d0baa 0x35447785930b2a)) (q (w 0x22dc01b86ad0a5a 0x1a84366812b04c2 0x98624480210836 0x25406988790019) (w 0x17142b7815f02c2 0x81c13282ab0b6a 0x1eac13e819d0df6 0x21cc0cf87f9033b))) (q (q (w 0x1e2407682c30372 0x19da147c6a10256 0x1a8414782c9022a 0x5e419f8a2c851f) (w 0x67c1ca84910926 0x232c2fd862105aa 0xe7c102811505ae 0xa3c33886cf06a6)) (q (w 0x1324350812b1546 0x3fc04341158f12 0x17840f689ff00f2 0x27a446580631162) (w 0x1b842da40ff9052 0x1e440064205840e 0xb0c0dc8205042e 0x81601b817b0f12)))))) (q (q (q (q (q (w 0x226c4b18a33089d 0x21c048804d0692 0x2a0410b800d00b2 0x1e2426488bb0592) (w 0x4ac4148aa3049a 0x3fc102803702f6 0x2a8c26481151052 0x98409586a10f12)) (q (w 0x2b7a07fc4890042 0x7c363411585d6 0x81606e882d0532 0x672130c12f0019) (w 0x90c0e48181033e 0x98416181b91546 0x2a020cec6a10912 0x340ce82c90f56))) (q (q (w 0x8143c480ed0d42 0x67601080ff0e12 0x2432147c78904c1 0x60401b87910366) (w 0x11ac45042ab8392 0xb2456086df0d36 0x1e2400682ab0586 0xa3c5518243049a)) (q (w 0x10fa155c489040a 0x296c3d342d789d6 0x4543bc85470a6e 0x90c15582d705de) (w 0x6741478aa3049a 0x1a840108557040a 0x1b3438480ff0912 0xe4292853681ff)))) (q (q (q (w 0x26320cec27b114a 0x249c23d8479114a 0x81603182ff016e 0xbf40ce847b0aa1) (w 0x20540c0427b8a46 0x1b34403870c851f 0x1bf2155c15f0ade 0x2440468039009a)) (q (w 0x54c54b814e85af 0x2ec1ed815085d7 0xc0c29b8a8d064e 0x53a0cec19d114a) (w 0x40205dc4710176 0x2a3419343538172 0x106e45285370a42 0x10fe17f847b1185))) (q (q (w 0x14ec3aa81af1349 0x2e417e82128993 0x13ae26481808427 0xa6412c81af1435) (w 0x1840a780f5052a 0x13ac0c087f9001a 0x6b4080406188f6 0x2dc06c81810532)) (q (w 0x10fc20d406180c2 0x3406e805a81eb 0x434094812502be 0x1a8454f854a80b7) (w 0xd4500808689d7 0x49402d800d042e 0x1b6202dc0630252 0x16542b686b90e32))))) (q (q (q (q (w 0x13406084d302c2 0x7e40f68a0100f2 0x2440448109042e 0x229419380390692) (w 0xd2603186a10aae 0xe6447282d70019 0x1b7c35c83e90ee6 0x2dc0a981fd03ea)) (q (w 0x2ec1a4878108ea 0x13ac03186a100b6 0x60400f835280b7 0x2ee06e87f90532) (w 0x674032847505d5 0x16c05d873709d6 0x18413d821280b7 0x3d420d80bb0e6e))) (q (q (w 0x1c24244805b08ee 0x16e07f86cd0042 0x1ae2030c09f0d71 0x1b3402d80610596) (w 0x434381405b81fe 0x15bc2ee85b702be 0x1e0a030c70d0bc6 0x15ca05dc285050e)) (q (w 0xc443be85d50516 0x1a8403086ad0176 0x2ee3aa86dc80c3 0x2a9207ac26700b5) (w 0xb0c0dc820b002a 0x57c086811d0232 0x15bc2db82c905aa 0x1c342f187851142)))) (q (q (q (w 0x218426f40ff88b2 0xe742f5826d0786 0x186424784910736 0x164437287690e96) (w 0x474527419d88b2 0x24440ce816102be 0xb5410d82190f86 0x67635680ff0a56)) (q (w 0x58414388590e61 0x674356853d0fc2 0x3fe212845901fe 0x604392820512dd) (w 0x1b7c40b8905102a 0x10c41c9419d8a2a 0xb0c0ce82c0840b 0x4340608425090e))) (q (q (w 0x84e1768180833b 0x9dc0da81150d3e 0x67439485370212 0x15bc060815f1266) (w 0x1a84212870d0f0a 0x14ac05d86de833b 0x3fc0ce84250d5a 0x8402d806101ea)) (q (w 0x135436c40618d42 0x9341ef86bc81eb 0x1e243948537020a 0x1840708299052a) (w 0x16c2438021084a 0x18600a80d68043 0x18206bc33712f9 0x57c104811d0232))))))) (q (q (q (q (q (q (w 0x1cbc2ea86e50dde 0x1c5435c4061861e 0x1ae207fc70d0ade 0x131407a419d8f1e) (w 0x1644315898109b2 0x14ac35c87150dba 0x1ab40ce82c90d42 0x16c010826701fe)) (q (w 0xa74527891081eb 0x1c540af86a3023a 0x1e1437486450ade 0x175447e419d8e1a) (w 0x1c542c886e50e76 0x171a13dc6b9023e 0x1754158830d04ba 0x86c2c886e50e76))) (q (q (w 0x18408f87150432 0x3d40ce827b0d46 0x8413383e101da 0x19e2030c6a100b6) (w 0x16c03080e1084a 0x1d6c3a740218042 0xabc481820a80b7 0x155c24d8a0a80c3)) (q (w 0x14ac11f880481eb 0x9762ab836a833b 0x154a13dc3ef0d29 0x1164368428588ee) (w 0x7ec0a742cb8db6 0x109440a42d78606 0x229402e808685d7 0x8436140fb81f6)))) (q (q (q (w 0x60c538808e8043 0x253c25d8027003e 0x114c22743038aae 0xe4c246834986aa) (w 0xdae28e853486a7 0x14d21f4c80312c1 0x6f440f43ef8a06 0x123622d86928837)) (q (w 0x10ea262c45b0fbd 0x6021afc11d06be 0x8fc20d44d583da 0x114c45788b289d7) (w 0x2a7c10386590372 0x263c18b821702d6 0x14962f185b705ce 0x22f40bf82730c6d))) (q (q (w 0x14ec29a84271216 0x1bfc38a86b68a8f 0x1aac295854b8bc6 0x121c55886cc8ae7) (w 0x15cc2e3c6d10b8b 0x1a422b9c6ab0a56 0x843ff84c509d6 0x198c3b4873b0d42)) (q (w 0x131434746798ae6 0x198c3b486790ffe 0x1ab233cc0210ae6 0x19e633c86bd8a56) (w 0xb2418a82170e31 0x1b32363c23f0b96 0x1a4435a8487021e 0x842b987ff0d8e))))) (q (q (q (q (w 0x1a842f185b70cf2 0x1ffc531868e8ae7 0x1bfc01085730d46 0x121c35445738bc6) (w 0x1b86357852b0d9a 0x1a822b9c6790ae6 0xc0c33644eb89d6 0xca41cc839f02ce)) (q (w 0x20c41cb83930d22 0x13ac35d86a106b2 0x198c3b4873b0042 0x15542fb85e30b6e) (w 0xd6422c882289d7 0x152c27586a30d62 0x15cc24e86630ed2 0x171c35544eb8d7a))) (q (q (w 0x16dc36386a08a97 0x7d44d845738bc6 0x59c51e87dd0636 0x121c47786cc8cf3) (w 0x1bfc01085730d6a 0x1ab4275854b0bc6 0xc5a275c4eb0dc2 0x13144e0454b85ce)) (q (w 0x17dc57383590726 0x15ce33185550ed2 0x1b8429246c78d7a 0x152c0b3816b0d8e) (w 0x149627586a10042 0xb841718a0f0301 0xc5c0b38ae68a97 0x171c355852b0a96)))) (q (q (q (w 0xc0a2a5c6ab0a56 0xe5c1cc89c10652 0xc5c17284c50726 0xc0e1ac86a10042) (w 0xc0c0b3816b0ae5 0x178c2db86630ed2 0x14942a585550bee 0x1af4010849d09d6)) (q (w 0x152e0d981808607 0x85c1048183096a 0xb8c170831b0aae 0x15ce01086a1062e) (w 0x171e3388a370d9d 0x121c4bf864b0ce5 0x15cc0b580cf0b8e 0x16dc01087fd0aae))) (q (q (w 0x149418186e10bc6 0xc0e36e849d09d6 0x13ae35b8a630d31 0x602292ca190d69) (w 0x170c499457385ea 0x201c36645c788b6 0x1094363c6f90ce3 0x5ac54f8755081e)) (q (w 0xc5c25f8a688dc3 0xc0c01086e11436 0x6cc0d584b48dc3 0x142a37ec5570636) (w 0x1492381c26f04ee 0x26cc18d47259266 0x18642fb83528e9f 0x201c54f86f50aaa)))))) (q (q (q (q (q (w 0xce401581010282 0x10a429a84b90a02 0x12fc0d881ab081e 0x1d3c31a86fd102a) (w 0xc6c2ab86cd0912 0x841818a3d062e 0xce62a587288363 0xc6c0fa8a3d0362)) (q (w 0xe3a0d8c021062e 0x1fca041c0850106 0x20c08080c1100e 0x22942448443087a) (w 0x1434366840f074e 0x9d431a874d0a6e 0xc140be851d04de 0x7d427483030362))) (q (q (w 0x1b8401083170636 0x1ae40de86d88107 0x6c638a86ba810b 0x14942e38a190d21) (w 0x25fc24886210dfe 0x9d654f8709090e 0x84041816702d6 0x201c35340838dc2)) (q (w 0x8240b086f90516 0x124c31085b70dfe 0x6cc54f853b081e 0x85c4c181810466) (w 0xce418b82e30636 0xc6c4c1831705c6 0xd4e04186a10042 0x1224221c2eb0301)))) (q (q (q (w 0x238418a82e1027a 0x14ec40d853489d3 0x8dc31b81b30e52 0x25fc406454b8aae) (w 0x2b2c08686cd090e 0x2a7c27483130a96 0xd4c0b3816b019e 0x842ab86e10106)) (q (w 0x288c0c040838606 0x2692181c31705f2 0x6cc0d583539436 0xc0e18d8a230606) (w 0x60426480f910e1 0x8418182f905ea 0x5fc11b44c98106 0x14644e244e982fa))) (q (q (w 0x152e2748971046e 0x2604229865b1349 0x1a842a581f90aa6 0x132418a84e9042e) (w 0x84181816b153e 0x5142a943038106 0x13ac23582628993 0x1a6416986db0d32)) (q (w 0x1e0a131c6b70db6 0x60c4e184e98182 0x85c33c83050eea 0x5ac18b831b03ea) (w 0xc0c01080830d42 0x14ec2078a988a97 0x6cc0d582990182 0x2a7c0b3831b0c6a))))) (q (q (q (q (w 0x1cec0de80608cb7 0x1862ca856d0b22 0x1e1403087730d65 0x18606080e102c2) (w 0x1ae433cc1bd12a9 0xa5414c823b0306 0x1ae2030ca9f00c2 0x5842ca856d0e32)) (q (w 0xb2418a82170182 0x20c32d826300c2 0x1a84181854b0042 0x15bc4b3815e8d4f) (w 0xa640c182090b6a 0xb2418a82170d4e 0x152c32d826300c2 0x8404186a10606))) (q (q (w 0x4bc3198a0c80c3 0xb9c02d80dd1282 0x98e07084890f12 0x16d4565856f0c29) (w 0x6ac10488cb0607 0x98c14a82990306 0x20c350898f042e 0x602131c0610042)) (q (w 0x1fd44c1831705c6 0x384366454b82d6 0x4f609e897e8c67 0x238406786331199) (w 0x151a32dc5570636 0x8dc0d981ab112a 0x98c32d854b05c6 0x151e010808300c2)))) (q (q (q (w 0x6ac1048303046d 0x33c31982990306 0x196c10b8547062e 0x155c03082630a96) (w 0x18601080830d42 0x20e1ca832912f9 0x1c0a131c5950bee 0x20a181c6af0936)) (q (w 0x2af2041c70d0bf2 0x28f418186ad12ce 0x201c04143038d9a 0x1fd40d981ab153e) (w 0x18436683030302 0x8418d831703ea 0xc5c13b874c8107 0xc5c0fa80830672))) (q (q (w 0xa3a041c0210636 0x5ac54f86f9081e 0x1b3440382f505f2 0xc0e01083150106) (w 0x8417a82f90885 0x110e39286908673 0xce418145479432 0x1242181c021062a)) (q (w 0x151c37286190e16 0x6cc1314339890e 0x114c2a984e3046e 0x186410484910306) (w 0x1a842ca86e50ada 0xc4c10b816b153e 0x57c4d786a284c7 0x98e0b3826311de)))))))) (q (q (q (q (q (q (q (w 0x18413183390d99 0x840b58a9f02ce 0x59c13a80830606 0x20e010808302d6) (w 0x98e2a783810f39 0x72c53f844713c1 0xc540b58237111e 0x155c3fe892f062e)) (q (w 0x9d6041802100c2 0x1222181c16b0fe9 0x242a19cc27505d6 0x14ec29a8429005a) (w 0xb60be85570366 0xb418d80cf0d99 0x121c173802d8aae 0x9d404180610672))) (q (q (w 0x1ca424440cf8042 0x6e43ae84928673 0x286c29d88b3081e 0x1a8454f8315042e) (w 0xce4243817d005a 0xc0c06783150366 0x84030808304ea 0x85c3c186a0805b)) (q (w 0x9bc0c182950182 0x7d401681810eea 0x9bc56382948107 0x36400640cf84ee) (w 0x250213ac295105a 0x193219cc299142a 0x6043c5835512ce 0x59c2ab8a9f019e)))) (q (q (q (w 0xb4041831b02d6 0x2702041c02100c2 0x15bc30e84910e4a 0x33e4bf82090b6a) (w 0x7e453f82630aa5 0xa640c180cf046e 0x1a842ab848901c2 0xc5c0b587dd00c2)) (q (w 0xb40418315042e 0x2a7c1c940cf8042 0x8242da85f902d6 0xd5413a83390306) (w 0x7b40fc8a7f0982 0x5ac10b80cf046e 0x20c18b87dd062a 0xb403085570d42))) (q (q (w 0x278453f40838042 0x275412181810396 0x29fa067c5570912 0x16c465888f088e) (w 0x1ff44978315019e 0x1842ab80830f12 0x21c2041c021005a 0x20c24480cf81c2)) (q (w 0x3d44d24263805a 0x9d61b4800c81eb 0x6443fc817d01e9 0x1840168263090e) (w 0xe3402a40f58106 0x3409781d30982 0x122413a817b05ce 0x1563fc8789019e))))) (q (q (q (q (w 0x6ac14c80f90a75 0x15418b83150366 0x20c181807501ea 0x860108061005a) (w 0xb652882d30ebd 0x15636f869b0d72 0x1ad434b802d0dad 0x148c1d28550805b)) (q (w 0x155c469881480c3 0x64425f83528107 0x29a417382f5019f 0x8c4030818081eb) (w 0xc5418b816d0466 0x1d6c4e7829480c3 0xc5c0b689ed0582 0x2a1c0af4263862a))) (q (q (w 0xa544e8805a85eb 0x18202dc31513da 0x186100802101ea 0x15442a7841d08fd) (w 0x8cc0c085230a6e 0xc5c18a816d0462 0x8403080f5090e 0x5a454f40618402)) (q (w 0x1bfc54a820881eb 0x2a7c26443038b6e 0x8da19cc2fb03f2 0x5a431083390402) (w 0xce617d8315062e 0x6cc54f880b0925 0x85c18186210672 0xbec18b831502d2)))) (q (q (q (w 0x15f4077406180c2 0x219c33040ef8dfe 0x18603086c28673 0xd4e1e581f310dd) (w 0xbd6292848705e9 0x18841c6c2170605 0x123c22c89be8797 0x116436f44478926)) (q (w 0x130654f849108ff 0x99c36644c98796 0x152e54f84928a8f 0x842a584150d11) (w 0x13241e585470402 0x132618a831702d2 0x153e36f846b0d35 0x1cd43454633891e))) (q (q (w 0x18cc207841511aa 0x196e0c082010042 0x1ae40c080b30d35 0xbd42c886df12ce) (w 0xb2059c65b027a 0xf2c059402d92fe 0x60c27440b3842e 0x6041398293052a)) (q (w 0x25d4247840f0a6e 0xf2e37f8714827b 0x1bfc21684430c42 0x2cc09e84438c42) (w 0x85c264816d0462 0x8040108317062a 0x152c18186208167 0x85c11981b31016)))))) (q (q (q (q (q (w 0x151a059c0b3062a 0x8dc565812b1536 0x16c100802102da 0x16e18a83170166) (w 0x10b4260816904c5 0x2cc100802100b6 0xe3418a405b862e 0x243202dc05b0c42)) (q (w 0xc540d581b3112a 0x16e059805b02fa 0x13b422781d506d9 0xc941e7800b014a) (w 0x10ac24480e9074a 0x14d425184bd07f6 0x1dd414a882d0a6e 0x155c0bf826f04ee))) (q (q (w 0x1a2420a86cc8167 0x8040108487027b 0x1a02016c633005a 0x57c56b867d0222) (w 0xb431086ff05ea 0x16c17b82010042 0xb44ba8054805b 0x84059818105ee)) (q (w 0x16c497805b0402 0x1561198a3e805b 0x287c13a86790db1 0x1b42059c487089e) (w 0x228c0dc81bd12c2 0x2cc24486b5055e 0x2684281824f0292 0x14ec29a890d0636)))) (q (q (q (w 0x6bc0c781ab0476 0x30414c82950306 0x155c0af8161021a 0x5f416482010042) (w 0x188437f857105ca 0xb402a805b0a96 0x2b32059c02d1512 0x75629b853507f6)) (q (w 0x1bfc3a58a6f0361 0x111a0d8c6210c36 0x75428881b11512 0x154059842d0912) (w 0x16c172802d0592 0x6c60c888948167 0x434551824d141d 0x18cc31086ff02be))) (q (q (w 0x5ec0be80b3060a 0x121c09e805b005a 0x98e36982010042 0x98c05989751515) (w 0x24cc34f4275805a 0x1bfc3a5854105eb 0x144413a86210c36 0x10b44ba848903aa)) (q (w 0xb405982c904c6 0xb603086c300b6 0xd541ac83530d81 0x54c1ee80bc80b7) (w 0x5a44924061829a 0x124c3198a9f0302 0x1efc07a86328167 0x2ce56984930166))))) (q (q (q (q (w 0x2a6207ac1691455 0x1543cd41d5953e 0x5ec0be81d50466 0x105429e80b30192) (w 0x98e17d88f280ab 0x146452a87d50ae5 0x1b7428c83a504eb 0x2cc29483e101da)) (q (w 0x297c36e40b3882a 0x1b7c182c5290607 0x60202ac0550166 0x22543ab84ad1032) (w 0x156436e80b3849a 0x1542948309005a 0x2ce0598558871b 0x5f40d88305141d))) (q (q (w 0x15655b8055071a 0x8c40fc828502d9 0x1192142c317062a 0x12b4287430582fa) (w 0x127c1f7438d8526 0x14ec252874287bb 0xa64258840c888f 0x13061fe84b688cb)) (q (w 0x278c22385310522 0x11941da838d07ba 0x132602a86cc888f 0xb41da84470ab1) (w 0x552223c4c90612 0x7de17b831503ee 0xa4c41984a70a75 0x129c14c44c9852a)))) (q (q (q (w 0x268429b853507ee 0x1012264c5590992 0x1302274c53b094a 0xf7428484e90a62) (w 0x1324232838d0522 0x15422386cd0ab2 0x3d21c6c309005a 0x268429a40f585ee)) (q (w 0x105c20c85fc87bb 0x106c21b848f013a 0xdcc39d87690c32 0x1f4452985910dca) (w 0x27608f84590fb6 0xdce35d811f0dad 0xe341268aa90165 0xc52059c309005a))) (q (q (w 0x18d411b816d05e6 0x9dc51442f382fe 0x1564253890d0a6a 0xa4c0c18309005a) (w 0xbca1c6c0b30182 0x1acc528869502d2 0x1f22223c2010d9e 0x1492260c7cb06ca)) (q (w 0x123c31084430dfe 0x3445184c112fe 0xb410082f302d2 0x14dc20783170612) (w 0x14dc22380e507ee 0x9641378273062e 0x3b41c6823b014e 0x96606080b300aa))))))) (q (q (q (q (q (q (w 0x1562179c9c71219 0xb414c82f3094e 0x6f436d42f38612 0x964179438d8d76) (w 0x96605983050166 0x2382179c24313a5 0x2432221c8cb13da 0x204c2ac82f3094e)) (q (w 0x7542218293088f 0xc2401682010182 0x132422382988993 0x1326184802d0402) (w 0x110c292c7570301 0x96405984c88a8f 0x110e22182928993 0x13242a5c17d141d))) (q (q (w 0xe7c43444c98166 0x13a436645738c32 0x1564179852707a6 0xb440985370402) (w 0x964059840f0612 0x135a12cc0550992 0x24244b844c983a6 0x149e38f829889d3)) (q (w 0x14ec29b84a7151d 0x24d426081308c67 0x18cc21083f71146 0x1c2c07180c10ab2) (w 0x5843728619091e 0x754184802d04c6 0x96402a86cd0182 0x129c1ee42638166)))) (q (q (q (w 0xb4366855908ca 0xa6414a80550612 0x18cc2ac426384c6 0xc240168263081e) (w 0x1ad2131c0b304b2 0x8cc2a343dd92ee 0x204c17980c103aa 0x7561008309005a)) (q (w 0x1194142824b0781 0x1b340ea88cd052a 0xb9c18a84e90a42 0xc2401685591026) (w 0x27a409f883e83ab 0x232c0b681ed03f2 0x14ec25382930886 0xb9c18a8317102a))) (q (q (w 0xb42ac81d5081e 0x6ac46541d58612 0xa164c782950532 0x98c02a80ed03a9) (w 0x173202ac0b304b2 0x15434440b3937a 0x1a6c16985b083ab 0x1b7c35c86d912ce)) (q (w 0x9663ee8315042e 0x1e32131ca3d1475 0x98c4b3869b0166 0x96436f86b90db2) (w 0xc24016881303aa 0xac1fe87c08167 0x14d428184b704b3 0x205425f82990526))))) (q (q (q (q (w 0x110e05983fd8322 0xf8a0fcc1f9046d 0x44c35a43e38a52 0x98c3ee44658d22) (w 0x110c18280b284c7 0x16442b483148167 0x6f45108715042e 0x1b2c36486b3023e)) (q (w 0xc5c0fa8a468887 0x1e12260c16b0636 0x2a42274ca9f0ee6 0x14ec2ac84e9094e) (w 0xc2401680b3081e 0x149e070852689d3 0x1a2429384e90d99 0xb4059840f00aa))) (q (q (w 0x1a2413184c10612 0x103c02a88150a6e 0x109429340b38166 0xbec3ee868884c7) (w 0x9d202ac0550166 0x109c21288350e92 0x146425f84bd093e 0x15640ea8a1b0eaa)) (q (w 0x9d60598309005a 0xa6427581830f2d 0x178c060856f0b6e 0x1b52213c7850e1a) (w 0x110c1f1852908b6 0x5ac0fc427b84f6 0x1d2418b83150aa6 0xc1413d8a69151a)))) (q (q (q (w 0x804184802d1026 0x9ee184802d04c6 0xb44098055084d 0x43c35943058612) (w 0x9ec182869104c6 0x75413a8309005a 0x149202ac0b300aa 0x204c12683fd05e6)) (q (w 0x43e56086cc8167 0x9d6184802d04c6 0x9d422386c50531 0xc2401680550402) (w 0xb402a81d50166 0x81a059c2010612 0x114c37842758e42 0x2a7c0f6883f10fa))) (q (q (w 0x263c100823703f2 0x20520fcc0550166 0xb9c18b88cd01f2 0x2cc0ea81f902f6) (w 0x204c17941d580aa 0x75411882330302 0xc240168201131e 0xa1202ac0b300aa)) (q (w 0xb9c18b853b01f2 0x2341a6803c8167 0x121c4f24087810e 0x7e609385e083ab) (w 0x1c9a118c4ef06a5 0x12fc041423389e6 0x8de05389d08107 0x246a13dc4f311e1)))))) (q (q (q (q (q (w 0x110416142858aae 0xd3624d8508860b 0x33a037c4f100dd 0x3e407d40cf82fa) (w 0xd4e1cf839281f7 0xefc1e883251125 0x7cc0c043bf92f6 0xff60f681d687c7)) (q (w 0x2142213c24b0019 0x89c18a44418652 0x111e08882b08887 0xc0c3445b85a6) (w 0x6842cd85bf0b52 0xacc10581e104be 0x15b40de87190836 0x47c2c885950e76))) (q (q (w 0x6860ec820e8007 0x2822001c0030e29 0x83415f41d98496 0x22a106c8cb0526) (w 0x29ba0a3c08f028e 0x1fa212fc4590c0a 0x1fa2260c2c305de 0xb02260c4c10392)) (q (w 0x59408044e9884e 0x38c45a44eb816e 0x123624686be8a8f 0x4022b4c4770895) (w 0x235a2cdc1050f32 0xf7c0aa45b1849e 0x40e0b881028b7f 0xb0c029800b12b5)))) (q (q (q (w 0x9cc48f405389d2 0x2ac056850e89d3 0x1816324847c8bc3 0x16ba1e7c3cf064d) (w 0x24f2319c73b05a2 0x13944f5463581c6 0x73416344e58396 0x2c097895a8c93)) (q (w 0x19e61b284488cb7 0x1a2e1b2812f0899 0x1f5a33cc6790fad 0x1d0a34ac3250762) (w 0x28c05e46a792ae 0x1b6c4cb86d68d5f 0x17fc0d2859e8d67 0xeac455826903ba))) (q (q (w 0xeae1868541078a 0x1b0a2ffc0c71439 0x137444c46c5918e 0x29bc2a181a5078a) (w 0x1b0c1688269114e 0x17741ac84330d8a 0x1d2c30c860b0c42 0xeaa362c48f0c36)) (q (w 0x232416882b30132 0x1b14360811f0fb6 0x1bfc2b8860b0e96 0x188430c861b0bba) (w 0x1b4a04cc6d3091e 0x1cf450c43ab94f6 0x289a364ca170f1a 0x15cc24846cb94ba))))) (q (q (q (q (w 0x18344cb4573873e 0x126c1c486048d9f 0xe7c4064605904a 0x1b861ce85fc8dab) (w 0x182c30e84330922 0x2262378c5d50bb6 0x229c4558269034a 0xd6436283c90de2)) (q (w 0x150c2a084db09ba 0xf0c1cd86e08793 0x182c30e84330922 0x1b141e4864f0caa) (w 0xb4436143c986b2 0x15c404b82b089b7 0x184c2c887db0792 0x13d41d5811f0c66))) (q (q (w 0x136c36c83e10d86 0x16ba04bc4530c0a 0xf262c883ab8e76 0x136e29984a10a11) (w 0x19d204ec0c70139 0x182c08f86d5132e 0x5a454f84910c32 0x60417b831689bb)) (q (w 0x181429b851d09ba 0x25c22988150902 0x13763dc831a812f 0x25e36f80970da5) (w 0x114c1f086050131 0x16be04b840f09ea 0x1a2436c809d0d59 0x27627a89ab0d42)))) (q (q (w 0x154319c9ab0d41 0x1b4c21283e1013a 0x27630285af012e 0x1ab204cc4f50131) (w 0x16be34486d90bfe 0xc242d7802d1575 0x103c04c83fb0da6 0x27421283e108a6)) (w 0x4cc605012e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4206339583997645340719),(2,27202970889757340920266758),(13,515043509127709532471063355532),(16,14966702233),(19,130857051480199),(22,122607827943471),(37,1071953480082833547),(41,4908892835657731628581331590660230),(42,12953509935),(45,73451025056554050428428352),(48,465519862336850895076083253388),(55,8670811983992216232071),(58,11678122127),(59,8929066404873044705419),(65,124259780976809),(66,128655343083563),(67,435805674616520401644369838214),(75,76171292748756839762157627),(76,76171292748756839694311483),(77,6368958884011645846577117779017768),(79,1135009371148263483),(89,76473118249173041234149529),(93,16980312178),(103,139100704661673),(107,1058473470210654343),(119,15975281232182994214929),(122,106114483200145),(123,1135026962529230864),(125,65590719657141344337510539),(127,12483215451),(129,534848131166699065170480726152),(135,16242098295),(138,139100906021032),(158,14362542169),(162,23624130640),(163,62871116281940435107168392),(173,50582903799830),(177,21139505174),(188,222104838832168),(197,8781442908838773792903),(202,8781474434036232470663),(206,517946946456313882),(208,71939720181063231424790694),(212,27506161791550352840015878),(216,133603213631657),(219,96768365756455),(221,32340942624702850958245894),(234,1094495120471548039),(236,118210050842771),(241,47189460052425859839010432891090083866),(243,100617059377302),(244,940872213068874023329333911624),(251,8117436682278578372756),(252,102815948316811),(258,1504253408939999259),(262,56826413428427188916813992),(265,851283145991192733),(280,133606435012781),(281,127558516924591),(283,103366643605651),(288,4317051569788667977746),(299,134702188167317),(300,14564253847),(302,8670987650769452613770),(303,563013731203350588),(304,986391133134405766),(305,122060220588185),(307,14967038042),(308,14020966716625669070901),(310,940872212995096054234085949512),(314,26391433527322),(317,12282364079),(322,1004403334030155942),(327,14496989356),(341,14362787866),(350,6936818042713054355603),(357,1135035763588415581),(363,41875144472763757057525538908229812372),(373,14429790361),(377,8633945524040772264110),(378,1288168042363060315),(384,76472122120488911333630093),(385,16979927154),(386,8154375214670621786268),(399,220457719136328),(409,8191327264457543041159),(412,76473339794770953431081164),(417,100617462005907),(418,133606435135689),(419,122060220809417),(420,986403777450582091),(422,134156727967954),(425,22414966801),(431,1558304301049856011),(437,16309354677),(441,1135026965348057115),(443,15384998938672699645978),(444,1058448728716075162),(454,9298212957725321977899),(456,1504261105521393734),(465,1712272),(466,134155251400856),(469,15385679000908801212475),(478,8966135553199758000274),(479,599233709365912283561411625098),(484,10589525541744317792315),(485,29058883643),(487,119311173255368),(491,1099011915513610422),(494,981886983817895994),(497,130304208887976),(498,50033684881430),(500,601710798849949524908637053062),(503,133606233890995),(505,48384350666807),(510,1053939631262097546),(525,11585037213481465954351),(527,119311441690777),(529,1071957328440713386),(531,842273747645841542),(538,3394610782213994266650),(543,139101979648157),(544,999917878961037335),(545,106115489980589),(547,1414163272303001629),(557,1414199006430904349),(562,981886983817609243),(566,37480131907821365445066780),(572,139103053611165),(575,16912195675),(576,138553297944732),(577,8966117539351138853014),(582,981890282352779328),(608,9334894775043940892811),(610,190222692999197),(612,8781708649256550097035),(613,1076485117055426698),(616,138548934615101),(618,98967926169768),(621,1099011914238410951),(622,118760209195168),(623,4021867631414115401768),(626,1058458625931436205),(628,139102986346675),(629,5792966772361025167496),(650,105562780344367),(658,869297544500756648),(659,999917878961954969),(663,1751965683640090678),(675,968376736504135827),(676,134706416558269),(677,16913416361),(679,16912711773),(682,3473526),(685,213856219643910),(686,71939720181062681064751242),(687,216055242899462),(688,213308745809960),(689,222652312666118),(690,224851335921670),(691,224853617901608),(692,9335052420824926757018),(693,3449143),(694,3481903),(695,3514655),(696,3547451),(697,6174621713),(699,58830046847005),(700,3350797),(701,3481873),(702,3547409),(703,3350805),(704,1441290429693173816),(705,3449113),(706,4237311744192104740624806865147942091033550895),(707,3318043),(709,3416349),(710,3547421),(711,3121439),(715,966682),(716,12214779991),(717,50780788071051228687237254),(718,218256548134952),(719,220455571390504),(720,216059672625224),(721,1801505279541166134),(722,8228094636420488282251),(723,3186983),(725,3186987),(726,3350827),(728,1094498968963309715),(729,292766964349526054),(731,3547439),(734,3350833),(735,74054823978158554413744268),(736,515041091202301341315915432076),(737,19260997712),(738,122610244304951),(739,6107562013),(740,8377184878184582828580199610146858),(741,4353913519544891490351),(743,1071985919098314891),(744,3350845),(745,896266909489184842),(748,3449175),(750,3547457),(751,3187043),(752,133605830647955),(753,3539062),(754,62871706699349633019265160),(755,3187015),(756,222656742391880),(757,224306009833544),(758,7919452230),(760,1837515931799576582),(762,3383631),(763,3481935),(764,3514703),(766,34457559077345613054541842),(767,3948017612971301068825),(768,64877025107990),(769,292764765796040729),(770,1135040712532533466),(771,3283907800872843280408),(772,7181393949),(773,3383643),(774,2842911),(776,3514715),(778,2343067),(779,238050374803478),(782,3514721),(783,8191340772507713495179),(785,1441187618846343197),(788,3383659),(789,3416427),(790,3948044635120968810538),(793,1818670),(794,8966104026351018393747),(795,8633923006042299809964),(796,8633918497494601515146),(797,3416435),(799,4317051569790144544820),(800,1099011913835569335),(801,1053958323832209555),(802,64875548606520),(803,2842650),(804,842270998598467723),(805,7919599633),(806,5369315354),(808,414381199403401290),(809,4966629402),(812,7919599696),(813,73148203427459771806474379),(814,563014832392732732),(815,3440758),(816,1139539363350806728),(817,3407990),(818,224869321728010),(824,14362787959),(828,8634076146574324023435),(831,117659959230487),(833,12323478983612450865206),(837,8191345281055344517259),(842,8966171584196203208917),(846,119857237680263),(851,8966104026902922166476),(855,954879131560116373),(857,104581381609640741120475162),(862,12214788211),(867,117659958706256),(868,65892213116157068654796829),(869,292766964819116057),(871,1292591923102179354),(874,6174228497),(881,14832836817),(882,3383583),(883,2629919),(884,64875548606512),(885,157784281120816),(886,133606435258566),(887,3383599),(889,2891798),(890,3383414),(891,7919599704),(892,7919566928),(893,292766964349526058),(895,3547423),(896,1058448728514674830),(898,50583642497083),(899,133603213631638),(900,1753270),(901,14631010397),(902,3506294),(903,25841342136342),(904,85766269542459),(905,12282380311),(906,19193880635),(907,11342766134),(908,1360145915297792047),(909,1094477525801844870),(910,109962371203209),(913,19193585689),(916,15571017881),(917,139104530088114),(918,103908211359766),(919,35738154827798),(920,4612208486566060326968),(921,414379548592275504),(923,120407060603014),(924,1441187618846318617),(925,3416379),(926,2580767),(927,102814874558598),(928,3099395317540793450536),(929,1094495120471548102),(930,963875885588340800),(931,100617260753046),(932,139103053766856),(933,3416445),(934,16376324249),(936,869298644213702831),(937,213310893555784),(938,16980533464),(939,106115422896301),(940,8781492448434943303822),(941,103366643826827),(944,12214525975),(945,139104530219186),(946,133606502391978),(947,6174670922),(948,3416411),(949,133606435078322),(950,139104530268376),(951,2744607),(952,5369282586),(955,127556637876399),(957,1134992872366907451),(959,116560246309013),(960,66196252509633430609363084),(961,26391433494550),(962,966678),(963,869297544702107818),(964,102816619372691),(969,1094477526070509718),(970,1918659564040838266886),(971,1360145915297783846),(975,9335052420824927125704),(976,3481963),(977,1071960626908471438),(978,11585073225236054728730),(980,8191327264458147258515),(982,1094495120404332698),(983,999917328870465671),(984,121510599164104),(985,7084401006900703273116),(986,100616455241779),(987,76171108344370893549813914),(988,14496964777),(989,1094477526070542490),(990,869297544030929050),(991,12953428128),(993,1842040971433844776),(994,999917328870744214),(995,7919591483),(997,999919527894032538),(998,157236001456153),(999,1094498968359362743),(1001,531483586076565586),(1003,8634076146574324023500),(1004,1441220604597829661),(1006,106115489833113),(1009,48383880544278),(1010,5906235418),(1011,5905793041),(1013,7933050323380293140618),(1014,1558314196654440474),(1015,23287529560),(1016,414381199403401242),(1019,133605831139541),(1021,68727396327512),(1022,106115422724249),(1024,133604757135541),(1026,531457745338384410),(1027,12214788183),(1028,999917878962176135),(1031,157236001693722),(1032,116010759110803),(1033,1925342),(1034,1769641),(1035,14631010331),(1036,133605830877365),(1038,139104530301148),(1040,972895731106103367),(1041,1558296054712582203),(1043,12953452605),(1045,869297544366366874),(1046,12282380423),(1047,3210111812980367835146),(1049,119861331779735),(1051,64875548573744),(1052,1032515441575152628765896966170),(1053,134156726722611),(1054,134155653800114),(1056,118209782145162),(1057,999917328870326407),(1058,7919058966),(1059,1878069771875614780),(1060,85218325913682),(1061,1139544860908806301),(1062,9298230999068712870090),(1063,4612217478921505357866),(1065,8781496958631842013354),(1066,16980312277),(1067,213858971246598),(1069,1558314196654506013),(1070,999917328870269063),(1071,1765458337761648646),(1073,1139540461520126109),(1074,73148203422957272563351750),(1075,130857052070089),(1077,5906235466),(1078,133605830910133),(1079,133606502392010),(1080,12282306710),(1082,999917328870596743),(1083,563013731270459452),(1085,130857051955366),(1087,193522435817501),(1088,999917878961684615),(1089,1089975025887764626),(1090,8929066404872709161106),(1091,846779546028187787),(1092,1058449279075721355),(1093,563014828969910320),(1094,1139539910891774106),(1096,999920078253408331),(1098,133603213631654),(1099,414381199000289302),(1100,4317051569788533702696),(1101,121510733349021),(1102,122060220735638),(1103,1998937),(1105,14564384972),(1106,14564294809),(1107,1441220604597854264),(1108,8966117539901095518355),(1110,16980443317),(1113,8929070911221921120426),(1114,842273746773524627),(1119,1139539913106366621),(1120,15235481799),(1121,1139531665762648237),(1122,128108339847318),(1124,1558296054712647739),(1125,842273747646120104),(1126,102816619528342),(1127,1058464122482909355),(1128,119311374540951),(1130,16309223605),(1132,1139544312226996424),(1133,16376332489),(1134,157233853972505),(1135,1139544311086129367),(1136,106115422879917),(1137,12282151047),(1138,12282175623),(1139,1094478076094898330),(1140,133604757168309),(1141,224869321728029),(1142,8191340768109532520602),(1143,19193847863),(1146,8966117537701804040339),(1147,1094477525197996179),(1148,13355924648406880313355),(1149,1089990971155439762),(1151,1999017),(1152,8965964399367460831366),(1154,16980312245),(1155,139102986404021),(1158,138554707345588),(1159,224854087524358),(1160,1747432393037717551),(1161,222657211752454),(1162,1819489987075645487),(1163,102816485294234),(1166,133606435135701),(1168,999920078253801619),(1169,1094478076094660755),(1172,70427603630808318149271692),(1173,139102986313901),(1174,96768768688297),(1176,103366643761299),(1177,19193880605),(1178,9335052420824927109274),(1181,64874407649322),(1182,1094495120403939478),(1183,9298023808193931911324),(1184,98416425255046),(1185,8966135548799832473746),(1186,1094498968963571890),(1187,73450582456316567458594962),(1188,18438037404183536125165574),(1189,986406529988247702),(1190,12282355862),(1192,1071980970557882503),(1193,73147133372170714242826386),(1196,9335151499467107565724),(1198,1089992620221554834),(1199,100615380688935),(1200,1071985919098724522),(1202,824256600088977543),(1203,12483526683),(1204,102816283992218),(1205,1071980970490773638),(1206,1094505567106941094),(1208,1139544861848338604),(1209,71937949244090909535092874),(1212,183625623232592),(1213,8634076146023963771018),(1214,129208187142310),(1215,138553096110173),(1216,139104530301116),(1218,67103352950441142543122578),(1219,139104529907869),(1220,8670969634721742692491),(1221,1067475718978773158),(1225,914332989407846546),(1227,1558304301117038618),(1228,8191345281055680061597),(1229,1139544311152943261),(1230,130857051742377),(1231,15638102220),(1232,134704335896755),(1233,134702456807590),(1235,98967791960231),(1236,6936818041062713122950),(1237,1818799),(1238,106115422748829),(1241,106114953126033),(1242,119311374590104),(1243,27716902999),(1244,100617059385486),(1245,999919524135018579),(1247,138548129792081),(1248,85771571306524),(1249,103916131229846),(1251,127555631227030),(1252,12282380463),(1253,1558304301049856026),(1254,1630361895557619754),(1258,118209782366361),(1259,15973703895),(1260,1139541010403442861),(1261,106115422871725),(1262,1135041812513841332),(1263,106115489980585),(1267,1841985993033531402),(1268,6899906535768945041562),(1269,129758144315562),(1270,7121285486199533084817),(1271,1094478076094898346),(1273,133603213631623),(1274,842273747176325270),(1275,8006783227888810475654),(1276,1049431081818857606),(1277,1044953322795352199),(1278,16980353237),(1281,9298262511619103187123),(1282,8781492450084345192587),(1283,8781501455634198216843),(1284,118209782366355),(1287,138554706919593),(1289,1094495120404078731),(1291,119857236893723),(1292,157244793782331),(1293,16980533480),(1295,963872585039691799),(1298,1288061932712206361),(1299,1441187618913443865),(1302,222659493994568),(1303,224308761436232),(1304,837770148085809267),(1306,1071980970490773655),(1312,589330187723269991831885389990),(1313,10035389077813222014983),(1314,4612104892778641981480),(1316,106115557032093),(1317,270248416054034454),(1319,213858702778378),(1320,68723436568605),(1322,139104530170044),(1327,16980533417),(1329,19193618461),(1330,21139775517),(1331,7919329309),(1334,2176950012070290743302),(1335,1711436585662898236),(1337,139104597057725),(1338,238047421874214),(1339,133056477839526),(1340,157783140196394),(1342,8966189605741135184006),(1345,7969898747490334834833),(1350,1646745),(1353,130855172645030),(1358,66497856896844568011686036),(1359,1179729),(1360,117659959230582),(1365,19194626135),(1366,292766964282376209),(1369,1269878),(1371,7919558681),(1372,995398333932773533),(1375,5838921754),(1376,16241320023),(1377,712759),(1378,15637840044),(1383,7718232144),(1384,9298262516566905512115),(1386,102816619585650),(1387,19193847833),(1392,9334894773395344654475),(1393,29058883613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559923,get4 s2559923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6422987ef1045 0x181420786d70db6 0xcca04bc0970132 0x1d5404b409981ca) (w 0xcce26d8408813b 0xac22d7c0c70e1d 0x1c443614655823e 0x195441d84368d8b)) (q (w 0x182c3108571023e 0xb24207848f0c32 0x27428c83d512b2 0x1a8232ac453012e) (w 0x195436946e184f6 0x274210809708f2 0x1ab40db85ae812f 0xd642b9409d8d12))) (q (q (w 0x16be0e28180836f 0x1ea44c246558492 0x1bf644389008de3 0x195616186550581) (w 0x1b540af86cf0ce9 0x1b040db866e8e07 0x1b3e367815e8cdf 0x2082388c71b0c71)) (q (w 0xd643e98397074e 0x102c1d385d28e3f 0x3943c945d3880e 0x48c00647218336) (w 0x27bc473804f0e4b 0x1cd641982948e4f 0xe7c060871f0ce9 0x1bdc32c8785081e)))) (q (q (q (w 0x1bf238fc5550bee 0x85237ec8870e4a 0x12e401184bf0b5e 0x13cc19b81990812) (w 0x1bf4176828e8b5f 0x14da2d7c8e90b5e 0x16be2d787258a02 0x7fc114810d0e05)) (q (w 0x12fc0c08655038a 0x1c0e37e819913f6 0x1d3e279818d1525 0x1d3c0c082ed0e05) (w 0xfe41c4838b11d2 0x26ac2d788a307ea 0x12ea2d7c4530d72 0x1c0e27983370332))) (q (q (w 0x6043aec4f31339 0x21b438186fd05da 0x120404b86b90b5e 0x1bf646084048b5f) (w 0x18a43afc9cd0db1 0xb0c0dc848f0c32 0x103c24a800d024e 0x1dcc09189228ee7)) (q (w 0x1dd61ac86d88247 0x114c0914779872e 0x304379848e8247 0x103c0918337081a) (w 0x25c24086b90dfa 0x18b436c412388a6 0x10da162c2c50372 0x114c42446f38c8e))))) (q (q (q (q (w 0xb1408687f08dfb 0x141c2808537081e 0x125435c8123074e 0xcca091c453012e) (w 0x39c28385030ee6 0x1c9c39f89230582 0xcce28a8274858b 0xe2c044810d0372)) (q (w 0x2ae431c82bf070e 0x14dc1ed850308fa 0x1c204801d0046 0x1a8404b86b9066e) (w 0x265c36c401d8e4a 0xb0c0dc875e8113 0x182c3148089021a 0x74207848f0c32))) (q (q (w 0x1ae40918021058a 0x25c24085af092a 0x21dc36d401d88a6 0x14340dc8511139a) (w 0x123c30c8629058e 0x103419487788247 0xb24091825101ce 0xb1624786190bea)) (q (w 0xb141d387750ca1 0xfbc09142c5892a 0x103c21282c507ea 0x12fc0a182c9102a) (w 0xbb417481810362 0x120424a86b9003a 0x19ba091c453012e 0x170406085150e5e)))) (q (q (q (w 0x202442e840d0dc6 0x12e42ab86390a0e 0x48c00383370326 0x5240c084bf0d42) (w 0x50c174814b05da 0x114c35c801d0592 0x762d78481012e 0x14da091c7210e4d)) (q (w 0x72414741438a0a 0x1cfc16082c30e36 0xb020a4c6b910da 0x20241d386fd0286) (w 0xa3a0a4c6b90292 0x1ae40a482ed10da 0x52e0fc81808293 0x18e20d8c73f0e21))) (q (q (w 0x10241d385050dfa 0xcdc25d85370052 0x20c0a581b10d72 0x1ae443681490aae) (w 0x1ab439186888293 0x18841c3c6ff058b 0x1a0a1f7c40f091e 0x10941f7447d8516)) (q (w 0x93439a87ce87df 0x7435c814907de 0x120404b84530b5e 0x4fc18b401d8da6) (w 0x52617289df0caa 0x17d4105847d02c1 0x188430c85b70dfe 0x2a7c1f7c71f0922)))))) (q (q (q (q (q (w 0x11c124806102d2 0xb0c49182c10372 0x1ff4172873f0362 0x6e41f740618d42) (w 0x4fc0b482c3153e 0x22209fc2e508a6 0xff416140898c8e 0x4fc18c8089021a)) (q (w 0xb942298061000e 0xb940a481230d42 0x25c00e86d30d72 0xf6c29b401d8902) (w 0x76302801c80c3 0x1ae2044c8a311b5 0x15dc3604097812e 0xf5403041238d26))) (q (q (w 0x256452f811480c3 0x7428c809700c2 0x25e1fa872a80c3 0x11e428c847b0111) (w 0x27ba00ec01d00c2 0x27d2027c8e7009e 0x8c0ca406183ce 0x155c50385a48113)) (q (w 0x6041718252827f 0x1a420a4c31504de 0x65635a86b70aee 0x5820d8c2d90a81) (w 0x11041ca41e7850e 0x105c20c85ea84a7 0xc664d18536850f 0x5ba129c25302c1)))) (q (q (q (w 0x12421f7c08b00c6 0xe821fec39b08ae 0x30c2b2447d86fe 0xaf612582bc8aef) (w 0x5822d7c12b13d1 0x2c07445c194f2 0x68c4a44605800e 0x81c04a8041002a)) (q (w 0x16dc0b0815f0412 0x15920d1c2650dfe 0x81c04a80150082 0x1bbc0b0815f0412) (w 0xfbc04740158dca 0xc440d1830e811f 0x3f405e41a38bba 0x5540a983d904e2))) (q (q (w 0x2c16182c1008e 0x3044a64047824e 0xc1618289ea84cb 0xb1a1f7c06d0eb1) (w 0x3a2323c24b014a 0x65c44a46558112 0xaf617682bc8cdf 0x10ea349c7690865)) (q (w 0x434329460d8c1a 0x1b06224893506aa 0x183608f860d0e29 0x572142c1890509) (w 0xd7c0d443ed87da 0x1da422f845d0876 0x198c3e9832d0656 0x14320d4c3590bda))))) (q (q (q (q (w 0xc5213bc27704de 0xb844ed89df041a 0x6a61d481a8841b 0x14ea195cad70cf9) (w 0x123a196c29911a2 0xf740ca435f88b2 0xb8c11388528753 0x8421543dd838a)) (q (w 0x1d5445283a488bb 0x17b6251853a88bf 0x5fe0bf852312e1 0x148e20884130bd5) (w 0x112a371c49b04b9 0x1582377c4491326 0xe5a16dc2db05ba 0x7d40c042dd8882))) (q (q (w 0x85403682388883 0x28d2036c1cd0096 0x12741f0894d032e 0x210436684f30cde) (w 0x2240064215929a 0x253427881cf0c8e 0x9643a74215842a 0x1bf64a68239902a)) (q (w 0x1bf446581f504f5 0x16944d546fd8526 0x65c10a86fd0b4b 0x1a5c4118690842b) (w 0x1b4c08f86b88dfb 0x116c08881628e23 0xb34536815e82c7 0x1bfc068829d0542)))) (q (q (q (w 0x178c3c288370dd2 0xdfe1bf85e4859b 0x2c096864312f5 0x1796151860288b7) (w 0x13c410881ab0e01 0x18742484211839e 0x73c116892c89e3 0x4141a887b08c07)) (q (w 0x27b403a43518202 0x20540c088e113b6 0x1243de40758486 0x276c0f689ed00e2) (w 0x8c121818111c2 0x2cc4fb8a7680e3 0x1c40bd854b097e 0xa44125824d00ea))) (q (q (w 0xc9427640718046 0x96429c89eb1406 0x1d743a784bf093a 0x1340e6824d02f6) (w 0x1b40fa89a880eb 0x12401184f304f6 0x1b6038829100ea 0x1e12038c3fb08b9)) (q (w 0x14a436640758a52 0x117608787848167 0x109c07280c1049a 0x105620a866689db) (w 0x176437b89bb07e1 0x15435043f18cbe 0x228c45280e880ab 0x197e09389e88bb3))))))) (q (q (q (q (q (q (w 0x16fe56885bf1405 0x16921e0c3d30781 0xf4e35084ed0522 0x13b40e6806d1371) (w 0xae411c84c080db 0x1a8403684ed07a6 0x176423d804680db 0x1c09384c1102a)) (q (w 0x7362988a76808f 0x8e6192847312b2 0x96411c81cd0aa1 0xa3a0e6c0070bb2) (w 0x14844cf824309ce 0x11c0e6853b0a6e 0x934125829109da 0x74c18242398aa6))) (q (q (w 0x1b6436786d2860b 0xb0c086812f07a7 0x14dc2a2830508a6 0x11c11c8291039a) (w 0x8e612684ed0496 0xaec182c8150981 0x93402381cd0472 0x11e27682910496)) (q (w 0x14c0e6c3f70c3d 0x27a2029c007025e 0x93448681b309aa 0x8e627681270486) (w 0x8e456281c903fd 0xe2403880530902 0xd3c1ea83810716 0x92c56885370bb2)))) (q (q (q (w 0x1b410084ed000e 0x9340238243121a 0x3f41ec80bc80a7 0x16fc0aa81530a6e) (w 0x283a07ec2430496 0x54e12680470486 0x434097897f07a5 0x3f20ffc1c90586)) (q (w 0x6040ff812700be 0x13b4121805302a6 0x14fc36f4053808e 0x14440ac85910e96) (w 0x204c24483fb0a6e 0x27ac26c897f0182 0xb0c0868051025e 0x11c02981d31112))) (q (q (w 0x1344187404789da 0x73432d40518d86 0x12fc260865f0902 0xf541a7838100e2) (w 0x152429b85350bb2 0x121c0744053800e 0x13044ee405f8042 0x112c2ec88150a6e)) (q (w 0x17e003805f0d16 0x1c647d83c10a6d 0x304252840508b9 0x17c2ac853b00e2) (w 0x11c15c82b700a6 0x90c276806d0402 0xb207ec24d0496 0x5bc00d85150e5e))))) (q (q (q (q (w 0x60417181f503f6 0xc8c19283a1102a 0x3f401083051406 0xae416480c10a6e) (w 0x13b40368201008e 0xf94369402d8486 0xb420780c10d36 0xae415b805300be)) (q (w 0x13b40368201008e 0xb6121824d0496 0xb41788a0f13d1 0x11c15b82b90486) (w 0x1dbc1cb402d849a 0xd2c23e404782c2 0x74c2e787b680a7 0x65c09f405f8aae))) (q (q (w 0xa62030c02d00c2 0xb4466406d805a 0x25fc40b83d281fb 0x43c09fc487024f) (w 0x2b5c0108688821f 0x178c37f813f0d9a 0x128c02f824d021e 0x7e4121824d121a)) (q (w 0xb414c806101fa 0x3f44ed805480c3 0x8340c48180821f 0x54e11b800c827f) (w 0x1e1c17082f303a6 0x20b40c8813f0302 0x43c1498757052a 0x155c4eb801c821f)))) (q (q (q (w 0x5661158284827f 0xe520c4c5410dbd 0x298c34f41cd87ce 0x89c13d41ff8d76) (w 0xc6c3a88316841b 0x253407c83188473 0xad435c40f9832e 0x124c31085710487)) (q (w 0x1ac0aa8a9f021a 0x12f4207842b064a 0x6e43bb8537074a 0x3a430286550056) (w 0xd0c3a8820d021e 0x272413882730476 0x8bc4a680f902da 0xae0cb855704f6))) (q (q (w 0xac035c3fb0631 0xae11c894d032e 0xac10681590301 0x3e61fd88148057) (w 0x1b9408983ed10b5 0x5662ea810f8c16 0x150c0f583cd1131 0x4ec09c81b104d2)) (q (w 0x44c08785890c9e 0xc3c0d284610a52 0x56436187d905b2 0xbb44f98726821f) (w 0x1ab4087869b1582 0x20441de41398a5a 0x2b020acc24d0f9e 0x126c56041b18cde)))))) (q (q (q (q (q (w 0x604174869a83d7 0x93431b88950322 0x5640d881eb1582 0x4e440383e11582) (w 0x602087c10f085a 0x4e60c884a306d6 0x25ca087c10f0d71 0x13cc4b58007004e)) (q (w 0xf6c24241b1832e 0x1bf416986d683d7 0x1cec3b482b10872 0x83650b8a190b22) (w 0xac446484fb14dd 0x164439d87690e96 0x8e622c8715023e 0x8da036c06d0525))) (q (q (w 0x1f3a11bc64703de 0x191c05482370996 0x26211bc7070016 0x64403640999146) (w 0x26604c832684e3 0x1b20c7c18f00d9 0x13c0a942738336 0xa164e4802082a7)) (q (w 0x142215cc453091d 0x4d436442bb8a32 0xb661858584826b 0xa6425b82590a75) (w 0x6a2179c4bf0322 0x10940ea41a98a52 0xd0e45186a68617 0x42a1a5c12f0c91)))) (q (q (q (w 0x127c50d417182e2 0x4542a8436b8ec6 0xe260de870e8703 0xae02a802b1355) (w 0xaca02ac51b09b5 0x139c2a982c9010a 0x28642c8873b024e 0x48a1c5c3a9142e)) (q (w 0x1502091c6bf091a 0x2944169823d0c7e 0x1a5c354839b082e 0x1a6211ec3410d0a) (w 0x8f41d582d30d9e 0x18643598491091e 0x164437287690e96 0x13d40918a190056))) (q (q (w 0x65411eca1712fe 0x1b4c57186208743 0x1a3a1d5c48f090e 0x19441d386410e46) (w 0x19f434b83590dfa 0x1bfc24383ab0d32 0x123c30c860b0c42 0xf3627481808757)) (q (w 0xf2616883c90e29 0xf5634280c70d51 0xe8216bc2d702a1 0xea1d0c309090e) (w 0x41e083810502d6 0x10221ecc55707d1 0x50a1f3c5090a62 0x155c25983e707ea))))) (q (q (q (q (w 0x50e128824d01ce 0x50c1ff82bb024d 0x1c6c193814b07b2 0x121c2ab808310ce) (w 0xec08141278fee 0x95c01d81708207 0x276c2ab814b07de 0x142400681810042)) (q (w 0x10942ab886704a2 0x40a01dc1270106 0xf740a583ef0efe 0x60401d84010e36) (w 0x155c0418867084a 0xee09380210fee 0x16c2dd83530449 0xa940a486bf0b3a))) (q (q (w 0x17dc14682a3053e 0x164c2ca82170ad6 0x76c11d81610f06 0x9441268487018e) (w 0x16e2ab84bb0306 0x1a3c045c0630115 0xe641cf84c50cd6 0x6e437186830d56)) (q (w 0x17dc104820b042e 0x16442ca87690ada 0xbb454e41038d52 0x24cc0af868f021a) (w 0x121c02d86a90206 0x12ec0c1824d027e 0x1854161405b8aae 0x552081c2ed03e2)))) (q (q (q (w 0x40e17681030c2a 0x40e08189330cf9 0x19f41cc808b0ccd 0xd64262839306a6) (w 0x85c0dc86e30d0e 0x15b42fb82090416 0x40c2c885950ed2 0x1c09f805b0d0a)) (q (w 0x9443fb80bd004e 0x60c0c98181003e 0x1a842ab83370976 0x121c01d87030042) (w 0xe641b7838e803f 0x136421a875b00d2 0x14fc36182c909a2 0x193c36f845914de))) (q (q (w 0x4341ac843b0c16 0x1d5c36c86d312d2 0x4fc4338763064e 0xe9c2ab850b0a22) (w 0x154a013c4870a1e 0x1b8a01dc2ef13b2 0x9c2ab85cf0396 0x12ec0d7818112d2)) (q (w 0x7c28783ff0966 0x7e3fb84870aae 0x1d8c369847f0de5 0x1ad41ea8388804f) (w 0x1c44013405b8da2 0x121c00f850f074e 0x22e08f89ca804f 0x268405ec3f50a6d)))))))) (q (q (q (q (q (q (q (w 0xa62081c01f004e 0x49e2ab84bb0806 0x50e1fc84a90a75 0x50c0a4c3e70965) (w 0x9c2ab81270522 0x40c15d41278206 0x5262ab81488297 0x121c17b897f0741)) (q (w 0xabc27885cc82e3 0x71c37141af8d72 0x6543bd8122838f 0xc5c0a7897f035e) (w 0xe6404081b903de 0x19c114838f041e 0x155c4c5855d00e6 0x19e243836f027e))) (q (q (w 0x20609f84870715 0xe641ca83870bf5 0x5540b981f5028e 0x204034814f03ee) (w 0x843508079007a 0x1192033c13f00ce 0x25fc28a8275041a 0xc540aa803d011e)) (q (w 0x7bc01086a100f2 0x14c1c281b903da 0x8c437181c706aa 0xca40a184b500ce) (w 0x219c0c083270292 0x284053814b0106 0x250c004800b0bc2 0x9c11d8103024e)))) (q (q (q (w 0x4fc2438557003e 0xf24361401f8fee 0x9e36f86d30d72 0xf61dc82510a1d) (w 0x622029c04d06dd 0xc52033c5910e96 0x84113820f03de 0x2c03940698aae)) (q (w 0x7f40c040818012 0x7a041ca55103a 0x11641e9408f8936 0x23c24386df0da6) (w 0x140c1c082c3021a 0xb12081c13f003e 0x1d7c36941238ade 0x84091862f090e))) (q (q (w 0x40c0dc81cb038a 0x7c1268181092a 0x48e44f83aa8207 0x14ca093c48712fe) (w 0xfbc1d1838f083e 0x14c01284a3001a 0x49c01087a3041e 0x24fc15b82510aae)) (q (w 0xe0424381fd03f6 0xb8c176813f0a06 0x126c00f81810206 0x19c0af4025803e) (w 0x21e043833280a7 0x1e40dc81f109aa 0x14c164875b057e 0x1a840b781230a22))))) (q (q (q (q (w 0x25fc047810d0042 0x121c34e813f0076 0x40e0c0802512d2 0xee4286851100a5) (w 0x281415f800d0592 0x4342ab8103038a 0x1a7409f803b12fe 0x6040128969090e)) (q (w 0x18ac4e686d280a7 0x5740ad85910596 0x10241c780c10732 0x12f4280851b064e) (w 0x125409f853b0a6e 0x60c53a4103890e 0x14c424984b90c42 0xfd41c7850d0732))) (q (q (w 0x1a84081840f1146 0x6e40e281f303e2 0x1cfc1b782bf066e 0x155c02981f905da) (w 0xec2438969021a 0x23c09f8181004a 0x6040128757003e 0x940b88442804b)) (q (w 0x17b4034403b8302 0x7c0c0803b084a 0x19d42ff866c8077 0x1ada029c66b0cce) (w 0x14c36a81b7023e 0x26fc1b9864c80a7 0x14c165845906b2 0x15c521832e80d3)))) (q (q (q (w 0xa1c3a985790bce 0xd741ab84630832 0xd4c1ca84910926 0x1b942bd85f70c32) (w 0x1a14391839f0b2a 0x1b4436b86a90ce6 0xea081c1db00d2 0x273201dc01f0936)) (q (w 0xf2c3184127837a 0x3d40344127824e 0x8f2034c02b0752 0x49c165805301ea) (w 0x1a6015830900d2 0x4d411e80f50205 0x1a436886d70d6a 0x126c0158309092a))) (q (q (w 0xf8401d80210d42 0x9400f8181090e 0xec17c8a548077 0x207201dc181027e) (w 0x20a034ca5503fa 0x9401d8027027e 0x185c3184025890e 0x1b6c34689cd018e)) (q (w 0xe3436b86b10d76 0x8b42ab818a8077 0x3e443880248107 0x1db401340f9804a) (w 0x155c25f84b907f2 0x272081c487004a 0x40c0d581ad010a 0x27604780f9004a)))))) (q (q (q (q (q (w 0x12fc3a783f90a75 0x9404e86a10207 0x2740818020813b 0x40c012409d804a) (w 0xa3411d8636824f 0x273451382030592 0x1b94315856b0baa 0x179415185910b26)) (q (w 0x1a2435682c5018e 0x121c36186d30db2 0x23c012817b092a 0x84350809d003e) (w 0x92047c0f9024e 0x269c520409d85d6 0x3e6115817b0aae 0x16a093ca5f0049))) (q (q (w 0x6ac18a82c904be 0xfe428884b90306 0x12fc40a8535081e 0x1a8401585570076) (w 0x3e404e8495090e 0x49c047801f004a 0x19c17a86d68077 0xb24172897f10ee)) (q (w 0x40c28885030c6e 0x12fc40a8535081e 0x23c093803b02f6 0x126c243801f004a) (w 0x25c482401f803e 0x9600f813f09d2 0x1a7a01dc0bd0a19 0x1f9c1f2867b02d2)))) (q (q (q (w 0x1a3418b8373018e 0xfd4212827711d2 0x235436b86b1081e 0x16e00f8487004a) (w 0x14a033c51d003d 0x11641a6812302d2 0xfd413b831711d2 0x7c02d806711aa)) (q (w 0x19c3a684870da6 0x7c28e874c80a7 0x19e06d80b080b7 0x14dc09183f50699) (w 0x25fc00f851d00b6 0x9a012c487004a 0x944cd824900a6 0x96243813f003e))) (q (q (w 0x1a22013c3f511a9 0x9401d4053818e 0x7a012c01f0a3a 0x7c0128801004e) (w 0x11344ae8450803f 0x133c1f184d6804b 0xee2128406804f 0x143202dc49b0bc1)) (q (w 0x60428f84e9079e 0x124c1ce8a2e811f 0x7942b04097891e 0xc340d2854304d2) (w 0xd040f1409d861e 0x1cec41387a4817b 0x1a7444240f98b22 0x14540d141038012))))) (q (q (q (q (w 0x2f424741238d86 0x1864187830d0922 0x1644372858b0baa 0x13bc4b64127859e) (w 0x4fe3328522826b 0x27e20a1c51908bd 0xd141934147836a 0x7c2ac4149923a)) (q (w 0xc9c02a84048297 0x82a0a7c01f1146 0x1cec2b682b512be 0x5c60af85910b2a) (w 0x1be422a839d0bd5 0x18741fe82870dee 0x114c3b341738e1a 0x626228844b06aa))) (q (q (w 0xd5430c81450891 0x4340af864d0dca 0x8c38041458312 0xa8c32240238052) (w 0x62e2bb82868313 0x1ca037c19900dd 0xac36140738452 0x6662778a7c832b)) (q (w 0x1d4a09ac1350db9 0xd0a0d5c45508ae 0x1b720d6c47508e2 0x32c35641af928a) (w 0x143c36e40cb8d12 0x3e607c815c836f 0x1b720dec36b0db9 0x228c48241c58e56)))) (q (q (q (w 0x78e47b86dc838f 0xc6a0f8c1950e89 0x155c21141f7845e 0x1b7c0d486d283f3) (w 0x170c0b041a98db2 0xa2415a41fb873e 0x80e3b286dc83fb 0x1b72106c3b50db9)) (q (w 0x147436e420f848e 0x8ae28486dc844f 0x1b72118c50d0db9 0x1c6c36e423d8936) (w 0x92627a849c848f 0x1b72126c5070db9 0x146436e42518a02 0xa361d786dc84eb))) (q (q (w 0x1b72148c3b10db9 0xee436e429f8776 0xad628286dc854b 0x1b7212ac4f504a9) (w 0x1eb436e424f849e 0xaee40e86dc856f 0x2192165c8010db9 0x1bb436e42e589ea)) (q (w 0xbbe43786dc85d7 0x1b7217ac7430db9 0x23d436e42f791be 0xcce46a86dc85f3) (w 0x1b721a0c8a90db9 0xf5c36e4343928e 0xd3643686dc868b 0x1da1abc4f512a5))))))) (q (q (q (q (q (q (w 0x248c36e407789ea 0xdbe3b186dc86d7 0x1b720eac1d50db9 0x27bc36e437393e6) (w 0xe164c086dc8703 0x1b721c3c4f50a95 0x284c36e43899436 0xe3646c86dc8717)) (q (w 0x1b721c7c93d0db9 0x261c36e43a194aa 0xea640c86dc8747 0x1b721d5c3bd0db9) (w 0x13d445943af9072 0xed62d886dc8763 0x1b721dcc6350db9 0x7436e43bb8bc2))) (q (q (w 0xef639086dc803b 0x1b721e5c6950db9 0x1c9c36e404f809e 0xf4e27a8882879f) (w 0x29da1ebc6a70db9 0x1eec36e43d989ea 0xefe27a83be87bb 0x1b7213bc2770db9)) (q (w 0x13d403841398272 0xf8e38386dc80e3 0x22120a9c1530db9 0xc2c36e43e789ea) (w 0x8de11b86dc8617 0x1b721e0c4f50781 0x13d4012405580aa 0x1a603486dc804b)))) (q (q (q (w 0x1b72081c4f50205 0x7c36e43e99336 0xf601e86dc803f 0x1b72047c08f0db9) (w 0x50c36e43c98792 0x16e02d86dc8287 0x1b720a4c1490db9 0x53c36e414b8296)) (q (w 0xfb624186dc829f 0x1b720acc1590db9 0x1dac36e41998332 0x6b60d686dc87df) (w 0x2a0a1fac6c50d71 0x5943c043fb8852 0x1006106897a87ff 0x64e19b819307b1))) (q (q (w 0x10120b4c1691359 0x28c0db43d9890e 0xf7c13c8257017e 0xeec053838e817f) (w 0xf5a0d7c343035e 0x7c42142579146 0x105c0f44279841a 0x18643278491091e)) (q (w 0x5ce2b281728687 0x922137c26f04a9 0x746006896b03a2 0xeee33688c90ce5) (w 0x1c073842501d5 0x6d429d80eb8056 0x1640a3853a87bf 0x59c1ef8a49029a))))) (q (q (q (q (w 0x3ac015800701ce 0x1c07381670216 0x1efa02cc0eb0056 0x1ee40c0414782ce) (w 0x3ac0b3831d028e 0x1c07380590172 0x205452440598056 0x14ea02cc05901d6)) (q (w 0x29240a0810b036a 0x3ac02c87dd02ce 0x166015800701ce 0xc32075c8a31309) (w 0xb642f581418f86 0x51e10d864f0baa 0x5361458283106d 0x54644d812502a1))) (q (q (w 0x2ea0dac46f0cc1 0xb3c223428385ee 0xd8c3f5844a85b3 0x9961328160863b) (w 0x7c6295801f03e1 0x6560f881950d49 0x279a0f8c11d02bd 0x7d411a43df8186)) (q (w 0x63c0c0401b8036 0x7d600f8488831f 0xba4176818f0e7d 0x1bac0af418f8702) (w 0x108e10a86b88807 0x10d605383b71295 0x10ee39186e7144d 0x1b942fa82dd02c1)))) (q (q (q (w 0x110e1d6832685bb 0x4c622689210261 0x155c0c8832d0971 0x14c41a2432d897e) (w 0xcdc17581350336 0xbae11e801f1102 0x1b7a1a2c01f1025 0x75c0f98385021e)) (q (w 0x13c0ac8381047a 0xc24294852d0d5a 0x1ae4164842d0d9a 0x43e2128688809f) (w 0x75e4b387e70ced 0x73624981cd0bc5 0x7321c2c5fb153e 0xe1436641cd8bf6))) (q (q (w 0x298c3364385890e 0x124a223c9c1073e 0x1a440af811b027e 0x12440ff846b08ce) (w 0x1bfc24386cd088e 0x15d4019413f870a 0x1f403d855f034e 0xdec04a811b01a6)) (q (w 0x19a4236815f02c2 0x1bfc076842d0d22 0x4fc29e83850afa 0x124c20884130922) (w 0x148a019c4870d9a 0x1244019846911d6 0x1bfc24386cd0926 0x1a8a019ca9f070a)))))) (q (q (q (q (q (w 0x23bc53180c1129a 0x188437f802102c2 0x1f624386cd0066 0x23bc060894d0d1d) (w 0x188437f807d02c2 0x121c36680210066 0x5845318a1e8067 0xcc24386cd0656)) (q (w 0x1bfc1cf81cc80fb 0x1b3403e86e50c32 0x2a7c3f1407d890e 0x19b433481110192) (w 0xcc03e84150cce 0x7da03ec4870d9a 0x293c0d5413f82d6 0x1bdc2b7839d03e2))) (q (q (w 0x217a0d3c70d0df2 0xe4c1cb855f073a 0x1c343c285f901a2 0x7fe19b813483ef) (w 0x7fa15dc4e10575 0x1b2a014c2eb0052 0xb9c17886c3102e 0x741d041ff8592)) (q (w 0xef435681ff05d7 0xb120ffc0df0d12 0xf0c21942f1877a 0xff422c85a106be) (w 0x25e419e832f0bde 0x1da42fb8619072e 0xbc42c885950dca 0x37c1ac81ff0dbe)))) (q (q (q (w 0x1b6400786d307c2 0x116432841ff8052 0x1c2c32842f1881e 0x103c36982751096) (w 0xe9c44082f10dbe 0xcdc00f81ff081a 0xa436c86d306b2 0xd7c36f4029803a)) (q (w 0x1b94164861905d6 0x1a2436982c50876 0x109420786c30d5a 0x1a6c0b48a9e83ff) (w 0xd640ff860910d6 0x103c36984ef0db2 0xb0c48b8212858b 0x73c037873f0c06))) (q (q (w 0xf9c0e9800c80df 0xbb40e583b08427 0xaf40b7837e85d7 0x21ac0068079153e) (w 0x604272835506ce 0x25f44e3871d0e2e 0xac20783f9118a 0xc8435682150042)) (q (w 0x3215ec55712c2 0x27d445a84e506ce 0xaf42048815095e 0x1ab4409855712c2) (w 0x22d4257825c857b 0x1484030425d8016 0xcc414d8533064e 0xbc645184af0942))))) (q (q (q (q (w 0xbc402f85cf0609 0x228c204825d001a 0x155c35688cf057a 0x84a02fc813090e) (w 0xbac0c042139566 0x9760868817122e 0x180c04042bd8b2e 0x14c3c240818422)) (q (w 0x14e00f852b0042 0x73c10980810579 0x17c13e852b00a6 0x17e409801f090e) (w 0x1c4204840f0fcd 0x97403783370cee 0x8540e780230206 0x8e243801f0012))) (q (q (w 0x1a24061811d02e5 0x1b4c01087850b2e 0x12fc0c9406f890e 0x7c007806f0046) (w 0x14ac13986ac801f 0x150a007c01f001e 0x1b7c268815f0b1e 0x164427b88468047)) (q (w 0x165c0af86f309a2 0x1be36f810d0e7e 0x1bc1638061084d 0xb1a030c6df08b2) (w 0x2b82037c88d01fa 0x21040168815120a 0xe9c247805f081e 0x1c2c37286f30c32)))) (q (q (q (w 0x1bc086873f02be 0x1b4c35688cf00c2 0x7c243800f00a6 0x9a41be84de801f) (w 0x162c26880230276 0x1f640d285910e96 0x1754028869b0dbe 0x14e184815f0dca)) (q (w 0x14a02fc12d04c1 0x1754028802303ca 0x8e184815f0dca 0x4b4028ca670d71) (w 0x8c2029c1250d36 0xb4c43b851109f2 0x1e7c22986df14a2 0x228c02983630262))) (q (q (w 0x121c20387c5081e 0x2b405580a50016 0x49434d812d0d72 0x2114294805a80c3) (w 0x43403086cd0192 0x6940dd40618d12 0x188c18787390566 0x194a037c5dd0ae2)) (q (w 0x123c2a7879f06aa 0x1b0c1fa806f0c42 0x31c06286ad0056 0x1ae4056810d0126) (w 0x1be092869b025a 0x123c22986c10a9d 0x1bc0ae86e50c32 0x101c3e28329081e))))))))) (q (q (q (q (q (q (q (q (w 0x29408686d9081a 0x1840928487015a 0xfd4322406181da 0xfd4365406f8d86) (w 0x8bc03e40818d86 0x31c04080f91356 0xcc4d5407d8d72 0x43403e8689027e)) (q (w 0xea07cc12d024a 0x15bc40786cd090e 0x3e436182d90b9a 0x294086807d0d12) (w 0x8fc092869b015a 0xee356812d0d72 0x16c0428a650565 0xfd434d86b9021a))) (q (q (w 0x16e3508125025a 0x101a028c0510d35 0x1b342438061021e 0x14405680a50a52) (w 0x16e02d8125025a 0x1b34030810f07d9 0x1ab405280530a5a 0x14ac2cb40538056)) (q (w 0xac356805300c3 0x9fc4024053821a 0xfd435c884500de 0x1b3421283ec80df) (w 0x204344806f0a5a 0x16c3a3803b0d5a 0x2ac052810d00a6 0x1ab201dc125025a)))) (q (q (q (w 0x299c2968053852a 0x1a6c01d84870d9a 0x2ac09681250d72 0x1cc0fc403b814a) (w 0x6e404286a11372 0x292a02dc00b0012 0x1b7c168805b0e26 0xb2c0e2823d0302)) (q (w 0xcb414f824f076a 0x1ae424386cd0a52 0xdb2037c02b0d86 0x1f2c2288073847a) (w 0xec005829f076a 0xedc420894a80fb 0x1f429480818d9a 0xec00586ad00de))) (q (q (w 0xadc3e5807280df 0x1b3414f8487035e 0x1bc13e852d0a56 0x26a037c03b0016) (w 0x15c4187830d034a 0xd242a040738bba 0x1cc3188657098e 0xcb40c081db00b6)) (q (w 0x1b6436f82d100fa 0x8f42888275044e 0xed43618231092a 0x9f4015824f0772) (w 0x16e14f86b90076 0x1b3424381ad0681 0x16e02d86ad0a5a 0x14ac29480810d59))))) (q (q (q (q (w 0x1bc4b3805b00fb 0x1f202dc03b0016 0x18e2037c03b0016 0x121c200407d842a) (w 0x1f4356852d0d9a 0x91c14f81b7047a 0xec005800900de 0x10841eb405b80b6)) (q (w 0x8c41ed825680df 0x112c3e5838f014e 0xfc2040c29f0076 0xec02d80cb027a) (w 0x42a055c0810d9a 0x14da056c1650072 0x32e452814303d6 0x32c44d80b70159))) (q (q (w 0xec3e588a50896 0x19da056c081053e 0x2ac06a80ad03f6 0xa7c01d844b08a6) (w 0x20635680810d9a 0x8c416885110cb9 0x16c015824f0d86 0x71435c86df053e)) (q (w 0x93c01d844b08a6 0xfba040c29f0102 0xa7c0408009048e 0xec005897b0016) (w 0x131c36c4081853e 0x114c2278355099a 0x155432787a10a82 0x1b7c0dc84950dea)))) (q (q (q (w 0x6dc0f1805b038a 0x144401d836b0592 0x2400582470462 0x4fc36140ab853e) (w 0x19dc09e82d10042 0x121c32586f70a82 0xe5a056c6f50c9e 0xd5426381bf105e)) (q (w 0x114c2338463089e 0x24c0e286df015a 0x1ae424386cd0076 0x8c428884950156) (w 0x15543d0870d0bf2 0x2040db86d900b6 0xa7c0db823d053e 0x35402d87848157))) (q (q (w 0x93c065c6ad015b 0x20424386cd0156 0x2ae02d85c48103 0x1a2207cc94d0041) (w 0x3e407ec6cd156e 0x16c24380ab0d5a 0x2ae004800b1282 0x59416b847506a1)) (q (w 0x2c4a0894c81f3 0x15a407c41038012 0x1cec09182d90d36 0x40c35086630bc6) (w 0x28411d805b0076 0x2bc004800b1282 0xac36182450d72 0x112c22986d481f3)))))) (q (q (q (q (q (w 0x2912081c67712ce 0x18040fd821f0442 0x1b0c06a82d10e5e 0x40c2b481670dbe) (w 0xec00486770b36 0x40e35686b900b6 0x594085c1630d35 0xe40a8810a824b)) (q (w 0x28411d81250202 0x406004800b1282 0x40436f83fb1269 0x28401d810301aa) (w 0x2bc004800b1282 0x5f413786ad0d72 0x3e4040825504b6 0x4f424740818d9a))) (q (q (w 0x1bd430c844b08a6 0x204057805b0076 0xec21a40818156 0x2ae01d894a8143) (w 0x250401d894b0101 0x20605780090016 0x204366824b0195 0x92c03e40818142)) (q (w 0x259c011407d8016 0xec04082c08143 0x1b3406a8052815f 0x16c3c280c10156) (w 0x1a2421d86ac80a7 0x1b0c4098021052a 0x2ae1bc82c905ce 0xc1a065c02b1555)))) (q (q (q (w 0xdc0bd817d09d6 0x178c09180a90156 0x2bc0658ad70d12 0xedc36683790d42) (w 0xec386856f00a6 0x270c555403780b6 0xedc36680a9015e 0x16c386856f00a6)) (q (w 0x6040e582c68157 0xde01d80370156 0x1b3401b807d0b31 0x16c01d8053076e) (w 0x2b436640378102 0x48c01c84ea80a7 0xe601580d90d42 0xc9c091806507fd))) (q (q (w 0x1d1c1d986a10072 0x178c02880b70162 0x14c356802b01b2 0xdc02d803b01fa) (w 0x20450440398102 0x226c22540538072 0x1a24512869b068e 0x1f6356870d0ade)) (q (w 0x1f403380b700a1 0x1ae402d803b00a6 0xe41db8081006e 0x1b340298598806f) (w 0xde02d8037090e 0x123a01cc9790db1 0x8dc2ac403b8e16 0xb441e786b880a3))))) (q (q (q (q (w 0xac36180090592 0xdbc251838880a7 0x364127829480b7 0x1b7c02984d080cf) (w 0xac2029c02b0d86 0x18841e285710482 0x11641af825f0fe2 0x1ae40e286df00a6)) (q (w 0xdc369809300a2 0x103c152824f04fa 0xa5a028c01f05f2 0x1b7c0e280a900b6) (w 0x1f34372861906be 0x1a2402886cd027a 0xdc369824f00ce 0x14e55f86cc80a3))) (q (q (w 0x101a033c0510555 0xddc2fe407d81b6 0x57444b815b0b22 0x1b7c20b841908b2) (w 0x29c06d81c50d12 0x24c20784070182 0xa9400f83e10da6 0x1b0a040c03700ce)) (q (w 0xe8416482fb0d96 0x123c1af84530dbe 0xf94372869b0c32 0x1f2049c0c702ba) (w 0x2040498689084a 0x1ab4033801f054a 0x14601b86d300a2 0x19e13a88ff0229)))) (q (q (q (w 0xe8413a89fd12b1 0x1b7c03383a300ce 0x7bc09c4067885a 0x43416082c700da) (w 0x564361804f075e 0x14b4356802b15aa 0x10b415686cd0ff6 0x19c1af861b08b2)) (q (w 0xc340f3852e809f 0x14d203ec3e1013a 0x15042888559093e 0x1012040c01f0592) (w 0x127c162853304a2 0x7c01585590956 0x7fc1ac82dc813b 0x13441e7801f085a))) (q (q (w 0x20404e86c300fa 0x10b4014823d0db2 0x1b6203ec4590a7a 0x2061aa835905de) (w 0x1f0c34d81690d85 0x67c31385df05b6 0x72426381810932 0x18a436c82c30372)) (q (w 0x2740e98202813b 0x136404085730cee 0x13bc264409d88b2 0x2a61aa83590db2) (w 0xb243f6810d0139 0x8ac288853f14de 0x340548651074e 0x1f41a6803d0052))))))) (q (q (q (q (q (q (w 0x177422c842d0ff6 0x186430586210dfe 0x19c1af861b0e96 0x52c366403d809e) (w 0x1ab427987fb0a5a 0xf6033803d042a 0x137418d8441062d 0x19dc40b86d4809f)) (q (w 0x10b4385804f02d6 0x19e01e840f0666 0x1f619988e1051d 0x1f404ec40f0079) (w 0x103c199804e80fb 0x26cc033816c809f 0xf4207804f0666 0x7c4c2406780fa))) (q (q (w 0xad403387fd027a 0x60426a87571262 0xc4c29b853b0366 0xf42078333009e) (w 0x6da027c02b00fa 0x7c20286f11182 0x11c467877480cf 0x30439f806707ba)) (q (w 0x101420388090652 0x1a4c2c84067803e 0x233c36c816106b2 0x1f61d383e30182) (w 0xc3c248858d0179 0x175c30d86130fb2 0x63c1d784370d36 0xe041ee82c9021a)))) (q (q (q (w 0x2ec36f845900fa 0x13c20786c315aa 0x70203ec3a7027a 0xc441c881df028e) (w 0x17742fb862d061a 0x184c307860b0932 0x17a421985ad0c4a 0x1b641b88359050e)) (q (w 0xca41988345064e 0x106420b840f0816 0x39c22c82a3003e 0xa941d3800d007e) (w 0x2ec36f86ad051a 0x1a2409e807d081e 0xa4156804f0d86 0x54a03ec42d027a))) (q (q (w 0xf8c06080e50e5a 0x129415a84048153 0x2ae00f853b0a6e 0xf9436983650c3d) (w 0x304207841f07ee 0x1444158816815b 0x3412380a5006e 0x20540558524814b)) (q (w 0x1a6c05685590666 0xac00580e700b2 0xe3a005c01f014a 0x13c369405980be) (w 0x9e4005c00b00b2 0x21fc17b86de809f 0x3040ae86e50c32 0x4cc0ea840f009e))))) (q (q (q (q (w 0x2c00480070d36 0x4ac0144007821a 0x2a003c00b000e 0x37c075404f8052) (w 0x8341c787cb014b 0x2c0048007009e 0x292003c01f0056 0x7c1c787cb01ca)) (q (w 0x123a004c037041a 0x160c30c80f3026e 0x1b2c46e85930dca 0xa6a005c2a3018e) (w 0x1a22027cad501ca 0x4ac34d800b0616 0x1c3618009021a 0x13c35681d5081e))) (q (q (w 0x2600f820d0f5e 0x107c1ec8329008d 0xe2c1aa83dd01ce 0x3422887cb0182) (w 0x7c004805f00b2 0x174a004c037041a 0xd6405d86df08b2 0x1b4c00f83450db2)) (q (w 0x24369809d0012 0x2400381fe8017 0x13640408432803f 0xe74303826d0786) (w 0x1d2c30c83fd0922 0x5842c886e50ed2 0x116406083e101da 0x19c40b8050808f)))) (q (q (q (w 0x1b7c023807d01ce 0x7c014803d0176 0x2600486d30016 0x864153859f0b45) (w 0x1e1439780a9034a 0x54c35086890592 0x9f410a80e501c2 0x1b0c00580c10012)) (q (w 0xfb2003c3e1000e 0xac1ab4009890e 0x124422b82868017 0x744107401f8926) (w 0x9ec14280d909aa 0x65c19688e5129a 0x8424385571372 0xf613280208053))) (q (q (w 0x23e2023c12911d9 0x104158404f86ba 0xd40064041855e 0x5940828109016e) (w 0x166243898880a3 0x17e402827f1089 0x19e369852b0f8d 0x11ec0e3407d8d72)) (q (w 0xce2040c2fd120e 0x65c518409d8492 0x3140618172814b 0x1c342b781f10f0a) (w 0x1ae0358a308153 0xe6c1c983750cb1 0x156a055c70d0bf2 0x2a413340ad8232)))))) (q (q (q (q (q (w 0x22fc21f809c8153 0x27624381f50aae 0x602057c271019d 0x1b7c04e80af0102) (w 0xd7c22984870076 0xf7c2f8403b891e 0x3c0b08779018a 0xf8408f87110846)) (q (w 0x2a40f8802b032a 0x17d40af8081890e 0xec31086190dfe 0x3c01c403b873a) (w 0x121c08f87110846 0x17d401581950fca 0x2a401d84930c32 0xe621186a0801f))) (q (q (w 0x1bfc0778715043a 0x15a01dc02b032a 0x15ec03f807b043e 0x57c1978595005e) (w 0x1d4c21885790bce 0xff4248801f06b6 0x17ec3108353072a 0xe7c01d839f0b8e)) (q (w 0x2a4015819507c2 0x7e0078419082e 0xcbc3b8811d0159 0xbe20c81ab0bce) (w 0x272428b823b09fd 0x82420186a1054e 0x245439c81c28077 0x9ec35082190416)))) (q (q (q (w 0x10c424b803b042e 0xe4c4bc8019085e 0x15b42fb85d5072a 0x16442ca86e50c76) (w 0xbc00080c502c2 0x7d4054802b032a 0x17a422c83e1090e 0x18f40d585ab0bbe)) (q (w 0x105c20c8457063e 0x1bfc0404019801e 0x57c30c85f50c42 0x188437f800f0832) (w 0x57200cc0190922 0x90a017c1f107be 0x138c26981b90396 0x1b7c40a89050302))) (q (q (w 0x13f41aa81e90db2 0x10dc4cb843909ee 0x164439d87690e96 0xa1c2078557005e) (w 0x106400c848b0736 0x7d4054800f082e 0x82c111402f890e 0x5d415381c30622)) (q (w 0x7942a1403b82ee 0x9a43e181790e5e 0x16443a586e50baa 0xc4078405782c2) (w 0x9a405a80570552 0x160c2c8874b0afe 0x58437285d50b26 0xe5c1ac803a8063))))) (q (q (q (q (w 0x9ac07880130022 0xc4418681e105be 0x85c48a86e08023 0x77c10380388027) (w 0xaa40bc8013061e 0x17540188011054e 0x1b942c1856d0bee 0x15940b085930b2a)) (q (w 0x47408c811307be 0x65400f802f023e 0x17a424580a90056 0x16f42d68419082e) (w 0x641cd82870ba2 0x30c2b1400f801e 0x14ac00786ac8023 0x1b4c24381f50152))) (q (q (w 0x1b4035400f890e 0x121c0fa8197129a 0x4e00786890042 0x159200cc7790da5) (w 0x34406685eb0086 0xf1c3c280ab0726 0x196437c870d0bf2 0x7c19f8394803f)) (q (w 0x57c38685f90df2 0x57a00fc70d0ade 0x4c00f86a9040a 0x1c342fc856f090e) (w 0x121c0fa86bd0cb2 0x4c356401f8026 0xc6499869a805f 0x1dc3c280c100a1)))) (q (q (q (w 0xc4030810d0e22 0x1a240108425153e 0x15bc00f800f0026 0x7d4017852b0e1a) (w 0x3e24386d3090e 0xeea009c19b12a1 0xd94476401f81ee 0xc60078526805f)) (q (w 0x122201cc00f0279 0x3c196403b801e 0x18600786cc8087 0x622035c12f0981) (w 0x159c04b407785a2 0x86c2ea86190e72 0x2b5c39786e50432 0x2ca03dc2d10192))) (q (q (w 0x2adc030407f801e 0xd3c047407f80fe 0xb2c45689b5087a 0x20600781810666) (w 0x10c04083a500d1 0x20f2040c00f04ea 0x60411383a9041e 0x1ee03d86b8811f)) (q (w 0x29c07481ed0111 0x155c4a6827b1392 0x1ec3504089801e 0x1b7c03080390112) (w 0x2040ca8043011e 0x23a01cc03b00fe 0x32021c00f065a 0x25a4096812f06e6)))))))) (q (q (q (q (q (q (w 0xec01c8ad50086 0x201c030403980fe 0xe60308ab70072 0x14b4021c02b0d59) (w 0x1e1401c800f0d9a 0xe4015800f0cfe 0x1fec34640398d12 0x15bc01e803880c3)) (q (w 0xf600780b30e1a 0x1d8400780750d99 0xf601e800f0d9a 0x1a8203ac0370019) (w 0xa4a03fc5e30246 0x20601e8197041e 0x2afa044ca9f0d8d 0x8404086ad12ce))) (q (q (w 0x23e01c800f0d9a 0x3c04ecac30d99 0x8a413d80a78d5a 0xcc010808f0302) (w 0x682047c03b0072 0x63411680830332 0xf4007855702f6 0xcc04780390042)) (q (w 0x9da019c03b0072 0x1941ff8157088a 0x229444d808902ca 0x3c199840f0852) (w 0x20401980b90076 0x20601e80390042 0x93439b804d089d 0xa1444d824f001a)))) (q (q (q (w 0x239454681b10052 0xe4010803d001e 0x60401980a70076 0xfcc35640298102) (w 0x1d3c40a8329081e 0xe40108029065a 0xf8a014c00f0d9a 0xd2c4b2800d01b2)) (q (w 0xe4010803d15aa 0x3c33880218076 0x1b343b080290f0a 0x3e014800f0042) (w 0x1b32010c21900e5 0x1242014c0d5068a 0x25a019c39b08ce 0xa9c2b38039850e))) (q (q (w 0x24542d9403b8066 0xf615482a7030e 0x1874019818b012d 0x16a401e88a70bb6) (w 0x3141ef855f0ac6 0x103c129403d85a2 0x1c3437c86ff0bf2 0x23b2026c00f0bc6)) (q (w 0x2060078989063a 0x4a4225802f0885 0xec4534083801e 0x25a044c5d50c32) (w 0x29e332808f8a46 0x15a026c39f0099 0x104424585230bd2 0x17c311405787d6))))) (q (q (q (q (w 0x1bd42ea8111059e 0x298c229812680bf 0xdc34d89670dde 0x3c4d540a9801e) (w 0x2be0688160815b 0x21444582d10041 0x862f186b90dbe 0x57a008c0c50021)) (q (w 0x3c40940b1824e 0x2d638887e48167 0xfd2052c9050149 0x1bca05bc2c910c6) (w 0x69427e874108aa 0x2dc186830f0562 0x1b9439d85d50e72 0x1c540ed84e30b22))) (q (q (w 0x604344839b073a 0x2e636987110d72 0x12fc25e87110b2e 0x1cec27e841a817b) (w 0x1c541ac85910c1a 0x165c062c6b90db2 0x29435080bd0e22 0x1f435689050062)) (q (w 0x14a407f40318da6 0x1f603e86ac814b 0x29636680a50da5 0xae42a640318062) (w 0x31437284e10c32 0x1c44193859702be 0x14c420784bd0da6 0xc405686a1083a)))) (q (q (q (w 0x2e40624031814a 0xc429d40b98da6 0x3263da82b0817b 0x25f405b873b04b2) (w 0x1c5438b84e10b22 0x1ae419380b9018a 0x1b4c456827d0e22 0x2b435087110b2e)) (q (w 0x1094210841d0062 0xc6052807d017a 0xe54194885505c9 0x1ae438a85950bee) (w 0x2d203ec6d3001e 0x1b3203ec07d081e 0xc6018807d159e 0x1b7c35c82d10471))) (q (q (w 0x1b62018c0310da6 0x1a8445180030576 0x9f400e89ab0176 0xc0c0c04003801e) (w 0x114c385806907d2 0x1ae400186cd0e0a 0x24c34440038da6 0x14c05d840f084a)) (q (w 0x1ab436986b9023e 0xf2436f40038006 0xc400186d30d72 0xc60cd80d68007) (w 0x24a2029c92b0469 0x20c02e807d82de 0x26ac0098053001a 0x24e00780370e92)))))) (q (q (q (q (q (w 0x20c02e821700f9 0xa6406088410b82 0x2a7c0428093094e 0x26ac35082630732) (w 0x1d24330824905e6 0x21a02ec00f097a 0x259c0b78049008a 0x341b28083089a)) (q (w 0x14c022c00f010a 0xbcc4d586a10026 0xc1db87490cc2 0xc645184053801e) (w 0x14c253829907ee 0x98c25e805d028a 0x3c05982490006 0x176007855880a7))) (q (q (w 0x1f64b380b10d35 0x6a043c45308ee 0x139c2a982ff02de 0x14ea00dc6610602) (w 0x6c0c040938842 0x5c200dc399153e 0x1ecc4b3804501ca 0x604273855305fe)) (q (w 0x22b417986a1010a 0x26ac04987490cc2 0x6c0a283b7001e 0x14c45680930e92) (w 0x98c059824905e6 0x3c35c80031356 0x114c44d80a08037 0x259c2a78022808b)))) (q (q (q (w 0x164439d80c88047 0x204420810d02be 0x130c02280230106 0x128c36f82d1097a) (w 0x173c426844c808b 0x114009800d06d2 0x4e00784ef006e 0xd0a022c0ad0d41)) (q (w 0x58429c86e50a22 0x226c210889d0182 0xcec00784c308a6 0x1a240118059008e) (w 0x1b7c00683690e52 0x3c01884c3006e 0xc00d86b90026 0x114c44d807c8027))) (q (q (w 0x1d442088e28047 0xf6061803c8063 0x8c04f80830061 0xc35c801b097a) (w 0x5843728088808f 0x1bec01e821b0432 0xc434482d1007e 0x1ca413e80850dbe)) (q (w 0x11c12482330d42 0x1ae4001801b0026 0x2534028807e8027 0xd8c1b480c1114a) (w 0x3f44b380250f0a 0x14a42cb810d006e 0x4c001800f0d9a 0x11dc1b286608037))))) (q (q (w 0x259c01283bf151a 0x1b34294803701fa 0x14a42cb800f021a 0x243c04740258d9a) (w 0x1b7c3c2803301a6 0x165c37a8619004a 0x4c00d86cd0a52 0x2a2009c6b90006)) (q (w 0x1ba00dc20d035a 0x1d2012c3210646 0x83443a801b0cf2 0x15200dc00f068a) (w 0x4d443d83270522 0xda40a4800d0336 0xed41d4802706c6 0x9e277823d05e6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,119859653853249),(2,27202970889757340920266758),(3,14429937778),(4,986407080079573106),(5,7121285479051029528691),(7,223),(8,222652782534666),(9,864793395318382657),(10,227076599054383),(12,183634147098694),(13,66196621561622786078154811),(14,121510666362994),(15,104581381537565556238598160),(16,623992508822999397208387141679),(17,8154447278861661511739),(18,120410953293938),(19,129207314604146),(20,129200267124759),(21,1581239),(22,102816619585687),(23,67103463585864089290883211),(25,23623344205),(27,1794195),(28,1837662170402881561),(29,106390084104871109575639065),(32,1414163272303001611),(33,1581110),(34,46),(37,1071953480082833547),(38,14429372433),(39,1630361895557357579),(43,2535595857087618308226513092747304),(45,139100167659634),(46,238),(47,531460494117494813),(48,9297843625170267996184),(51,119854485430327),(52,139102986281074),(53,9335038892432046751883),(54,12550856870),(56,119860928594035),(57,1072090530805345312993221902378),(58,14697971846),(59,4612217478921505398809),(61,56219662694463284338614297),(65,8117553798961519894667),(66,128655343083563),(67,9335047917223688020027),(69,1558304301049856059),(73,15571017929),(75,224323995410520),(76,8191322759208849825927),(77,6368958884011645846577117779017768),(78,1753143),(79,1135009371148263483),(83,12987795926110268129290),(85,966733),(86,175),(87,19193585671),(89,235),(93,16980312178),(95,1103506163989913714),(122,106114483200145),(125,65590719657141344337510539),(126,14362542198),(131,534850550383464911527149207686),(133,702630265306365974),(135,14564384792),(138,139100906021032),(152,67103500542403732950974602),(160,15090877872899011051560),(166,292764215570391063),(167,968389382297419890),(191,139103925928117),(206,517946946456313882),(209,238048629882927),(211,531474789714812951),(212,1135035763588489303),(214,995415928601813106),(215,8338914727845095194738),(218,9335106464020656914632),(222,139104261390450),(230,237518134632528),(234,986407080079450226),(235,102265051545688),(236,118210050842771),(251,4353818951649029406730),(254,94905067430580550491234330),(262,120410953375858),(281,127558516924591),(286,15772442738),(292,15705333875),(294,124808731189362),(314,16980549746),(321,139102919516274),(323,224306345377817),(358,531460494117494832),(370,67103426741923787801411699),(377,15168102569),(378,986407080079966322),(389,986406526162886770),(409,14496997490),(418,15772344434),(451,16912818291),(452,16980443250),(454,1139540462795292786),(464,139102986403954),(469,8338910223695174844530),(479,579423041849184339849221587059),(480,1103501769634365555),(485,8634076146574324047986),(486,1139531664017686696),(489,851280397144834163),(490,981884784526180375),(494,842273747041992818),(497,102816619348082),(500,1139531664151781490),(525,11585037213481465954351),(557,8634076146022420430995),(572,139103053611165),(608,9334894775043940892811),(610,190222692999197),(650,105562780344367),(675,968376736504135827),(679,16912711773),(691,224853617901608),(694,3481903),(695,3514655),(696,3547451),(704,1441290429693173816),(707,3318043),(715,966682),(716,12214779991),(723,3186983),(727,8080516178031825715357),(731,3547439),(736,26391433527318),(740,8377184878184582828580199610146858),(741,4353913519544891490351),(750,3547457),(753,3539062),(762,3383631),(764,3514703),(772,7181393949),(776,3514715),(793,1818670),(801,1053958323832209555),(816,1139539363350806728),(818,224869321728010),(824,14362787959),(828,8634076146574324023435),(855,954879131560116373),(862,12214788211),(869,292766964819116057),(882,3383583),(890,3383414),(893,292766964349526058),(895,3547423),(900,1753270),(902,3506294),(903,25841342136342),(908,1360145915297792047),(916,15571017881),(919,35738154827798),(920,4612208486566060326968),(921,414379548592275504),(925,3416379),(926,2580767),(932,139103053766856),(934,16376324249),(955,127556637876399),(962,966678),(964,102816619372691),(970,1918659564040838266886),(971,1360145915297783846),(993,1842040971433844776),(997,999919527894032538),(1003,8634076146574324023500),(1004,1441220604597829661),(1022,106115422724249),(1034,1769641),(1035,14631010331),(1063,4612217478921505357866),(1067,213858971246598),(1088,999917878961684615),(1093,563014828969910320),(1096,999920078253408331),(1102,122060220735638),(1105,14564384972),(1107,1441220604597854264),(1121,1139531665762648237),(1138,12282175623),(1143,19193847863),(1151,1999017),(1159,224854087524358),(1160,1747432393037717551),(1161,222657211752454),(1162,1819489987075645487),(1181,64874407649322),(1228,8191345281055680061597),(1237,1818799),(1243,27716902999),(1252,12282380463),(1258,118209782366361),(1302,222659493994568),(1303,224308761436232),(1319,213858702778378),(1335,1711436585662898236),(1337,139104597057725),(1360,117659959230582),(1366,292766964282376209),(1386,102816619585650)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2559923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x75c14b804901f5 0xfa402d844d0262 0x60411a83cd0706 0xf2c03486610856) (w 0x23fc013838d0e92 0x2b405d840f04ea 0x12f41c44031801e 0x4a401740318062)) (q (w 0x23401a8079001e 0x1ec34481650122 0x7341cc839d00ae 0x86403280730c42) (w 0x1bec33b82170436 0x27c01082d1155a 0xdc435086df010a 0x2b401183cb064e))) (q (q (w 0xc401386cd04fa 0xc35c80130036 0xfac3974023801e 0x12c10b87331116) (w 0x114c36f807505a2 0xbe0cb84f30d9a 0xbc3eb824d1391 0xc841198777066a)) (q (w 0x123a017c00f097a 0x18840e6803300ae 0x1bec10d821900e6 0x1b7c042802105a2) (w 0x199439e809a8043 0x18c42ea804f061a 0x86424c80730b92 0x28b437d86250436)))) (q (q (q (w 0x1b7c0428a2f05a2 0x3c01084530db2 0x8c19d802f0d42 0x1b3413e80270062) (w 0xc35c80130036 0x21c44881f68027 0x165c086811b022e 0x1af4356800f07c2)) (q (w 0x6e00180130d72 0x6c36685290b31 0x4c356401b8026 0x77408b87948043) (w 0x67402082a1053a 0xb3416888a7109e 0x15c437a85d50dbe 0x1c342b780af0bc6))) (q (q (w 0x8435c823f0a56 0xa04085401b8036 0x114c0d685110e62 0x3425086790a72) (w 0x240ea82f50182 0xb4401b823d041a 0x8600782830dbe 0x1a243e5810d0d95)) (q (w 0xb4401084251146 0x3c141820d0dbe 0x1a24185800c8043 0x1a6c03b81ad0106) (w 0x17c01280370dbe 0x6bc35c82830042 0x6c00980030d5a 0x1b4a001c0130e12))))) (q (q (q (q (w 0x1b643cb82890836 0x16442ca873b0ada 0x3c4d586a102c2 0x29cc1d04013868a) (w 0x17e400c401b84ea 0xca431987970b6a 0x3c36c80c10816 0xa4063828b021e)) (q (w 0x128405f40138026 0x14ec083874d01ea 0xf540c0804d003e 0x220420583a70116) (w 0xac1998815080e 0x30444e870d0c22 0x1841ea401f801e 0x1b6400f840f084a))) (q (q (w 0x4c3c28029018e 0xac00e801b0d72 0x19c009c043013a 0x41c05180708037) (w 0x227440a84071102 0x69c3668681081e 0x1e1406080d5018e 0x4c295801b0d6a)) (q (w 0x892009c043001e 0x1e5c38c818503c2 0x16e40fb83610b96 0x243c42b811b0be6) (w 0x224200dc5970156 0xca419883970e92 0x6c350401d801e 0x10b4184823f015a)))) (q (q (q (w 0x15bc05785e30b6e 0x14ac366804d0e1a 0x4c06a80cd0d72 0x2200dc52b0f0a) (w 0x35406386cd021e 0x2600d80130182 0x1ae404281fd0f2d 0x8f43e586d9021a)) (q (w 0x8340d78025029e 0x1654366873b0ada 0x1e140b0852d0b22 0x26ac350802b0012) (w 0x10c007801b0026 0x4e007840a8013 0x101200dc00f0819 0x3c4cc401f801e))) (q (q (w 0x8e00783be8043 0x262012c00f08b5 0x3c1724027801e 0x3e007889c8053) (w 0x92017c2010c85 0xc8c0da40258402 0xd600486c28063 0xe01a80090005)) (q (w 0x24a004c3250061 0xcc01c4031897a 0xde1568002806b 0xa01cc2e10005) (w 0x4bc001403d85d2 0x10e15f80028083 0xa023c2c30005 0xdc09040498582)))))) (q (q (q (q (q (w 0x13656a80028097 0xa027c2e30005 0x1e24001405185da 0xbe017800280a7) (w 0xa005c00b0005 0x1ff400140218042 0x1601b800480ab 0xa01bc4c10005)) (q (w 0x151c001405783b2 0x16e1ee800280b3 0xa02fc5af0005 0x1b40014025804a) (w 0xb6016800280c3 0xa032c3e30005 0x1c0014067822a 0xe0358002800f))) (q (q (w 0xf601e80510301 0xc52028c3d30629 0x7400c40398072 0x1094009401d8652) (w 0x1c342fc8689003a 0x57c08680c70182 0x35436685e30dfe 0x82200ec52b0f0a)) (q (w 0x743564069829a 0x129402e401d8166 0x1a34212853b0026 0x244414e87d880d7) (w 0xd741ac8a4f000a 0x10940098329072e 0x30403486d90d12 0x1606880c7019a)))) (q (q (q (w 0x1440c0804f0091 0x6e449d82170072 0x1a22005c0250016 0xe1c005881700aa) (w 0x17742fc80050d86 0x1b34035815f021a 0x31c386856f11de 0x178c2db87850182)) (q (w 0x11400e852b0166 0x64403040058d5a 0x7646180268017 0xa41e083d10aa1) (w 0x12c400d401f803e 0x6e071802f00b2 0x243a4801d00e9 0x19c0bf81810006))) (q (q (w 0x11e446188a28007 0x1314194869b003e 0x1b642fd86130032 0x7cc02340098da6) (w 0x57c23c810d0aa6 0x2430486ff0d36 0x6c01880030da6 0x19c0bf81810db2)) (q (w 0x924022805d05e6 0x14c01b800c8007 0x165c07e810d11ca 0xbcc00186cd0a52) (w 0xe0598249000a 0x4c39484a900c1 0x25c143840f0d12 0x55447286ae8013))))) (q (q (q (q (w 0xf403183ad00ea 0x114c2a780210106 0x96c28981810a82 0x43400780090ace) (w 0x1b940b0815f0182 0x1454005830d0baa 0xac361821b0432 0x18840198657008a)) (q (w 0x384344400f8dbe 0xcc04b82870012 0x144c53786d28013 0x243e18567001e) (w 0x86436f86210cae 0x11401586c30436 0x40c3820a801f 0x10b402f804b0372))) (q (q (w 0x5c489400184fa 0x17d400086d30032 0x242c385a70c32 0x1f0c04a89151222) (w 0x16040b0815f05aa 0x16dc37f87d9061a 0x2c36f800f0bba 0x11401586c30436)) (q (w 0x38425480128003 0x582005c4250e52 0x245431086ff0022 0x2c34482a70076) (w 0x15c0cd800d007e 0x86410d800100c2 0xac36186df008a 0x18400586888003)))) (q (q (q (w 0xc3c18887c30552 0x188400480150baa 0x1b7c02280010346 0x29a000c02b0d86) (w 0x15bc0868023007e 0x2ac2cb8619004a 0x14a44db81a90e1a 0xc00086df0d9a)) (q (w 0x60598045000a 0x170416481b90085 0xe060802d0e5e 0x86410d803b0281) (w 0x162ea8619006a 0x40b080c100c9 0x1e00080068013 0x1c338400b9542))) (q (q (w 0x6f402e400b8016 0x3e000800b009a 0x1a24002800300c9 0x1b94361800f0dbe) (w 0x11400580010012 0xc015800a8007 0x1ab4003809c8007 0x6e4020805a800b)) (q (w 0x3740c1870f001a 0xc14a80610182 0x940008045009a 0x12b402e4007808a) (w 0x1844ea80d90756 0x1c0268003052a 0x5980050002 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h56 h61 h64 h79 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s2559923 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1129,Z2209,Z3716⟩,⟨Z388,Z1345,(R Z2378 u112 112),Z3924⟩,⟨(R Z612 u92 92),Z1547,Z2946,(R Z612 u92 92)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),Z3424,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R u124 Z2257 124),Z3764⟩,⟨(R u65 Z440 65),Z1399,(R u115 Z2623 115),(R (R Z4030 u56 56) u120 120)⟩,⟨Z643,(R u98 Z1735 98),(R u124 Z3003 124),Z643⟩,⟨(R u18 Z971 18),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3493,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1259 u17 17),Z2311,Z3849⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),(R u124 Z2693 124),Z4074⟩,⟨Z703,(R u34 Z1810 34),(R (R Z3200 u61 61) u64 64),Z703⟩,⟨(R Z1044 u17 17),(R Z2115 u97 97),Z3561,(R Z1044 u17 17)⟩⟩,⟨⟨Z282,(R u18 Z1296 18),Z2339,Z3884⟩,⟨Z548,Z1527,Z2787,Z4166⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R Z1877 u33 33),Z3321,(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),Z2170,Z3632,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2220 u123 123),Z3729⟩,⟨Z401,Z1356,(R (R (R Z2430 u79 79) u103 103) u112 112),(R (R Z3936 u56 56) u120 120)⟩,⟨(R Z616 u92 92),Z1606,(R (R Z2959 u123 123) u125 125),(R Z616 u92 92)⟩,⟨Z948,(R u98 Z1948 98),Z3451,Z948⟩⟩,⟨⟨(R u65 Z128 65),Z1211,(R u124 Z2269 124),Z3801⟩,⟨(R u65 Z447 65),Z1411,(R u115 Z2630 115),Z4040⟩,⟨Z653,Z1746,(R u63 Z3030 63),Z653⟩,⟨(R u18 Z984 18),Z2076,Z3500,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R Z2323 u125 125),Z3861⟩,⟨(R u15 Z519 15),Z1500,Z2736,Z4114⟩,⟨Z713,(R u98 Z1836 98),Z3222,Z713⟩,⟨Z1057,(R u34 Z2131 34),Z3589,Z1057⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R u48 Z2344 48),Z3896⟩,⟨(R Z560 u79 79),Z1532,(R (R Z2801 u114 114) u120 120),(R Z560 u79 79)⟩,⟨Z817,Z1898,Z3331,Z817⟩,⟨(R u18 Z1094 18),Z2179,Z3639,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1179 u95 95),(R u48 Z2224 48),Z3739⟩,⟨Z405,Z1381,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3945⟩,⟨(R u15 Z621 15),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2965,(R u15 Z621 15)⟩,⟨(R u115 Z952 115),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3462,(R u115 Z952 115)⟩⟩,⟨⟨Z149,Z1222,Z2285,Z3809⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),(R u115 Z2639 115),Z4049⟩,⟨(R Z665 u79 79),(R u115 Z1780 115),(R u124 Z3111 124),(R Z665 u79 79)⟩,⟨(R u82 Z1008 82),Z2096,Z3538,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1280,(R Z2328 u125 125),Z3874⟩,⟨(R u15 Z529 15),Z1504,(R Z2748 u125 125),Z4128⟩,⟨Z720,(R u98 Z1840 98),(R (R Z3226 u125 125) u128 128),Z720⟩,⟨Z1065,(R u98 Z2148 98),Z3604,Z1065⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1322 82),Z2362,Z3907⟩,⟨(R Z586 u16 16),Z1536,(R u127 Z2847 127),(R Z586 u16 16)⟩,⟨(R (R Z827 u79 79) u112 112),Z1905,Z3339,(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1108 82),(R Z2193 u47 47),Z3651,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1184,(R u48 Z2241 48),Z3758⟩,⟨(R u1 Z421 1),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3956⟩,⟨(R u15 Z631 15),(R (R Z1656 u95 95) u128 128),(R u124 Z2992 124),(R u15 Z631 15)⟩,⟨(R u115 Z962 115),Z2011,Z3467,(R u115 Z962 115)⟩⟩,⟨⟨Z185,(R Z1234 u120 120),(R (R Z2300 u47 47) u61 61),Z3830⟩,⟨Z497,Z1479,(R (R u115 Z2645 115) u123 123),(R (R Z4061 u56 56) u120 120)⟩,⟨(R Z694 u16 16),(R (R Z1794 u97 97) u103 103),(R u124 (R (R Z3121 u92 92) u123 123) 124),(R Z694 u16 16)⟩,⟨Z1023,Z2106,Z3545,Z1023⟩⟩,⟨⟨Z275,(R Z1286 u81 81),(R u48 Z2332 48),Z3880⟩,⟨Z541,Z1516,Z2753,(R (R Z4158 u56 56) u120 120)⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u39 Z1866 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31)⟩,⟨(R Z1074 u81 81),(R u98 Z2158 98),Z3617,(R Z1074 u81 81)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u82 Z1334 82),Z2374,Z3915⟩,⟨Z598,Z1541,Z2916,Z598⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1918 34),Z3380,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),Z2201,Z3686,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1130,Z2214,Z3719⟩,⟨Z391,Z1349,(R Z2379 u112 112),Z3929⟩,⟨Z613,Z1548,Z2947,Z613⟩,⟨Z917,(R u98 Z1937 98),Z3434,Z917⟩⟩,⟨⟨(R u65 Z125 65),(R Z1205 u56 56),Z2258,Z3765⟩,⟨(R u65 Z441 65),Z1400,(R u115 Z2624 115),Z4034⟩,⟨Z650,(R u98 Z1736 98),(R u124 Z3004 124),Z650⟩,⟨(R u18 Z972 18),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3495,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1262,Z2313,Z3850⟩,⟨(R u15 Z513 15),(R (R Z1497 u95 95) u125 125),Z2700,(R (R Z4075 u56 56) u120 120)⟩,⟨Z707,(R u34 Z1814 34),(R (R Z3201 u61 61) u64 64),Z707⟩,⟨(R Z1048 u17 17),(R u34 Z2119 34),Z3575,(R Z1048 u17 17)⟩⟩,⟨⟨Z287,(R u18 Z1297 18),(R u48 Z2341 48),Z3885⟩,⟨Z554,Z1528,Z2788,Z554⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),Z1886,Z3325,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R u18 Z1088 18),Z2173,Z3633,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2221 u123 123),Z3733⟩,⟨Z402,Z1361,(R u48 Z2446 48),Z3937⟩,⟨(R Z617 u92 92),Z1617,(R (R Z2960 u123 123) u125 125),(R Z617 u92 92)⟩,⟨Z949,(R u98 Z1949 98),Z3452,Z949⟩⟩,⟨⟨(R u65 Z129 65),Z1213,(R Z2271 u112 112),Z3803⟩,⟨(R u65 Z449 65),(R Z1418 u60 60),(R u115 Z2632 115),Z4045⟩,⟨Z654,(R u39 Z1751 39),(R u63 Z3031 63),Z654⟩,⟨(R u82 Z997 82),(R Z2088 u33 33),Z3517,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1273,(R Z2325 u125 125),Z3866⟩,⟨Z522,Z1501,Z2739,Z4119⟩,⟨Z717,(R u98 Z1837 98),Z3223,Z717⟩,⟨Z1058,(R u34 Z2132 34),Z3591,Z1058⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1305 18),(R u48 Z2345 48),Z3901⟩,⟨(R Z564 u79 79),Z1533,(R (R Z2802 u114 114) u120 120),(R Z564 u79 79)⟩,⟨Z820,(R (R Z1900 u97 97) u103 103),Z3333,Z820⟩,⟨(R u18 Z1095 18),Z2180,Z3641,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1180 u95 95),(R u48 Z2228 48),Z3741⟩,⟨Z406,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3946⟩,⟨(R u15 Z622 15),Z1646,Z2972,(R u15 Z622 15)⟩,⟨(R u115 Z953 115),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3463,(R u115 Z953 115)⟩⟩,⟨⟨(R Z165 u2 2),Z1225,(R (R Z2297 u47 47) u61 61),Z3813⟩,⟨Z459,(R (R Z1471 u31 31) u61 61),(R (R u115 Z2641 115) u123 123),Z4054⟩,⟨(R Z666 u79 79),Z1781,(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z666 u79 79)⟩,⟨(R u82 Z1009 82),Z2097,Z3540,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1282 u81 81),Z2329,Z3875⟩,⟨(R u15 Z530 15),Z1510,(R Z2750 u125 125),(R (R Z4129 u56 56) u120 120)⟩,⟨Z721,(R u98 Z1841 98),(R (R Z3227 u125 125) u128 128),Z721⟩,⟨Z1069,(R u98 Z2151 98),Z3613,Z1069⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u82 Z1323 82),Z2363,Z3908⟩,⟨(R Z588 u16 16),Z1538,(R u127 (R u115 Z2850 115) 127),(R Z588 u16 16)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1906 34),Z3341,(R (R Z828 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),(R Z2195 u47 47),Z3670,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1187,(R Z2247 u60 60),Z3759⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R u115 Z2525 115),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u15 Z632 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u124 Z2994 124),(R u15 Z632 15)⟩,⟨(R u115 Z963 115),(R u48 (R u39 Z2013 39) 48),Z3488,(R u115 Z963 115)⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R (R Z2302 u47 47) u61 61),Z3835⟩,⟨Z498,Z1490,(R (R u115 Z2646 115) u123 123),Z4064⟩,⟨(R Z695 u16 16),Z1799,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),(R Z695 u16 16)⟩,⟨Z1032,Z2109,Z3547,Z1032⟩⟩,⟨⟨Z276,Z1288,(R u48 Z2333 48),Z3881⟩,⟨Z542,Z1519,Z2761,Z4161⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u39 Z1867 39),Z3317,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨Z1076,(R u98 Z2160 98),Z3618,Z1076⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),(R Z1337 u92 92),Z2375,Z3917⟩,⟨Z600,Z1542,Z2922,Z600⟩,⟨(R u82 Z906 82),(R u34 Z1923 34),Z3395,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),Z2203,Z3688,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1151 u31 31) u55 55),(R Z2217 u123 123),Z3722⟩,⟨Z398,Z1350,(R Z2381 u112 112),Z3930⟩,⟨(R Z614 u92 92),Z1551,Z2948,(R Z614 u92 92)⟩,⟨Z922,(R u98 Z1938 98),Z3445,Z922⟩⟩,⟨⟨(R u65 Z126 65),(R Z1208 u56 56),(R u124 Z2259 124),Z3773⟩,⟨(R u65 Z443 65),Z1402,(R u115 Z2626 115),Z4035⟩,⟨Z651,(R u98 Z1739 98),(R u124 Z3007 124),Z651⟩,⟨(R u18 Z981 18),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3496,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1264,Z2315,Z3854⟩,⟨(R u15 Z517 15),(R Z1498 u125 125),(R (R Z2724 u55 55) u61 61),Z4076⟩,⟨Z709,(R u98 Z1827 98),Z3220,Z709⟩,⟨Z1051,(R u34 Z2125 34),Z3581,Z1051⟩⟩,⟨⟨Z288,(R u18 Z1299 18),(R u48 Z2342 48),Z3886⟩,⟨Z558,Z1529,Z2789,Z558⟩,⟨Z814,Z1887,Z3327,Z814⟩,⟨(R u18 Z1089 18),Z2174,Z3635,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1156,(R Z2222 u123 123),Z3735⟩,⟨Z403,(R Z1362 u31 31),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3939⟩,⟨Z618,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z618⟩,⟨(R u115 Z950 115),(R u98 Z1950 98),Z3458,(R u115 Z950 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1214,Z2276,Z3806⟩,⟨(R u65 Z450 65),Z1447,(R u115 Z2633 115),(R (R Z4046 u56 56) u120 120)⟩,⟨Z663,(R u39 Z1764 39),(R u63 Z3037 63),Z663⟩,⟨(R u82 Z999 82),Z2091,Z3525,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1274,(R Z2326 u125 125),Z3868⟩,⟨(R u15 Z524 15),Z1502,Z2745,(R (R Z4120 u56 56) u120 120)⟩,⟨Z718,(R u98 Z1838 98),(R (R Z3224 u125 125) u128 128),Z718⟩,⟨Z1063,(R u34 Z2137 34),Z3595,Z1063⟩⟩,⟨⟨Z329,(R u18 Z1306 18),Z2354,Z3902⟩,⟨Z565,Z1534,(R (R Z2805 u114 114) u120 120),Z565⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1901 u97 97) u103 103),Z3335,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1103 82),Z2186,Z3642,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1181 u95 95),(R u48 Z2230 48),Z3745⟩,⟨(R u1 Z417 1),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2488,Z3950⟩,⟨Z628,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2989 u50 50) u60 60),Z628⟩,⟨Z960,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3464,Z960⟩⟩,⟨⟨Z172,(R Z1230 u120 120),(R Z2298 u47 47),Z3816⟩,⟨(R Z484 u2 2),(R (R Z1473 u31 31) u61 61),(R (R u115 Z2642 115) u123 123),Z4055⟩,⟨Z671,(R u115 Z1782 115),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z671⟩,⟨(R u82 Z1012 82),Z2102,Z3542,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,(R Z1283 u81 81),(R u48 Z2330 48),Z3878⟩,⟨(R u15 Z531 15),Z1513,(R Z2751 u125 125),Z4130⟩,⟨Z722,Z1852,(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u61 61) 63) u64 64),Z722⟩,⟨(R Z1070 u81 81),(R u98 Z2154 98),Z3614,(R Z1070 u81 81)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u82 Z1331 82),Z2364,Z3913⟩,⟨Z595,Z1539,Z2912,Z595⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z3352,(R u18 Z891 18)⟩,⟨(R u82 Z1113 82),Z2197,Z3680,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1190,(R u124 Z2252 124),Z3762⟩,⟨(R u1 Z426 1),Z1395,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3958⟩,⟨(R u15 Z633 15),(R (R Z1658 u92 92) u128 128),(R u124 Z2995 124),(R u15 Z633 15)⟩,⟨(R Z964 u81 81),(R u48 (R u39 Z2016 39) 48),Z3489,(R Z964 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1236,Z2303,Z3847⟩,⟨(R Z509 u66 66),(R Z1494 u95 95),(R u124 (R u115 Z2681 115) 124),Z4068⟩,⟨Z698,(R u34 Z1800 34),Z3177,Z698⟩,⟨Z1038,(R Z2112 u97 97),Z3551,Z1038⟩⟩,⟨⟨Z277,(R u18 Z1290 18),Z2335,Z3882⟩,⟨Z546,Z1520,Z2762,(R (R Z4162 u56 56) u120 120)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1868 39),Z3318,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z3619,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1341,(R Z2376 u112 112),Z3918⟩,⟨Z604,Z1545,Z2928,Z604⟩,⟨(R u82 Z907 82),(R u34 Z1924 34),Z3399,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2205,Z3697,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2219 u123 123),Z3726⟩,⟨Z400,Z1351,(R u127 Z2420 127),Z3935⟩,⟨(R Z615 u92 92),Z1552,Z2958,(R Z615 u92 92)⟩,⟨(R (R Z941 u17 17) u51 51),(R u98 Z1942 98),Z3447,(R (R Z941 u17 17) u51 51)⟩⟩,⟨⟨(R u65 Z127 65),Z1210,(R u124 Z2265 124),Z3774⟩,⟨(R u65 Z446 65),Z1406,(R u115 Z2627 115),Z4039⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3016 u114 114),Z652⟩,⟨(R u18 Z982 18),Z2064,Z3498,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1265,Z2317,Z3855⟩,⟨(R u15 Z518 15),(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4078⟩,⟨Z711,(R u98 Z1828 98),Z3221,Z711⟩,⟨Z1053,(R u34 Z2128 34),Z3582,Z1053⟩⟩,⟨⟨Z289,(R u18 Z1302 18),(R u48 Z2343 48),Z3895⟩,⟨(R Z559 u79 79),Z1530,Z2799,(R Z559 u79 79)⟩,⟨Z815,Z1888,Z3328,Z815⟩,⟨(R u18 Z1093 18),Z2178,Z3637,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨Z88,(R Z1177 u95 95),Z2223,Z3738⟩,⟨Z404,(R Z1367 u31 31),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3944⟩,⟨(R u15 Z620 15),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2964 u123 123) u125 125),(R u15 Z620 15)⟩,⟨Z951,Z1955,Z3460,Z951⟩⟩,⟨⟨Z146,Z1216,Z2281,Z3808⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),(R u115 Z2636 115),Z4047⟩,⟨Z664,(R (R Z1770 u33 33) u51 51),(R (R Z3042 u51 51) u60 60),Z664⟩,⟨(R u82 Z1000 82),Z2093,Z3536,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1277,(R Z2327 u125 125),Z3873⟩,⟨(R u15 Z525 15),Z1503,(R Z2747 u125 125),Z4123⟩,⟨Z719,(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),Z719⟩,⟨Z1064,(R u98 Z2145 98),Z3596,Z1064⟩⟩,⟨⟨Z332,(R u82 Z1319 82),Z2361,Z3903⟩,⟨Z574,Z1535,(R u127 (R u115 Z2843 115) 127),Z574⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1904 u97 97) u103 103),Z3337,(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1107 82),Z2190,Z3644,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1182,(R u48 Z2236 48),Z3756⟩,⟨(R u1 Z420 1),(R (R Z1391 u92 92) u123 123),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3951⟩,⟨(R u15 Z630 15),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2991 u50 50) u60 60),(R u15 Z630 15)⟩,⟨(R u115 Z961 115),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3465,(R u115 Z961 115)⟩⟩,⟨⟨Z184,(R Z1231 u120 120),(R (R Z2299 u47 47) u61 61),Z3823⟩,⟨Z486,Z1478,(R (R u115 Z2644 115) u123 123),Z4060⟩,⟨Z690,(R u115 Z1792 115),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z690⟩,⟨(R Z1021 u92 92),Z2103,Z3543,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1285 u81 81),(R u48 Z2331 48),Z3879⟩,⟨Z536,Z1515,(R Z2752 u125 125),Z4132⟩,⟨Z723,(R u39 Z1855 39),(R u127 Z3260 127),Z723⟩,⟨(R Z1072 u81 81),(R u98 Z2157 98),Z3615,(R Z1072 u81 81)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u82 Z1332 82),Z2365,(R (R Z3914 u56 56) u120 120)⟩,⟨Z596,Z1540,Z2915,Z596⟩,⟨(R u18 Z894 18),(R u34 Z1917 34),Z3355,(R u18 Z894 18)⟩,⟨(R u82 Z1114 82),Z2200,Z3684,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1196,Z2253,Z3763⟩,⟨(R u65 Z437 65),Z1397,(R u115 Z2621 115),Z3960⟩,⟨(R u15 Z634 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2998,(R u15 Z634 15)⟩,⟨Z970,(R u48 (R u39 Z2020 39) 48),Z3491,Z970⟩⟩,⟨⟨Z194,Z1248,Z2306,Z3848⟩,⟨(R Z510 u66 66),(R (R Z1495 u95 95) u125 125),(R u124 (R u115 Z2682 115) 124),Z4069⟩,⟨Z701,(R u34 Z1801 34),(R (R Z3198 u61 61) u64 64),Z701⟩,⟨Z1043,(R Z2114 u97 97),Z3553,Z1043⟩⟩,⟨⟨Z281,(R u18 Z1293 18),Z2337,Z3883⟩,⟨Z547,Z1525,(R (R Z2776 u50 50) u56 56),(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z1872,Z3319,(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3620,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1344,(R Z2377 u112 112),Z3923⟩,⟨Z606,Z1546,(R Z2937 u61 61),Z606⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3420,(R u82 Z910 82)⟩,⟨Z1126,Z2207,Z3703,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
