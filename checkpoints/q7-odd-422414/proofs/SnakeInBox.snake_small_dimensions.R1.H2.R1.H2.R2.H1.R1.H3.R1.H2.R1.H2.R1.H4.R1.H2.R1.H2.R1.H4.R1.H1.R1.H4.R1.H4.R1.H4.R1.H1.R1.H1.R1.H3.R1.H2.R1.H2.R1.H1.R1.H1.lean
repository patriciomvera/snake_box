import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2570519 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 139100905906333) (lf 105563585773596) (lf 141838208024582)) (node (lf 117108525703317) (lf 118211661586583) (lf 117108525703317) (lf 117108525703317)) (node (lf 123708011454609) (lf 1859751) (lf 123708011454609) (lf 123708011454609)) (node (lf 97318457409680) (lf 3326251) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 9664798854) (lf 1736908) (lf 105564793733166) (lf 9664798854)) (node (lf 87971199107220) (lf 999920078253867162) (lf 87971199107220) (lf 87971199107220)) (node (lf 58827831894059) (lf 139104127639725) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685058227) (lf 3359055) (lf 12685058227) (lf 12685058227))) (node (node (lf 112710479093899) (lf 14832771277) (lf 138551351017536) (lf 112710479093899)) (node (lf 981886983818403978) (lf 139103322218709) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12684992683) (lf 16309313715) (lf 12684992683) (lf 12684992683)) (node (lf 33539064422427) (lf 3342691) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 7674638256168252833928) (lf 14027423888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35736342732817) (lf 53332555735073) (lf 35736342732817) (lf 35736342732817)) (node (lf 96218744414351) (lf 208915598639164) (lf 96218744414351) (lf 96218744414351)) (node (lf 68723839311917) (lf 3539325) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 9799024774) (lf 1581121) (lf 133051376877596) (lf 9799024774)) (node (lf 118207768879251) (lf 122060220711062) (lf 118207768879251) (lf 118207768879251)) (node (lf 1008911880453062800) (lf 130857051930790) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102816619602099) (lf 3522863) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 10403029131) (lf 1663051) (lf 119858981978166) (lf 10403029131)) (node (lf 1269787) (lf 1810525) (lf 1269787) (lf 1269787)) (node (lf 129204361732267) (lf 138554371817644) (lf 129204361732267) (lf 129204361732267)) (node (lf 1482901) (lf 3539279) (lf 1482901) (lf 1482901))) (node (node (lf 3154255887) (lf 14832738445) (lf 138552827412566) (lf 3154255887)) (node (lf 121506840682651) (lf 139103053717661) (lf 121506840682651) (lf 121506840682651)) (node (lf 11879686285) (lf 2072819) (lf 11879686285) (lf 11879686285)) (node (lf 103916399648939) (lf 3375473) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 12013707411) (lf 118211795902611) (lf 12013707411) (lf 12013707411)) (node (lf 53328528744465) (lf 12986944727638820388896) (lf 53328528744465) (lf 53328528744465)) (node (lf 1071952929991475342) (lf 139104060407996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 106115557187741) (lf 95667175669776) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13355786375) (lf 1441187618913386528) (lf 1523770) (lf 13355786375)) (node (lf 118209782145171) (lf 1558296054712647754) (lf 118209782145171) (lf 118209782145171)) (node (lf 1368103) (lf 130307900137643) (lf 1368103) (lf 1368103)) (node (lf 133603213615283) (lf 3506491) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11476787339) (lf 129206375243915) (lf 105565599039546) (lf 11476787339)) (node (lf 120407060603027) (lf 68725987057693) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816082649227) (lf 1958063) (lf 102816082649227) (lf 102816082649227)) (node (lf 100617327796375) (lf 3490139) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 95667176464522) (lf 183623811153934) (lf 133055940280416) (lf 95667176464522)) (node (lf 8117414157133615939732) (lf 9298167940976811344028) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906218125) (lf 2072757) (lf 15906218125) (lf 15906218125)) (node (lf 103366643826842) (lf 3506545) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161207443) (lf 133605361344659) (lf 14161207443) (lf 14161207443)) (node (lf 106113677893785) (lf 123709958095056) (lf 106113677893785) (lf 106113677893785)) (node (lf 3288719377) (lf 3350935) (lf 3288719377) (lf 3288719377)) (node (lf 103916399599773) (lf 123154966773776) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 11208417415) (lf 12953551008) (lf 1835104) (lf 11208417415)) (node (lf 963870385950048390) (lf 122610379350171) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282290311) (lf 1071986469458493610) (lf 12282290311) (lf 12282290311)) (node (lf 133603213598867) (lf 3408193) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624500363) (lf 14027432139) (lf 117660629778496) (lf 13624500363)) (node (lf 120409073868947) (lf 123709890977949) (lf 120409073868947) (lf 120409073868947)) (node (lf 837765199746654346) (lf 24696717360) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100617260679318) (lf 3473761) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7674566190327676371080) (lf 663569) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1318945) (lf 15101321431) (lf 1318945) (lf 1318945)) (node (lf 1360113478899417126) (lf 712759) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 35738222026781) (lf 3375485) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 7748434236364146507923) (lf 1745107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 123708011454621) (lf 1859683) (lf 123708011454621) (lf 123708011454621)) (node (lf 106114751783085) (lf 3383707) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557073053) (lf 123155503644696) (lf 106115557073053) (lf 106115557073053))))) (node (node (node (node (lf 1138823) (lf 9298023808194401697964) (lf 117658213859356) (lf 1138823)) (node (lf 954862087250813074) (lf 122060220809414) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 864779649611399312) (lf 1958087) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 105564995960976) (lf 3359023) (lf 105564995960976) (lf 105564995960976))) (node (node (lf 10201669766) (lf 1630279) (lf 123156980039726) (lf 10201669766)) (node (lf 84122707067016) (lf 999920078253801626) (lf 84122707067016) (lf 84122707067016)) (node (lf 10994520702001000833034) (lf 130307900154029) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12148170901) (lf 3408207) (lf 12148170901) (lf 12148170901))) (node (node (lf 95118293082253) (lf 15906513101) (lf 119861129461846) (lf 95118293082253)) (node (lf 981886983751221386) (lf 123709890928797) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11611234445) (lf 16309182643) (lf 11611234445) (lf 11611234445)) (node (lf 1414163272303001642) (lf 3359083) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 5570256915) (lf 1728595) (lf 5570256915) (lf 5570256915)) (node (lf 53328528777233) (lf 1585320401323098144) (lf 53328528777233) (lf 53328528777233)) (node (lf 1071953480082866342) (lf 1711436585126035516) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 68723839311901) (lf 3383707) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 9597689991) (lf 35738221944865) (lf 138548935098396) (lf 9597689991)) (node (lf 100615582834823) (lf 53332287348761) (lf 100615582834823) (lf 100615582834823)) (node (lf 160532187676712) (lf 1630362445917470794) (lf 160532187676712) (lf 160532187676712)) (node (lf 100617462112403) (lf 3211577) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 11476770955) (lf 7181393995) (lf 123157516910646) (lf 11476770955)) (node (lf 50031738724379) (lf 68725987057755) (lf 50031738724379) (lf 50031738724379)) (node (lf 102815948431499) (lf 138554371571884) (lf 102815948431499) (lf 102815948431499)) (node (lf 3825655859) (lf 3359067) (lf 3825655859) (lf 3825655859))) (node (node (lf 96216999387275) (lf 15906480269) (lf 123159932829786) (lf 96216999387275)) (node (lf 121508719763613) (lf 139103053652125) (lf 121508719763613) (lf 121508719763613)) (node (lf 15906250925) (lf 1990869) (lf 15906250925) (lf 15906250925)) (node (lf 103916399648923) (lf 3408241) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 14161191059) (lf 133605361377491) (lf 14161191059) (lf 14161191059)) (node (lf 53330676293657) (lf 123710025212113) (lf 53330676293657) (lf 53330676293657)) (node (lf 1450033) (lf 1958111) (lf 1450033) (lf 1450033)) (node (lf 139101174472891) (lf 100065222246416) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 10134610055) (lf 1441187618644951072) (lf 1572928) (lf 10134610055)) (node (lf 118209782145159) (lf 1558296054712647706) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617059360903) (lf 131407411962027) (lf 100617059360903) (lf 100617059360903)) (node (lf 102816619585683) (lf 3522875) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 13624270987) (lf 129207314768011) (lf 123157785346106) (lf 13624270987)) (node (lf 102814874558603) (lf 123709890978005) (lf 102814874558603) (lf 102814874558603)) (node (lf 129205167055019) (lf 24696946768) (lf 129205167055019) (lf 129205167055019)) (node (lf 12282380454) (lf 3539291) (lf 12282380454) (lf 12282380454))) (node (node (lf 95667176464518) (lf 1712209) (lf 138553498501216) (lf 95667176464518)) (node (lf 8117414157133615939724) (lf 9298167940976811278492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8707709976289488486540) (lf 138554707181748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103366643761306) (lf 3539313) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013756563) (lf 981902380739747986) (lf 12013756563) (lf 12013756563)) (node (lf 123705863938201) (lf 123709958095008) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362477613) (lf 3482023) (lf 4362477613) (lf 4362477613)) (node (lf 139100906021037) (lf 1245208) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 13355901063) (lf 106115489988768) (lf 1917034) (lf 13355901063)) (node (lf 1253401) (lf 122610245001371) (lf 1253401) (lf 1253401)) (node (lf 100067236438150) (lf 1071985919098699946) (lf 100067236438150) (lf 100067236438150)) (node (lf 837769598330101906) (lf 3473729) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 86321394720907) (lf 14832738507) (lf 119859653066816) (lf 86321394720907)) (node (lf 120409073868939) (lf 121510733455517) (lf 120409073868939) (lf 120409073868939)) (node (lf 1053937981860438154) (lf 1990771) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 35737953558553) (lf 3490145) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7674638247921714299016) (lf 6510223377) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 18143888220177) (lf 14967070935) (lf 18143888220177) (lf 18143888220177)) (node (lf 1360113478899417102) (lf 2072701) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 68723839311931) (lf 3391869) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 86321931657363) (lf 1810645) (lf 86321931657363) (lf 86321931657363)) (node (lf 106113677861009) (lf 23757471843) (lf 106113677861009) (lf 106113677861009)) (node (lf 97318524526737) (lf 3244315) (lf 97318524526737) (lf 97318524526737)) (node (lf 139101174472877) (lf 1277980) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 1204359) (lf 9298010295745849426076) (lf 119857237147676) (lf 1204359)) (node (lf 954862087519248530) (lf 122060220809366) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1008894837687255184) (lf 1958055) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 105564995944592) (lf 3408175) (lf 105564995944592) (lf 105564995944592))) (node (node (lf 1812062219) (lf 14430036103) (lf 102266795671606) (lf 1812062219)) (node (lf 87971199107208) (lf 990912328639266970) (lf 87971199107208) (lf 87971199107208)) (node (lf 102816082665643) (lf 139104127393965) (lf 102816082665643) (lf 102816082665643)) (node (lf 1482931) (lf 3457359) (lf 1482931) (lf 1482931))) (node (node (lf 112710479126669) (lf 14027432077) (lf 123159664394326) (lf 112710479126669)) (node (lf 1286173) (lf 139103322218701) (lf 1286173) (lf 1286173)) (node (lf 15906218155) (lf 133605898215603) (lf 15906218155) (lf 15906218155)) (node (lf 1414163272303001626) (lf 3391851) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 10134659219) (lf 120410953392339) (lf 10134659219) (lf 10134659219)) (node (lf 53330676293661) (lf 1585320401323032608) (lf 53330676293661) (lf 53330676293661)) (node (lf 1071953480082866318) (lf 16980484317) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 106115557187765) (lf 85771570872336) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 10134560903) (lf 1441187618913452080) (lf 1425454) (lf 10134560903)) (node (lf 118207768879239) (lf 1794139) (lf 118207768879239) (lf 118207768879239)) (node (lf 1482925) (lf 1630362445917470762) (lf 1482925) (lf 1482925)) (node (lf 133602945179827) (lf 3359035) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 13624254603) (lf 129207314784459) (lf 128655075131446) (lf 13624254603)) (node (lf 10404224881745549475850) (lf 53332555816989) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 129205167038635) (lf 1958123) (lf 129205167038635) (lf 129205167038635)) (node (lf 3825655847) (lf 3391835) (lf 3825655847) (lf 3825655847))) (node (node (lf 96216999387271) (lf 8707854109071898132620) (lf 138553095848026) (lf 96216999387271)) (node (lf 6936696433977169445004) (lf 9298167940976811344076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12684992653) (lf 1990837) (lf 12684992653) (lf 12684992653)) (node (lf 102816351084699) (lf 3457393) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403111059) (lf 120410953375891) (lf 10403111059) (lf 10403111059)) (node (lf 53330676293649) (lf 123710025212065) (lf 53330676293649) (lf 53330676293649)) (node (lf 35737416622097) (lf 1949918) (lf 35737416622097) (lf 35737416622097)) (node (lf 103916399665309) (lf 105562780467216) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 11208351879) (lf 106115489988768) (lf 1753174) (lf 11208351879)) (node (lf 819738705199775878) (lf 1558296054712582170) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282355879) (lf 1071986469458690250) (lf 12282355879) (lf 12282355879)) (node (lf 133603213631667) (lf 3350935) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 11476885643) (lf 119860459298954) (lf 128655343566906) (lf 11476885643)) (node (lf 120407060603019) (lf 123709890977997) (lf 120407060603019) (lf 120407060603019)) (node (lf 129204361715851) (lf 24696946736) (lf 129204361715851) (lf 129204361715851)) (node (lf 12282380438) (lf 3375457) (lf 12282380438) (lf 12282380438))) (node (node (lf 1187857) (lf 794705) (lf 1187857) (lf 1187857)) (node (lf 8117414155484147122316) (lf 9298154428528259072156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1433647) (lf 942167) (lf 1433647) (lf 1433647)) (node (lf 102816283967642) (lf 3252619) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 1089990970819895442) (lf 14161240211) (lf 14161240211)) (node (lf 106113677893777) (lf 123709957996704) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362477609) (lf 3514795) (lf 4362477609) (lf 4362477609)) (node (lf 106115557138589) (lf 102264782405656) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 13356032135) (lf 12953452704) (lf 1982578) (lf 13356032135)) (node (lf 720660063086346376) (lf 999920078253867210) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825606697) (lf 1941613) (lf 3825606697) (lf 3825606697)) (node (lf 1089971177462849682) (lf 3506497) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 95117487743115) (lf 15906480331) (lf 123158187999296) (lf 95117487743115)) (node (lf 981870491076804746) (lf 121510733389981) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1053944578930204810) (lf 7718199347) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 11511025036863824265240) (lf 3514795) (lf 11511025036863824265240) (lf 11511025036863824265240))) (node (node (lf 7674638256168252850316) (lf 123709085556881) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35736342732825) (lf 123160269373654) (lf 35736342732825) (lf 35736342732825)) (node (lf 1360113478899384334) (lf 208915598770268) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 68723570860061) (lf 3416479) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 117108257235091) (lf 1745045) (lf 117108257235091) (lf 117108257235091)) (node (lf 123705863905425) (lf 16309379299) (lf 123705863905425) (lf 123705863905425)) (node (lf 106114751783057) (lf 3195173) (lf 106114751783057) (lf 106114751783057)) (node (lf 139101174472861) (lf 100066027552796) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 1204363) (lf 9298023808193998979228) (lf 123155772080156) (lf 1204363)) (node (lf 100615582834835) (lf 118211594469526) (lf 100615582834835) (lf 100615582834835)) (node (lf 1008911880453062808) (lf 1630375) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1466419) (lf 3506479) (lf 1466419) (lf 1466419))) (node (node (lf 2885902347) (lf 14362927238) (lf 105565330604086) (lf 2885902347)) (node (lf 87971199090824) (lf 999919527894007962) (lf 87971199090824) (lf 87971199090824)) (node (lf 96218878664843) (lf 138554371817676) (lf 96218878664843) (lf 96218878664843)) (node (lf 1548469) (lf 3490127) (lf 1548469) (lf 1548469))) (node (node (lf 1140973575) (lf 15906611405) (lf 128657222615126) (lf 1140973575)) (node (lf 88521223397525) (lf 123709890863261) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685025453) (lf 133605831098546) (lf 12685025453) (lf 12685025453)) (node (lf 1414163272302936090) (lf 3506539) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 10403094675) (lf 133605092925651) (lf 10403094675) (lf 10403094675)) (node (lf 35736342700049) (lf 1585320401054597152) (lf 35736342700049) (lf 35736342700049)) (node (lf 1071953480082833550) (lf 16980353213) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 106115557187757) (lf 1179664) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 11208302727) (lf 1441187618913452064) (lf 1490998) (lf 11208302727)) (node (lf 118209782161559) (lf 51133398278171) (lf 118209782161559) (lf 118209782161559)) (node (lf 1474732) (lf 1630362445917274154) (lf 1474732) (lf 1474732)) (node (lf 102816485367955) (lf 3391803) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10403045515) (lf 120410282221707) (lf 138550679928886) (lf 10403045515)) (node (lf 102814874558611) (lf 68725718605853) (lf 102814874558611) (lf 102814874558611)) (node (lf 129204227498123) (lf 16040943791) (lf 129204227498123) (lf 129204227498123)) (node (lf 3691405351) (lf 3473755) (lf 3691405351) (lf 3691405351))) (node (node (lf 79174434898054) (lf 183623811153990) (lf 128657893703776) (lf 79174434898054)) (node (lf 8117288054694580748428) (lf 8265136760400524181660) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 2072789) (lf 15906349229) (lf 15906349229)) (node (lf 103366643826858) (lf 3482023) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013723795) (lf 133605092909203) (lf 12013723795) (lf 12013723795)) (node (lf 88521223381137) (lf 123710025113761) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362477615) (lf 3227907) (lf 4362477615) (lf 4362477615)) (node (lf 139100906021045) (lf 117657408552976) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 13355835527) (lf 12953551024) (lf 1785946) (lf 13355835527)) (node (lf 963853893275631750) (lf 1558295504352788506) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11745419399) (lf 1071986469458690218) (lf 11745419399) (lf 11745419399)) (node (lf 133602945163411) (lf 3375425) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 13624369291) (lf 128656552321162) (lf 138550948364346) (lf 13624369291)) (node (lf 120409073885339) (lf 139103322218715) (lf 120409073885339) (lf 120409073885339)) (node (lf 129205167022219) (lf 202317387923504) (lf 129205167022219) (lf 129205167022219)) (node (lf 12282282134) (lf 3408225) (lf 12282282134) (lf 12282282134))) (node (node (lf 6493974569610265067656) (lf 6510223377) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 15101321435) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 26941189349391) (lf 942135) (lf 26941189349391) (lf 26941189349391)) (node (lf 1548349) (lf 3219847) (lf 1548349) (lf 1548349))) (node (node (lf 14161436819) (lf 14832804051) (lf 14161436819) (lf 14161436819)) (node (lf 123705863938193) (lf 123709823778976) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362477585) (lf 3547567) (lf 4362477585) (lf 4362477585)) (node (lf 139101174472885) (lf 105563317338136) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 84122371432583) (lf 1745101) (lf 2064508) (lf 84122371432583)) (node (lf 720660063086346376) (lf 8191345281055680184474) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1400875) (lf 8389501035) (lf 1400875) (lf 1400875)) (node (lf 1089973376486105234) (lf 3522881) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 95118293049483) (lf 13758980237) (lf 128655746220096) (lf 95118293049483)) (node (lf 981886983818403986) (lf 139103053766813) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11879686315) (lf 16309313747) (lf 11879686315) (lf 11879686315)) (node (lf 1531963) (lf 3539297) (lf 1531963) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 15034097868) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 1843297) (lf 53328528777241) (lf 53328528777241)) (node (lf 1360112928808026126) (lf 208915598770236) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 68723839311925) (lf 3473789) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 99516339658901) (lf 1761367) (lf 99516339658901) (lf 99516339658901)) (node (lf 123708011454617) (lf 16242262243) (lf 123708011454617) (lf 123708011454617)) (node (lf 106114751766673) (lf 3326245) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100905971869) (lf 102265050841116) (lf 139100905971869) (lf 139100905971869))))))
set_option maxRecDepth 65536 in
private def p2570519 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108e1f881710845 0x10860b881770841 0x10841f4816f07d9 0xfb612a824e87d3) (w 0xe7a210c3e3072d 0xf8c1c1439f86ee 0xe361f1838c88ab 0xf221c1c4210705)) (q (w 0x44c0db442187c6 0x11541e444578116 0x84e0b7821288b3 0x104422dc12102b5) (w 0x664004445d881a 0x8360ed820c88bf 0xeda230c38d072d 0xeea231c3db07ba))) (q (q (w 0xb941ce8465877a 0xe961e783a488cf 0xe1c1d3c3bd074d 0xf6c1ee8398879f) (w 0x2c405a800888d3 0x11b61f183aa88d7 0xe3a1bac3750721 0xdd41d8439187ba)) (q (w 0x2bc059800886eb 0x11be23683d88763 0x86410e81470409 0xb14160822088e3) (w 0x30400380be8583 0xce41bb83d2817f 0x10e41ac84268183 0x11ce1ac8414858b)))) (q (q (q (w 0xddc1c44475881e 0x11e60bc821a88ef 0xf6a217c359085d 0xf5c1be43db87ba) (w 0xdfa1bec10b0716 0x5a2085c10b06e2 0x4fc0e74371805e 0x43a1bfc1e7042e)) (q (w 0xd40e7438b869a 0x11541da43d783a2 0x10aa23dc2e502ba 0xbf418b447d86b2) (w 0x12061f183a088ff 0xf741d64483876a 0x12160d3810e875b 0x86410e8487828e))) (q (q (w 0x5a2245c0ff0913 0x764205448d822a 0xdf40de448f83b6 0x4c41b881d2837b) (w 0x68c042437186d6 0x68e1348284810b 0xdf60f28189039d 0x124604381930369)) (q (w 0x112a249c3730799 0x101e2038453055e 0x12560a0814f0631 0xf0a1f1c3e30785) (w 0xe0c10843c38842 0xf6c1e5438382b6 0x4f609f813c892f 0xe3c24cc3dd0709))))) (q (q (q (q (w 0x118623081c6871f 0xf621bbc3770725 0xac41ae4393871a 0xd401b831a8937) (w 0xe8621083a0893b 0xb3a1b9c3730735 0xdcc1e642cf84f6 0x5040a3816486e7)) (q (w 0x1086090830e879b 0x56a1eec3dd0789 0x12641e2445988b2 0x126618f8362878b) (w 0x88224fc31f066d 0x77420044a1856a 0x129608681848947 0x1282253c2770441))) (q (q (w 0x3041c442b38566 0xde41ec83628183 0xa1413b82f286f3 0xf660ca81b88713) (w 0x128617a824105e5 0x74a254c19503a9 0x51c10c44ab83ce 0x87c16944ad843a)) (q (w 0x96c17342d185a2 0xef61de83d085a7 0x11fa1e8c1950369 0x8ec150447f865a) (w 0x6541a344af854e 0x62e0c581b48963 0xa8414e8037046d 0x83e0f1820e8967)))) (q (q (q (w 0xbc417980f704c1 0xde41d544b5843e 0xc7c18543798522 0xeae07882188617) (w 0x12de0d281a7039d 0x18402e800b0045 0x18615582948047 0xcda1ddc3bd0775)) (q (w 0x95417243bd84aa 0x12ee0f483aa8973 0x117a25ec46306b9 0x6c14244bf826e) (w 0x7740e244c18506 0x131607f82188987 0x6d2263c1a5021d 0xcb41b644c980e2))) (q (q (w 0xccc24b835c8997 0x47c1148318899b 0xc5401c8234899f 0xe4c1b044d1862e) (w 0x6d400c81b28727 0x216034808489a7 0x68a26ac2d905e1 0xb0c25a44d78112)) (q (w 0xf541b78000896b 0xdbe1ca83808003 0x46a1c0c1190335 0x130a1cac309036a) (w 0xd409d43d58156 0x7440a0813a8987 0x1c03a84d983aa 0x7060e0830e89b7)))))) (q (q (q (q (q (w 0x13761088373066d 0xa5226fc279068d 0xabc055836308de 0xd2c11044e183ba) (w 0x139608c81b689c7 0x6ca273c49706bd 0x8ac27044e98602 0x46400444eb863e)) (q (w 0x7ac1b444ed8366 0xcce18f833289df 0x135413582390539 0xd8214ec2b505ae) (w 0x11bc14942b587b6 0x13c623483608527 0xde618f822b06f1 0x774055829306c1))) (q (q (w 0xc6c0a2832a8527 0x13d600a800889e7 0xf52149c2af0525 0xe4e157833d0726) (w 0x88227bc37707a9 0xa0a164c2c90596 0xfb4148822304c6 0xa0c038827489f3)) (q (w 0xbf418a44fb8512 0xa2227fc32d09fb 0x7d40874501811e 0x2ec11982a48a07) (w 0x141e1b381d08a0b 0xbf427e823b09a1 0x142e11282888a13 0x4dc286c0b303a5)))) (q (q (q (w 0x136e03b84da8a1f 0x14460f3812d03a5 0xb92289c1950365 0xaec11045158562) (w 0x118c1b142bd857a 0xd8e15881dd05ca 0x118e190849506d1 0xa2428bc307036d)) (q (w 0x76c1084519811e 0x74c039819c8a37 0x147616b84ca833b 0x9e428fc307050d) (w 0x742290c08f036e 0xd4a291c1ed0312 0xd440874525834e 0x8e411d84d48a4f))) (q (q (w 0x14ae16c84ca8a53 0x14b612a831f0999 0x43a297c4bd05c9 0xda2298c1ff0402) (w 0x9c41a34533864a 0x14d61dd82e484e3 0x13e6240846d09f1 0x742272c08b09c9)) (q (w 0x9541994537832a 0x15e02180568a73 0x4e229dc1e7042d 0xd3c110453d828a) (w 0x15061dd83368a7f 0x1e22a1c2bd0545 0x5d4085407d80fa 0x6640ea410b82e6))))) (q (q (q (q (w 0x66611d84a682eb 0x71a253c45f03a1 0x61c0d9437586ea 0x96c2a082d28a8b) (w 0x151e12a83388a83 0x152600c80710011 0x146a2a5c0350011 0xc6a233c2ab08ce)) (q (w 0x8ac14a454d85fa 0x15461b9849e8a9f 0x8822a9c1df06c1 0x59a161c2c70586) (w 0x4f40b442c7809a 0x8f411a413d82ce 0x140a2aac31b062e 0x19c06b455783f2))) (q (q (w 0xbf4279455981a6 0x1cc0e744f389fa 0x38c1fd455b83a6 0x1576060815c81c7) (w 0x116624f812108b1 0x22230c4610421 0x6940cd455f80de 0x154428d4561868e)) (q (w 0x4540db451b82ee 0x46e08d83088aa3 0x158e0ec80e10421 0xc521c7c38f0385) (w 0xc3a29ec31b0a7a 0xeec17443c5878a 0x139c19a42e9893e 0xd9e1b3852489cf)))) (q (q (q (w 0xc22292c14f0655 0x151200ac015002e 0xddc0ac81c30222 0x8f418d454588ee) (w 0x1241f3423d862e 0x159e12c83388acb 0x110a2b4c25907e1 0x942214c42906b2)) (q (w 0x14940e9444384aa 0x43a292c23d062e 0xbc27a456b82f2 0x9420b2c16502c6) (w 0xe86115849f0742 0x13d6089808b0371 0x15b60ea814103a1 0x8da2b7c2fd0611))) (q (q (w 0x4f211bc2a7095e 0x102a153c1690252 0xce2205c2ab055a 0x8ac12744af8a6a) (w 0x14d61158250849f 0x15522b8c1130371 0xac42264573865e 0xb52202c40b080a)) (q (w 0x15ca226c2f30942 0x101420344a18266 0x101e18f841a880b 0x15ce16b82d904e5) (w 0x15d614284c10129 0x59a2bbc25d0441 0xda22bcc0130032 0xab420f83fb0a62))))))) (q (q (q (q (q (q (w 0x514087457b8556 0xa8e05a82a28afb 0xdac0a2814b02c5 0x16060f582168aff) (w 0x103a2c1c3550839 0x161e20e858586ae 0x105a2c4c359081d 0x2dc150458b8456)) (q (w 0x163e090830c8b1b 0x9ca2c8c2ab082d 0x222c9c227000a 0x164a2cac22504de) (w 0x16a2cbc221045a 0x57c0ac856502d6 0x57e2be84fe80b7 0x16541108597047a))) (q (q (w 0xd341a582fd065a 0xfec27b83a88b2b 0x1a420c80d507da 0x89c00484d500e6) (w 0x66a1d4c1870446 0x1400dc01b036e 0x4b420883070752 0x8fc20b810f0282)) (q (w 0x8a411682390476 0xcb4110823d02be 0xbf41a3834d0696 0x138a0afc41f0b2a) (w 0x43c0978307847a 0xcb41a4815f031a 0x8f411043a985fa 0xd340cd84bf07db)))) (q (q (q (w 0xc17e832d0696 0xea41a4815f000e 0xfb619683ec8753 0xea617e83a909be) (w 0xd341d4812f021d 0xe2a0afc34902be 0x5141c543a9825e 0x9cc0028394897f)) (q (w 0x43c09482790686 0x57c1848549069a 0xe561d482fd065a 0x1dc1c0c3810011) (w 0x16c23b83b289ef 0x15ec00a800f0522 0x135413784190012 0x8e41168417072a))) (q (q (w 0x13dc26f82210332 0xea408f811104c6 0x50c25f84fd0452 0x43c0968129081a) (w 0xbf41968309069a 0x65c08d405b82be 0x6661848381000a 0x4b40cc805b068d)) (q (w 0xea41a6810f0252 0xc1c0af82fd065a 0x30a02dc2fd065a 0x1dc0cf415f806e) (w 0x98203bc1a50686 0x6940d94199843e 0xc1e198848c84df 0x67a018c03102c5))))) (q (q (q (q (w 0x58e0db81b300de 0xf9c1fd825b0a29 0x67e06c80fb01e2 0x106a018c03102cd) (w 0x11740ad8251099e 0x10341f3856504ae 0xe5602d841c8703 0x7440e981310abd)) (q (w 0xece198836c8753 0x1062246c1e90431 0x151a076c3e701da 0x3401044bf8792) (w 0xad60ee82b4899f 0x104a1b3c27b06cd 0x24c2b840ed81da 0x144001805289ef))) (q (q (w 0x14e19684f280a3 0x14221c9c1dd0725 0x7dc10b44f3865a 0xf9612b83e489fb) (w 0x592186c31f0619 0x4041f34165806a 0x96428ac4190a13 0xe409c454984aa)) (q (w 0x4e22b8c317062a 0x11fc27f8039027e 0x13fe13e80828273 0x6ca2bdc18d05fd) (w 0x8f41954595822a 0x89c184423d862e 0x165e03681d08657 0x4341be84c303a1)))) (q (q (q (w 0x23c0da437d83ca 0x16660a281ce8987 0x14ea2cdc189021d 0x9e41a9459d82f2) (w 0x74c01b80bc8b3f 0x125c24f40bd8ab6 0x7c42cd44978932 0xc622d0c1d503a6)) (q (w 0x5fc2cd45a3865a 0x169e0ca81ce8b4b 0x65428980190369 0x16a62cd81b48a27) (w 0xd4a2d5c1f3021d 0xc22d6c1950312 0x7bc2d545af828e 0x16ce197831a8b63))) (q (q (w 0x6d22dac17107cd 0x166c0e845b78122 0x79c0f2810e8b73 0x16f61aa84148b77) (w 0x106a2dfc093036d 0x170e20e85c180b6 0x156a0f7c1ef03a1 0x22c082455b824a)) (q (w 0xf1422d45c5836e 0x8ac22543c58242 0x2ae05583fa8897 0x8622e3c5350859) (w 0xf3c12845c983ee 0x5bc10843cf82b6 0x173606c82188b97 0x4ea2c7c31f0b1d)))))) (q (q (q (q (q (w 0x86a09dc3310626 0xdd414a431382fe 0x15fe08a857e86eb 0x5460a8814b00b9) (w 0x127a2e7c2a901a5 0x124c29c45d184aa 0xe3e1c781588ba7 0x17422eac33b02c5)) (q (w 0x1746108839b0926 0x9ca2ebc1770acd 0x43a139c34709be 0x7d41d544df83f2) (w 0x176607a821c83eb 0x8722edc25b092d 0x15dc17a45dd81b2 0x29c03d80988bbf))) (q (q (w 0xb5c1504099814a 0x5640d781c28bc3 0xe3a0d7c455071a 0xe5c10681ab035a) (w 0xcd20d5c1db035e 0x8ac1ba41ad863e 0x70e17e832a835f 0x83609f814b0631)) (q (w 0xdd60ed816f0ba1 0x6cc01885790abd 0x12e21c7c1150aa2 0x21c00445d18556) (w 0x17961a881628bc7 0x151a2f3c22b079d 0x5bc108839b0926 0x108611584208a8f)))) (q (q (q (w 0xbca19ac16f0669 0x155c10c45e981fa 0x17b613f82dc8bd7 0x352286c1310a19) (w 0x50e0f885a10286 0x81a2f7c04b0011 0x81e0e881d50282 0x7b42f8c1f1021d)) (q (w 0x10322fac1d10be7 0x139400445f78aa2 0x17ee24880b30bf3 0x3520a1c143021d) (w 0x50a2fec1d30056 0x17d40c485ad0102 0x160a0a1c5890bf6 0xc8c18c45f5832a))) (q (q (w 0x4740b981bc8647 0xf6c10782110aa6 0x12e41df83b7073e 0xd641fe81e30562) (w 0x4760a1809b01b2 0x10ba0b9c2b107f5 0x2ec2fc411d823a 0x6f6248827f05ba)) (q (w 0x83e0ca834d040d 0x154e10381a703a1 0x160a204c3550811 0x50c08e81bd041e) (w 0x50e0968322823b 0x47620c811d0825 0x6f629d813f0955 0x7440e7808b0a95))))) (q (q (q (q (w 0x12442dd85f5036a 0x74208ec11d0b12 0x16b2065c0cb0192 0x4742c4820f84f6) (w 0xb4414c85528647 0x12ae08e83230196 0xc8c0e8838b06cd 0x3c41688299037a)) (q (w 0x43a08ec11d0956 0x7cc2cc42998256 0x4340a2819c8647 0x6760b783bc828b) (w 0xd541dec3490839 0xdac11983188957 0x154e192853e8467 0xc222c4c4ab0239))) (q (q (w 0xa1c13c8353067e 0x28c010800f0022 0x28e16e810d06d6 0x28c2ccc08d0011) (w 0x2cc05780c705ba 0x12e2051c109016e 0x104a063c19d0776 0x124c19c83bb82de)) (q (w 0x17d612a84b90772 0x12ba2fcc40d01b2 0x17e420c44af84aa 0x28c2fcc0ef080a) (w 0x17ee16d84148147 0xce2051c5890146 0x3040ad43398792 0x306206825507d2)))) (q (q (q (w 0x17fe206811f0aca 0x5b42258569079d 0x17fc21e83f1089e 0x112e206811f0aca) (w 0x11541e4831f0339 0xfbc223816d02b6 0xb6c22284390892 0x74c08f812d0896)) (q (w 0x10342c481f10aca 0x12ba051c1090146 0x9f4042410982de 0xac406c8108810b) (w 0x111421c84490806 0x28c07785f905b6 0x107a051c40d0b12 0x12dc08743ef8b22))) (q (q (w 0x111408f80c0888b 0x1064051840d0aca 0x9540b784968183 0xd5c20e805b0836) (w 0x107c20783fb03c6 0x112e20285f4888b 0x100c22482b10211 0x112e22582db0872)) (q (w 0x11461ab838b08a1 0x304077844b0856 0x10342c480d90146 0xda40a283228147) (w 0x104c1a481090552 0x3641a885ab0a4e 0x28e20680a30832 0x16b2060c2a905c9)))))))) (q (q (q (q (q (q (q (w 0x11ea084c4c30a42 0x9d428f41458222 0x23c0ca81b70a42 0x1052191c2db0986) (w 0x28c24883230b12 0x170a191c4110147 0x76c1c183550242 0xe0e06c841f0aca)) (q (w 0xe0e1c1816d07cd 0xe0c077848f0a8d 0x105419184ab01b2 0x7642a34323881a) (w 0x10621c1c0ef07f6 0x147a191c4130646 0x23c26181b700ee 0x112e1ab83bc80ef))) (q (q (w 0x107c2258077081d 0xb6c20b825708ce 0xf9c208840d02da 0xc8c051841901b2) (w 0x36420c84110706 0x28e20980a3081a 0x7cc191c12b03a5 0x11ee02180d28707)) (q (w 0x7be087859b03dd 0x30a25bc1f10645 0x11ea28fc003000a 0x84053447b8402) (w 0x9342ac815e8a43 0xaec04080ce82bf 0x80416585328577 0x13b61eb84ec8597)))) (q (q (q (w 0x2b20afc15f01a5 0x6031800106f6 0x1552031c42f0891 0x65420e40ad86d6) (w 0x10541aa84ed06f7 0x10be23a84110922 0xfbc299c52d083d 0x103c20d844b05b6)) (q (w 0x15561ab83948a8f 0x10422a3c40f0a8e 0xb2c08745898212 0x28426180850a7e) (w 0x151c2c4808f06a2 0x1112051c0a3085e 0x17cc1fd82ad0b62 0x11d416d8411082e))) (q (q (w 0x43a165c0a3081a 0xc7c27341ff83fe 0x107402d841b02de 0x75c20a841f06aa) (w 0x10262048402885f 0x16c42068109085d 0x28e20882cb0146 0x33a084c0810141)) (q (w 0x15c2165c203029a 0x10be1b583170282 0x127a222c16f0819 0xf8424c837505c2) (w 0x107c0ed854507a6 0x16c20d81210692 0xd542228475083a 0xb86051840d082a))))) (q (q (q (q (w 0xd2420f816f0355 0xd5c20d841d0242 0xb8403b840f0aaa 0x106420680a3037e) (w 0xf2429c40778826 0x43a170c3e30147 0x7dc08743e1827e 0xd242c341f783f6)) (q (w 0x14fe0fa810e888b 0x1dc10c821d028e 0x151c1a682048a8f 0x86410e81470b0e) (w 0x106a2a3c44500ee 0x11d416d84050a66 0x111403b854701e2 0x7960f282188a67))) (q (q (w 0x8640f38547821e 0x162629980770ae3 0x124c20d8539083d 0xb6c20282e50772) (w 0x3c408e8255082a 0x1114299858901b2 0x862222c41900ee 0x1724087453383ce)) (q (w 0x1da2c4c21903f6 0x4340c0459183ee 0xaa40a28162821b 0x6040a583690692) (w 0x85c086816b081a 0x3ec2b282550b22 0x111403b858901b2 0x3041b44145881a)))) (q (q (q (w 0x38e07183e68183 0xf4c12a849f083d 0x106c20881210a8a 0x86410e81d702d6) (w 0x1dc222840d01f6 0x116420f4163828a 0x9542da85458822 0x5140b1841b0aca)) (q (w 0xe0c2dc4145881a 0x13b4045855f0176 0x23c16e849103d6 0x13bc15484b882c7) (w 0x166c1c3814b08ca 0x6d40db811102ba 0x36407d856502c6 0x7ac2c0821902d6))) (q (q (w 0x51403b8445081a 0xe0e07d857082c7 0x6022c0c5bb042d 0x5142c0838303ce) (w 0x23c20a458980ee 0x16ae0b9841e8b23 0x5741c3846505ca 0x4742c881b70222)) (q (w 0x16040b585890432 0xe0c12a856501c6 0x10340a284bb02c6 0x47620c8077088a) (w 0x51608e8555081d 0x160a0b1c23b059d 0x474167c41500b6 0x130c0d0810e8707)))))) (q (q (q (q (q (w 0xe0e0a281470706 0x107c1288483033d 0x134c2f1419f84aa 0x17142af4445836a) (w 0x8a40cf4483836e 0xdac0d3810f092a 0xe0c10e80fb0aca 0x1dc08e81f7081a)) (q (w 0xf54208419f8832 0x105c20f82e507ca 0xe141c3839108ca 0x101420c856502ba) (w 0x8340b183688707 0x4441c181810296 0x23c26181b7030e 0x474206836b05ba))) (q (q (w 0x86407d80d90756 0x5140cf821702d6 0x1594221416380ee 0xe1c20c83a701f6) (w 0x1114241811102ba 0x52c10682330452 0x15940b18181027e 0xeac10b80fb02d6)) (q (w 0xdac206819f0432 0x58e03b8145023a 0x43c09680bd0419 0xdac16e84c30312) (w 0x144414d820c830f 0x85c0c384ed0b36 0x58c24884bb0b76 0x1dc0a2811d06d6)))) (q (q (q (w 0x4760f3831280ef 0x149a0a2c0eb07e5 0x85c10c810502fe 0x61e16f81f702c7) (w 0x37e1f980df07f5 0x16940da859709d9 0x1dc0c3419f842e 0xc4a0c3c2df02aa)) (q (w 0x3241b4423381ea 0x864087814b037a 0x30214dc1fd042e 0x3060fe814b04aa) (w 0xed423b84810701 0xa6c0a580c1077e 0x86407a836b021e 0x4340fe821702d6))) (q (q (w 0x7f410c821701ea 0x7f42e68155030e 0x105a060c413030e 0xc741ae410d8bf6) (w 0x55420f82ab0702 0xefc23b816b06d6 0xedc1ed83b50902 0x9541f782e4830f)) (q (w 0x61e0c3829b851a 0xe04189c14b0301 0x11dc0b5815506d6 0xe061df83b50902) (w 0xfcc1f3828b05a5 0xb7c0aa8077021a 0x36407a81870702 0x12e20c3c2170432))))) (q (q (q (q (w 0x1072169c41f02e6 0xd5418e841b0272 0xa2c12a833705d2 0x1dc20f83f302e6) (w 0x4340b582df02aa 0x4e616983b90926 0x104420f82b507f5 0x4e416983b70816)) (q (w 0x86410b80d9030e 0x2dc2f6810c8273 0x1dc0828181037a 0x4e40cf82df02aa) (w 0x61e14d82170432 0x2dc0de8523021d 0x414086827f05ba 0x2214dc15500ee))) (q (q (w 0x64c05981110b7e 0x6041bf81bd02ba 0x41414d828d05ba 0x55403b819f0aca) (w 0x85c0b5821908ee 0x4e40c383bf05be 0x126420d41398b9a 0x5cc1aa841d08fe)) (q (w 0xedc1ed810d083e 0x53c0fc81d705a6 0x106a086c1390282 0xa540908229092a) (w 0x11b420880ab038e 0xb4c1df83b506ee 0x43c0fc810d0816 0x4e40eb836b034e)))) (q (q (q (w 0x37a086c1390b76 0x55403b810d0aae 0xfca086c13905be 0x4e61f380e981d2) (w 0x306060810d0825 0x8ca086c4cb0835 0x140c10c417383f2 0xdb20b9c17301ea)) (q (w 0x6241be4181860a 0x166c2d2853a830f 0xc142f2419f8366 0x32427741bd86da) (w 0x41409f814b0b42 0xc140d9819f0b36 0xdb40f582170432 0x16d42ec83fa827f))) (q (q (w 0xc7c24f836302d6 0x104410480c1021a 0xee42498255083e 0x15942a2810c833f) (w 0x12e20e3c2550b6a 0x5cc0e3419f833e 0x107c0cf82b107f6 0xf9a0cfc2090182)) (q (w 0x3a606f80e902e6 0xf9a0cfc09b033e 0x6f20e3c5b50a82 0x3040cf81bd8692) (w 0x1b42a5419f8412 0x16ec0e881cf036a 0xb8a119c1950a26 0x5cc1fd82b1097a))))))) (q (q (q (q (q (q (w 0x107c18f81c7063e 0x82406084cb0836 0x61c132835282e7 0xaa41f783fb0b1a) (w 0x71e20f835d0936 0x71c14ac5d307bd 0x5cc1458415063e 0x3040aa84cb0836)) (q (w 0x67c119841f0412 0x36424680de82e7 0x5ce0cf809b02e6 0x5cc10480c1027d) (w 0x26e16f809b033e 0x62a09fc1f90431 0x5fc1024173810e 0x67e12d849e8317))) (q (q (w 0xfcc0e3c5570755 0x16d42ed42058136 0x62a12dc2b107ce 0x3ec10c821d069a) (w 0x77402d841b04b6 0x16e20f841107f6 0x16a07dc0ab035d 0x16e04d83f3040a)) (q (w 0x62e20e85190b79 0xfcc10480c100b6 0xeac1f9405b8136 0x6be04d805b03fa) (w 0x6bc02d82df02c5 0x10520b1c05b03ee 0x58c28c81af8956 0x16e10480c100b6)))) (q (q (q (w 0x132c1bf8187021d 0x3040c54163832a 0x26c1f982330412 0xc7c1b1405b80b6) (w 0xc9c12181508137 0x8405241518652 0x62e0aa83e8830f 0x12da0fbc32d0a99)) (q (w 0x1bc2cb41fd8166 0x816198838e80df 0x1052104c31f089d 0x96422c42338b06) (w 0x8f60a7823c84b7 0xdb414dc3310819 0xb4e0c98008856b 0x1062171c2050819))) (q (q (w 0x7e423c42e981c6 0x96e0b8825a864f 0x106a194c3890aed 0x36c1f3436388ba) (w 0x105a06dc3f307f6 0x9642f340ab8156 0x15941f385b5082e 0xdf60c985b686ef)) (q (w 0x5621c0c1450825 0x3ac1fa41598776 0x7cc0f743838862 0x4ac0f7438783a6) (w 0xdcc10941ef870e 0x11ec0ff80d08427 0x3320ffc07b0592 0x3941fd438781de))))) (q (q (q (q (w 0xafc15040e58826 0xe3e05780088713 0x65c138439181ca 0xe9e13e80d484e3) (w 0xd1a1d5c23b0469 0xe421ddc07300ea 0xb321c8c0e50166 0x4c40ea43d584f6)) (q (w 0x96e024825a87bf 0x10921f2c5d707d5 0xa221f4c3eb0a36 0x110200bc0170026) (w 0x100421d843f09d6 0x106c27583fa87d7 0x4e420c43f5882e 0x1006236854e8273))) (q (q (w 0xf3a1f5c2c307d5 0x7042a743cf8092 0x7061f1846d0456 0x13cc123827b05a9) (w 0x106c09080fa85ab 0x91c1ea40fb83b6 0x3ec15a43d589e6 0x102e29583d481f7)) (q (w 0xaa416a80fb07d5 0x28a07dc2c305b2 0x10fc21e831f0382 0xa5424c40a383b6) (w 0x28c20c841b0383 0x28e15480fb07aa 0x3ee24c846f0a9d 0xa5616182d507e9)))) (q (q (q (w 0x106c18f82e10841 0x101c1ae42e18832 0x95417283b707b6 0x10321aec0d90832) (w 0xd74087832705c2 0xa5416883d5069a 0x107c20b80a30552 0xa5618f84208147)) (q (w 0x1062170c22b0615 0x22404f435d81ca 0xd2405143b780f6 0xfcc06e83fa8147) (w 0x8ac20d40dd8826 0x78c2e543d58522 0xfec0f184f107d7 0xecc206841f0826))) (q (q (w 0xb4406c82d90552 0x108623485ca87eb 0xddc2ba811f02e9 0xf542a782630152) (w 0xe942a4825082eb 0x15941158175075e 0x105c20881630836 0x40416c83b3081a)) (q (w 0x9ec22683f501fe 0xb4416c80a30552 0x494087416385aa 0x129a0c8c19102eb) (w 0x23428542d18a1a 0x94023800085ab 0x11b412882910a9e 0x95c17283b50902)))))) (q (q (q (q (q (w 0x620d83e70456 0x960e9819103a1 0x1362023c117058d 0x24c1ec419188be) (w 0xe3c16842518232 0x82c24f42578a1a 0xf8c23283c90972 0xf22105c255078e)) (q (w 0x48c24f80270802 0xbec1e0836f0216 0x77c105830b061e 0x70418f825503c2) (w 0x10dc21884330456 0x5a2013c155086a 0x45c143801302ea 0x95a085c331044a))) (q (q (w 0xd3408581238be2 0xcec1618027067e 0x45c184410b8552 0xd340918331044a) (w 0xcec15480270216 0x9e0b182c30146 0x5bc12a820b092d 0x10c4219840d05c2)) (q (w 0x106a085c435086e 0x1062091c41f05c2 0x16602c80ed0002 0x5d606282a90192) (w 0x7420e0c20908a5 0x1620efc3b10682 0xb3406582410492 0x34009827b0682)))) (q (q (q (w 0x42c11280c5050e 0xcfc15480a305f2 0x9c17c810b03be 0xaa405181630586) (w 0xaa417c810b0be6 0x9c0b182c30146 0xe0c03b84f880b3 0xc7c24f80c70792)) (q (w 0x1034115816f04aa 0x10d421b84310866 0x42e21084988197 0xfc41158569079d) (w 0xa6422f41df889e 0xd341d881d103a6 0x78615482c30196 0x340ba834303a1))) (q (q (w 0x784260850b002e 0xb0c06582490482 0x7c41c540178552 0xaa416180cb002e) (w 0x7860fe810e802f 0x13620c8c3b10321 0x3c143834302ea 0x89400a83090032)) (q (w 0x7840c882a90196 0x924120801706d6 0xaa416180cb069a 0x9c02c827b059a) (w 0x105c0b180a30586 0x940648218802f 0x108c0ef401983d2 0x32407a81d3023e))))) (q (q (q (q (w 0x960f4821903d2 0xaa406c80f50001 0x7a40128219018a 0xb0c2088019081a) (w 0x58c0518017082e 0xf9a000c3490816 0x106a00bc3fb01c2 0xd42d340198b16)) (q (w 0x24400440258a6e 0xdc2013c1b909ee 0x16ca02cc36b0b5e 0xbd2051c133017a) (w 0x78c1b040c585b2 0x32e09281528193 0xb8a070c03b019d 0x5c4171412582d6))) (q (q (w 0x172c092416382d6 0x2440d141258422 0x7c402180ca8123 0xc00380968197) (w 0x596003816482e3 0x75207ec0fd05ed 0x81a036c19300da 0xc220bac34d0a0e)) (q (w 0x30421e4191822a 0x128428680a28183 0x21405040a385ae 0x68e07b82f2810b) (w 0x6e618a823909a1 0x28c01983cd0715 0xdac17e81f7015a 0x4fa051c13305ae)))) (q (q (q (w 0x154c1b4413381f2 0x454206413f83e6 0xb7407f84ac83ab 0x13400f805e83bf) (w 0x78603d80ce80bf 0x7a622383590859 0x67a07fc0ff00ed 0xf94213417782ee)) (q (w 0x7ce15982f2833f 0x2b20fbc28b05cd 0x12c0c2420785fa 0x4c4018c03102d2) (w 0x82e1b9819c8413 0x1c05c84db046d 0x82e10585ca8173 0x178a112c4b504bd))) (q (q (w 0x2bc06642378116 0x16742d280508493 0x1460c4810f0a76 0x81410481470751) (w 0x6c401780130662 0x24c119401380a2 0xf9a028c2d3032a 0x169410e40938ace)) (q (w 0xa1e1c084188413 0x82606c81390412 0x68a145c16f093d 0xb0409f41a38586) (w 0x83c1d385ac827f 0x10f40e083348533 0x42e0f1810a8383 0x111c21c84490806))))))))) (q (q (q (q (q (q (q (q (w 0x70629c81c0858f 0xc1a13cc27904e9 0x103402881310026 0xec13082f68027) (w 0x2cc16180d30082 0x4c604782328083 0x1440ca804101ba 0x822020c0d90432)) (q (w 0x1060ca80410262 0x8840c48325021d 0x1062168c369069e 0x54c0b582d3895e) (w 0x1040e98029021e 0x62416883650552 0x7340f742e180a2 0x54a0e6c05105c2))) (q (q (w 0x5440c542e18256 0x5ac10b82e1020e 0x2ec014840505a6 0x4ac04781d3005e) (w 0x4ac09880968257 0xfc14c412b8006 0x654087812b0166 0x4c02881890326)) (q (w 0x133201fc1cd0082 0x101420f841904aa 0xdc05d85a3063a 0xfc09b850f03a6) (w 0x135201fc051039a 0x1694020c09704c2 0x87c107848b042e 0x144001803f0b5a)))) (q (q (q (w 0x2f42d1412b8326 0xc7420381370a0a 0x107c0f1816f09ce 0x167c009841307f6) (w 0x6540c48051041e 0x2cc2fe40bd8256 0x16b410780bd04fa 0xb0416880bd80a2)) (q (w 0x25a01fc03f017a 0x167a04bc07705b6 0xc04b82a103de 0xd742c182c6812f) (w 0xc0c087828303ce 0x25c202836d04f2 0x55401f81cb06ce 0x64c0c480510026))) (q (q (w 0x1440f784cb032a 0x24a04bc03f0396 0x304108839b0926 0x53408380230316) (w 0x97c08781e7028e 0x8240f785ad043e 0x72c0eb809700ee 0x1440098155007e)) (q (w 0x17d420c40238312 0x8a049c41907de 0xfc0e481cb0b42 0x25e16c82328047) (w 0xfc1b380d905e6 0x13c205ec1950046 0x107c20b85cb055e 0x2f42d0841307f6))))) (q (q (q (q (w 0x6242cf85e103ae 0x4c0e483670046 0x4e01f81cb032a 0x122c2b881010081) (w 0xc2d6821f0026 0x64c028803f06ce 0x72c0f78023032a 0x1062009c051007e)) (q (w 0x9542b4402387de 0x111c0b781ac807f 0x127429240418892 0x162028c36b026e) (w 0x16600985a9022a 0x30205ec013036d 0xfaa060c43905b2 0x1024224804106e6))) (q (q (w 0xb6c04940418b06 0x160c060804105b2 0x21406e4041881a 0x654009804101b2) (w 0x169404b81048083 0x1042b8853b01fe 0x7f40ca830100a2 0x4c0db80590b36)) (q (w 0x10603780088027 0x14606c817f0439 0x166206805b0831 0x104a02dc32106d1) (w 0xabc1cc83db0192 0x9fc0928474810b 0x216042841303c6 0x9405785130011)))) (q (q (q (w 0xfec2c181f10a6e 0x24e1ac840f010a 0x9ca060c38b0b05 0x3260ca84b10992) (w 0xa9a049c0930181 0xcc41958003002a 0x24c20840c1822a 0x2f605e81b28127)) (q (w 0x1be036814100dd 0x1c4037813b0961 0x1b61e8800700da 0x1be16b859500ed) (w 0x104a038c38906b9 0xcc40234017802e 0x1060128040808f 0x89207fc2d90651))) (q (q (w 0xb5c1d94105843e 0x4ae05d83de820f 0x173a098c3c50821 0x4de14b82910152) (w 0x101a09dc2d90379 0x107c0ee835f0996 0x159c1e583db07f6 0x122407c82d902c6)) (q (w 0xb3c20384e6829b 0xfec20f81dd02c6 0x3e60a6848901f2 0x15aa083c1070819) (w 0x53608a820504de 0xb7c28a80f90821 0x142424440f98912 0x11541e4856682a3)))))) (q (q (q (q (q (w 0x15940a8811102ba 0x3e405e8115081a 0x16040b584890202 0xbb40c040f981f2) (w 0x454080831306d2 0x3e405e857103d6 0x3e409d81ae82a3 0x7ec087413b82a2)) (q (w 0x3e409d821709fa 0x26a02cc14d00b2 0x12740e940f984aa 0x35a09dc36b015a) (w 0x2fe06180bf0052 0xc9a0a6c2cb01a1 0x8c29640f181e2 0xb641a485c1083e))) (q (q (w 0x54616c841905b6 0xc52094c129040d 0x5761b5824b047e 0x30a0b1c49d0185) (w 0x49c0b4402f805e 0x13a093c36b027a 0xd72027c005000e 0x1da09ec0d901a6)) (q (w 0x60604782d90aa2 0x59a03cc08900f1 0x2e1b5800f0016 0x123c1ff81e3086d) (w 0x2fe05f80d0801f 0x59e09c81f505d1 0x62618a857d0635 0x5ce0b984570011)))) (q (q (q (w 0xc20c9c34d0311 0x15942ae4031826a 0x6b612985770b6a 0x9220d7c17b021d) (w 0x7c02b41bd80f6 0x4142bb4057809a 0xacc0004105818a 0x2a40ca81748393)) (q (w 0x78c27080fb0822 0x107c1fd822b063e 0xacc16082c3082e 0x170402c84130552) (w 0x4320bac1c908ea 0x4941cc83db0932 0x8cc16c851901ba 0x104c0f182a902ea))) (q (q (w 0x107c16183fb00b2 0x5d42c3410d8582 0xd2404b410d821a 0x72e019824c832b) (w 0x4ee0e783410275 0x6aa0e6c16f066d 0xcb42b741ab8242 0x10a41ac85c683a7)) (q (w 0x12040ad811f0632 0x47e1e983c908ee 0x106a0adc27d0441 0x3fc17a41318262) (w 0x3fa0eec2d901ff 0xd7416c801701b2 0x23c0ee801681ff 0x16406e835d01b2))))) (q (q (q (q (w 0x7ae11e831683bb 0x12612c80490a69 0x7be12984d5007d 0xd5c20e81510765) (w 0x6420fac359082a 0x63413941918662 0x41607b810483f7 0xcca0fec2d700ed)) (q (w 0x104a103c30d0786 0xcb40e1420980b2 0x83e16182f28387 0x85e16c80d901ba) (w 0x1072112c24104c1 0x5141fc41d383a6 0x7a40908424828b 0x178211ec41506b2))) (q (q (w 0xd1c20e423f856e 0x92e279841c8493 0xbdc126c34b0aed 0xd7400b80d902ea) (w 0x9be10482c484b3 0x105420b8085083d 0xb5c0a8825907f6 0x5141fb4085832a)) (q (w 0x514075826e828b 0xb7c03b80e881d7 0xb7c0a8807701d6 0xd6402c840e81d7) (w 0x54423a4145882a 0x6340d780ec84fb 0x51413e8595040a 0x3ae07582df02a2)))) (q (q (q (w 0x81a13ec17d0439 0x10340f48063047a 0x15841808126840f 0x5a211ec2d7005e) (w 0x95c1a08117002a 0x34c2b9823d039e 0x51c10680850ab2 0x12940c283e106a6)) (q (w 0xbac0ca836b0306 0x984122823905de 0x13140ef8484802b 0x66416c82d7002a) (w 0xd4c1a08190802b 0x60c25282270b2a 0x65400a805909ca 0x13a200ac19905b2))) (q (q (w 0x6c418441178682 0x21c2b98117068e 0xdac2728227030e 0x6541a982ef05b2) (w 0x134c29041838332 0xbbc0c181a50352 0x47c1ac819e8307 0x47e20685650316)) (q (w 0xb6420a836b0af2 0x2c08f418585ae 0x94c1b58185014a 0x90c1778015043a) (w 0x105416b82610472 0x262005c2d90306 0x874042800b0042 0xb640c182ef002a))))))) (q (q (q (q (q (q (w 0x28426780a68017 0x65400583530352 0x25c126819905de 0x34c09780c28017) (w 0x21200ac55902a6 0x83424a80150436 0x90c11c82450286 0xbbc17582d706d6)) (q (w 0x7c40f38084802b 0x25e16b812d0276 0xbe41808127040d 0xd1c2b6804f002a) (w 0x1ac2bb815b036a 0x20c032806900ce 0x43c0058253032a 0x2e1a5834d05b2))) (q (q (w 0x147c19581110359 0x324060814d081a 0xdac0998475022e 0x43c17782eb032a) (w 0xd2c1a682d705b2 0x14cc238400b8016 0xd34087800b010a 0xb6411982ef032a)) (q (w 0xf9c07383f28017 0x13e135841c802b 0x1072032c18d0839 0xbf420e4067869a) (w 0x20e19d82fe80d3 0x9d204cc3450839 0x99c20e40a78676 0x45e1a1841c81cf)))) (q (q (q (w 0x107208fc34b0839 0xe2c20e4127832e 0x4ce14e841c825b 0x107209dc33b09f5) (w 0xcec1b3405380a6 0x56e289841c8287 0x10720c1c5610839 0x9c420e418584e6)) (q (w 0x6361dd841c830f 0x1072000c0010839 0x9420e419184a2 0x65e254841c804b) (w 0x9e2051c0a30839 0xf4420e41998676 0x106020841c833f 0x1072036c06d0839))) (q (q (w 0x4a420e417582ea 0x5460a8841c8253 0x10720c9c1930839 0x138c20e41a983f6) (w 0x326064841c835b 0x10720e1c1c30839 0x96420e41c98392 0x216042841c839f)) (q (w 0x1072075c0eb0839 0xacc2f44097812e 0xbcc00582f683bf 0x4d4041832a83cf) (w 0x156406180d28107 0x47608e85468187 0x3f607e800b0bd1 0xbda09ac1470405))))) (q (q (q (q (w 0x80e00581fb8586 0x68c00580f703f5 0x3de15c80008017 0x10620b3c16701d9) (w 0x8fc03840df81be 0x1ae035824880e3 0x1102041c0830011 0x33a0d1c00f0946)) (q (w 0x61201bc02d006e 0x3bc07041b18362 0x68c007843081c3 0x36401b835c801f) (w 0xc0e38094806f 0x5ec065400380b2 0x32e078853e812b 0x3c602c81f5081d))) (q (q (w 0x68e0c4822d0359 0x71e196806900ce 0x66a0fac1ef0741 0x6140d284c7012e) (w 0x8e4294823b05e2 0xcb40c9811f0442 0x74c08c800500d2 0x66e0ca84ca8327)) (q (w 0xcb403483b30235 0x7ee0a881a58326 0x1a40c181170309 0x1c094812c830b) (w 0x7ec0d280a3030a 0x64c034832d0236 0x63403580d48147 0x240ae842f024e)))) (q (q (q (w 0x2b411a83ab0622 0x1ae0a880c90a7a 0x34c06a80f309fd 0xb401c81eb0586) (w 0x1c24e81a90312 0x5440ca808500d6 0x1640c98069065a 0x132c0e980a3022a)) (q (w 0x47c03483ec805b 0x1400e801a8073 0x164c11380970492 0x19c26a82f1021e) (w 0x92c00dc02d00d2 0x76034832d0372 0xcb400e821f09a1 0x87c029401d80d2))) (q (q (w 0xe400e83110336 0x91c121801a805b 0x6e016801d0442 0x7601a802b070d) (w 0xae1ab815104dd 0xae0158209084d 0xb72016c2d90209 0x9a403e403582a2)) (q (w 0xb3413b82848073 0x5600a841280d7 0x106203ec1510995 0x12ac2d5409785ae) (w 0xb5c174803f05ca 0x25e04b82db082a 0x824102816b0ac5 0xb5c03b82db08ea)))))) (q (q (q (q (q (w 0xefc1f3839f0822 0x77a04bc3fb012e 0x72417940a385ae 0x1b6036836c815b) (w 0x6d2064c5950819 0xa06ac087024e 0xcbc0184003800e 0x7a41f480628063)) (q (w 0x18e20a8359058a 0x21c1f0808300c9 0x13942a8820500de 0xb6c1b58307022a) (w 0x13c150408383fa 0x46e0408220820b 0x6d2094c0b50a85 0x5461bd815b0082))) (q (q (w 0x4c600c84070261 0x17ba0aec0690305 0x8dc050404d809a 0x14c06c8357081e) (w 0xe0404080fb0836 0x8d420f82ab01ca 0x14e10f828d000e 0xd5420a802b09ad)) (q (w 0x104402981db023e 0x22015c41f0702 0x36402e805f0076 0x3b402680e50702) (w 0x9c207404d85be 0xaa41b48022804f 0x17e16c82d280a7 0x52c02940e582d6)))) (q (q (q (w 0x3940118527028e 0xfea072c2d905b6 0xc7415680530402 0x124c23283370972) (w 0x106420b839b073a 0x17c2a9805281f7 0x95407d821103ae 0xb6420c82db0a4e)) (q (w 0x17e02c858480a7 0xd402980fb8826 0xd2029c2d905b6 0x8142c240fb81f6) (w 0x3ec01a816f081a 0xb6c16c80e500a6 0x104c0b782e280a7 0xd42c280e500b2))) (q (q (w 0xf5a072c2d905b6 0x46400481d70026 0xe7c1be80bd0422 0xb9423383bf0822) (w 0xfbc20f80e5082e 0x1614104841900a6 0x95416c82db006a 0xa1a009c2d90832)) (q (w 0x604215405380be 0xd4009805306ae 0x3b2029c2d905b6 0x742072c17b02f2) (w 0x3640f2818f0722 0x4c2ad810f000a 0x1616c807700a6 0x240d78057021d))))) (q (q (q (q (w 0x1dc06c835d01da 0x3ee06c821900af 0x1fc046801f0139 0x59c0f2835d0012) (w 0xb6400980d901f6 0x4741744005800a 0x364002850d06ba 0x1616c80770026)) (q (w 0x86c0be80cb01c5 0x5cc2c2401f81b2 0x6bc16d8035013b 0xb6403b801f01da) (w 0x103a065c0530026 0x12c0b48357022a 0xd41b580cb003a 0xd740d7807f05b6))) (q (q (w 0x14c03b801f01da 0x1da00ec01305b2 0xb6416d8035013a 0xd74021810e813b) (w 0x1dc00f809d01da 0x32e16c801300a6 0x2a420b802b0599 0x3b403d82c9070e)) (q (w 0x36400280cb0186 0xd7404e805705b6 0x4c0298077003e 0xd5c013402b85b2) (w 0x9040a9805d02c2 0x1cc087802b048e 0x1ec06583870186 0xb6c01a809d00ae)))) (q (q (q (w 0x7c076835d01b2 0x1402982d900ee 0x46a002c01d0026 0x134066813d0482) (w 0x14003803b02ca 0x7c1ae80ed003a 0x14c00980d906d6 0x50c002c2d900ee)) (q (w 0x1e16c82db006a 0x594067807f021d 0xd74076803b01b2 0x740d381ae803b) (w 0xdac076804b079a 0x1416c80770026 0x9f41744007800e 0x4c06c80070aae))) (q (q (w 0x1e00282d900ee 0x282002c1a70009 0x1402b808900f6 0x17c1ae800701b2) (w 0x4c16c82db006a 0xb640748286800b 0x1600280530026 0x19a003c35701ed)) (q (w 0xb4228401386ae 0x16420785dd02fe 0x434179401d81d2 0x9e06c801f800a) (w 0x103a00ec01d01be 0x4e406d8059000e 0x7409c82f3003a 0x83a003c0d9000a)))))))) (q (q (q (q (q (q (q (w 0x14056401d800a 0x43a015c0d900be 0x36410c81a700a2 0x164009840e806b) (w 0x22400180088027 0xac01a82e9000e 0x27c00882888097 0xeda026c005011a)) (q (w 0xa402680090042 0x1c06c80d101ae 0x137c015803505d2 0x4c015803505d2) (w 0xd415e82e88053 0x282014c0290056 0x12c003804d81b2 0x33425d851e8097))) (q (q (w 0x43c0fc80290292 0xd417480d90026 0x854003804b0056 0xba406c810f03f2) (w 0x4e009802b006a 0x29414480110041 0xc2cc4021800a 0x4c03d80d90042)) (q (w 0xac01a82e9000e 0x1e11785428007 0x14008800d0511 0x460018216801b) (w 0x364008808d0149 0xb54143400d801a 0x360068003000a 0x1413680b1053d)))) (q (q (q (w 0x4415180088023 0xc1ae800d000a 0xc15e835c8023 0x1c420f40118022) (w 0xd74002826d0162 0x8bc08d40138006 0x107c00482bf006e 0xd74143800d0026)) (q (w 0x882009c0110006 0x36401d822f0576 0xc076835d050e 0x3440d0814c8043) (w 0x1ec1368079057a 0x3406c80210012 0xd6c001835d050e 0xd74008801308d6))) (q (q (w 0xbca008c00d0006 0x4400282b901b2 0x37405180168027 0x4600880130006) (w 0x1612009c16f0355 0xa42010c1cf03ba 0x8ac1d183ad0046 0x7840534029849e)) (q (w 0xae10f8241048a 0x24404080e10011 0x14015822100d6 0x3b41ae800d01b2) (w 0xd60018287011e 0x1d4053821f04bd 0xa420d807d006a 0x4420b825306b6))))) (q (q (q (q (w 0xd613180270446 0x1f201bc07503fd 0x14c409b404b8332 0x93c11583a3075a) (w 0x2401d804b0836 0x98c01a841f006e 0x3b41ae825301b2 0x341118011082e)) (q (w 0xa140018027050e 0x9c1438005011e 0xd5c0ae40358006 0xd420780890502) (w 0xde0138003050e 0x87c0158075014d 0xdc142807d04be 0xd7414380d9000a))) (q (q (w 0xae01380030022 0xde11580610831 0xf6c01b828f0931 0x93c01483a3075a) (w 0x107c0ed802b0836 0x4420b841104a6 0x103c2258223004e 0x39c1414029806a)) (q (w 0x14280402b800a 0xae1ab802a806b 0x76c01183790b85 0x105c09d844b083e) (w 0xa1c01a840f0022 0x9c14182630822 0xac01480050006 0xa1c0148035081e)))) (q (q (q (w 0xc2098003004e 0x1ec044804c8047 0x9e001808901fe 0xa601180d90189) (w 0xae04785170069 0x440008357081e 0xbc243805c806b 0x8c06c80cf017e)) (q (w 0x9c004803b0022 0xa4076835d001a 0x17201bc0350006 0x43c09a814f0396) (w 0x8c06c82210a62 0x3401380090076 0x20403f803501da 0xc014835d006e))) (q (q (w 0x8840a5815e8097 0x4f4017805d021e 0xdc03f80810096 0x3b4004803b006a) (w 0xc06c802906ba 0x9c0118011001a 0x4406282868023 0x4600180d90046)) (q (w 0x8e03f81ed0199 0x6f400480b30645 0x3406c804303e2 0x3b41ae82870022) (w 0x8c08740278006 0xa1c1ae80b30047 0x9c06c80110006 0x2405780228053)))))) (q (q (q (q (q (w 0x4400680d90052 0x9c001835d050e 0x43c0c780388047 0x2405780890442) (w 0x9c011803b008a 0xc143835d01da 0xb4006c011001a 0x5a008c0030042)) (q (w 0x3640068011003a 0x1420a40038006 0x4600282dc801b 0x11d2006c3550019) (w 0x43417b4017800a 0xdac03481a2803b 0xbe4060840c8043 0xe5c1f18123052a))) (q (q (w 0x24c0df81db024a 0x107c209841508ea 0xb740ca8067021e 0x141ca85c3082e) (w 0x15fc04a4023801a 0xf9c20683fb0822 0x5dc14581e303b6 0xee41cf8493024a)) (q (w 0x107c12a81f7077e 0xb5c20c812d077a 0x11d400284150b86 0x3400280230826) (w 0xa1c10180dc8047 0x5a011c02301b2 0xfcc011801780b2 0x45403281b28047)))) (q (q (q (w 0x341de4027801a 0xb601f80628053 0x10b2017c00d00cd 0xd6421283fd01f2) (w 0x841028029083e 0x1dc017810f02f6 0x8c04b8005082a 0xd6008800d039e)) (q (w 0x105403b802708f9 0x9e0118035000a 0x43c0bd820508f9 0x1dc04b8035004e) (w 0x1420a80110046 0x11ac01982a4804f 0xaf409380090132 0x1394060808300de))) (q (q (w 0x8c03b800d000a 0x1401640338022 0xcc014802101d6 0xbc0878027001a) (w 0xaa4297402d8022 0xf3403d85ee806b 0x95401a80d3019e 0xdac0f4846b063e)) (q (w 0x8c0778077000a 0x5ec02380110086 0x1dc01080eb005a 0xcc014841f0046) (w 0xbc0878027001a 0x43c019847d0022 0x9c0028415005e 0x24043819e8043))))) (q (q (q (q (w 0x341bd812b09ea 0x11d4008802300ee 0x1da002c021000a 0x16002802301e2) (w 0x3404280f30405 0x1600b80050046 0x132a006c40d0766 0x141b64011800a)) (q (w 0x1405a8006802f 0x1408081f2800f 0x8e09981ac8043 0x103c013c00308e5) (w 0xb6203841e8053 0xfea017c25b0569 0x107c04d80338bd6 0x112c20d841104aa))) (q (q (w 0x16420784190022 0xf9c017841e806b 0x3e41fd80f5000a 0xd42258411083e) (w 0xbe20c80110836 0xbc201ac0050505 0x142ba4037800a 0xee00284b28073)) (q (w 0x177a01fc0050171 0x140364043800a 0x11e0028128808b 0xd8a002c0050209) (w 0x12e20685b50aca 0x1362026c1130819 0x55401f405182aa 0xc6018840c807f)))) (q (q (q (w 0x12a029c0e50819 0xc20a404b82aa 0x103c013802e80af 0x96c083402780b2) (w 0xca010c02107ce 0x8420b801909c2 0x8620f84070836 0x8428a825b0019)) (q (w 0xb7c208841b083e 0x86013844b0022 0x103a013c3930525 0x104c010c0590042) (w 0x106c009841e805f 0x10441ab83bd005e 0x103c009c011001a 0x4441a885d48067))) (q (q (w 0x107c25f845502b2 0x34090816f06ea 0x104401784190836 0x17600880210066) (w 0x106c1ba83bd083d 0x3420884130832 0x176010801100ba 0x1a40e381b10385)) (q (w 0x18608680fc80bf 0x8a41a88463021d 0x4340138297083e 0x71419e841707f6) (w 0x172c1cb838d08da 0x16c08740278156 0x75c00783510582 0xcb428e8411004e))))))) (q (q (q (q (q (q (w 0x9e017800b0042 0x15dc12e82650075 0xee02e82b309aa 0x5bc23081210835) (w 0x16c0ec83fa80b7 0x9c01d84110156 0x1054006800b005e 0x79a013c05d06aa)) (q (w 0x16e062803b844a 0x115422d80110835 0x40c16181ef0672 0x62c2b2841100b6) (w 0xd5420a802b004e 0x17400680330042 0x6e0e3801a804f 0x107c24f8253006d))) (q (q (w 0xe6c249841b02ea 0x3c017816f0b96 0x9c00d8021077a 0x174005805d001a) (w 0xce422a804a801f 0x6c00780210316 0xae006805d004e 0xac12982b3006d)) (q (w 0x4c420f402b80ba 0xac017816f077a 0x1594013805d0036 0x15a007c00d001e) (w 0x6da00dc00f06aa 0x10a013c08b009a 0x2c06e80fd04f6 0x3b401d801c8057)))) (q (q (q (w 0x7600780d90042 0x2408780310af5 0x9c1958053010e 0x75417185f70192) (w 0x8414380030536 0x9e009800f081e 0x4240f582cd0279 0x58c01e812f0462)) (q (w 0x43c0c4805f0012 0x71c034806701aa 0xef400180d9065a 0xa1c272835d0036) (w 0x3c207801d0042 0xf240e0402f8026 0x1c20b829507c6 0x21c004811f0442))) (q (q (w 0x13940138411036e 0xef420f802f0836 0x103c143835d0036 0x1e00780210026) (w 0x8a40c380470011 0xa5418782f9082e 0x5641c283dd0b1e 0x48418f80070222)) (q (w 0x1044272802f0836 0x6c1de841f004e 0x4c207828706ba 0x74015800f0042) (w 0x1e00780d90042 0x7b4003400f837e 0x6e05d80068027 0x1a00ec0b7000d))))) (q (q (q (q (w 0x7c4003402186f6 0xae1bf8006804f 0x1a017c191000d 0x1440034025804a) (w 0xce0cb80068063 0x24a01dc03f000d 0x2f4003400f801e 0xfe0cf8006807b)) (q (w 0x1a020c041000d 0x56c0034043827e 0x1160228006808f 0x52003c151000d) (w 0x43a005c0dd0016 0x7a009c0270026 0x15400ac4190a2a 0x1242218014803f))) (q (q (w 0x106c00684170032 0x5c182803c802b 0x149a01ec585004f 0xac408540438086) (w 0x12e01e83bc8093 0x3420382130339 0xa1c008804b083e 0x104c20781bb0832)) (q (w 0x84c0e6404d87e6 0x107c01b8253080e 0x11d401183bd0002 0xfcc0dd800d007a) (w 0x1342098029081e 0x75c00340378022 0xf400684070416 0x12c209841f0832)))) (q (q (q (w 0x13601b8011050e 0x9412981d709b9 0xbc000800909aa 0xc7c0b780450046) (w 0xf420d804b083e 0xdc209800d0006 0xc2001c04d0022 0x84006803f02e2)) (q (w 0x11c0044025807a 0x107c00784170036 0x2c01e80450086 0x4401b8025009a) (w 0x127a001c003082a 0xe2004c30f02ae 0x3402c803b009e 0x2e01e80030022))) (q (q (w 0xf8c24980090029 0x17441da83b90902 0xc00584170032 0x12c20f841b001a) (w 0x16423a82550022 0x16d40fa40098006 0x7c00084170aca 0x106401e800d0046)) (q (w 0x107c016800908ea 0x4402580590836 0xc02c80290006 0xf415e80048003) (w 0xfbc0634003803a 0x12423a83fb0006 0x34025841f080e 0x4420d84190826)))))) (q (q (q (w 0xf40a0812c8007 0x6c0078416800b 0x105420f80050066 0x130c0258237000e) (w 0xf40108001036a 0x1601480038006 0x6d427280130081 0x8400181cf0002)) (q (w 0x105a001c03d000a 0x8c0f785650742 0x5b401e847502ea 0x34000806107ce) (w 0x12c209841b083e 0x601380030022 0x45c0154003828a 0x19c181810f006a))) (w 0xc000803d002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570519 : (runProg 5 (evenMask 217) (s2570519,get4 s2570519 0) p2570519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h15 h39 h59 h79 h92 h95 h108 h115 h124 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u122 := (R (R u124 (R (R (R Z3120 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3122 u92 92) u108 108) u123 123) 124) u128 128)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u58 := (R u122 Z2965 122)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have good : Claims4 f s2570519 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1546,Z3946,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z498,Z2211,Z498,Z498⟩,⟨Z823,(R u116 (R u115 Z2624 115) 116),Z823,Z823⟩,⟨(R (R Z1231 u84 84) u120 120),Z3525,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z4019,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R (R Z614 u92 92) u108 108),(R Z2325 u125 125),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1038,Z2788,Z1038,Z1038⟩,⟨(R u82 Z1319 82),Z3680,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z282,(R u98 Z1942 98),Z4078,Z282⟩,⟨(R Z668 u79 79),Z2367,(R Z668 u79 79),(R Z668 u79 79)⟩,⟨(R u82 Z1107 82),(R u122 Z2947 122),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1455,Z3774,Z1455,Z1455⟩⟩,⟨⟨Z405,(R (R (R Z2060 u100 100) u103 103) u120 120),Z405,Z405⟩,⟨Z791,Z2450,Z791,Z791⟩,⟨Z1167,(R (R (R Z3200 u58 58) u61 61) u64 64),Z1167,Z1167⟩,⟨Z1515,Z3879,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1606,Z3958,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z542,(R (R Z2221 u108 108) u123 123),Z542,Z542⟩,⟨(R Z827 u79 79),(R (R u115 Z2646 115) u123 123),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1262,Z3543,Z1262,Z1262⟩⟩,⟨⟨(R u65 Z225 65),Z1852,Z4040,(R u65 Z225 65)⟩,⟨Z618,Z2329,Z618,Z618⟩,⟨Z1053,(R (R Z2801 u114 114) u120 120),Z1053,Z1053⟩,⟨(R u122 (R u82 Z1334 82) 122),Z3688,(R u122 (R u82 Z1334 82) 122),(R u122 (R u82 Z1334 82) 122)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1949 98),Z4123,(R u39 Z310 39)⟩,⟨Z701,Z2374,Z701,Z701⟩,⟨(R u82 Z1114 82),(R u124 (R u122 Z2992 122) 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1478,Z3826,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z440 65),Z2094,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z795,(R Z2461 u64 64),Z795,Z795⟩,⟨(R Z1181 u95 95),(R (R Z3227 u125 125) u128 128),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1529,Z3900,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1630 u31 31) u64 64),(R (R Z3965 u15 15) u79 79),(R u65 Z118 65)⟩,⟨Z554,(R (R Z2297 u47 47) u61 61),Z554,Z554⟩,⟨Z917,Z2736,Z917,Z917⟩,⟨Z1268,Z3595,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z232 65),Z1888,Z4050,(R u65 Z232 65)⟩,⟨Z651,Z2345,Z651,Z651⟩,⟨Z1063,(R u127 (R u115 Z2850 115) 127),Z1063,Z1063⟩,⟨Z1381,Z3739,Z1381,Z1381⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R u39 Z1982 39) u47 47) u55 55),Z4138,(R (R Z350 u79 79) u103 103)⟩,⟨Z720,Z2378,Z720,Z720⟩,⟨(R u82 Z1121 82),(R u124 (R u122 Z3004 122) 124),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3831,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),Z2109,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z815,(R (R Z2482 u108 108) u128 128),Z815,Z815⟩,⟨(R u56 Z1192 56),Z3328,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1534,Z3909,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3972 u15 15) u79 79),(R u65 Z128 65)⟩,⟨(R Z564 u79 79),Z2306,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u115 Z963 115),(R Z2750 u125 125),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨Z1280,Z3615,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1932 98),Z4068,(R u65 Z239 65)⟩,⟨Z663,Z2359,Z663,Z663⟩,⟨(R Z1070 u81 81),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3761,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z401,(R u56 (R u39 Z2021 39) 56),Z401,Z401⟩,⟨Z777,(R u127 Z2414 127),Z777,Z777⟩,⟨(R (R Z1151 u31 31) u55 55),(R u63 (R u59 Z3037 59) 63),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1503,Z3873,Z1503,Z1503⟩⟩,⟨⟨Z455,(R u122 (R u98 Z2151 98) 122),Z455,Z455⟩,⟨Z819,Z2488,Z819,Z819⟩,⟨Z1210,Z3341,Z1210,Z1210⟩,⟨Z1540,Z3931,Z1540,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1548,Z3950,(R u65 Z24 65)⟩,⟨(R Z509 u66 66),(R (R Z2217 u108 108) u123 123),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R Z824 u79 79),(R u116 (R u115 Z2626 115) 116),(R Z824 u79 79),(R Z824 u79 79)⟩,⟨(R (R Z1233 u84 84) u120 120),Z3536,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z1746,Z4025,(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R (R Z615 u92 92) u108 108),(R Z2326 u125 125),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1044 u17 17),Z2789,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u82 Z1322 82),Z3682,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z287,(R u98 Z1943 98),Z4114,Z287⟩,⟨(R Z670 u79 79),Z2368,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u82 Z1108 82),(R u122 Z2948 122),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3801,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z424 1),Z2064,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z792,(R (R Z2458 u47 47) u64 64),Z792,Z792⟩,⟨(R Z1177 u95 95),(R (R Z3201 u61 61) u64 64),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1516,Z3881,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1620,Z3960,(R u65 Z115 65)⟩,⟨Z546,Z2230,Z546,Z546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2721 u55 55) u61 61),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1264,Z3582,Z1264,Z1264⟩⟩,⟨⟨(R u65 Z226 65),(R u39 Z1866 39),Z4041,(R u65 Z226 65)⟩,⟨Z628,Z2332,Z628,Z628⟩,⟨Z1057,(R (R Z2805 u114 114) u120 120),Z1057,Z1057⟩,⟨(R u59 Z1345 59),Z3733,(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨Z329,(R u98 Z1950 98),Z4124,Z329⟩,⟨Z713,Z2375,Z713,Z713⟩,⟨(R u82 Z1115 82),(R u124 (R u122 Z2994 122) 124),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1479,Z3827,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z441 65),Z2102,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z796,Z2463,Z796,Z796⟩,⟨Z1182,(R u127 Z3260 127),Z1182,Z1182⟩,⟨Z1530,Z3901,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1631 u31 31) u64 64),(R (R Z3966 u15 15) u79 79),(R u65 Z125 65)⟩,⟨Z558,(R (R Z2299 u47 47) u61 61),Z558,Z558⟩,⟨Z960,Z2739,Z960,Z960⟩,⟨Z1273,Z3596,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z233 65),Z1898,Z4056,(R u65 Z233 65)⟩,⟨Z652,Z2356,Z652,Z652⟩,⟨Z1064,(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z1064,Z1064⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3741,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2011,Z4140,(R (R Z351 u79 79) u103 103)⟩,⟨Z721,Z2379,Z721,Z721⟩,⟨Z1126,(R u122 (R Z3016 u114 114) 122),Z1126,Z1126⟩,⟨(R (R Z1497 u95 95) u125 125),Z3832,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2112 u97 97),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z816,(R (R Z2484 u108 108) u128 128),Z816,Z816⟩,⟨(R u56 Z1197 56),Z3335,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1535,(R (R Z3919 u15 15) u79 79),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1656 u95 95) u128 128),(R (R Z3976 u15 15) u79 79),(R u65 Z129 65)⟩,⟨Z565,Z2317,Z565,Z565⟩,⟨(R (R Z964 u81 81) u84 84),(R Z2752 u125 125),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1282 u81 81),Z3617,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z275,(R u98 Z1936 98),Z4069,Z275⟩,⟨Z664,Z2362,Z664,Z664⟩,⟨(R Z1072 u81 81),Z2912,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1400,Z3762,Z1400,Z1400⟩⟩,⟨⟨Z402,(R u56 Z2031 56),Z402,Z402⟩,⟨Z788,(R u127 Z2420 127),Z788,Z788⟩,⟨(R (R Z1153 u31 31) u55 55),Z3177,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1504,Z3874,Z1504,Z1504⟩⟩,⟨⟨Z486,(R u122 (R u98 Z2160 98) 122),Z486,Z486⟩,⟨Z820,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z820,Z820⟩,⟨Z1211,Z3445,Z1211,Z1211⟩,⟨Z1541,(R (R Z3940 u15 15) u79 79),Z1541,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1551,Z3951,(R u65 Z25 65)⟩,⟨(R Z510 u66 66),(R (R Z2219 u108 108) u123 123),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z825 u79 79),(R u116 (R u115 Z2627 115) 116),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1234 u84 84) u120 120),Z3538,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z205 1),(R u115 Z1792 115),Z4034,(R u1 Z205 1)⟩,⟨(R (R Z616 u92 92) u108 108),(R Z2327 u125 125),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1051,Z2799,Z1051,Z1051⟩,⟨(R u122 (R u82 Z1323 82) 122),Z3684,(R u122 (R u82 Z1323 82) 122),(R u122 (R u82 Z1323 82) 122)⟩⟩,⟨⟨Z288,(R u98 Z1944 98),Z4115,Z288⟩,⟨Z671,Z2369,Z671,Z671⟩,⟨(R u82 Z1109 82),Z2958,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3803,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z434 65),Z2091,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z793,(R (R Z2459 u47 47) u64 64),Z793,Z793⟩,⟨(R Z1179 u95 95),(R u122 Z3220 122),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1527,Z3896,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1628 u31 31) u64 64),(R (R Z3963 u15 15) u79 79),(R u65 Z116 65)⟩,⟨Z547,Z2276,Z547,Z547⟩,⟨(R u82 Z910 82),(R (R Z2722 u55 55) u61 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1265,Z3589,Z1265,Z1265⟩⟩,⟨⟨(R u65 Z227 65),Z1886,Z4045,(R u65 Z227 65)⟩,⟨(R Z639 u15 15),Z2333,(R Z639 u15 15),(R Z639 u15 15)⟩,⟨Z1058,(R u127 (R u115 Z2843 115) 127),Z1058,Z1058⟩,⟨(R u59 Z1350 59),Z3735,(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩,⟨⟨Z332,Z1955,Z4132,Z332⟩,⟨Z718,Z2376,Z718,Z718⟩,⟨(R u82 Z1119 82),(R u124 (R u122 Z2995 122) 124),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1490,Z3829,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z443 65),Z2103,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z797,Z2465,Z797,Z797⟩,⟨Z1190,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1190,Z1190⟩,⟨Z1532,Z3903,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1653 u92 92) u95 95),(R (R Z3970 u15 15) u79 79),(R u65 Z126 65)⟩,⟨(R Z559 u79 79),(R (R Z2300 u47 47) u61 61),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u115 Z961 115),(R Z2747 u125 125),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1274,Z3613,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1900 u97 97) u103 103),Z4060,(R u65 Z237 65)⟩,⟨Z653,Z2357,Z653,Z653⟩,⟨Z1065,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z1065,Z1065⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3758,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u56 (R u39 Z2019 39) 56),Z353,Z353⟩,⟨Z722,Z2380,Z722,Z722⟩,⟨Z1129,(R u63 (R u59 Z3030 59) 63),Z1129,Z1129⟩,⟨(R (R Z1499 u95 95) u125 125),Z3854,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2115 u97 97),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z817,(R (R Z2486 u108 108) u128 128),Z817,Z817⟩,⟨(R u56 Z1200 56),Z3337,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1538,Z3924,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3978 u15 15) u79 79),(R u65 Z130 65)⟩,⟨(R Z612 u92 92),(R Z2323 u125 125),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u18 Z981 18),Z2753,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1285 u81 81),Z3618,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z276,(R u98 Z1937 98),Z4070,Z276⟩,⟨(R Z666 u79 79),Z2364,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R Z1074 u81 81),(R u59 Z2928 59),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z1418 u60 60),Z3763,(R Z1418 u60 60),(R Z1418 u60 60)⟩⟩,⟨⟨Z403,Z2052,Z403,Z403⟩,⟨Z789,(R (R Z2430 u79 79) u103 103),Z789,Z789⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z3198 u58 58) u61 61) u64 64),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1510,Z3875,Z1510,Z1510⟩⟩,⟨⟨Z489,(R u122 (R u98 Z2163 98) 122),Z489,Z489⟩,⟨Z821,(R u115 Z2525 115),Z821,Z821⟩,⟨Z1216,Z3489,Z1216,Z1216⟩,⟨Z1542,Z3944,Z1542,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1552,Z3952,(R u65 Z28 65)⟩,⟨Z541,(R (R Z2220 u108 108) u123 123),Z541,Z541⟩,⟨(R Z826 u79 79),(R u116 (R u115 Z2630 115) 116),(R Z826 u79 79),(R Z826 u79 79)⟩,⟨Z1235,Z3542,Z1235,Z1235⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1794 u97 97) u100 100) u103 103),Z4035,(R u1 Z211 1)⟩,⟨(R (R Z617 u92 92) u108 108),(R Z2328 u125 125),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1052,(R (R Z2800 u114 114) u120 120),Z1052,Z1052⟩,⟨(R u122 (R u82 Z1332 82) 122),Z3686,(R u122 (R u82 Z1332 82) 122),(R u122 (R u82 Z1332 82) 122)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1948 98),Z4119,(R u39 Z307 39)⟩,⟨Z698,Z2370,Z698,Z698⟩,⟨(R u82 Z1113 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3808,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z437 65),Z2093,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z794,(R (R Z2460 u47 47) u64 64),Z794,Z794⟩,⟨(R Z1180 u95 95),(R u122 Z3222 122),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1528,(R (R Z3897 u15 15) u79 79),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1629 u31 31) u64 64),(R (R Z3964 u15 15) u79 79),(R u65 Z117 65)⟩,⟨Z548,Z2283,Z548,Z548⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114),(R (R Z2724 u55 55) u61 61),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114),(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114)⟩,⟨Z1267,Z3591,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z231 65),Z1887,Z4049,(R u65 Z231 65)⟩,⟨Z650,Z2339,Z650,Z650⟩,⟨Z1059,(R u127 Z2847 127),Z1059,Z1059⟩,⟨(R u59 Z1356 59),Z3738,(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R u39 Z1979 39) u47 47) u55 55),Z4136,(R (R Z348 u79 79) u103 103)⟩,⟨Z719,Z2377,Z719,Z719⟩,⟨(R u82 Z1120 82),(R u124 (R u122 Z3003 122) 124),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3830,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z2106,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z814,Z2470,Z814,Z814⟩,⟨(R u56 Z1191 56),Z3321,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1533,Z3907,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3971 u15 15) u79 79),(R u65 Z127 65)⟩,⟨(R Z560 u79 79),(R (R Z2302 u47 47) u61 61),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u115 Z962 115),(R Z2748 u125 125),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1277,Z3614,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1901 u97 97) u103 103),Z4064,(R u65 Z238 65)⟩,⟨Z654,Z2358,Z654,Z654⟩,⟨Z1069,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1069,Z1069⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3759,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z400,(R u39 Z2020 39),Z400,Z400⟩,⟨Z723,(R u127 Z2411 127),Z723,Z723⟩,⟨Z1132,(R u63 (R u59 Z3031 59) 63),Z1132,Z1132⟩,⟨Z1500,Z3868,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2148 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z818,(R (R Z2487 u108 108) u128 128),Z818,Z818⟩,⟨(R u56 Z1202 56),Z3339,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z1539,Z3925,Z1539,Z1539⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1739 98),(R (R Z3980 u15 15) u79 79),Z172⟩,⟨(R Z613 u108 108),Z2324,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1023,(R u56 Z2755 56),Z1023,Z1023⟩,⟨(R Z1286 u81 81),Z3619,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z281,(R u98 Z1938 98),Z4074,Z281⟩,⟨(R Z667 u79 79),Z2365,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨(R u82 Z1103 82),(R u122 Z2946 122),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1447,Z3764,Z1447,Z1447⟩⟩,⟨⟨Z404,(R (R (R Z2058 u100 100) u103 103) u120 120),Z404,Z404⟩,⟨Z790,Z2435,Z790,Z790⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R (R Z3199 u58 58) u61 61) u64 64),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1513,Z3877,Z1513,Z1513⟩⟩,⟨⟨Z497,Z2170,Z497,Z497⟩,⟨Z822,(R (R (R Z2539 u81 81) u97 97) u114 114),Z822,Z822⟩,⟨Z1222,Z3496,Z1222,Z1222⟩,⟨Z1545,Z3945,Z1545,Z1545⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570519 ok2570519)
