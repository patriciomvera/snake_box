import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 155655) (lf 8120639541) (lf 136905372803241) (lf 1179664)) (node (lf 720655664502898824) (lf 14564270279) (lf 68727597867123) (lf 720655664502898824)) (node (lf 85837127663781805736280084) (lf 50033618214931) (lf 3449251) (lf 85837127663781805736280084)) (node (lf 12684992683) (lf 12765570287955625000986) (lf 3359067) (lf 12684992683))) (node (node (lf 13355835527) (lf 499757) (lf 129758144512170) (lf 117661569302606)) (node (lf 14161436819) (lf 12175328519691929477130) (lf 136905641074869) (lf 14161436819)) (node (lf 1318945) (lf 1089988771796639890) (lf 3260709) (lf 1318945)) (node (lf 1450033) (lf 121510733455517) (lf 3424615) (lf 1450033))) (node (node (lf 11476770955) (lf 1441222253529661472) (lf 139104127639757) (lf 1884262)) (node (lf 118207768879251) (lf 630859) (lf 136904768684216) (lf 118207768879251)) (node (lf 15503515783) (lf 9003002018649834406036) (lf 3522871) (lf 15503515783)) (node (lf 7717953587) (lf 63229100089443) (lf 3457393) (lf 7717953587))) (node (node (lf 1140973579) (lf 113812943986823) (lf 16175169712) (lf 1140973579)) (node (lf 6107144219) (lf 113813078204559) (lf 1139544861982818492) (lf 6107144219)) (node (lf 1400875) (lf 66526426882121) (lf 3342661) (lf 1400875)) (node (lf 16443220149) (lf 127558852821158) (lf 3539321) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 136901614182553) (lf 1117020816129196200) (lf 113259898847256)) (node (lf 792721505079361672) (lf 14564270217) (lf 68727597867093) (lf 792721505079361672)) (node (lf 8117288054694580748428) (lf 12470512453668838203410) (lf 3383707) (lf 8117288054694580748428)) (node (lf 12684992653) (lf 120960977617098) (lf 3490139) (lf 12684992653))) (node (node (lf 84122371432583) (lf 8389107757) (lf 1941613) (lf 128656685744206)) (node (lf 86321931657363) (lf 129207314784459) (lf 1135043461982617780) (lf 86321931657363)) (node (lf 2214830105) (lf 6241820755) (lf 3211559) (lf 2214830105)) (node (lf 7583703081) (lf 139103053717661) (lf 3342697) (lf 7583703081))) (node (node (lf 13624270987) (lf 1679561) (lf 139104396091565) (lf 2031736)) (node (lf 1253401) (lf 7315628109) (lf 68727329235005) (lf 1253401)) (node (lf 7046766631) (lf 12617996333166656798742) (lf 3506491) (lf 7046766631)) (node (lf 133602810945683) (lf 133606435250403) (lf 3473779) (lf 133602810945683))) (node (node (lf 5301723143) (lf 127008023109831) (lf 64329148555315) (lf 5301723143)) (node (lf 221195) (lf 113813011087502) (lf 8658067569) (lf 221195)) (node (lf 15772000427) (lf 119311441764505) (lf 3457359) (lf 15772000427)) (node (lf 3422871575) (lf 66528037642343) (lf 3391869) (lf 3422871575)))) (node (node (node (lf 2617368583) (lf 3422904347) (lf 58830516477995) (lf 138548666662936)) (node (lf 5570256915) (lf 50033081294923) (lf 13724936103172250435636) (lf 5570256915)) (node (lf 2214813719) (lf 133605361361107) (lf 3408159) (lf 2214813719)) (node (lf 11879669903) (lf 120410617757850) (lf 3318163) (lf 11879669903))) (node (node (lf 900812294652502150) (lf 139100905906333) (lf 68726792478765) (lf 119861129461846)) (node (lf 204823) (lf 120410416439435) (lf 13872528070710125199416) (lf 204823)) (node (lf 1482921) (lf 7852499029) (lf 3309867) (lf 1482921)) (node (lf 16174686381) (lf 1135028616360984732) (lf 3457387) (lf 16174686381))) (node (node (lf 7453250302387237781643) (lf 1630279) (lf 1135037413930401964) (lf 138553901154406)) (node (lf 119307280490633) (lf 15906611405) (lf 14020102025498287898684) (lf 119307280490633)) (node (lf 12416524455) (lf 118211661586583) (lf 3408193) (lf 12416524455)) (node (lf 7852204085) (lf 1892455) (lf 3228021) (lf 7852204085))) (node (node (lf 9731956871) (lf 963883583378350214) (lf 1666395641519685682) (lf 9731956871)) (node (lf 6107127819) (lf 7583948817) (lf 1056881) (lf 6107127819)) (node (lf 1417261) (lf 136903762026649) (lf 3342673) (lf 1417261)) (node (lf 170427658059798) (lf 66528037642281) (lf 3408255) (lf 170427658059798)))) (node (node (node (lf 11208302727) (lf 172627352436762) (lf 130307900334283) (lf 126454307012636)) (node (lf 12013723795) (lf 58829174300683) (lf 139104664576213) (lf 12013723795)) (node (lf 1288081172622163990) (lf 133605092909203) (lf 3522847) (lf 1288081172622163990)) (node (lf 1400999) (lf 68725718605853) (lf 3260771) (lf 1400999))) (node (node (lf 2885902347) (lf 4094107681) (lf 13429788193594314162220) (lf 128657491050586)) (node (lf 5838659603) (lf 1053955576194228362) (lf 136905641238713) (lf 5838659603)) (node (lf 6912548903) (lf 14295916693) (lf 3408183) (lf 6912548903)) (node (lf 132503030833297) (lf 6376054863) (lf 3244397) (lf 132503030833297))) (node (node (lf 112710479126669) (lf 47834057990151) (lf 13577380161132188991536) (lf 136355548954736)) (node (lf 7969822190145161576584) (lf 5302214671) (lf 139104597409980) (lf 7969822190145161576584)) (node (lf 15637815465) (lf 118761685827734) (lf 3178821) (lf 15637815465)) (node (lf 16443154611) (lf 1612345298024710182) (lf 3252619) (lf 16443154611))) (node (node (lf 13892706439) (lf 5973286983) (lf 134156727763122) (lf 13892706439)) (node (lf 119857237680274) (lf 50033618231379) (lf 3227907) (lf 119857237680274)) (node (lf 4094042157) (lf 1794139) (lf 3473751) (lf 4094042157)) (node (lf 466969) (lf 132506789404841) (lf 3539327) (lf 466969))))) (node (node (node (node (lf 141838208024582) (lf 8120639529) (lf 132506789159081) (lf 131951059927056)) (node (lf 792713258540826760) (lf 15638012103) (lf 66528306159701) (lf 792713258540826760)) (node (lf 103914386186389) (lf 63227757748243) (lf 3482023) (lf 103914386186389)) (node (lf 15906218155) (lf 12765570287955624935450) (lf 3391835) (lf 15906218155))) (node (node (lf 11208417415) (lf 499741) (lf 1062978719843958954) (lf 119860592590926)) (node (lf 7748434236364146507923) (lf 120410416455883) (lf 139104664330421) (lf 7748434236364146507923)) (node (lf 270365) (lf 1089990970819895442) (lf 3309861) (lf 270365)) (node (lf 3288702993) (lf 139103053766861) (lf 3457383) (lf 3288702993))) (node (node (lf 13624254603) (lf 1441222253261226016) (lf 139104127639725) (lf 1917034)) (node (lf 118207768879239) (lf 6241755211) (lf 1121530463204868280) (lf 118207768879239)) (node (lf 126455112851590) (lf 1761367) (lf 3359035) (lf 126455112851590)) (node (lf 417811) (lf 194620672491619) (lf 3482023) (lf 417811))) (node (node (lf 1140973575) (lf 127008023060679) (lf 16175136944) (lf 1140973575)) (node (lf 6107144219) (lf 13893189830) (lf 1056863) (lf 6107144219)) (node (lf 7181017131) (lf 12691760790363645214744) (lf 3244363) (lf 7181017131)) (node (lf 16443154581) (lf 127558852591782) (lf 3187075) (lf 16443154581)))) (node (node (node (lf 9799024774) (lf 101716906541208) (lf 1117024664621220008) (lf 119856968712216)) (node (lf 1204243) (lf 15638012041) (lf 68727597867061) (lf 1204243)) (node (lf 8117414157133615939732) (lf 120410953392339) (lf 3244303) (lf 8117414157133615939732)) (node (lf 15906349229) (lf 990912328639266970) (lf 3539291) (lf 15906349229))) (node (node (lf 110511187370119) (lf 8389107741) (lf 68727060930667) (lf 131955220676686)) (node (lf 99516339658901) (lf 120410282221707) (lf 2039929) (lf 99516339658901)) (node (lf 88521223381137) (lf 7852433491) (lf 3309863) (lf 88521223381137)) (node (lf 7583703057) (lf 139103053652125) (lf 3359083) (lf 7583703057))) (node (node (lf 11476885643) (lf 1745097) (lf 132507057627309) (lf 2064508)) (node (lf 84122774184073) (lf 14832738507) (lf 14020102025498824900700) (lf 84122774184073)) (node (lf 3825606697) (lf 12617996332616565440534) (lf 3522875) (lf 3825606697)) (node (lf 12081062034) (lf 15705358563) (lf 3506547) (lf 12081062034))) (node (node (lf 9961593089371192508422) (lf 118211393151111) (lf 63228563054643) (lf 9961593089371192508422)) (node (lf 6107127819) (lf 7583948877) (lf 1056893) (lf 6107127819)) (node (lf 129204227498123) (lf 136903762043081) (lf 3490127) (lf 129204227498123)) (node (lf 170428060811302) (lf 62129454243913) (lf 3416479) (lf 170428060811302)))) (node (node (node (lf 4764852231) (lf 1414163271698956314) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 5570453523) (lf 58829174317131) (lf 139104933028083) (lf 5570453523)) (node (lf 2214813711) (lf 133604958691475) (lf 3440927) (lf 2214813711)) (node (lf 1450151) (lf 1810525) (lf 3514795) (lf 1450151))) (node (node (lf 1812062219) (lf 103915929829532) (lf 68727060930637) (lf 1753174)) (node (lf 5838675991) (lf 129206509461643) (lf 13872528070710125068344) (lf 5838675991)) (node (lf 1482925) (lf 14564368595) (lf 3326251) (lf 1482925)) (node (lf 11879653521) (lf 6376087639) (lf 3506539) (lf 11879653521))) (node (node (lf 86321394720907) (lf 56630151028807) (lf 1135039063399170220) (lf 131957099724906)) (node (lf 6789122479188201341064) (lf 15906480269) (lf 139104664527069) (lf 6789122479188201341064)) (node (lf 11342766217) (lf 118761685926086) (lf 3440961) (lf 11342766217)) (node (lf 12416622771) (lf 1612345848116297798) (lf 3277173) (lf 12416622771))) (node (node (lf 113809185431687) (lf 1035941177416278150) (lf 1666395090623021106) (lf 113809185431687)) (node (lf 120407060603027) (lf 1513252360850833424) (lf 3162371) (lf 120407060603027)) (node (lf 3288703019) (lf 136903761928345) (lf 3293523) (lf 3288703019)) (node (lf 1515577) (lf 13282196226605859799080) (lf 3441023) (lf 1515577)))) (node (node (node (lf 13355786375) (lf 172626681348122) (lf 130307900137643) (lf 128653330300956)) (node (lf 14161207443) (lf 58829979607051) (lf 139104664576181) (lf 14161207443)) (node (lf 1288081172622163982) (lf 133605361344659) (lf 3178789) (lf 1288081172622163982)) (node (lf 1400975) (lf 12839352759550854397980) (lf 3309923) (lf 1400975))) (node (node (lf 5033385995) (lf 3825606689) (lf 139104396091627) (lf 131956025983066)) (node (lf 188423) (lf 1053962173263995018) (lf 136905574121688) (lf 188423)) (node (lf 6912532487) (lf 14832836821) (lf 3424567) (lf 6912532487)) (node (lf 132503030800529) (lf 778327) (lf 3342701) (lf 132503030800529))) (node (node (lf 918828891648401546) (lf 56630151012359) (lf 132507057856689) (lf 138554572243056)) (node (lf 7969822190145161560200) (lf 5302181903) (lf 139104597278908) (lf 7969822190145161560200)) (node (lf 15637881001) (lf 118211594469526) (lf 3195205) (lf 15637881001)) (node (lf 12685090997) (lf 128108608643271) (lf 3375481) (lf 12685090997))) (node (node (lf 1187857) (lf 7047028807) (lf 1099011914909499570) (lf 1187857)) (node (lf 119857237680266) (lf 63227757764691) (lf 3293443) (lf 119857237680266)) (node (lf 7315267629) (lf 51133398278219) (lf 3490135) (lf 7315267629)) (node (lf 991289) (lf 136904835915977) (lf 113259361976336) (lf 991289))))) (node (node (node (node (lf 1138823) (lf 8120639513) (lf 136904835670185) (lf 138548129792016)) (node (lf 792721505079378060) (lf 13490512009) (lf 66528306159669) (lf 792721505079378060)) (node (lf 121506572181645) (lf 63228026183699) (lf 3514795) (lf 121506572181645)) (node (lf 12685025453) (lf 12765570287405265141786) (lf 3440987) (lf 12685025453))) (node (node (lf 13355901063) (lf 1024061) (lf 129758144315562) (lf 1687630)) (node (lf 29139004497941) (lf 129206509478091) (lf 1117027414004367540) (lf 29139004497941)) (node (lf 270361) (lf 1744981) (lf 3326245) (lf 270361)) (node (lf 7583703085) (lf 121510733389981) (lf 3506535) (lf 7583703085))) (node (node (lf 10403045515) (lf 630857) (lf 130307900154029) (lf 1966192)) (node (lf 83573018345606) (lf 7315497035) (lf 2072701) (lf 83573018345606)) (node (lf 3288670247) (lf 12617996333166656897094) (lf 3391803) (lf 3288670247)) (node (lf 942131) (lf 194621209362531) (lf 3391859) (lf 942131))) (node (node (lf 5301739535) (lf 118210990497927) (lf 132506990739632) (lf 5301739535)) (node (lf 221203) (lf 13893189774) (lf 25636634718) (lf 221203)) (node (lf 7181000715) (lf 12691900403601361141784) (lf 3342667) (lf 7181000715)) (node (lf 3825623079) (lf 127008761233574) (lf 3219847) (lf 3825623079)))) (node (node (node (lf 1105927) (lf 4094058539) (lf 1925227) (lf 1245208)) (node (lf 3422740499) (lf 1044953874296258696) (lf 13724918087124272185396) (lf 3422740499)) (node (lf 8117414157133615939724) (lf 133605092925651) (lf 3375389) (lf 8117414157133615939724)) (node (lf 15906218125) (lf 120960977617050) (lf 3244381) (lf 15906218125))) (node (node (lf 92919001391241) (lf 8389107765) (lf 62129722712141) (lf 136353267253326)) (node (lf 117108525703317) (lf 129206375243915) (lf 66528306077753) (lf 117108525703317)) (node (lf 10805772432) (lf 6241853525) (lf 3162411) (lf 10805772432)) (node (lf 11216124826914660876304) (lf 1135028616763703500) (lf 3391851) (lf 11216124826914660876304))) (node (node (lf 13624369291) (lf 1745101) (lf 1135039063399415980) (lf 131956831289446)) (node (lf 101715094462601) (lf 15906480331) (lf 14020102025498824900668) (lf 101715094462601)) (node (lf 7046832169) (lf 119311441748167) (lf 3350935) (lf 7046832169)) (node (lf 1482805) (lf 16242229475) (lf 3539315) (lf 1482805))) (node (node (lf 9731956875) (lf 127007486173319) (lf 1666395641519816786) (lf 9731956875)) (node (lf 745499) (lf 7583948873) (lf 8658034801) (lf 745499)) (node (lf 15771984011) (lf 119311441666201) (lf 3211601) (lf 15771984011)) (node (lf 170428060811286) (lf 66527500755017) (lf 3359103) (lf 170428060811286)))) (node (node (node (lf 2617434119) (lf 172627352502314) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 10403094675) (lf 58829979639883) (lf 136905641320661) (lf 10403094675)) (node (lf 2214780943) (lf 133605361377491) (lf 3473695) (lf 2214780943)) (node (lf 11879637135) (lf 68725718605909) (lf 3162467) (lf 11879637135))) (node (node (lf 2885804043) (lf 138551150149804) (lf 68727060930605) (lf 1785946)) (node (lf 5838675991) (lf 129207314768011) (lf 13872528070709319761976) (lf 5838675991)) (node (lf 12081004712) (lf 14832804051) (lf 3211569) (lf 12081004712)) (node (lf 16174686377) (lf 6376087631) (lf 3539307) (lf 16174686377))) (node (node (lf 112709673787531) (lf 56630687899719) (lf 1974385) (lf 136355146301546)) (node (lf 7969714099905612644488) (lf 1062970472097464460) (lf 139104127525053) (lf 7969714099905612644488)) (node (lf 15637749927) (lf 972895731106496662) (lf 3522881) (lf 15637749927)) (node (lf 12685058227) (lf 1612345848116297766) (lf 3309941) (lf 12685058227))) (node (node (lf 13892722831) (lf 1035945575462789254) (lf 134156727894226) (lf 13892722831)) (node (lf 120407060603019) (lf 1513271052548505616) (lf 3187075) (lf 120407060603019)) (node (lf 4094009387) (lf 977398781112287384) (lf 3342675) (lf 4094009387)) (node (lf 466997) (lf 136905372803303) (lf 3473791) (lf 466997)))) (node (node (node (lf 10134610055) (lf 1548349) (lf 129207851638955) (lf 136349911810076)) (node (lf 12013756563) (lf 12175256455500821782538) (lf 139104933028053) (lf 12013756563)) (node (lf 1288081172622131214) (lf 1089990970954121427) (lf 3195173) (lf 1288081172622131214)) (node (lf 1368207) (lf 12839492372788570325020) (lf 3342691) (lf 1368207))) (node (node (lf 5033517067) (lf 1441222253529727024) (lf 132507057873101) (lf 136354072559706)) (node (lf 5838659591) (lf 1053962173398212746) (lf 136905574121656) (lf 5838659591)) (node (lf 1324114368224616454) (lf 16443449557) (lf 3473719) (lf 1324114368224616454)) (node (lf 1466419) (lf 778319) (lf 3285391) (lf 1466419))) (node (node (lf 918828892453707914) (lf 118211393167559) (lf 16175169768) (lf 918828892453707914)) (node (lf 1269787) (lf 43435743043599) (lf 139104060407996) (lf 1269787)) (node (lf 15637749897) (lf 1777753) (lf 3227973) (lf 15637749897)) (node (lf 12416622741) (lf 128108608413863) (lf 3424633) (lf 12416622741))) (node (node (lf 97316511015053) (lf 860233) (lf 133605831098546) (lf 97316511015053)) (node (lf 119857170497674) (lf 63228026200147) (lf 3326211) (lf 119857170497674)) (node (lf 7315365933) (lf 51133398278171) (lf 3211609) (lf 7315365933)) (node (lf 8120639529) (lf 136904835915945) (lf 117657408552976) (lf 8120639529))))) (node (node (node (node (lf 1204359) (lf 136901614280857) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 792721505079378056) (lf 15638143177) (lf 68727329415221) (lf 792721505079378056)) (node (lf 6936696433977169445004) (lf 12470512451469814947858) (lf 3547567) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 121510733439179) (lf 3473755) (lf 15906250925))) (node (node (lf 13356032135) (lf 8389107765) (lf 129207784521898) (lf 126457662455886)) (node (lf 46731190542357) (lf 113813212455051) (lf 1135041812513849524) (lf 46731190542357)) (node (lf 270353) (lf 5973385299) (lf 3162407) (lf 270353)) (node (lf 3288670225) (lf 139103053766813) (lf 3178857) (lf 3288670225))) (node (node (lf 11476787339) (lf 178126521466952) (lf 139104396091597) (lf 1982578)) (node (lf 117657878806662) (lf 761933) (lf 68727329366109) (lf 117657878806662)) (node (lf 3825541159) (lf 12617996333166656897046) (lf 3473723) (lf 3825541159)) (node (lf 7717937171) (lf 194621209395299) (lf 3424627) (lf 7717937171))) (node (node (lf 5301723147) (lf 127007083520135) (lf 1990771) (lf 5301723147)) (node (lf 6107127827) (lf 13893157006) (lf 8658067577) (lf 6107127827)) (node (lf 1342130966025822218) (lf 136903762043093) (lf 3440975) (lf 1342130966025822218)) (node (lf 3825623063) (lf 1908841) (lf 3375485) (lf 3825623063)))) (node (node (node (lf 1543626759) (lf 4094058523) (lf 59930564976683) (lf 136349643374616)) (node (lf 5570224147) (lf 1663051) (lf 13724936101522781667380) (lf 5570224147)) (node (lf 8117414157133615890572) (lf 118211795902611) (lf 3359007) (lf 8117414157133615890572)) (node (lf 1450155) (lf 120960977551514) (lf 3342685) (lf 1450155))) (node (node (lf 110511187435657) (lf 139100905971869) (lf 62129722712109) (lf 138552290541646)) (node (lf 1237015) (lf 129207314800843) (lf 13872528070710125199448) (lf 1237015)) (node (lf 160532187676712) (lf 7852466261) (lf 3244331) (lf 160532187676712)) (node (lf 11879686289) (lf 995415378645057692) (lf 3441003) (lf 11879686289))) (node (node (lf 13624500363) (lf 14228750536) (lf 1080994218401956012) (lf 136354877866086)) (node (lf 119307280507017) (lf 13758980237) (lf 14020102025498824769596) (lf 119307280507017)) (node (lf 11879653543) (lf 119311441649815) (lf 3375425) (lf 11879653543)) (node (lf 7852171315) (lf 16242262243) (lf 3178869) (lf 7852171315))) (node (node (lf 113809185431691) (lf 127008023044231) (lf 1666395641519816754) (lf 113809185431691)) (node (lf 6107127827) (lf 5302198289) (lf 1056889) (lf 6107127827)) (node (lf 128654404575370) (lf 136903762043033) (lf 3244369) (lf 128654404575370)) (node (lf 170428060712982) (lf 66527500754985) (lf 3383707) (lf 170428060712982)))) (node (node (node (lf 4765048839) (lf 172627352502298) (lf 1630361895557480490) (lf 1277980)) (node (lf 10403111059) (lf 50033081278475) (lf 136905641320629) (lf 10403111059)) (node (lf 1812127759) (lf 120410953375891) (lf 3490079) (lf 1812127759)) (node (lf 1450127) (lf 68725718605901) (lf 3228003) (lf 1450127))) (node (node (lf 5033287691) (lf 4094107697) (lf 13429734148749316948012) (lf 126458467762266)) (node (lf 188435) (lf 981897982156300426) (lf 136905641238745) (lf 188435)) (node (lf 1368103) (lf 16443416787) (lf 3359031) (lf 1368103)) (node (lf 16174686353) (lf 778331) (lf 3178861) (lf 16174686353))) (node (node (lf 95118293082253) (lf 56630687948871) (lf 62129722695729) (lf 138554169589866)) (node (lf 7969822190145161576596) (lf 1695823) (lf 139104597410012) (lf 7969822190145161576596)) (node (lf 12416589993) (lf 118761685926038) (lf 3547567) (lf 12416589993)) (node (lf 12148170901) (lf 1612345848116068390) (lf 3342709) (lf 12148170901))) (node (node (lf 13892706443) (lf 1646665) (lf 134156727894194) (lf 13892706443)) (node (lf 85772310036618) (lf 1728595) (lf 3195139) (lf 85772310036618)) (node (lf 7315234859) (lf 1117012018828214424) (lf 3424599) (lf 7315234859)) (node (lf 466985) (lf 132506789404873) (lf 3506559) (lf 466985)))) (node (node (node (lf 11208351879) (lf 499765) (lf 129758144512202) (lf 138548935098396)) (node (lf 14161240211) (lf 12175328513094859710474) (lf 139104933028021) (lf 14161240211)) (node (lf 1288081172219478030) (lf 981902380739747986) (lf 3227941) (lf 1288081172219478030)) (node (lf 96768433111182) (lf 139103053766869) (lf 3408231) (lf 96768433111182))) (node (node (lf 10403029131) (lf 1441222253529727008) (lf 132507057873069) (lf 138553095848026)) (node (lf 712727) (lf 1679437) (lf 136905573990584) (lf 712727)) (node (lf 15503532199) (lf 16443482325) (lf 3506487) (lf 15503532199)) (node (lf 434227) (lf 1859683) (lf 3375473) (lf 434227))) (node (node (lf 1171471) (lf 127007486189767) (lf 132506990739632) (lf 1171471)) (node (lf 237595) (lf 12322848423038629232654) (lf 1139544861982818492) (lf 237595)) (node (lf 8560118009301034123400) (lf 66526426882133) (lf 3293509) (lf 8560118009301034123400)) (node (lf 16443187381) (lf 127558852821190) (lf 3449251) (lf 16443187381))) (node (node (lf 97316510998665) (lf 7047159881) (lf 2007157) (lf 97316510998665)) (node (lf 1286173) (lf 63228026216531) (lf 3350935) (lf 1286173)) (node (lf 11879686315) (lf 12765570287955625001034) (lf 3342681) (lf 11879686315)) (node (lf 8120639513) (lf 136905372803273) (lf 119856431841296) (lf 8120639513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x143e2a785ef0a1d 0x192232ec04705c9 0x153a32fc64107d2 0x3b408c46618bde) (w 0x199603a82e48cc7 0x17722aac5070aa9 0xb9a2a9c5530bbe 0xf241ef45dd803a)) (q (w 0x19a61b6824e8ccf 0x1392335c3e9095d 0x176a284c5090bda 0x17bc2f6466d8bde) (w 0x150e2f785428cdf 0x4bc2af85910a45 0x140c2d14671848e 0x176a33ac3d90ce7))) (q (q (w 0x19ac272866f8cde 0x19b633685368cef 0xb8a33cc2af0711 0x554205467b84d2) (w 0x19fe02282e48cfb 0x93c340c2a505c9 0x1a1628385188d07 0x1392343c01f05cd)) (q (w 0x141c2fc46898bee 0xd6228cc51909ca 0x3b408d468b8186 0x1a3e022838e8d1b) (w 0x1802348c3b70c69 0x7ec0f54693824e 0x1a5e112823c8d2b 0x136234cc1d30395)))) (q (q (q (w 0x153a34dc1810306 0x10ec22e469d8a86 0x1a862ec855c8d3f 0x1a8e1cd82470b1a) (w 0x11e2352c36f0981 0xffc25d46a78926 0x15a62e185688d53 0x14ea2b5c5930ad5)) (q (w 0x17ac2a845018a02 0x17bc2c0453b8bd2 0x15162f585448b03 0x13ac32546ab8a22) (w 0x17ce2f984e48d5b 0x3e2334c3690cd1 0x188207cc0fb0012 0x14da07dc3bd0776))) (q (q (w 0x19b40f745378bde 0x1abe2a984b28c43 0x14fa358c5370a9d 0x177c2bb46b38a0a) (w 0x1ad61a485130aef 0x93a35bc5010a25 0x17ac2f446b98746 0x141628285168d77)) (q (w 0x192228bc36f097d 0x156412346bd83f6 0x4bc27f85248d7f 0x149604d838c89ff) (w 0x11da360c493097d 0x17ac2c146c38926 0x1b1e13482e68d8b 0x1452364c4930975))))) (q (q (q (q (w 0x13b432446cb8ad2 0x1b3e22384608d9b 0xf8a368c4ef0c91 0x159a369c13f07f2) (w 0xac41c446d58bbe 0x894111861e8daf 0x90433085ec8db3 0xfa41eb45ed89ca)) (q (w 0x1b6e1dd86328cc3 0x191c36ec3c10c85 0x185c07086348dbf 0x5a422284228dc3) (w 0xc3c1ab4445854a 0x164c2fb430f86d2 0x1b8e28c811c8bef 0x118a366c6cd0c89))) (q (q (w 0x140c2e046e5850e 0x192c1cc86348b83 0xfdc14643998c2e 0x6040c584248dcf) (w 0x16ae2f785aa8dd3 0x9b417345ef8bb6 0x1bb617b83908dd7 0xb9a377c5df0b8d)) (q (w 0x8fa378c26b00f2 0x179a29dc4cf0a76 0x14e22d5c4130b56 0xa3229cc5c50bd6) (w 0x176c25a46f382b6 0x1bde01282e68deb 0x1be611f869d042d 0x146c37dc5e309e5)))) (q (q (q (w 0x171237ec12f0006 0x7ec32a45c58bd6 0x13d427980028dff 0x7bc33684b489e7) (w 0x1c0634e821889eb 0x179a283c5070a95 0x140c29e454b8a86 0x12c02684268a07)) (q (w 0x1c1615782e48e07 0x11e0238049084d 0x12d237ac3e90de9 0x10ec210470787d2) (w 0x1c2e1de86248e13 0x1be2386c691055e 0x135a37cc4e30446 0x71437c470f8876))) (q (q (w 0x1ae61cf86b88df3 0x97417147118712 0x1c562e185b08e27 0x1c5e26e81e109ad) (w 0x85a281c5030b45 0x17ac2d645a3838a 0x1c6612f82e68b5b 0x16ba38dc3c1082d)) (q (w 0x11b420985c70bbe 0x1c7628382148b8f 0x118a38fc3f708b9 0xabc1c847218342) (w 0x1c961f384b48e47 0x1342383c4e30e0d 0x9741ac47278856 0x1cae18a83908e53)))))) (q (q (q (q (q (w 0x93a2efc5df0b41 0x9c1ad472d84ba 0xcec127472f8046 0x1cce14083568e63) (w 0x564204473584e6 0xe3239bc45d08c2 0x93a39cc24f0676 0xb2c1c6473b8502)) (q (w 0x1cfe19a824e8e7b 0x12ec26081df094d 0x12fc0ad84068e83 0x16ac26847438976) (w 0x1bec2ac45ab89c6 0x1bf22acc2470006 0x137237dc1bf0386 0xcf426b4745843a))) (q (q (w 0x1d2618a83568e8f 0x11d2345c6690d15 0xc441c6874b867e 0x1d3e15782e28e9b) (w 0x1d4625d815b097d 0xe42399c73306b5 0x17ac288473d8e7a 0x85c355811a8ea7)) (q (w 0x12ca3aac225024e 0x17c2337c4e50cde 0x13941bf87578d8a 0xa4414b85588eb3) (w 0x1d6e1e48474852f 0xe341c4804d0571 0x7b435b811c8ebb 0x13bc357823e8ebf)))) (q (q (q (w 0x1d8616884508d5f 0x1d8e20b821108e5 0xd3e1a8834f0681 0x118a3b2c42b0825) (w 0x1d4c2c1476787ea 0x3b41c186630b07 0x91c350856e8ea7 0xbe42ac42f385e6)) (q (w 0x3841c1456f8602 0x61c3b040e1852a 0x1a22350c46308ba 0x161a3b0c5890b26) (w 0x105c1bf85b10b86 0x9a41ad4587852a 0x170e026867e8b63 0xa9433fc441083d))) (q (q (w 0x1dae0de84788ed3 0x1daa359c6b30af5 0x1adc0f6476b88fe 0x1ad635a81188edb) (w 0x17de27285f70af5 0x1464331476f8692 0x1dce2f884e48ee3 0x13942f485eb0be1)) (q (w 0x91a265c4cb0bd3 0x179c26645618ac2 0x17c603782e48bd7 0x1dba3bac5930af5) (w 0x17d4272476f817e 0x1dde28385f88beb 0x13423bcc4e50436 0x1dee11582170a96))))) (q (q (q (q (w 0x17e42a0c5570a81 0xd5a2abc4e503da 0xb8a3bec353004a 0xd4a3bfc2e50042) (w 0x9d23c0c77d04e6 0x4623c1c2e30efe 0xfa41e94785817e 0xf840a884c08f0f)) (q (w 0x1574123478987fa 0xf8401382708abb 0x19f41f2478b87be 0xfd425d467d87be) (w 0x9b434383e48f1b 0x1e3e24984d68d0f 0x133a3c8c2a50f05 0xefc1e9479388fe))) (q (q (w 0x1e5e07683828f2b 0xe222afc55f048d 0x76425447998552 0xfca254c47508fa) (w 0x5261e983d90292 0x16223cdc371097d 0x1ddc27245898b26 0x1e761f383d28eef)) (q (w 0x15ec2c9845d0b4a 0x164e05f81ec8af7 0x85a3cfc0ad0681 0xe7c26b47778eee) (w 0x107c02782b68f43 0x1b542d047a38842 0x13943ab83808b43 0x1d5e13483528dab)))) (q (q (q (w 0x46a3d2c3f508b9 0x13c432247a780ca 0x19ae276866a8f53 0x1b9a187c0c1061d) (w 0xedc33147ab84be 0x13ee27d80028cc7 0xa27ec4fd0005 0x13e400144f789ee)) (q (w 0x13e628d812e8007 0x4ba28dc51d025d 0x1484097451d8a3e 0x4be291812e8a3f) (w 0x1392123c55b048d 0x178c2ca44e58bf2 0x148e2f185268a43 0x13da293c5e30a59))) (q (q (w 0x179428d44f78bca 0x91e2f282468a37 0x1742296c5d90b2d 0x1764001455b8bb2) (w 0x14762ec851c8007 0x16622aec5d90ab9 0x16f428f45958b7a 0x15ce2c885728a3f)) (q (w 0x157a27dc59109f5 0x1534299455f8b22 0x13f62a684fc8a67 0x1e122a6c4eb0d2d) (w 0xedc3a945918776 0x16661dd876e8b2f 0x16f61b0835f0abd 0x284005826f063d))))))) (q (q (q (q (q (q (w 0x176611b84b08ba3 0x1aec2ed8459099a 0x17d43b985090b82 0x1796111823e8bc7) (w 0x17e618f80a108ed 0x1cda34bc2d108c1 0x14242a74753888e 0x1e1611282168edf)) (q (w 0x88c3d6c0df042d 0x1ec615187828f5f 0x11f23a5c3350e95 0x46a3d9c477066e) (w 0xaea3dac2df0d96 0xb9c17187b78092 0x118c0c384508f73 0x62c22747bb88ba))) (q (q (w 0xefc20947bd89b6 0x1f063b782428f7f 0x12d228cc5190231 0x6841f382430aa6) (w 0x15d23e1c46108ba 0xbdc23c47c589fa 0x19c23e4c1bd0f8f 0x152c10c47cb82c6)) (q (w 0x1a861fa86a08a97 0x16923e6c5ad0825 0x1dbc11f47cf8b12 0x1413a82e68edf) (w 0x1f4e15d87d18092 0x60c22947d58f06 0x1f6620f84270faf 0xd1420987150af1)))) (q (q (q (w 0xbfc14a82570782 0x19ac2f787648af3 0x19c22f7c4810782 0x135a21ac4350866) (w 0x1f6e24e87bd8f7a 0xe223eec49d09ad 0x1f623efc2f7051e 0xbdc1ab47d9855e)) (q (w 0x1f8e0f084dc8fc3 0x1612252c1e10949 0x129426e45858dde 0xb2c20f44a589ae) (w 0x1efe21487be8fcb 0x93a3acc2950eb1 0x1e7a3f3c3a90756 0x1d1a3cfc499061a))) (q (q (w 0x1fa625287478676 0xd641a9809b0645 0x10da3f6c2630fd7 0xfdc1ef47ef8b72) (w 0xf7a3f9c2630fe3 0xa0c22e47f584c6 0xc1c2b9859a8fef 0x98c1ac4307878a)) (q (w 0x12a61e484a88ae7 0x123a3fcc3c9083d 0x11d23fdc4b503a2 0x12ba3fec499061a) (w 0x126c23b47fb8ff6 0x10ec223875c8fff 0x3d415a838e9003 0x10f4154841e9007))))) (q (q (q (q (w 0x201e1678080900b 0x202616482c30825 0x1caa405c4d308b9 0xa0c1f0480d81ea) (w 0xb2c3d1480f87ca 0xd4a408c3c90ff2 0xa1c34f48138fee 0x204e21d8813102b)) (q (w 0xc8240bc54f0485 0x17b240cc38f013e 0x2f414b45ed844a 0x207612b83449037) (w 0x10d410181a90479 0x1344267848b0912 0x1fb612587ec903f 0x12923f0c0af0fc1))) (q (q (w 0xae41c74821888e 0x1d741908009013e 0x208e27f85d68573 0x20961d283a1049d) (w 0x107c21382d10fad 0x147429781668faf 0x209e21d87a48a5f 0xd62414c44709ad)) (q (w 0x12fa415c26306d6 0x1d02416c1f306ba 0x20be1fa878d066e 0x93a418c43d083d) (w 0xd9c127483387fe 0xfec1ef483586d6 0x1fd61fd87f4906f 0x20e61ef82810f15)))) (q (q (q (w 0xdc61b98371049d 0xfd43c6833f0e81 0x92c1ff874086e7 0x206640c83889077) (w 0x20f622186e909b9 0xe3241fc225047d 0x894120484181e6 0x19fe154867e9087)) (q (w 0x11b2294c5290279 0x118a422c5f30dde 0x8c426e484782ae 0x1302425c4431093) (w 0x10ec200845f02ae 0x101c09884a6909b 0x207617f881c909f 0x1ae43c745f78bee))) (q (q (w 0x214e0c584da90a3 0x11e40e9809d0395 0xb341c44855897a 0xe8c3c7485785a2) (w 0xc5442b883490b3 0x1e3a42cc83510b2 0x1ae442dc24f088e 0x17e423a485d8622)) (q (w 0x1f5c12688188bf3 0x9a41ef47d98fb2 0xb8c140878290bf 0x218e199867890c3) (w 0x2062432c2a30cf5 0x146c29a48678546 0x17741ac41ad835a 0x12743a1451b84d6)))))) (q (q (q (q (q (w 0xcdc12745358496 0x11cc0e784908bbb 0xac417141cf88da 0xcfc19b867890d3) (w 0x21b60d484fe90d7 0x219a3edc7db049d 0x1f741274867849a 0xabc3ec47dd8d72)) (q (w 0x21be412838e8fb3 0x21c6125825d0fd5 0x21ce159865d084d 0xb8a431c33b10c5) (w 0xabc33d487584be 0x20c6152883090ef 0xeba43cc481099d 0x694436487b8496))) (q (q (w 0xfbc09c83d490db 0x21f605f811c87df 0x157e2af85d50919 0x1cc243fc05f05cd) (w 0xacc17248818596 0x220e24a84748567 0xfd433d82cd08b9 0x93c1ff87ba910b)) (q (w 0x1e461248790910f 0x10ec40a8747049d 0x11840c284d89113 0x19ec3db82e69117) (w 0x2fc33147b784d2 0x14a60a28528911b 0x1cfa447c43b08c1 0xf9c3dd473f8596)))) (q (q (q (w 0xb9412882a307a6 0x9b4174489185ce 0x224e0b2841684db 0xc8a420c31b1081) (w 0x26c3ab48958666 0x16c244bc26906b2 0x208244cc09f012e 0xfe43904821849a)) (q (w 0xff410484c09137 0x20de12f8836913b 0xd1a44fc26105cd 0xbfc1a248a185fe) (w 0x1abe24086ae9147 0x229612e831906a5 0x20ea37ac5090de9 0x9741a9483b88ce))) (q (q (w 0x20543dc48a7862a 0x12ea454c2490502 0x22ae1ff845d09a6 0x165a456c49f097d) (w 0x2c43af45978162 0x22c624d84d8915f 0x1172459c5070431 0xf4a45ac24f05a2)) (q (w 0x12dc26b45038a06 0x1d7245bc44708ba 0x129a45cc24f0666 0x38c1c044a7867a) (w 0x22f635e84b09177 0x22fe011809b0015 0x13f2460c3c9084d 0x8fa461c0e501d2))))) (q (q (q (q (w 0x210a116c201045a 0x1992380c2250e02 0x64c1f148c5854a 0x23260cb8460918f) (w 0x232e19e833308e9 0x21541c648cd8792 0x21561fa83df079e 0x233e1c7809f0711)) (q (w 0x136a23dc1c908f5 0x4fc1f048d1845e 0x43404a810e91a7 0x50e0aa8142812b) (w 0x20e40aac287049d 0x109246ac3c9119a 0x1c34127816105a2 0xf2c19e82190cf2))) (q (q (w 0x153c23e84790a86 0x138c37c823f0c8e 0xd5c44c809d01ba 0xc5c04b835b04ba) (w 0x88c09186db0e16 0x1be634880f30c2e 0x7e435e836f0c19 0x25c1ab86f911af)) (q (w 0x1be636d8691062e 0x109426781610a95 0x2a2a5c3cb08fe 0x1ae41c648d9812e) (w 0x1d04427874291b7 0x213e03c800a8e83 0x1dc17248dd80ee 0x9ac439800a91bf)))) (q (q (q (w 0xf343a7870b0db6 0x1c42470c317062a 0x1c34470874f04ba 0x2386348870b0db6) (w 0x7ba471c2e30e15 0x11fc0f9846d0a72 0x13d229cc4bb0982 0xf7c1f283e7026e)) (q (w 0xf8c2ed872489eb 0x2c0f6872f0a6e 0xf3c23c81bd0132 0x183432481ff09ea) (w 0x138c1b4833d06ce 0x21a41ae80af0e9e 0x16c434882690eae 0x188227ac70b0db6))) (q (q (w 0xf8c0ff84b3026e 0x93c41a82870c92 0x1cac23c82a308fe 0x22641ae80af09c6) (w 0x2c060860d0132 0x21a427a82e7003a 0x16c434882690eae 0x93a259c70b0db6)) (q (w 0xf3c1ef828710ca 0x1d5c3a784f50966 0x1a4438586db04d2 0x13d60e281ec8967) (w 0xf9c25a85e10a82 0x1786324835d09c6 0x1c1c214845d0c89 0x14dc38a85db0826)))))))) (q (q (q (q (q (q (q (w 0x1b7c2f084f50a7a 0x190c25986410c8e 0xa3c057835d0e9e 0xd6c41a864903fe) (w 0x238c15186690c1a 0x1b6c1a986910e16 0x14de00e800a83ff 0x7fc23e82e70132)) (q (w 0x1d3c1ad83cb10d2 0x12cc348870b0db6 0x11e4115854a83ff 0x185c005809d08fa) (w 0x192c1c988250b86 0x215c388838901ba 0x12cc27182a30e7a 0x1c2c0ff825d04d6))) (q (q (w 0x1dea29ec6910db6 0x2c02584250852 0x37430b8097037a 0xe4c1d0835708f2) (w 0x218c435872b0c96 0x138c38688e10cf2 0x93c348826b0966 0x1c2c0ff825d0a7a)) (q (w 0x1b5c00544e38db6 0x1ecc3a583570132 0x93c27183cb1196 0x9ac25986910a7a) (w 0x1b6c38581ff04ba 0x19cc448864489c7 0x85c2d585470856 0x1c2c06f81c50456)))) (q (q (q (w 0x1b7c32186470d22 0xa3c170864b0c82 0xd5c30b80970722 0xe4c35c833b0742) (w 0x2c25984e304ba 0x1a4438581ff04d6 0x1be41c642e18db6 0x9ac005869105c2)) (q (w 0xb8638586db03fe 0x237a29ec1b108c1 0x1c2c34885478562 0x12c46c42e185c2) (w 0x218c213839106ae 0x9ac34882e10e1a 0xf3438586db03fe 0x2a170c4b309c6))) (q (q (w 0xe4413585c30df2 0x974170824f0546 0x1b6c348870b03fe 0x1c2c46e82e683ff) (w 0x1b6c1a68691062e 0x1a3c00542e183fe 0xc5c385851b05ca 0xb8436d869103fe)) (q (w 0x12ce3b2864a8723 0xe44158851b0015 0x7fc18b870b05c2 0x2a170c6db0d22) (w 0xc5c3bf82e500ee 0x7fc17083870e16 0x2a03bc6db0d22 0x7640e541ff8132))))) (q (q (q (q (w 0xe4623e847505c3 0xd6a271c4310999 0xbc4300454b8e6a 0x178618a847c8b57) (w 0xc5423a81d908f9 0x18840e5847c8c43 0x1cf439c4621862a 0x1a4605480d68d1f)) (q (w 0x1a3e1ab87330d1d 0xf9236dc28707c5 0xb441d746df84d2 0x11b237cc4db09b2) (w 0x10a421247078782 0x1714238470b851e 0x1c960e281ea8e1b 0xd62397c34d05cd))) (q (q (w 0xf9239ac2870506 0xf8200fc01f0042 0x89c10a473987ea 0x1e7425d4227837e) (w 0x1d2e14182748e7b 0x12fa3abc3ff08b9 0x55425e47658d32 0x2843b281558d32)) (q (w 0x1dee249847708ea 0x110426c81d50395 0x1d94465877a90cb 0x11dc23a80a110ca) (w 0x2840aa477b8926 0x556465847708ea 0x219621082cd084d 0x180c32d80650ea9)))) (q (q (q (w 0x6ac38046038c56 0xdd22fdc5fb0c5e 0x2c0a083e504de 0x16642fe465b8142) (w 0x180c35685fb05e2 0x6f432d80d30242 0x75c34c816106ba 0x9bc07d802504a2)) (q (w 0x63c00d80830efe 0x17441c780dd003e 0x72c005814107ca 0x10f4203816d0142) (w 0x92416882cd05a6 0x28443281cb0262 0x11841f284068037 0x17e41a6818f0332))) (q (q (w 0x12f400d841f0552 0x21940e586990262 0x2843bd81550492 0x6e465847708ea) (w 0x1a4a00fc43f0841 0x1d9207dc1210112 0x11dc23a80a10036 0x89438e84e48037)) (q (w 0x55640782708263 0x135a0ebc3c907c1 0x110c210427190a6 0x10ec22f42f182d2) (w 0x174618c854a869b 0x113a2fdc49309b1 0x11fc3e3444f85a2 0x18942d586448bfb)))))) (q (q (q (q (q (w 0x136422784da8b57 0xd5c3be80c4889f 0x7e0b4801e8c07 0x116232dc0f5071d) (w 0xbc06a470187d2 0x10ec3f1870e8e3b 0x1d5602680f68e1f 0x211a3b2c6ef08e5)) (q (w 0x6d423147c78802 0x211e42384c08fc7 0x135a429c43b09b1 0xa541c14869893e) (w 0x16862d083d290d7 0xc8c3f5800704e5 0xa1c14086669123 0x23661fe83e08ccf))) (q (q (w 0x17d246ec04d01f9 0x1e0233ac3c10cea 0x22ea46fc3530506 0xb82470c2f70b12) (w 0xc341ab84750132 0x118a170c7b31196 0x14cc2b248e38802 0x239605580da8a67)) (q (w 0x2392251c4a3049d 0x36a473c371040e 0x23a620482870516 0x210a3d0c4990f41) (w 0xedc3cb484389d6 0x21e627388788f2f 0x2282393c4e90e4d 0xed407048a18766)))) (q (q (q (w 0x1e7e1b4879e81c3 0x1a323d3c3bd0f4d 0xed440e468d876e 0x8b6273822c903b) (w 0x17da1ddc3bb10f9 0x13b433b45f7876a 0x161e1da85868cef 0x14ea3d8c2490f61)) (q (w 0x139c2f1453b89d6 0x1f0e27787c28bc7 0x228a3cfc3a90f3d 0xdac43843b38766) (w 0x1d661da875890e3 0x4c22f6c4eb0bd9 0xee42bc413189d6 0xc285806a8773))) (q (q (w 0x142e0db846280d7 0xf522bcc2af0cc9 0xf740a1487d8782 0x9cc1ac4143804e) (w 0x228e0f084bc87bb 0x23ae210886508a5 0x105a0aac15507c9 0xb4c3dd48ed852a)) (q (w 0xabc3bf47bb88ba 0x23be22484608eff 0x20a02ec2d300b9 0xcfc3a048f180ea) (w 0x6460c882e4867f 0x9b23a0c3e90961 0xc543be426d80f2 0x1e4e3c984be8efb))))) (q (q (q (q (w 0x23ce176886d0ac1 0xd5c1ad82810e61 0x23d617585608e63 0x139e27385e910f1) (w 0x179c1c085fd099d 0x17a634485090b12 0xb7a2fec3f908c5 0x1caa47bc6890ad6)) (q (w 0x1852395c04b009e 0x185608d868d01be 0x18d247cc4930979 0x136247dc625052a) (w 0xfc02d48fd8972 0x1a3a02dc10f0216 0xb1c2ac468f862a 0xef61de87b491ff))) (q (q (w 0x7ba3dac4e90be9 0x7fc1ab4901817e 0x7e4092823e9207 0xb4e1698452920b) (w 0x114e0a381d1025d 0x304483c0c30015 0x1410380c49213 0x127c36840058012)) (q (w 0x7ec3e040c58d5a 0x242e10481348f83 0x24360c681870109 0x175a487c4eb09a1) (w 0x7460e8848d10da 0x4f2488c2b5084d 0x12b42664015802a 0x17c38244ad88b2)))) (q (q (q (w 0xac615885f09227 0x233a2f8c0730dd5 0x3a427946eb855e 0x245e1fa84bc922b) (w 0xf2446cc13f11b1 0x147628e87ee9233 0x4c23f7c8b309c9 0xaa4212413180ee)) (q (w 0x65c17248b3887a 0x11f43d9831e9237 0x24761fb8462863f 0x139248fc0f30e45) (w 0x9042aa84e580ee 0x248e05d84f29243 0x249611782310269 0x118a1a6c3f90699))) (q (q (w 0x2a406344038806 0xcae1958490924f 0x1dca494c52309f1 0x85c2a2892b80ee) (w 0x7540ec84da925b 0x24be1ff846283b3 0x1d02498c49309b5 0x9ec1f9474189da)) (q (w 0x93a13dc3d507b2 0xfce23086e505a2 0x13e448ac0e51229 0x248e05b89229267) (w 0x11ca49ac447049d 0xf0c195c46f0656 0x13e427f85210bae 0x24de1e4877a8a43))))))) (q (q (q (q (q (q (w 0x72a49cc6b909b5 0x126426d41cb8142 0xfce19d83f28933 0x55249dc3cf07c1) (w 0x61c212493d8792 0x112c419493f82fe 0x212225c46108c6 0x76c26c494180ae)) (q (w 0x20143ee494383be 0xe4c10e84e0928b 0x24c414387e6928f 0x123a4a4c6c111f2) (w 0x123e25884b5065e 0x223a162c2c50871 0x127c227494b8342 0x25362d4827a889f))) (q (q (w 0x13bc1f485d90e01 0x253e45487d28bb3 0x16424a8c1a70485 0x238a3b6c0bf0eda) (w 0x7d427c48e38376 0x93c20284c092a7 0x25561fe83e2880b 0x12f419d828706e9)) (q (w 0x81c25f4375897e 0x124c2fc4957893e 0x1f0e0fd87c292b3 0x10924adc40108b9) (w 0x13cc2db495d856a 0x257e0de87768b6f 0x18c24b0c3f50981 0x81c09a4631817e)))) (q (q (q (w 0x25060dc894092c7 0x2024b2c0570219 0x4224b3c05300de 0x8c44b2496980b2) (w 0xb5404a88dc92cb 0xe84056810892d7 0x2ac117810a92db 0x110c11885fa92df)) (q (w 0x25c605580d68463 0x100a2afc27d0abd 0x25ac08644038376 0x25ce0e2877692d7) (w 0x25d61038497097d 0x18b24bbc1fb0c39 0xff425e497983f6 0xbfc239497b8412))) (q (q (w 0x624084497d838a 0x6144774189846a 0x25fe050869891df 0x13ea4c0c47508ee) (w 0x111c3d2498381e2 0x117e3df845e930b 0x10123dfc0ef1305 0xbec2ac44058a6a)) (q (w 0x3ac14d838485f7 0x15660bf813481d7 0x1fc16a498382b2 0x261e346863e80ff) (w 0x11824c4c0ed0c7d 0x1edc33d898b859a 0xdde1268376931b 0x2062265c42b0995))))) (q (q (q (q (w 0x263e12682a90fae 0x1724c8c90d0899 0x634169405d831a 0x3ae1db80ea831b) (w 0x23da169c4ed0e01 0x13c440f43b7876a 0xed61da886a8e03 0x112a3e0c4ef0f81)) (q (w 0x20144c7444b8372 0x21ae2158642903f 0x23aa390c3f50e41 0x64421248f78316) (w 0x85c3e488ba8323 0xe222a1c5430b02 0x8ac3d64581862a 0x1eb602b80888457))) (q (q (w 0x34a159c06f0565 0x4d2069c0a90256 0x1f9c4b2810b045e 0x1f26054802d005e) (w 0xe32488c16d1221 0xbc040498f874e 0x26561d3861c9327 0xc8c125833307b9)) (q (w 0x1976027865c87bb 0x25421eec3dd0a95 0x1d4c12749518406 0x9241668736932f) (w 0x16a171c7b905c6 0x76c119405b825a 0x27404f847c9333 0x2676199824e9337)))) (q (q (q (w 0xe2217dc30305f5 0xa0c139499f8556 0x225e44b800a9343 0x11824cfc99f0eb9) (w 0x1b1c3db82cd032a 0x118a4d1c67b0dbe 0x1d0a1fbc3f7118e 0xfd441c433f867e)) (q (w 0x269e21d87a2934b 0xd624d4c7610769 0xe02010c021003a 0x165a1c0c07701da) (w 0x165e321860d11f6 0x22ea303c1250c0d 0x257c2f448bb8ec2 0x1dc2f645e980ee))) (q (q (w 0x92412583ac8bdb 0x257e24b878c875b 0xbdc3b0c7610701 0x26b62c183b49357) (w 0xe4c11280ed0bd1 0x7cc3c945e98d5a 0x17a62f486348f27 0x1dc31289a90c85)) (q (w 0xb2c49f86969353 0x17a62f4864a8d2f 0x7f60fe813903dd 0x1a6249fc2ed0e01) (w 0x48c30349af8132 0x21ae43586448c0f 0x1422345c2650d15 0x38430b450980ee)))))) (q (q (q (q (q (w 0x26c6091861681c3 0x1e5e32188fb0f2d 0xd5c1c8809908f9 0x1dcc36287969367) (w 0x1dc36883930f2f 0x1dc3cb49b58c6a 0x24724dbc3930f2f 0x30406a491d836e)) (q (w 0x1ff41d749b98152 0x26ee40883c905a2 0x204426989ab0eb5 0x1d6e03b85e90726) (w 0x13e243dc24910f5 0x22ec30b49ab8402 0x1e0417b88bb80ee 0x17a44dd887b0726))) (q (q (w 0xbdc1c049bd936a 0x1e544d948139026 0xe0417b835304a2 0x177c40986450cbe) (w 0x190434485f30b12 0xe4c4de87e70eb6 0x18d403b89b50bd2 0x13c411f475b8da2)) (q (w 0xf2c1fa86451362 0x141c10b81bd0d86 0xed42a1858b0a9e 0x189430b80e30446) (w 0x1dc24986430c6a 0x124c25d86c103e6 0x162e2f4875b0726 0x237c23b83190d31)))) (q (q (q (w 0x162c3f383fb0796 0x1d6c24984bb0d82 0x1ba4119458b8bd2 0x21ec37c873f03b6) (w 0x8ce19a86c10926 0x18d432284f10ec1 0x8cc3f383ff00ee 0x162c49b88df05ee)) (q (w 0x1d6c24984bb0726 0x1b443cb42338bd2 0x13c43e1863c89e3 0xe4c4d889971022) (w 0xebc168887b06ba 0x13c62f482330676 0x13c41d588891369 0x1892278c2330bd2))) (q (q (w 0x1dcc362864301c2 0x13c436680770726 0x19dc3b5877681c3 0x1904071822305ee) (w 0x192430b86451176 0x3844dd80770d9a 0x17a4278835d0726 0x1902070c6350466)) (q (w 0x8144db86670dea 0x19143f386690c1a 0x1b34119835d0c92 0x17a407083ab09e2) (w 0x165a070c63500ee 0x8cc070836f1362 0x17a43f386350726 0x81611980e106d6))))) (q (q (q (q (w 0x86423c88e10a91 0x1ba409a816103aa 0x124c34f8401084a 0x13c603b80e3043a) (w 0x19143d488f30481 0x40405280a709e2 0x4a42a1854f0a1a 0x1894306861701c6)) (q (w 0x1dc10e836f0926 0xafc16882cb0c6a 0x124c19d86f9075e 0x3841c985e9040a) (w 0x3841b587e70466 0x1dba052c5e90466 0x7e430540a780ee 0x1dc4d6811a81c3))) (q (q (w 0x40609f895481c7 0x4a6137814107c9 0x1e02102c86b0c95 0x17ca119c3350676) (w 0x1dc3e043af80ee 0x13c629685b887cb 0x1b52286c73508c5 0x8cc448452d80ee)) (q (w 0x67a2a1c0a50f02 0x1dc08c4549826e 0x47603b811c8233 0x46a1a2c0770689) (w 0x1dc08f411b80ee 0xe0e03b8382823f 0xd221bfc07706fd 0x1dc1a5434980ee)))) (q (q (q (w 0xd1e03b83468697 0xb7a1c2c0770709 0x1dc37142df80ee 0x165e03b875e8b17) (w 0x19ba2abc0770aad 0x1dc2f145e980ee 0x17ce03b86888bc7 0x1de22fac0770be9)) (q (w 0x1dc28c466f80ee 0x19d603b86748a33 0x19da344c0771089 0x1dc30a467780ee) (w 0x139e03b84e68c2b 0x1fba36ac0770f69 0x1dc45746e380ee 0x1d6e03b89728e7f))) (q (q (w 0x132a37ac0770de9 0x1dc35a44cb80ee 0x1de03b87708d6b 0xd22059c0b30d69) (w 0x125c09a46b58eea 0x1aa442d475f8bf2 0x168416f47618926 0x2430145a184ae)) (q (w 0xb9c17282750576 0x180e029810884eb 0x17720efc1df0415 0x82e26084bf07fe) (w 0x46a203c735080d 0xc5c2d845dd81be 0x1dae24e878c8e6b 0x1dbe3d281870ecd))))))))) (q (q (q (q (q (q (q (q (w 0x17ca3b8c9930fcd 0x1dde08f87738a0a 0x14242aa85e70e01 0x1c06275822509ca) (w 0xc23bcc6bb1255 0x163c1cd40318512 0xe6e140874e8513 0x161623985850709)) (q (w 0x1db23a7c2ff0a59 0x1dd41d9476d838a 0x1e5617f83848767 0x12fc3cbc1db09b5) (w 0x160c1c247b5893e 0x16de2db84388b07 0x23c23e0c2cb056d 0x6c409a47c3836e))) (q (q (w 0x130425f8401018a 0x12ec06281348fdf 0x1d5c1ff88118892 0x250c09a48138d5a) (w 0x204c1278447108b 0x1b443f786ad02ae 0x111c22e84b91116 0x1ab40ab8813049e)) (q (w 0x24d225cc6d10fde 0x12e4231846107fe 0x12e63d486ad0da2 0x13643f7c8ef0269) (w 0x12fc3a8843b1286 0x1ea436886ad093a 0x21ae0ed87ee90b7 0x1b4424e84bf0ea2)))) (q (q (q (w 0x21ee35684b90f52 0x1b4424e833509b5 0x140c27a488b8d5a 0x190432186470782) (w 0x12fc0f984bb07ce 0xd5c1a98251015e 0xf2c3fe887b1116 0x1b4424e876b10b6)) (q (w 0x12e635684b90f52 0x1ab441482cb1235 0x20d4230845d096e 0x20d422384b90f52) (w 0x1b4425c87a90d5a 0x140e32e816e8973 0xaec3c1417f82fe 0x118c32e844707fe))) (q (q (w 0x4d242dc76708c2 0x222e25f887b83b6 0x1ab40bf885b0f51 0x222a0bfc6d10972) (w 0x1a6c26c885b8ea2 0x93c3d287908d37 0x127434d47918eae 0x10ec25c86d10f22)) (q (w 0x5fe0bf86ad0f52 0x1f5234dc76d0c8d 0x1d9c231844707fe 0x1ab23b6c88f08c2) (w 0x116c47e47d590d6 0x31425d486b8eda 0x21ac408845c9117 0x1f1c35684b90faa))))) (q (q (q (q (w 0x116c26048118da2 0x137438b87ee915f 0xaec16587ef8d5a 0xf3420087d10e12) (w 0x1d5c3d2845d0f06 0x1db440886c1115e 0x5fc36884b90d5a 0x9c443d417f8f52)) (q (w 0x9c626d8751097e 0x2046356849d073e 0x204a455c8ab0d71 0xa8c12783ff108e) (w 0x1ab445587611032 0x130a3b0c7a91022 0x5fa408c0c5040e 0x5fe25c86d10ec2))) (q (q (w 0x1ea417381970dc9 0x1f52372c17f0502 0x46a3b0c6d10f8e 0x374173805f0d26) (w 0x5fc356833311b6 0x204e37282a3049e 0x104c1e088cb0c8d 0x190440985110b5a)) (q (w 0xa3c42a86430796 0xccc19e86b9055e 0xa8c12787470852 0x1b44356817f0dca) (w 0x1a4c059860c8e8f 0x94436883710c66 0xccc46d80dd0e8e 0x5fc1ae84b9049e)))) (q (q (q (w 0x1ea415186ad0dca 0xccc42e83208167 0x12e435c8711119e 0x2cc35686e502fe) (w 0x24ea059c6d10f52 0x245c3b08931032a 0x111c127833d0676 0x1db41fa88270f4a)) (q (w 0x1b44059878305ca 0x1ab425c817f0dca 0x1d4c3e941958f52 0xa9444487a88643) (w 0x1d1e0ca817f0d5a 0x1f463e888b70575 0x1ab436687470641 0x65405986e50972))) (q (q (w 0x22043a387d08643 0x12e435683210f52 0x65405986e502fe 0x245c3b084da8167) (w 0x2204223824f067a 0x1ab436887a90f4a 0x2cc0ca86e502fe 0xac402e87c28167)) (q (w 0x1d40db819e80bb 0x253c02e80310032 0xdc441a88610a06 0x245c21d822f088e) (w 0x4d406284db0ec2 0x238c35687ef0892 0x12fc36880b30f52 0x4d406284db0ec2)))))) (q (q (q (q (q (w 0x1ea447187ef0892 0x6635680b30da2 0x5fc018c1b707e5 0x663d480b30032) (w 0x10a42bd405d8c4a 0xf0412b83b9103a 0x157417786008167 0x8441da83850652)) (q (w 0x156c09a81cd0656 0x10e42dc81b70362 0x16b42e288ed02c6 0xf4c2d2859f0b12) (w 0x1b4425586ad098a 0x17414a87a908aa 0x71c2c2417f8782 0x58c2db4195860a))) (q (q (w 0x251c1da421182ca 0x141c2c482b18432 0x84447685b50b66 0xbbe14a84c5032a) (w 0x161c377833108d9 0x1afc47682fd0b5e 0x3c407784f30422 0x5fc129825b05de)) (q (w 0x1ea422a86ad098a 0x171a0bfc3c100ba 0x1bbc1be81cf0662 0xac20e7c4130b5e) (w 0x652078c0f102ca 0x73c1bf40ef81de 0x175c2b082fd070a 0x94c07880ef09fa)))) (q (q (q (w 0x16241ea83d3002e 0x16bc2d985070bbe 0x10040bf84130b6a 0x118422e83e7096e) (w 0x18cc41a82bf088e 0x1ab426283c10166 0x1b4425587a906ba 0x20a2059c05d052a)) (q (w 0x232c2fc8835014a 0x18d405986470926 0x1ea436880190d5a 0x1a6414384bc8167) (w 0x1b0c23a885d0142 0x37c30b40a18926 0xe9c0db86930d36 0x20d43ea863309b6))) (q (q (w 0x12f422381f302ae 0x2cc050845d08c6 0x1ea41e586410c86 0x22e2078c6ad0da2) (w 0x3c20bfc6b9116e 0x1d5c1b582b909a6 0x5fc124824b050e 0x190c1e580b30142)) (q (w 0x1ea436880190d5a 0x63c21240a18c82 0x10ec44788b70596 0x1b4435680a11112) (w 0x134c15c40a18f52 0xa0446340b38926 0x1f5426d833b049e 0xf3c24988f902ae))))) (q (q (q (q (w 0x1a7c22388351072 0x2841fa87670f4a 0x1ea436880190d5a 0x1b0c4bf84748143) (w 0x4d2078c6d10d5a 0x5dc10c417f8372 0x7140f8417782fa 0x65646f84ba82fb)) (q (w 0x12ea0e7c009056d 0x224418e42878142 0xade26b849d0563 0x28435680f10d81) (w 0x96c3df40f18da2 0x16242ea83d3070a 0x16bc2d984910bbe 0x191c1e084130b8e))) (q (q (w 0xc9424e81cd01e2 0x93c09a86410796 0xf9c1ff840107ea 0x12ac3d486ad098a) (w 0xbbe32182950da2 0x269c165895b0fdd 0x1b4400c86ad083e 0xf4c3e78384860b)) (q (w 0xc861ff850a863b 0xc72192c3f50f15 0x3b432382ff0782 0x93c14a849d01e2) (w 0x111c32183cb04ae 0x223c32083e707fe 0x1ab43b3846308c2 0x18040db86d10f52)))) (q (q (q (w 0xc763d4863500ca 0x112422382f705dd 0x118444788df0852 0x64356876708c6) (w 0x6dc36887a90142 0x18d431980650c02 0x82a177c31d0f52 0x93c09a83370f2e)) (q (w 0xffc20084491002 0x1b3c00c846308c2 0xbbc0328601036e 0x1ab43d480a10da2) (w 0x82c49786b88417 0xbbc0328601036e 0x82e36887a90d5a 0x1b4405088ab0f51))) (q (q (w 0x111c05942ef8d5a 0x1dac1fa87a50d3e 0x1f7c16f40b38f1a 0x14542bb85690696) (w 0xc761dd80bf0a26 0xc721bec43b1289 0xd0c059864104ae 0x1b443d480a10032)) (q (w 0x2ce35682ef0416 0xe3c128828f05bd 0x46c05780dd06b2 0x17243428569023a) (w 0x9c4356431d8b9a 0x1f8423842718142 0xc740f981c50b2e 0x191c23f80a10416))))))) (q (q (q (q (q (q (w 0x2cc31982710926 0xee636886ad05de 0xdf417b87070c85 0xffc46f8641079a) (w 0x1ea400c84c112c2 0x11fc050820b063a 0x18cc13884930c8e 0x1b4435682ef0166)) (q (w 0x112442440b38772 0x496092860c84e3 0x36c06c8023124d 0x82401686a502be) (w 0x2342011c4010376 0x4940118135018a 0x48434989b104e2 0x1b443d480a10166))) (q (q (w 0xeea059c2ef0d5a 0xa54321415f8416 0x15a416f869f0c6a 0x1ab412b815f0a2a) (w 0x1ea420080b30416 0x21341e7415f8da2 0xbbe20086c90f12 0xbbc319815f0c81)) (q (w 0x1ab405087a90da2 0x47436582de82bf 0x18d432180b1052a 0x8243f5860d04a2) (w 0x21343a884c1093a 0x1b24059820b02be 0x1b4405087a90802 0x8c092415f8d5a)))) (q (q (q (w 0x1ea405086931362 0x57e0af81210da2 0xffc408817f08c5 0x1ea405086ad0fce) (w 0x26c4349815f0da2 0x9c409a417f824a 0x9c44ab8134863b 0x1ab44d8812502fe)) (q (w 0x57c36887a90142 0x14441e087cc82ff 0xa5434686470852 0x8bc321893109c2) (w 0xdf609a80c50e1e 0x1ab418e80a11115 0xee60af86d10f52 0xdf43d482710d59))) (q (q (w 0x1ab41dc83f50c82 0x57c10586d10f52 0xdf6059863502fe 0x104c20b88090421) (w 0xf042d6825b01de 0x191c28880e3077a 0xa54078861501da 0x31438786430796)) (q (w 0x82c22a86ad098a 0xdf4059863502fe 0x1b443d483f50c82 0x18cc15b878081df) (w 0x190c14a83c10b42 0x1e3c32383cd060a 0x190407781350892 0x1ab41f383ff07ea))))) (q (q (q (q (w 0x1b443d480a10032 0x2cc31a815f0416 0xbfc3f586328033 0x18d41de8251070a) (w 0x28400c86c90c8e 0x144436286ad0da2 0x2cc1be86e10236 0x190a077c17f0416)) (q (w 0x3bc1478295107a 0x28435684bb093a 0x6405986350da2 0x7cc0e2873e81df) (w 0x31440884c30c1a 0x1b2432380ef026a 0x1b4405086ad0032 0x660bf815f0416))) (q (q (w 0x216a062c2870da1 0xe0c26c828f0dd2 0x144432186c50876 0x1f9c370811b01c6) (w 0x28435680c507fe 0x5fc10586d10f52 0x641c980b30c6a 0x1a5c07186428143)) (q (w 0x1ea43f3824f0dc2 0x2cc31a817f0416 0x4d400c849d0726 0x1ab436880a1093e) (w 0xffc40540b382be 0x1ab405087a90166 0x1a3200cc0190da2 0x172050c0ed0b06)))) (q (q (q (w 0x1dbc09a40198032 0x1763c6849f05de 0x4d2059c509102d 0x12ec22487c7093e) (w 0x4d2062c45d0982 0x38e06284010892 0x14f406284010269 0x17c2c540e381c6)) (q (w 0x2bc00c860704ea 0x1f9c19a876d0e62 0x12fc0ed84db1156 0x111c127845b093e) (w 0x38c4ab843b07fe 0x21ac28d8943018a 0x127c25f81db1272 0x31606283ff01c6))) (q (q (w 0x312071c2ff0695 0x179430b405d80ba 0x17431240c58032 0x3be12a83d280bb) (w 0x59a078c2490f45 0xf4161829f0a66 0x85c1c0838502ea 0x172c28385890436)) (q (w 0x57e07684730b9a 0x24aa0bfc7750695 0xb741a5420b8e1a 0x21a108c385023e) (w 0x17ca10dc0710052 0x46428282558032 0x96012828c84b7 0x228a13ac993049d)))))) (q (q (q (q (q (w 0x77c260428783b6 0x1c542fa41df8976 0x13a428485ea853f 0xdc436042b78856) (w 0xb7638283ca8587 0x1762099c133089d 0x9ea177c47f0852 0xa541c2427b83ca)) (q (w 0xcd63bc84d0860b 0xd400781630df9 0x141428c811b0432 0x86649585450be6) (w 0x24821bec2ed11e9 0x1ad42f943818032 0x89419a43b984ae 0x68c0d389aa866b))) (q (q (w 0x22020d1c241047e 0x69e17282e70502 0xef61c487550719 0x24aa1eac1230bc9) (w 0xa7c20b43f38032 0x105e00c80b2853f 0x147221cc0ed0c75 0x714337444f8592)) (q (w 0xd2435984f488db 0x222402e4491816a 0x13d4358883e80bb 0x12ee03a86c68973) (w 0x19740c1841b02dd 0xc9c1844183833e 0x1e421a4c3490696 0xcc4246441b887a)))) (q (q (q (w 0x179c1128335099a 0x87c097448d8a12 0xb9c0a181828987 0x1d4231846105ca) (w 0x1dcc3464143836e 0x884499811a8307 0x1a1405d81f503ee 0x13942c580b31242)) (q (w 0x87c27c40b38032 0x134608b8923042e 0x14642ab891512a5 0x139428386fb09a2) (w 0x63c44744d18032 0x5ee0bd844e89c3 0x113e033806909a1 0x90c059822103ee))) (q (q (w 0x64284854f0482 0x140e04b85248167 0x1c72285c0b100ed 0x92434545118256) (w 0x127439d84c08a27 0x1b743204515897a 0x38e12b80e28a3b 0xc8a292c6b504a9)) (q (w 0x225425f8533866e 0x15ee2bb83ae8ad3 0x219a2c1c05f010d 0x10043f145858746) (w 0x165e0da85fc8b0f 0x203a2cfc3a31041 0x127449c41418282 0xc2c46d45a18496))))) (q (q (q (q (w 0x1cc44f45a58496 0x16be4c789b080e7 0x20fa2d9c49308e9 0x1b5c4cf45b589d6) (w 0x13be27789508b6f 0x8ca2dcc67f103d 0x13ac25c42338496 0x132e27484ca8973)) (q (w 0x1372011c12b0045 0x4ac3b844e9888e 0x90600c82408b8f 0xcd2276c4ed0de9) (w 0xdbc3be433589d6 0x136c16885fa89d7 0x172e17280a48b93 0x138a2e6c05f0d8d))) (q (q (w 0x26bc23c42298452 0x11844c1845c89c7 0x182a2eac865087a 0xfc08745d98162) (w 0x42a01fc0fd01f2 0x3b431140f98312 0xc1607683048313 0x179631a850b0c19)) (q (w 0xaf2022c04501f9 0x4344d845eb8092 0x197c45e45f98242 0x17f636686450c92) (w 0x269a303c1fb0cb1 0x20c2d546158baa 0x24c40c5878e8107 0x19660fd85b48b57)))) (q (q (q (w 0x26e232fc0c101a5 0x304051468b8cd2 0x1a5e24d88d08147 0xd1201fc03f0215) (w 0xcec45a434584ae 0x1a6615a880c8677 0x11e234dc4970035 0x4d424d81d9133a)) (q (w 0xe40b9852e8937 0x93a356c217042a 0x1a8a274c7e709d2 0x1aec1f946b18592) (w 0xfd419d83728d67 0x3640ee80d48d6b 0x1b3624987508d97 0x4d2368c04905a9))) (q (q (w 0x6d41a646d78d9a 0x96612c8348869b 0x19ec1738049112d 0x1c2e8451b8a36) (w 0x106e126841a8ba3 0x21ea36ec92f049d 0x1b9649886c10d9a 0xd5a374c3c91335)) (q (w 0x240a37ac30d06d2 0x1c1e18687b31196 0x1262386c26307ed 0x260425f44998752) (w 0x218c1cd824e8e3b 0x1cee00c84e48e63 0x15ea2b5c56b05bd 0x16ac372457b8032)))))))) (q (q (q (q (q (q (q (w 0x10ec3f289a68dcb 0x124c16183748e7f 0x2334333824e8587 0x199e19980d486eb) (w 0x1914321851d0965 0x1bde00e86f68967 0x198a2e4c4930b91 0x199a287c5b50a1e)) (q (w 0xac14643398672 0x1974028402b84c2 0x1bc2e182a700aa 0xa2c0ae840a80a3) (w 0x98647b842080ab 0x12541ab84e3097d 0xa36127828b861a 0xa9421e819108c1))) (q (q (w 0x11ee18c847a8323 0x26ca200c401108d 0xd6a271c35307b6 0x11d423c83db0132) (w 0xf6c25b84e287b7 0x12362eb848c87b7 0x1054098886d08d2 0x1b5438a842b044e)) (q (w 0x89415b84e50a0e 0x1236436848c896f 0x12dc234855f08b1 0x170411384150262) (w 0x139428386d50e2a 0xb1c11282b70662 0x1f2a113c42b066a 0x7dc163822704fa)))) (q (q (q (w 0x1b542e0854d08b2 0xadc19884e50aaa 0x89e2158335044a 0x47408c80631229) (w 0x10ae00c850880c7 0x39c28c808f0709 0x7b2047c5f30b12 0x15040588519041e)) (q (w 0x1aac2ee446989ca 0x2e4108422b8456 0x1e417442118602 0x155a135c2af04d6) (w 0x6428c80a7041e 0x12de2ba83488603 0x1d8a271c2490ea5 0xe9c17b838f051e))) (q (q (w 0x120415b44e5931e 0x1466134851a8a13 0x146e0d581270bd9 0x157e11287930b69) (w 0x17061e4880511a9 0xa322e1c5c90c8d 0x1dec323428d906a 0x177621483348b93)) (q (w 0x191a2f0c5e10c8d 0xa0c171447d88fa 0x11ac23e42838812 0x18ca171c2f7077e) (w 0x1a9c3234409817e 0x101641a840488d7 0x191a2f9c8351159 0x257c09a45d18ba2))))) (q (q (q (q (w 0x56c06d46638ede 0x12b202ac0550816 0x8f41008203086a 0x36e2b0886d0032) (w 0x962100c1b708c1 0x120434440018002 0x1e1212cc01905fe 0x39c108440b81da)) (q (w 0x7140fa86ac81cf 0xf2434d42118296 0xc5618a8646886b 0x191a0e4c1c90c8d) (w 0x11dc3234497892e 0x11d623a864688ef 0x191a23cc4790c8d 0x119c1e743c98792))) (q (q (w 0x90e00c8242879f 0xc8a11ec0190479 0x124c323432388ce 0x12b600c84b48927) (w 0x12c2257c019095d 0xc3432344b18032 0xc461888646861b 0x191a189c3130c8d)) (q (w 0xc64323431b8636 0x116600c84588633 0x133a25ac0190999 0x125432344cd8032) (w 0x8fe00c823e892b 0xf32267c0190b15 0x1d3432343cd88ce 0x155e00c85568b17)))) (q (q (q (w 0x1662333c78f0c8d 0x12a432345998032 0x129623384a48953 0x191a353c4670fd5) (w 0x642f446ab8ffa 0x1b563cf86468bd3 0x17d21d7c019075d 0x643ac45f58032)) (q (w 0x1d1e00c87fa8e2b 0x191a337c0190cdd 0x119c1b9474d8f42 0x1d463fc864686e7) (w 0xae23a9c4670fd9 0x216432342b988ce 0x1d6623388188eab 0x1fa22fbc0190bed))) (q (q (w 0x119c410476188ce 0x1dae45286468ec7 0x21c23b6c8a70c8d 0x119c3ec477188ce) (w 0x1de642086468ee7 0x191a310c6210c8d 0x2354323401b8036 0x19d600c86748ef7)) (q (w 0x191a344c0190d11 0x17ec32346c38d86 0xb8617086468bf7 0x191a3bec7ff0c8d) (w 0xe44323478591f2 0x1cae39586468723 0x24b23c5c8510c8d 0x64482478f8032)))))) (q (q (q (q (q (w 0x1a3e34786468f23 0x129a1dbc019076d 0x1b0432344a788ce 0x1e4e4a486468d83) (w 0x191a18fc31f0c8d 0x642474797926e 0x1e7e4608646891f 0x1b8a3d0c9190c8d)) (q (w 0x643ad46e38032 0x16e623385b88eb7 0x167a03bc01900ed 0x119c1ee459f88ce) (w 0x1ea64cd864687bb 0x191a052c0a50c8d 0x160432347b39366 0x8c611886468b03))) (q (q (w 0xcfa296c0190a59 0x119c417433f88ce 0x1d3e00c874e8f7f 0x191a158c4670561) (w 0x1d7c32347c392b2 0x16ce2d986468ebf 0xf52364c6c90c8d 0x6423643d58032)) (q (w 0x86600c821888db 0x191a285c0190a15 0x640d141d783ae 0xee600c83b88347) (w 0x1dda14fc019053d 0x119c2b447778032 0x161623385848ad3 0x82a275c4eb0c8d)))) (q (q (q (w 0x119c299420b8032 0x8a600c82288a67 0x191a2e5c5cb0c8d 0x16ac32347c79106) (w 0x1b5e36b86468b57 0x191a34bc6970c8d 0x64053469b8d36 0x60e00c8182814f)) (q (w 0x191a366c6cd0c8d 0x642f246998d32 0x126e24d86468bcb 0x191a24cc4990c8d) (w 0x119c35a42c38586 0x11ee23d864688cf 0x191a35ac6e90c8d 0x644d4437586ea))) (q (q (w 0x89e00c82268dd3 0x191a372c6e50c8d 0x1c1c323428b8516 0x1d263a486468e0f) (w 0x191a37ac6f50c8d 0x64246471d8e3a 0xf6e1ed8646891b 0x23a234c01908d1)) (q (w 0x24f4323408f8032 0x6600c855e8f97 0x191a2afc5c10c8d 0x22c4323428d851a) (w 0x198e33186468b83 0x191a3e6c9750c8d 0x5cc1204435886a 0x79c27c82210426))))) (q (q (q (q (w 0x141c2aa81f703ea 0x9060fc80a68427 0x6ce0d981af0269 0x137426d84470945) (w 0x191e11284b48947 0x4323e7c6bb121d 0x21f204ac09501fa 0x7142ab40fd87d2)) (q (w 0x1f4e034811e8fa3 0xe021bbc24906ed 0xe8c3ac47d5843a 0x12d2126c24d0552) (w 0x1ac624088790d62 0x2022bdc57b1141 0x61411a47d981a2 0x1f7e0de8478846b))) (q (q (w 0x16023f0c2f708e9 0x112429e47e38552 0x1f963fb87f08a7b 0x29a3f4c6730be9) (w 0xcaa3f5c6130446 0x13fc2e985a904f6 0x9ee0fa81f70a3e 0x8fa062c6bd0189)) (q (w 0x147e0fd84b10aa6 0x560f6801503d5 0x18cc1ae80af0af5 0x170432f88e501a6) (w 0x8bc01781211286 0x189438a864281a7 0xbfc0e4847883d7 0x10ec26981eb05ee)))) (q (q (q (w 0xe9c31a839301a6 0x1f9c017868b0c66 0xeac09281210d26 0xa0c03e846281a7) (w 0x1eac04b810705ca 0x4d447388a90d96 0x10ec22484d50576 0xbc05483a70012)) (q (w 0x1f63f384030756 0x1d5c0dc884511d1 0x1f438f846108ba 0x1a4c3f381210806) (w 0x1f606981250152 0x4d2069c1b90f59 0xbc03e80d30806 0x48434981250fce))) (q (q (w 0x241c06a407d9362 0x41a0dcc10500a6 0x4d411780ab008a 0x6e407d85c70376) (w 0x49401780d3074e 0x1f412786930242 0x6e64d883a90756 0x250c063845b0049)) (q (w 0x6ec09a86cb11ca 0x26c401780d300fa 0x14dc06a40258242 0x3ec043810500a6) (w 0xbc09081b9004a 0x1f41278693024a 0x964d883a90756 0x205445480ed0dd1))))))) (q (q (q (q (q (q (w 0xe4c31a824f004a 0x26c41d583a70752 0x1f614086da804b 0x17843d480990d1d) (w 0x11fc3ef40998c42 0x1d343f2824e81a7 0x3ee1e488050876 0x1aa2082c3bf0e79)) (q (w 0x10ec3c58493102a 0xcec34f83ac8373 0x3be13e80ee83d7 0x8fa13ec6ef075d) (w 0x155411e423f83f6 0x13c421b423d8e76 0x269441d42838786 0x132410542bb864a))) (q (q (w 0x71417f875b0e9e 0xeb63598726864b 0xf0e349806f0015 0x2bc201c87f099d) (w 0x10c0268108886f 0x1360bf82548087 0x31a0bfc12b0c05 0xb9a063c09b0dee)) (q (w 0x26c2224c0c706a2 0x1d92021c1210086 0x10da22dc3af038a 0xf0a063c0c706a2) (w 0x31c04d8449003a 0x2443e28308803b 0x95c1dc804d064e 0x133c12d803300d2)))) (q (q (q (w 0x26e1d182c28123 0x29c1c0833103a1 0x11aa063c2b7075a 0x1dd40de834705ee) (w 0x183405a82550aae 0x74605f8556816b 0x8942da82111085 0x7ec4a582428613)) (q (w 0xf2441883748663 0x2224442876086a3 0x1db221bc5190876 0xc5415787110736) (w 0x1ad418d87228737 0x11762ee87508893 0x157a1cfc39f0fb5 0x11fc416446386a2))) (q (q (w 0x82e10585570af6 0xcf619e83a909bd 0xea60d58127082d 0x3da235c30b049d) (w 0x1c4207bc38f119e 0x1742264c24f0616 0x134e18c835b04ba 0x15ca26ac3fd03ad)) (q (w 0x4a226fc24f06ea 0x4fc09a44f18792 0x66c041413f82d2 0x4d41fc815d02b2) (w 0x72409f81d702d2 0xab4005831908fa 0x11043a882a5059e 0xf2435584df10ca))))) (q (q (q (q (w 0x1c1c254413f89e2 0x5661e480090632 0xdd426f830d06ad 0x5640b6800a82bb) (w 0xf240ae886509e2 0x53c0a9808282b3 0xf24023813509aa 0x1b1c20f843d0d36)) (q (w 0x11c02082ad02d6 0x5641e4815d10ca 0x6640eb4041827e 0x104005831907b6) (w 0x57443284f102b2 0x12ba020c13f0792 0x11e1f683d304f2 0x23fa041c73f0e1d))) (q (q (w 0xedc1bf83850066 0xbfc1b0835f052e 0x20e04186148067 0x4660f686b70231) (w 0x25c2f082dd0ba1 0x2fc12d4097813a 0x4fe1b78748813b 0x13ea0a7c2db0a49)) (q (w 0x164c0f884530276 0x3041ab4153817e 0x17a4069855682b3 0x57606f86e281a7) (w 0x5a62a386eb0015 0x133a0b5c7e910f9 0x11fc3f0414f829e 0x224a13cc66b068a)))) (q (q (q (w 0xe410b42978532 0x79c12d4217842a 0x1bbc13d42a58f1e 0x105c1e082210ce6) (w 0x17b41c085f5075e 0x18ca167c65307ca 0xd429742dd8d8e 0x1b24366840686ff)) (q (w 0xf6e3bf8168876f 0xe421f6c25f07ed 0x15b417a43f78792 0x15ac12a4407848e) (w 0x5b44ae445384ae 0x1356058811882db 0x8fa26fc03500d5 0x128a278c5a30d3a))) (q (q (w 0x6b2251c22f0fce 0x1a5410f8221028a 0x1a4a292c23f07ca 0xa436541af835e) (w 0x2b4127452f8186 0x154e18b891e8a6f 0x255a145c3670515 0xaac437436786de)) (q (w 0x15ae41287e28abf 0x93c09a82650de5 0x20202bc05900ae 0x1a4c09080290042) (w 0x2b402b4021824a 0xa429780d901aa 0x8409280c30d26 0x202010c9b10242)))))) (q (q (q (q (q (w 0x164090802900e2 0x8434989b10cd2 0x3cc1c54021824a 0x196c0054057862e) (w 0x1c64d8802100ae 0x14c090806d0101 0x1a4c0928825005e 0x26c4010800b00e2)) (q (w 0x209433485108187 0xe9406180c10152 0x1a4c4d8812500e2 0x3cc2d7864a80e3) (w 0x9d2061c9b1062e 0x10c02482ab015a 0x192c00583a700a6 0x49401081210186))) (q (q (w 0x30e03886931362 0x5fc08680ab0469 0x25b413a410d80a6 0x48402980490556) (w 0x12634989b1024a 0xe94412802f0d15 0x42c0ea80f884cb 0x2a418b80a304ca)) (q (w 0x8409080490016 0x131434989b1024a 0x3d4079800a8093 0x26c403880c30092) (w 0x1ccc12740498042 0x28e11284e680e3 0x30e3ad82390fa1 0x3ce4dc809f0f91)))) (q (q (q (w 0x153c2df85e701b5 0x10ac176848b0912 0x19241ae81fb0bd2 0x36e112812506de) (w 0x13e207cc30d06a5 0x164127410b8352 0x63c0058085061e 0x26c401081210cba)) (q (w 0x2a11cc69300ea 0x1ecc127831900a2 0x108432183c105c2 0x67c0d084590852) (w 0x1e1c09b83bf0472 0x50c32283e90cc2 0x8403a82e704a2 0xebc2ef842b0b7e))) (q (q (w 0x67e32086490d26 0x2a11cc31906ad 0x92401789670d16 0x8409089b1033e) (w 0x17bc322419f8d26 0x8bc0f0847b0c96 0x6dc0d78095026a 0x190c1e5828f005a)) (q (w 0x19940408085034e 0x1440058075118a 0xd7402480210242 0x93c02c86490c82) (w 0x26c4349836d06d2 0x178a04ac125033e 0x2424348419f8902 0x107c3d182ad0016))))) (q (q (q (q (w 0x1d040f9819f0852 0x494010812107d2 0x10ac2ed89b1079a 0x120404a86410092) (w 0x3c439b419f8c92 0x69e240864681e3 0xf340cf80f10c89 0x179c32581a70852)) (q (w 0x12432480950856 0xf040e2846e81e3 0x12041f985c50c86 0x6dc232419f8c92) (w 0x12bc33b83e70c8a 0x120434980f106ba 0x179c0d3819f0852 0x10ac2ed864b0c92))) (q (q (w 0x120c33840f18c82 0x7141f7846f090a 0x10b4217878704a6 0x67e1d785df0782) (w 0x242413980f306a9 0x1e8c15682490016 0x26c40108121083e 0x67c20940f38d26)) (q (w 0x15f20cfc3c1052a 0x12c41978363048e 0x8ec17582ed09da 0x190c079842905a6) (w 0x3241a183e9033e 0x16fc3248635079a 0x17142d6842b0bb6 0x3c4312864107e6)))) (q (q (q (w 0x19140248095024a 0x1294125873681e7 0xf0414a84130852 0x943b189a70c86) (w 0xfcc2d68635079a 0x2120cfc6250c82 0xb5411785eb0366 0xa54209842912d6)) (q (w 0x18d409086430782 0x26c434980590c4a 0x6bc22084a4835f 0xda41b686690fce) (w 0x16b4078819f01e6 0x1244d8864107e6 0x1742078c125012a 0x8ec16940f38182))) (q (q (w 0x10f432284ed033f 0x16fc15682d50852 0x190a0d7c6490856 0xd7433481af060a) (w 0x14c32082550b12 0x259408641af8d26 0x1b2c0ab8045026a 0xa1406c80890102)) (q (w 0xbdc0d7835904e6 0x18d405281210a96 0x2c02986250092 0x8404a812501e6) (w 0x6be34980f11362 0x6ce06581b30111 0x1dda123c0530156 0x18d417b838505b2)))))))))) (q (q (q (q (q (w 0x1e02132c2550b12 0x2040178265019e 0x91c08480dd008a 0x2c02981af015e) (w 0x8409086930c4a 0x3cc02480a51362 0x25604a812501e2 0x1d0c322847f0995)) (q (w 0x4d43f389410c96 0x259c321802d005e 0x494090806f0566 0x1be1c986931362) (w 0x1bc00580c10471 0xdbc01080a50f9a 0x112c4b140f1824a 0x304054830f01ae))) (q (q (w 0x81c28b41af86de 0x1bc02888870942 0x238c0d7800b0566 0x843b887e7067e) (w 0x4941b786931362 0x1f42028c0f10242 0xf7426080af03e6 0xbc353868b1342)) (q (w 0x1442a182330492 0x1a4c4d8802101e2 0x146090812506de 0x7cc2b488df0d49) (w 0x841ee80af0fa2 0x1444158406f86de 0x304054830f0a96 0x1a4c4d8802100de)))) (q (q (q (w 0x25a2037c12506de 0xc3c1ab824f013e 0x1cf2078c0c10152 0xd5c1ac853304a2) (w 0x7844928234835f 0x3340658517007e 0xf041d785df035e 0x259c0428643005a)) (q (w 0x2c1e180530566 0x84037877101e2 0xdbc32086931362 0x2540908051024a) (w 0x1fc127406f8092 0x43c46e8187015a 0xbc11a810d026a 0x14c4b38085005a))) (q (q (w 0x494090800b0786 0x3c203fc6931362 0x212065c0c109a6 0xfc0bf8235008a) (w 0x48412340cd80a6 0x204022810c81e3 0xd6413982850112 0x1fc02980cd01e2)) (q (w 0x1b943e680cb0016 0x124010805100de 0x4941b786931362 0x190a028c0950242) (w 0x4d40c08715084a 0xbdc04f810703b6 0x26e41ab80d7005a 0x18d405480c10242))))) (q (q (q (q (w 0x1912037c6250092 0x19ec31280db0062 0x28c32440318c96 0x19ec052806f06de) (w 0x192c02c82d10596 0xc3c02487e7049e 0x1442037c39300a2 0xca4183407f86da)) (q (w 0x16b41c183850826 0x10a412a83f30b12 0x190c15e829505aa 0x22c00483d10d6a) (w 0x1d6c312863501ba 0x43c06e8899043a 0x93c03780590212 0x124090834300fe))) (q (q (w 0x2a4028830f0182 0x1d6a037c9b10d26 0x192c112863501da 0x146405287530fce) (w 0x1fe4d880510092 0x43c1ab80ad0645 0x1d6c061821d015e 0x2c02980ed0242)) (q (w 0x1a4c4d8802100de 0x22e024863500fe 0x264204ac34f01f1 0x25412782d5036e) (w 0x4d40f081db01ae 0xb40178185124a 0x12c04080850f3e 0x424021803f008a)))) (w 0x14c02880490242 0x26c4010806f0016 0xfe045807f0d26 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,218254266155014),(2,1121498024188764299),(10,11438305440069220450344),(12,114859759901112008570535968),(13,1121530463406276722),(14,14161666199),(15,132506923581613),(16,14429511713),(17,75264524574524632911257745),(18,139104395960353),(21,8560262141533687586951),(24,5111739215219529181542942857855009),(25,57491565274013368737156950738342133766),(31,972895727280881697),(32,1058472920454709362),(33,990903528384978977),(34,119857170497679),(35,113652235457531251960594505),(36,14698602529),(38,47834259308566),(40,15436800033),(42,614090803631881119930512515220),(43,8117553798961654112403),(45,544755279439118144216088346768),(46,9335174030111171772494),(49,1752057487357558801),(53,2877773149089082458118),(55,118207768846369),(56,968390482211733654),(57,113812943544455),(59,6107168790),(62,127008157278374),(63,121510532145185),(65,9335137998015014060238),(71,50032745381907),(72,34458186293667916167774230),(75,69521315270104604231188594),(76,124259512541298),(77,76473745564589931191795826),(78,5838733338),(80,409872651033772046),(81,68727597850716),(82,995415378846400626),(83,4026990624),(89,5301993504),(90,76473745253783824086261816),(97,63224133402646),(98,175938504720416),(99,37783359595007339110301728),(105,7748177509190992330774),(112,119856968712249),(113,103367400792108542871592982),(115,104584702257691367991533587),(117,1558304301049856011),(119,1612345298024849481),(121,8486470661086244921458),(123,990912328102019210),(125,9335137998015349612658),(126,108203325485551235583762470),(128,136904701427881),(130,108208048433061136637419590),(133,1747458781316784172),(140,252229069071138838),(141,157232310468622),(142,157232310435854),(143,157231907782670),(146,1245217),(148,127008761372807),(151,222104838832168),(152,8389017642),(153,9335174029561348718773),(159,9187464955233519714418),(160,127008761258119),(161,16174932113),(164,891425031574052344718489616454),(167,396364601266274326),(169,767558189237580618183309672458),(170,8523413693231168536710),(172,972895731106128019),(174,4026875933),(175,34760528465067011962683442),(180,1058466873409659014),(181,517972787999858726),(182,129758144454795),(187,172630640795674),(189,33853944816850376856051752),(190,170432020135958),(193,6107168782),(196,119860592492571),(198,138554573168781),(200,132506923425997),(202,75264635318065312367788238),(207,111225640025577860217905185),(209,14316114619603850887185),(211,1711436585998639212),(214,4132304886632550826000),(217,54407565529895666034286732),(220,9335174030111171895410),(228,99517816004722),(229,14161445043),(231,981897982156300435),(232,5838929970),(235,1058473471284396146),(236,139102986346675),(239,1121523865060966552),(245,8892389116998617612505),(254,1396182411850883094),(255,98416425255046),(256,16175169681),(258,138554573144173),(261,75259875432023019672190998),(264,11585073250524889292849),(265,15976627795826120540183),(267,172627352502283),(268,32340979518189348573102098),(269,792721505616273543),(275,4612226512512260407344),(276,1711436585663029293),(277,562977443359727630),(278,1441220608355901472),(280,9335174026808475754610),(281,1035949424760234190),(282,138551150149809),(286,4026990640),(287,175929981108256),(288,4026794009),(289,175925618933792),(294,9335110967620351402099),(298,428),(300,4612231017210795745367),(301,2147696662),(304,9298240006267967348906),(309,1058466323385409671),(310,127007486197895),(312,1139543211641249949),(316,62480652945560966867165760774480781391),(317,61484056214735868180431193447038656556),(318,371),(321,33853944816855327812714540),(323,136904768463029),(324,15052962048396000591900),(325,136903627808882),(326,1121514518407086194),(331,1630361895557521419),(335,58830449360938),(338,32989174300698),(347,563013732679901244),(348,579422437386274564424498511987),(349,623997044324473768516387455091),(353,76473745564587181741637746),(354,13429788193594314154028),(359,72544182771079783263895584),(366,127007485706326),(367,1504245711217672206),(369,97863179329587),(375,931042139757982528365619109949),(376,139103993348269),(377,378345254753468432),(381,34759827421229969580310534),(384,3758358550),(386,1558304301049856079),(388,11807330406184302493728),(392,120410819158130),(393,117112149532786),(394,120410953375858),(397,120410684416114),(398,9335137989765589434525),(399,8338910223695174844530),(400,136905372541073),(402,563013181447528474),(405,921139219441970303187357696050),(408,11807055750386760491040),(410,8389492828),(412,7859263322892843270280),(413,1085495068377948360),(414,9335115470120399896733),(418,12618036865563303231567),(419,1540279456911474710),(420,846853145309220564801958363154),(421,1540278906820018198),(422,1139543212648358057),(424,8892389116448593272946),(435,1139547609352282265),(440,136903761952921),(441,76171514199764863985320051),(442,1058472920589369458),(443,136354006147224),(446,224307956056143),(447,3910943954999190028303),(448,4026925088),(449,1558296054712582170),(450,1558295504352788506),(456,124258907996274),(460,138553096110173),(461,9335110967620418527346),(463,626472924366164547869290889416),(468,7583760401),(470,563012083009683516),(471,420),(473,15827824379233628250182),(474,12765628834750780792858),(475,626472924366146531821647741042),(476,463919145969901590),(477,157236001505294),(478,990912328638890130),(484,129208120270962),(486,15436898419),(487,15705333875),(490,21475295261),(493,129207382008015),(498,8120565792),(502,132506654990537),(505,416),(507,1058472920119132274),(512,136905372663977),(513,113812741292054),(514,626472924366146531271154008233),(515,504449342854725648),(516,1753111),(517,172631714914354),(523,3758489632),(525,9187564045424532250829),(533,413),(538,1121525515335147634),(539,626470506330044367624853905523),(540,131956025983003),(546,1058470171139219629),(548,8671010166567827824754),(549,1121528812594897041),(551,355808562502696975),(553,463918595677175822),(557,7718322258),(558,8671010157216475791452),(559,109416679050727388246532170),(561,72846451641947976275509362),(563,76171514199764863985188979),(564,33538863005721),(565,986406530055766216),(566,7717863450),(570,134155586912370),(571,134155586650226),(572,134154512908402),(574,124258908258418),(582,37783359595007339177345073),(583,931043344219167655751412285492),(584,4243147501553859362841),(585,139104933027954),(586,136905641074802),(587,136905640812658),(588,1139527816330846322),(589,626464158805286995980201558130),(593,1139543210299138205),(595,1135041810835865715),(596,76171477279255118197964914),(598,1693419987324829752),(601,109417084915129658790273098),(602,1711436585663037500),(603,1010262439420710375717817466898),(604,563013179098267670),(605,127008023109777),(609,222105442811944),(612,9335038907826619105480),(614,1711436585662906428),(615,2147663886),(616,1623493640064728121350),(618,252229069071138841),(623,2877885740179345498118),(624,139104396075179),(625,1139547061341700301),(626,61484137663792735386492122205717807131),(627,563016481593065532),(628,9335137985368885264541),(629,9187464955233519591538),(630,544997684231733304),(631,1441218403963764753),(632,544998780857221146),(633,213856219643910),(634,170432020283414),(635,216055242899462),(636,213308745809960),(637,222652312666118),(638,224851335921670),(639,224853617901608),(640,3449143),(641,120960977133715),(642,3514655),(643,3547451),(644,4612231017211802509372),(645,6107168793),(646,1085485721186599062),(647,562999984958734358),(649,118210990121095),(650,9335174025161289031864),(651,1121530462063755417),(652,127008090284239),(653,8389533713),(654,128658296430691),(655,544999333566054432),(656,61479310120983581885907971940762877992),(657,3186983),(658,96725503095493164817186832),(659,3186987),(660,1765467132310904838),(662,50583642456090),(666,9335174029561080512725),(667,918844285683703957),(668,616564265231168433073143726102),(669,4612208486565724749856),(670,16980517037),(672,3547447),(674,3416379),(675,14698537099),(676,96768432914471),(678,175930249510960),(681,8670956121173276205203),(682,3547457),(683,3758506006),(684,98967926169768),(685,3252597),(686,218258695880776),(687,8080597252170094690443),(688,224306009833544),(693,71032472544650382047158386),(695,27506272503542194532073478),(699,3449175),(700,129207314800785),(704,990912328974811250),(705,792721505079328783),(706,9335038907277064642675),(707,16712081577),(708,3514715),(709,1017933926604423282),(712,157236001505306),(713,170430141235250),(714,3285347),(715,16175128745),(716,5906292806),(719,9335169526510470668403),(720,1139547609620979900),(722,1139531116678127770),(725,1139547609687761010),(726,3416427),(727,1139531116342100001),(728,1040449725517127830),(729,1139547610090717298),(730,175930249510944),(731,1053963273782313099),(732,8670987648570161209459),(734,1824024375511933004),(737,1139547608681250930),(740,1139547610694828146),(741,8154442783509445722226),(742,127008023109647),(746,1085496717980836020),(748,119856968712215),(751,3449191),(754,14630977568),(758,8389001248),(760,127007485730951),(761,9335174015815440072885),(763,4243215057748501389391),(764,990895282450432033),(765,1139547610761625714),(766,1693489815441162356),(771,136355548889145),(792,119861129461783),(812,175930250043424),(816,13208413754460270542886),(817,9187564043225642893426),(818,13893189777),(819,1139547610761887858),(820,119311441690777),(821,13872496542763753201752),(822,3088695),(823,3355787290),(824,3099395317540793450536),(826,517972787932479526),(828,1058466873409683663),(829,127008023109834),(830,9150666051479267770566),(831,1139539913509396685),(832,129206509478030),(833,1058462474557784206),(834,3547423),(835,127008761307271),(836,63779392733266),(838,157236269940750),(839,986406526230118514),(841,1179681),(842,170432422887462),(843,1139531664151781490),(844,8670956121169920614514),(847,139104396075240),(848,9298280541963685781725),(849,3431499767861029175324),(853,1139534964968824946),(854,94904587819736584939773992),(855,37783396492985339107278880),(856,7707625170971705306018316785516572),(857,381),(858,1058472916428152946),(860,139103053766856),(861,3416445),(862,2031673),(863,213310893555784),(864,1139547609419415666),(865,1139547610090455154),(866,3416411),(867,127008023109774),(868,1139547610493419634),(871,139104395829424),(872,8707854107418469433483),(873,132506654916777),(874,9335020892325443477618),(875,9335174016363585175666),(876,16912711741),(878,1121528812595151024),(879,1040455773166624934),(880,14631010331),(881,4026875930),(882,1139547609688113266),(883,8892371093802672767112),(884,1053955568677117978),(886,120410080493651),(887,3449203),(888,14430101639),(890,968391028141899890),(892,9335151499467107565724),(893,229707772936142854),(894,1918659564040838266886),(895,136355146186809),(896,563016481458847816),(897,129207784136843),(898,129207314800782),(900,1139543212648317098),(901,129204025663563),(902,132506655056073),(904,1139531116342493384),(905,118211393175753),(907,139104060407989),(908,127007486189710),(909,13355960682153647882282),(910,1121530462802215026),(912,136905372786737),(913,1058466323049865370),(914,170432020283430),(915,14020088508102268911676),(916,972895730905194646),(917,986406527370879090),(918,968390482010407111),(919,977399330801049742),(920,1058466323519627468),(921,118211594494102),(922,8523382168583599734931),(924,1121528813870399654),(925,432),(929,9187577558973267247304),(930,139104060407869),(931,931043344219167655751412547668),(932,986407080079573106),(933,1049465171377447046),(935,517964540790104090),(937,8523377665534265466995),(938,9335174018015335997554),(940,8117553798412569755763),(941,7718010906),(942,8634067138824709456076),(943,616562451916671906465533198450),(947,136905372786864),(948,1139539913509298381),(949,7969961827575354515570),(951,136905372786861),(952,9187460451637516640371),(953,623994324019996184869802205299),(954,3514711),(955,1745010702),(956,990912325082046578),(957,71032915275520298536501362),(958,1139534962686836850),(959,129207314800775),(961,1035945575932575944),(962,1139547610493157490),(963,13208413754460270772294),(964,1121523315976634537),(966,1121530463808970968),(967,4026941466),(968,21475328025),(969,9335174000970690699378),(970,12765664862997775466522),(971,1139547610694869106),(972,1058466873409683661),(973,1121530461929537689),(974,1612416766616289350),(975,1058472919582457970),(976,1121525515335049330),(977,8707921672962785788108),(978,136905372827879),(979,1288072926284955665),(983,21072592925),(984,1035948325181448397),(986,1139547609688113333),(987,8634116677871190270156),(988,1053962173465329862),(989,1135039612953886861),(990,9335151511563212128460),(991,76171514199764863649734771),(992,995415378242396298),(993,76473745587107379573063794),(995,1121520566325100658),(997,71032915262005098922950770),(998,1121515066619011186),(999,1878069771338743868),(1000,7717978134),(1001,1288072925882269703),(1002,12683968544),(1003,9298240006267967611082),(1004,65590129361329886120231052),(1005,76473745650166570851860680),(1006,9335174027361318961352),(1011,139103053611165),(1013,927827290380238880),(1017,1085494518957662409),(1018,1121523315976626377),(1024,76473450488742895968469198),(1025,1058466873409249419),(1026,1085496717980950733),(1027,7564079388915934544008),(1028,1630361895557636173),(1031,127008761258150),(1034,1139543212648243401),(1037,225331384385924658206475477010),(1041,205062408601640),(1042,121510733349021),(1043,1139547611097555175),(1044,1139544862318362829),(1045,1121523315238314134),(1049,1121528814004502732),(1050,136903762043084),(1051,1121523315976560841),(1052,8560329705974532849870),(1054,1139539913106604205),(1061,1139539913106366621),(1063,113809252540554),(1065,1139544862318485692),(1067,130306826453197),(1071,1044962122311327951),(1074,129207784546474),(1076,1139547610761887925),(1078,224857711607857),(1079,986399382491603098),(1081,129207784562827),(1082,127007486197961),(1083,1058472920723677391),(1084,14020088512500852293692),(1087,13893156879),(1088,121510599155912),(1092,1139543212648243404),(1094,157236270391328),(1095,139104396075184),(1101,132506654679089),(1102,1121523315305160857),(1103,113812943519879),(1113,1085496717511073962),(1119,116009685147786),(1121,27447746566),(1124,16175169679),(1127,120960977551507),(1128,1139544860908757149),(1129,127558852821161),(1131,14564384825),(1132,136904701657257),(1141,9298240006267967209642),(1149,119860592730187),(1152,170430141235238),(1156,118207768879242),(1157,1121498024121827481),(1158,1067448230181216398),(1159,1711436585126035516),(1160,129207784661131),(1161,129207314800655),(1162,26105569286),(1163,1121530463808970936),(1166,132506654941329),(1169,26105536522),(1170,139100905865373),(1172,162181455118376),(1177,234211372563652614),(1180,1139544860841803964),(1183,940931148534689195368192270396),(1190,1010267275345448851108805279782),(1193,213309081354280),(1195,1139547609419391129),(1201,1121498023584923801),(1202,76472675437228434505547921),(1205,584374197506482051782802645132),(1207,76472675473257231524511897),(1208,65288783476248604570755222),(1211,136349911293980),(1212,136353266909241),(1213,1121530463137374361),(1214,1666395090623094871),(1218,1139547611097522381),(1219,10552672637123050078222),(1220,138553095847963),(1221,132504910127280),(1222,72846414748459278966317232),(1223,1139531116342124698),(1226,9335169515515353694236),(1228,103916265373852),(1233,72846414748463677214220495),(1240,1277985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2332797,get4 s2332797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2332797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c02981210365 0x2ac349802100de 0x362025c9b1007e 0x226016808902ae) (w 0x8d40c586d10109 0x93c0448925026a 0x484025835904c6 0x1bc005805300a2)) (q (w 0x2ac03f86930042 0x12e4d8803f015a 0x4d4127818712d5 0x204042802d005e) (w 0x2b402585f9008a 0x14c03f803f0156 0x4844d886930016 0xfe03780490042))) (q (q (w 0x17e408780450fb1 0x11634989b10242 0x19ec32580a30149 0x1141c988810fce) (w 0x1924024836d00a2 0x1bc005805306de 0xfc34989b10042 0x1bc036800a808b)) (q (w 0x1132025c6930042 0x10402182d5036e 0x1a4c4d88053014a 0x10a435981a680db) (w 0x14c02182d480ff 0xc2021c6931362 0x1b403f80431102 0x3440c289250c96)))) (q (q (q (w 0x204042802d019e 0xafc022804b0d8e 0x2c127864900a6 0xdb41b789b10d26) (w 0x484037803f06d2 0x49402880490042 0xc622086668043 0xfe1ac872f06b5)) (q (w 0x10e00185630541 0x19d2022c0691185 0xa72024c0110026 0xfec35c404b848a) (w 0x14e37286c900a3 0x902036c3bf0f39 0x6f4171406f844a 0x185a040c04d00ff))) (q (q (w 0xf240414089874e 0x2560db888e8117 0x189204fc3110f8d 0x53c31340ab8772) (w 0x13ec29540ab8156 0x3b431a40ad827a 0x13d411b82108183 0x33610389708197)) (q (w 0xf9c256866d0e49 0x34605f817c819f 0x189405f80cb0165 0x1cec2a083f30a8a) (w 0x10ac2a783088197 0x18fa06bc3f30a8a 0x3042c840db911a 0x3c631982550a0a))))) (q (q (q (q (w 0x276370809d0c65 0x192c3218225018d 0x123411340c78c8a 0x56494801481f3) (w 0x41e1e384fd0b39 0x31639d85550189 0x1c5c09a41099362 0x1d4c319410d84e2)) (q (w 0xeac3f3874f1112 0x10ec1a6810d0726 0x19240e28524821b 0x141422a80c10f4e) (w 0x1cec2a0855504aa 0x192432c864a829f 0x9640bb828282fb 0xa44086864b034e))) (q (q (w 0x3b418283850c86 0x18cc31a864905fe 0x11541e8814f0042 0x1aec36285450212) (w 0x1264274410d87e6 0x180411f891d043a 0x42406087a70c92 0x1cec2aa82550a0a)) (q (w 0x15540be414f821a 0x53e0a781778e76 0xfe40dd845f11a5 0x9c43218135052a) (w 0xb5c012808b0d2e 0x22e1f985ad0d26 0x89411e852903dd 0x1f4c03386bd09ee)))) (q (q (q (w 0x150407680bf0eee 0xfcc36280e70e76 0x18cc12a87750a0a 0x6061e8817f8042) (w 0xc7c3cf8865039d 0x102c37181bd02c2 0x22c0c0864a830b 0x18d40868109029e)) (q (w 0x42611284f08117 0x2bc05f80410c65 0x53e198862c821b 0x10dc40a88810cf5) (w 0x22c0a780f10a32 0x13420a7c73b0aaa 0x2ec110814502ca 0x13c41f2846d0e4a))) (q (q (w 0x18a44bc80770306 0x1cec2a081890c5a 0xf3c4d180f08303 0x53e045814f0302) (w 0x61e31686590c5d 0x3c607885cd0305 0x53c39d8555030e 0x884261414f8116)) (q (w 0x13cc27d81a309de 0x9c434b8134830f 0x13a438686328313 0xc0410e80bf0932) (w 0x53c4bc87eb014e 0xfb43f3418b8116 0xb9c0cb898c8347 0x65e28c826906a2)))))) (q (q (q (q (q (w 0x4d400581c90ef9 0xd3400f88730d0e 0x68c04e401f8792 0x68e0a7818b032e) (w 0x1ee417384471191 0x62c0cb809c834f 0x128c18e4197829e 0x69c12f8597032e)) (q (w 0x53c0c5801f0346 0x8944bc80a6803f 0x62e00f808b0c5e 0x28417b89090b61) (w 0xddc153828f00be 0x14643db867b05ce 0x53c28c835104d2 0x2fc28740a18316))) (q (q (w 0x7c325864903f6 0x7e31a80a10c66 0x217c1ae8137019d 0x4d2050c5190dbe) (w 0x1892067c6970b2e 0x7c349808b0286 0x22e49184f8803f 0xf9403381a909a1)) (q (w 0x46411080bb0306 0x192432281c509e2 0x7c07686250d7a 0x3c631a80f10c6a) (w 0x18cc06080bf0185 0xb72078c0f10042 0x60c03b805f017e 0x53e00f86448233)))) (q (q (q (w 0x248c110821f0215 0x19c35e80a7082e 0x18940a7818300ee 0x46608c810b8c6a) (w 0xea431884bb0bfd 0x18f431d81fb0602 0x42e00f810b0232 0xc7c09b80070f95)) (q (w 0x155c2a081bd1202 0x3c41e486bd0e76 0x42c0108633017e 0xe741e28808800f) (w 0x13f4194859b0b1e 0xc140bf806709f6 0x1ba407387770fa6 0x3fc31280c10c86))) (q (q (w 0x1a1431980bf1362 0x9542c487750e76 0xf4401083f30b5a 0x18d4085800701e2) (w 0x203c29b8054800f 0x4dc1ba83c903ae 0x17c2a086811202 0x1af405f87770e76)) (q (w 0x48400f81250182 0x18cc00380f11362 0x11f200fc10b0042 0xa6c17b829f077e) (w 0x162403580eb02ca 0x70c480801104aa 0x1cec2ab8541037a 0x30435e86430eee))))) (q (q (q (q (w 0x18cc05f81270c6a 0x1c16b801f0042 0x105a003c0f10216 0x10ec23081a10d7a) (w 0x1564918062803f 0x18e0b384fb0a61 0xcb413f86bb0d61 0x14ec28f80eb8aa2)) (q (w 0x71432c822b0d5e 0x1af403282250902 0x192431286010c96 0x3c60038379003e) (w 0x147c29d80df01d5 0x120408486590d5e 0x192432586bd044a 0x1c1bc80f1012a))) (q (q (w 0x87c0d48014812b 0x8fc05980eb8442 0x153c2a086bd038a 0x1924312842b0e76) (w 0x2561e880950c8a 0x133c0d281a9089d 0x1af405340f18166 0x3ec0bb4109844a)) (q (w 0x3c207dc095000e 0x25407d8645021a 0x1ae41ed40958c4a 0x192c05f84b881f7) (w 0x1af443b80fb0c66 0x1c04a82af10ea 0x1a1c224800a81f7 0x2542a380fb0792)))) (q (q (q (w 0x7ec1804095800e 0x1ad41fb40fb817e 0x42e1e4858b0622 0x94325822510f1) (w 0x1c0432541198726 0xe4c41283a704ee 0x2fc3e8414f9362 0x840bfc6330d7a)) (q (w 0xce20cbc0950317 0xe1c22e41a38052 0xe841d384a90c96 0x1b9a0d3c9b10726) (w 0x2014085824f04ce 0x6be01483c908c6 0x13412881410cf9 0x6bc05f83f705ee))) (q (q (w 0x69c40187790016 0x26c40928633000e 0xf2404a80210d26 0xe9c0bb4095832e) (w 0x192a0a0c007018a 0x19244d883a70146 0x28e00383930282 0x3d41c6855f08d5)) (q (w 0x18740e287ae8283 0x167c235875c82ef 0x1c0be83cf0fe6 0x254215854f0146) (w 0xe0444d8134832f 0xcdc25184db043a 0x9c43ae82b90496 0x3140cb817d0b3e))))))) (q (q (q (q (q (q (w 0x254003842b0a9e 0x51400a40a38146 0x563928221043e 0x181c0e283e5047e) (w 0xebc280842b0a9e 0x714075823e818b 0x192406286bd07ca 0x10ac1d7854f0a02)) (q (w 0x28e0c583d10146 0x1a1c05787350015 0x151c36f813703e2 0x3ae0b18214818b) (w 0x440fb84d10442 0x16441dd859301d2 0x141c062863301a2 0x1cec0e285050a02))) (q (q (w 0x1c32a8255075e 0x282062c095079e 0xf3c062817f03f6 0x2860c580a3012a) (w 0x37c11182a507a9 0x1182051c42b0a9e 0x1b4c0c440c59002 0x16dc005417d874e)) (q (w 0x5fe18a83a70ef2 0x5f60bf826f02f9 0x18ca08ec0bb0239 0x5f4325417f8d1e) (w 0x2fc30b82250c66 0x1af418080a3014e 0x5f60508095000e 0x26427d83bf052d)))) (q (q (q (w 0x18cc2d6821f025e 0x6940d480bb016e 0x3c407d83f3014e 0x189435e86450166) (w 0x254003817d0c86 0x33a0bec6490142 0x33e4d880250a7a 0x11fc20a83bf08ed)) (q (w 0x6b40b182290862 0x33c325854d028a 0x179c2a7812708aa 0x6f41f985ad0856) (w 0x240405f8557037e 0x8431983af0a02 0x175c1f8848e819f 0x1f4c03384fd0df6))) (q (q (w 0x176c110820f0eee 0x70c12a85050856 0x4f20c4c557037e 0x13e42ba85230002) (w 0x8f40d281a910da 0x622000c2550eea 0x33c3228001044a 0x155c28081bf1202)) (q (w 0x189405f86bd075e 0x5f401086330c86 0x254003837907a2 0x34a000c6490142) (w 0xd740fd85b1015e 0x18ca069c519062a 0x192400080d301f6 0x190a069c0070142))))) (q (q (q (q (w 0x17c400540cf819e 0x33c322814f0ef2 0x34c4d886930d7a 0x25432480010a8e) (w 0x96a000c0070142 0x18d2003c4cf008a 0x88c0ae40458dd2 0x33e06e86e28143)) (q (w 0x1492069c1810c45 0x34c06086490f4e 0x1414215854f038a 0x34e1d7850104aa) (w 0x4ec14b80b70df9 0xc0410f82210272 0x25dc11f86950782 0x153c0bb86190c36))) (q (q (w 0x141c1d785010856 0x3ee05181c50e76 0x8fc37f83c10c9d 0x11fc26d821d014e) (w 0x1d7417b847308e2 0xebc377842b0a9e 0xe9c07d8612827b 0x167c0e280a3027a)) (q (w 0x7c1f985ad01a6 0x1c2200fc4550002 0x34e00083cd09c2 0x1aa07dc7130991) (w 0x5942a784d109de 0x10ac02480b702c6 0x19040c1807708da 0x18d406086430c92)))) (q (q (q (w 0x34c00f82d70002 0x37c4ca838e8093 0x12c0a4413d81ba 0xba42d3856304a2) (w 0x17c01b84f30006 0x96c08d80bd0172 0xa3c07d8633027a 0x14141bc82d708aa)) (q (w 0xe1d785df04aa 0x9ec1d38745014d 0x104c0b1842902ee 0x141c2d68003053e) (w 0x1cec1f985df0dde 0x193c32a83c1075e 0x167c22a84c50002 0x37c27286168007))) (q (q (w 0x6842a4404b81ba 0x14f41f2872502de 0x12c08d805f0d7a 0x141428086ef0b5a) (w 0x190c12a83af07e6 0x1242a380030a3a 0xe000801f01a6 0x12140d281a906fd)) (q (w 0x60c2fe83e508da 0x18d406086490c8a 0xc000842b0bb6 0x45c229401f881a) (w 0xe3c17b828f009a 0x37c30b83a7131e 0xdf2024c25701ba 0xf94242848310da)))))) (q (q (q (q (q (w 0x191432486250bfa 0x421585db0006 0x185c1d383da81a7 0xabc21381610142) (w 0x7c00083cd01a6 0x13cc17e86be803f 0xc141298809011e 0x189402288fb052e)) (q (w 0x190c31a82550b12 0x3f4128801710fe 0x190432287870306 0x18d406086430c92) (w 0x16b41d785df0a3a 0x4001801f07e6 0x23e16d8624802f 0xfc050c5910c65))) (q (q (w 0x944057805f011e 0x12c3c3825b0236 0x190c32486410c8a 0x1bbc2d680170a3a) (w 0xebc1f985050bbe 0x4001801f04aa 0x12d4101817a8007 0x16d42f6822d099a)) (q (w 0x19243258481044a 0xc215854f0bce 0x147a00bc455081a 0x192c24083e9044a) (w 0x5c32486410c8a 0x105200bc0030002 0x19c200fc1630862 0x8a40a588090652)))) (q (q (q (w 0x29c273822d008e 0x176c2f385df0b5a 0x8942f686890a9e 0x120421583af07e6) (w 0x190c32486410c96 0x400180170a3a 0x1054162829e8007 0x16ec2eb832b041a)) (q (w 0x1bbc10f822109fe 0x5140b54017875e 0x29c20b8017029a 0xdc27d404b8782) (w 0x96c08d829f001e 0xcac0e3820f041a 0x88427f812f0bae 0x1bbc12a8505043e))) (q (q (w 0x70410c4037875e 0x23612d878f011a 0x83c27383290d61 0x136a047c0ed01be) (w 0x34e10e84dd05de 0x2ec49981390d29 0xc040bc821f041e 0x153c1f281fb047e)) (q (w 0x18dc1d785010856 0x3ee00080ed0c7a 0xc0207ec98f0c2d 0x18cc35e8117817e) (w 0xc07e8315025f 0x3ec32580df01ba 0x2bc05f817e81bf 0x1b3c286824e81f7))))) (q (q (q (q (w 0x6a40d284d081fb 0x84a09cc0b300ce 0x1cec1d480611246 0x68407e413d84b6) (w 0xcc41e586ab07ca 0x96c057842b0a9e 0xc12a85050142 0x1840c340fd8002)) (q (w 0x1914069864080c3 0x153c11f85db0b7e 0x141405080a50856 0x3f4001800104aa) (w 0x19ba069c0df0c92 0x4f40f4806b006a 0xfc1288661016e 0x3c02f80af05ae))) (q (q (w 0x954282811b0c8a 0x19041d785df04b6 0x407e80d3025e 0x93a069c64901be) (w 0x2140438059005e 0x184430286f50256 0x684319861f00c2 0x36c05180b70162)) (q (w 0x153c28280af07ca 0x95412d805f001e 0x34c31f81830856 0x18606f80030c92) (w 0x1b6041806d0d3d 0x160403882a90795 0xe9c36a83150132 0x2c430e86330c1e)))) (q (q (q (w 0x20e05780a3017e 0xaa420c833d00e1 0x1ae4388821d077a 0x1ccc04b823f0796) (w 0xc5404c868f0e92 0xc03080830142 0x17c057842b0a9e 0x96c12a85050236)) (q (w 0x19a2038c0df0002 0x1d2439983cb0ad6 0x18cc30883150132 0x28c05f80b10c3e) (w 0x412d80af00e2 0xe03080df0006 0x10a030c6f50d05 0xee16f82c10076))) (q (q (w 0x182001c1090005 0x1ca4127404384ba 0xfa030c6f50cd2 0x8cc1d8403f8086) (w 0x1cac34c83bd1166 0xeea004c3150012 0x2f401940439226 0x17dc12b80e701c6)) (q (w 0x9542c487750a0a 0x189433286928067 0x16243ca828f0066 0x1924000864104aa) (w 0x30400180210c66 0xa5422940338c6a 0x1b4043864300be 0x189412b83af0bbe)))))))) (q (q (q (q (q (q (q (w 0x1a5c09a81bb005a 0x18cc090802504e2 0x49431a89b10042 0x1c2c48740258d26) (w 0xd842b7406d8706 0x45403480670772 0x84319838508a6 0x1341b0881a80e3)) (q (w 0xe54038837b068a 0x14143ba80e7072e 0x18cc12b82550b12 0x1b402240838042) (w 0x89437181610106 0x179c31a80250c96 0x189412a85890856 0xa442de8746804b))) (q (q (w 0x176c296838305f2 0x166c12a85890856 0xd12022c5950ba6 0xb1c03885bd06f6) (w 0x16243ba859b008a 0x116010863304aa 0xed414a82c700e1 0x894041893e80e3)) (q (w 0x1e1c03883c7008a 0x95c012864507d2 0x18d401086330c4a 0x162421585e70a9e) (w 0x961d785df04aa 0x94022c1430d25 0x1d1a038c6410c92 0x16342ad855d06c2)))) (q (q (q (w 0xe0c19482c7073a 0x1992041c3e9070a 0x843198083051e 0x162421585db0246) (w 0x1904324869304aa 0x67a041c0030002 0x21e33584ed098e 0x25e043836105e5)) (q (w 0x1b61d6806d0c85 0x1b41cb8395012d 0x20c11286e302c2 0x9416b80710c8a) (w 0x16fc2ed85e70b12 0x84319842b04aa 0x190431a8033024e 0xc06086490002))) (q (q (w 0x1a8c1968086804b 0x16fc17682eb0e02 0x2a019c42b0bb6 0x2a40ad824f0056) (w 0xd7406a80d90672 0xd1c0168547003a 0xbdc09a86250546 0x25bc4b28049071e)) (q (w 0x18cc09080890b5e 0x49412a87750042 0x44406e86931362 0xd7c16084068057) (w 0xcc1dc845306c2 0x23a024c0210c66 0x1474344846f008e 0x176c240811907b6))))) (q (q (q (q (w 0x1bbc2ef842b0bce 0x192c0248625075e 0x190408881130056 0x11e093812306f2) (w 0x1b639183cb08e9 0xc440058073049d 0x1c62a386930636 0x179c266847f00d9)) (q (w 0xe341c982250856 0x3743d8804700e2 0xac32580490c4a 0x190432481110226) (w 0x84093812306f2 0x14243b98642808f 0x1b63258021079a 0xd7c39382c70ac1))) (q (q (w 0xd1c32188c306c2 0x2c17b82af001a 0x1b43bc838d071e 0x151c0238645029e) (w 0x192c11280490c4a 0x37408881130056 0xde409181270c66 0x9543ba842b0bce)) (q (w 0x26c432486410042 0xbdc0db80c4808f 0x2a024c7750696 0xe2419c80f50052) (w 0xa3c3ac838f119e 0x124057811508a6 0x26c409282550242 0x9409180890d26)))) (q (q (q (w 0x4320862504ae 0x12600180210c66 0x4842828583023d 0x4d401681bb017e) (w 0x95413880490d2e 0x11c34989b1024a 0x401281230112 0xb600180210c66)) (q (w 0xd2c03382eb05f5 0x84319811f0fa6 0xbb412a87750a0a 0xe240d1800a8093) (w 0x114c1478759119e 0x200c02480af022a 0x26c409281210a3a 0x1e1c09180890d26))) (q (q (w 0x190412b83af0bbe 0xf1a024c0210c66 0x16f43ae859b081a 0x2c01482eb100e) (w 0xbdc2d7838901ea 0x47c1dc834b00be 0x9543ba85050242 0x177c3c38693024a)) (q (w 0x843198257075e 0xf1a014c9b10ef2 0xdf42cd84fd0532 0xbac13c835f0b7a) (w 0x45405e80b908a6 0x1e1c1df80490052 0x189412b802d0c8a 0x1dd421585db0c66)))))) (q (q (q (q (q (w 0x841d785df04aa 0x402386490c82 0x9400181230112 0xf2c03883908053) (w 0x26c43bc84e307b6 0x123c1108822805b 0x191401a83e90dc6 0x6fc0e1802d00d6)) (q (w 0x24040f6811f0276 0x62c35e80bf03fa 0x192c044802905ae 0x176c09181270c66) (w 0x140412a85050856 0x19243208021075e 0x40018025008e 0x19c1b082fa8053))) (q (q (w 0x47c1dc87d30696 0x108c321402d84ae 0x454229828f081e 0x12d41648429005a) (w 0x18cc1e6848109ce 0x141421585e70042 0x58432082550eea 0x24c27e84b6805b)) (q (w 0x47c3e9834b00ce 0x3ba024c7750a0a 0x15c415082f50822 0xb0401e84fd0aca) (w 0x45405e80b908a6 0x95c019802d0092 0x48c09380210c66 0x19041d785df04aa)))) (q (q (q (w 0xb611286e30f1e 0x47a019c18b0005 0x3405f81c309be 0x19140a787790016) (w 0x18942a38033008a 0x8943c786e3005a 0x19244d880470052 0x941bc81270c66)) (q (w 0xc01082550a0a 0x15dc1a440038002 0x230c01d85750ace 0x95c088811301ca) (w 0x16a006c0210c66 0x7ac1b884a703c6 0x87436c84c1122e 0x10f420b838103e6))) (q (q (w 0x1dbc3b387a50342 0x9600183f50d3e 0x94014c1b70ecd 0x64c3b340258006) (w 0xce1e78739005b 0x4d2012c003004a 0xdd43d18789087e 0xee21a83c90baa)) (q (w 0x55c03e833b0935 0x1dbc3b38985005a 0xb61fa87850d92 0x1f3a01ec4010cc5) (w 0x43c2a883990db2 0x12f40f981dd0a9a 0x4d2023c497050e 0x4b402380498b0e))))) (q (q (q (q (w 0x6843dd86a10ede 0xec3d284290ece 0x12f201dc3f5005a 0xec0248497040e) (w 0xb41fa876f0c96 0xa012c0250006 0x93a012c0250052 0x3c09c402d893a)) (q (w 0x18d432280f10306 0x4e2012c0250c4a 0x6a4121403b80d2 0x1a408e404783ee) (w 0xc441a86e48093 0x4d429e864a80b7 0x84c01180cd0b6a 0x248c1b786450256))) (q (q (w 0x185c31981390c02 0x2fc05d806500ce 0x60c051854f015e 0x1794215873b00ee) (w 0xc31286350182 0x119c1b5837280cb 0x1efc154883480d3 0x1b6034838d071e)) (q (w 0x14a038c7d7071d 0x3d42af40538eaa 0x124c3aa819480e7 0x35c32b4077862a) (w 0x20e23f851680fb 0x2bc09b82f70a71 0x98c41583e306a6 0x40c4cc408787f6)))) (q (q (q (w 0xc2c1a08443097e 0x1f7424e85a10b4a 0x1fd4047c6b9049e 0x24e33f88350cfe) (w 0x12409c88c30235 0x182204bc2550a0a 0x7cc10480a708d2 0x20d43da8135080a)) (q (w 0x184c1d3884b0cfe 0x215c26b40a18146 0x11cc23f82f70f7a 0x13ac00540a988de) (w 0x7c40a380ac8173 0x2b60e284f501ca 0x2c4319813f0c11 0x176205dc0af017e))) (q (q (w 0x1b1c1b7805f0d1a 0x2f605f86330a32 0x93a062c2510805 0x12543cd40cd84ee) (w 0x133c28280bc81a7 0x9a4173805f04aa 0x740ff847c81ab 0x1cc43df8678803b)) (q (w 0x21dc43a841b08ce 0xe9c4d840df855e 0x11f445f80d881c7 0x7c40f781bd03e6) (w 0x93c407802f026e 0xf2415a82a90ef6 0xd40ba8062805f 0x3c3ad846d016e))))))) (q (q (q (q (q (q (w 0x18e18b8158801f 0x2de18b850306ad 0x36636181cb0b65 0x82a072c0210c65) (w 0xb425f40ef85fe 0x25f41e4402d87f6 0x1f3436b40f5877e 0x66c21340fd8462)) (q (w 0x93c3b882af0e0a 0xf343b488350a6a 0x17c38280c08207 0x40c31985910776) (w 0x40e001873b0d0a 0xedc3b58005109d 0xa343c986d70b96 0x1be42218419106a))) (q (q (w 0xe6c24985fb0b86 0x1b02002c28b00b6 0x87405381f311ae 0x1662002c5c9000a) (w 0x3161ae80bf018a 0x18cc08b81f30d82 0x160018103000a 0x2c400585130c19)) (q (w 0x20d404780f1016e 0x244405086450112 0xf3403280a30cfe 0x18ca050c0050006) (w 0x1420680a10196 0x16c03b80a48143 0x1b040f9811680b7 0x18cc05f80ab06ba)))) (q (q (q (w 0xc00280a100b6 0x30c01580c0800b 0x26c407f80e5017e 0xc2015c0050c82) (w 0xac07e83710756 0xc00281251362 0xdc40f980b4800b 0x394364878506ba)) (q (w 0xc606b864a8057 0x1de002805b881a 0xabc3bf87d702d1 0x18d407683248143) (w 0x17e2052c64b01ca 0x10a40c683350726 0x58406e842104c2 0x192c11281310eb6))) (q (q (w 0x1dc1e68005038a 0x2624007825a80ef 0x1cec34280d7130e 0x10e0218632801f) (w 0x151c2a9826b0015 0x1a14051861f0086 0x244c26740438e76 0x52c0fa86ad03ce)) (q (w 0x10c11285ed0b6a 0x141c215854f081a 0xfc30840b18e76 0x96c2858633015e) (w 0x262431f80db00be 0x1a1403b8005130e 0x4c1eb403f8e76 0x89406082a4816b))))) (q (q (q (q (w 0xfc215854f0b6a 0x189a01fc0050162 0x3c40358457016a 0xebc2ef851b091a) (w 0x3a426781f50bda 0x10ac2a785b5054a 0x41c4a640b1844a 0x19343158049000e)) (q (w 0x1a1415280e90162 0x79c0f283af0bbe 0x141c0fa86ad0386 0x16d42f6814b0e76) (w 0x192c112842b0a9e 0x14255803f081a 0x1a4a003c0770006 0x2041ec403f8af2))) (q (q (w 0xd4035813b0026 0x102c3bb86e30386 0x1cec28380bf0182 0x1ec11283af0bbe) (w 0x190432586930c6a 0xfc16b80e5000a 0x41400d4013800e 0x1a8c3cc80cc8037)) (q (w 0x12d426684330726 0xd61bc847f092a 0x1e3c0f8813b0019 0xc9c01a8479037a) (w 0x2fc2cc804d05ee 0x10341bc82250c8a 0x1cec2a0842b0bce 0x95c4d880ff0c96)))) (q (q (q (w 0x3607286250c82 0xf4c2bf83eb06c9 0x1fc17c806709fa 0x166402687770fa6) (w 0x2fc060840b01ce 0x95c00686350c8a 0x192c09286250192 0x1dc00284ab0c82)) (q (w 0x141c342800701ca 0x9542c487750e76 0x4c00183af0bbe 0xb5c3b4805c800b) (w 0x201402e8042800f 0x103400780d705ae 0xc00283cd000e 0x2bc0308610800f))) (q (q (w 0x18fc12d86330a16 0x1a14021898901b6 0xb5c0c8805d0e76 0x12fa006c003000a) (w 0xa2c24a8633018a 0x16d40d081f30dba 0x10ac2a7800d0bda 0x1c00180050322)) (q (w 0x360fc84d4800f 0xdc406988330981 0x1402280068027 0x87424f8852800f) (w 0x223c10a81b50ab2 0x141c018870902c2 0x7141e6840d0e76 0x114a018c0050006)))))) (q (q (q (q (q (w 0x584213828f0226 0x192c11281310eb6 0x18940e281b7111e 0xc407286410d26) (w 0xc61e68007000a 0x21ba007c40d001d 0x37400982490552 0x96c30481f30c26)) (q (w 0x2ec03785b50146 0x10ac2a780070c5e 0xd600180050372 0x6e400480f30171) (w 0x7e423487908013 0xfe215854f0c22 0x1ab431981e70121 0x18340fb81f50012))) (q (q (w 0x2cc03782250b6a 0x6e401a86410c96 0xc4003840d06f2 0x141c215854f000a) (w 0x1c03280030e76 0x125422581348013 0xd7400d87cd0046 0x95c1d785df0b32)) (q (w 0x190434981250c4a 0xc400480e51362 0x160038003000a 0x15040538015082d) (w 0x12003c1c50e76 0xdc44ab4009812a 0x1ed402881de802b 0x20d4043808e8037)))) (q (q (q (w 0x402011c0050012 0x20f4005813504de 0x5b438b80f700ae 0x8c22083a30552) (w 0x8e1df8009000a 0x2400280d50049 0xd61d588d08063 0xb61b8802d0981)) (q (w 0x8bc00a844109b1 0x1cc43124043893e 0x5405f801b01e2 0x24c33f81350c66) (w 0x1400488d905e2 0x1c140ce83e28037 0x5a435c83fb04be 0x3c431282af04da))) (q (q (w 0x6c0118633017e 0x6e3228009000a 0x4d41b380430139 0x1400488d905e2) (w 0x714060800d0c1a 0xbfc078815e801b 0xefc0188633017e 0x71400d8635001a)) (q (w 0x24413840d0c8a 0x20e43c4400d800a 0x54428a401b87fa 0x8e1fe83e107be) (w 0x38c016884b1215 0xb60218021049a 0xd400ac0150249 0xbc409a4031893e))))) (q (q (q (q (w 0x16e40118015006b 0x13c3e040438042 0x21943b4841f0e2e 0x8a00ac0150882) (w 0x5401a801b0ed2 0x8400280090086 0xb44d84015801a 0x340028009024a)) (q (w 0x18d413e80f48037 0x39400280150036 0x7dc290400d801a 0x85406b8221000e) (w 0x141e8840d038a 0x1bbc39d85070956 0x55200ac009075e 0x8434981250436))) (q (q (w 0x4d40e680150242 0x58446c8199031e 0x3400480a111d6 0x1c0c0054015800a) (w 0x1a441a806d016e 0x37c1ef82bb004e 0x2400a83f50e72 0x2a00ac005001a)) (q (w 0x1f5c46787030252 0x201415485b900e2 0x560068005002a 0x11b423980dd0dd9) (w 0x6e1d786ef038a 0x6a011c00d00b5 0x6e1df8161083a 0x11fc44e8963097d)))) (q (q (q (w 0x714092846f06e2 0x1400a83bf0046 0x9e00483af0dde 0xaa400a801b0849) (w 0xbdc22d401b804e 0x541df801b10ae 0x340074015804e 0x3e00a800d014a)) (q (w 0x254a00ac0290d25 0x149c0688593028e 0x714072840d02ce 0x1cec3c780390a82) (w 0x71432582250262 0x8c0078171001a 0x3e18987c6801b 0x3c3af8445049d))) (q (q (w 0x21cc005801d0082 0x20dc05087a10d0e 0x24007c7970792 0x189200dc005001a) (w 0x43426786450076 0x6e002800d0036 0x1e7c0388161019d 0xf243cb810b005e)) (q (w 0x34010800f0242 0x6c39d8541000a 0x3040c2401d8012 0x1cec283801d0c6a) (w 0x494325810d044a 0x3c1e487970d26 0x14004800d0042 0xdd401e400f8036))))))))) (q (q (q (q (q (q (w 0xf2400784350baa 0x160028009001a 0xd4a004c24b073d 0x3641a80090e5a) (w 0x3412482a30e21 0x3e18b800a801b 0x183200dc36f00c5 0x2c00d803f00de)) (q (w 0x14378800f001a 0x227a006c5470006 0x1d2c28a400f80f2 0x164c02f81f305ce) (w 0x93c00786330776 0x150434285850012 0x3400180050e76 0x58c38d4009838a))) (q (q (w 0xb9426880ad051e 0x34402f80e90022 0x1a1405f83bb0b22 0xfcc2d6873b0a82) (w 0x191403e80470c66 0xcaa007c42b0a9e 0x173c26883c1003e 0x245407480ad03ea)) (q (w 0x2fc1dd85910b26 0x16b439d85410d0a 0xebc37781c507e6 0x34004800e8037) (w 0x14740544009800a 0xebc37780a30112 0xa22006c005038a 0x25c23982930652)))) (q (q (q (w 0x189428e84b3066a 0x28c102864b0c8a 0x7141bc83f30b5a 0x3400283af0dde) (w 0x14004800d00fa 0x3b41b780e08013 0x11fc04680a70e86 0x12ac1e0846f006e)) (q (w 0x13141d786ef038a 0x36215854f008e 0x10e402582370eb5 0x16b43268653059e) (w 0x190a007c00507e6 0x3c3b88641001a 0x3625584c5000a 0x2234008801b0c71))) (q (q (w 0x3431983bb01a2 0x10ac2a7800f008e 0x1439d85410d0a 0x2400184c50956) (w 0x192c2058634801b 0x714004873b0a0e 0x260048065001a 0x2fc0a980e90185)) (q (w 0x714072873b0a82 0xfcc2d6801f001b 0xf04239830308de 0x3940e283af0dde) (w 0x192c07180a8801f 0x7144be8635001e 0x39432186410782 0x141d786ef0012))))) (q (q (q (q (w 0x3a400880ac8013 0x34405f83bb0b22 0x462c287da801f 0x2a00dc8d70a31) (w 0x183430b80630282 0x9405186b911ae 0x1fd4094801b03f2 0x141e783d1000e)) (q (w 0x18ca00ec0090002 0x1a1400e800f801e 0x241e8873b0a82 0x60008008803b) (w 0x4431a80bf01dd 0x26c400088370fce 0x3940108009079e 0x46002801d038a))) (q (q (w 0x4d406180dd12c9 0xc40728121017e 0x26c4349863501c6 0x8c17f83048047) (w 0x190c000862511b2 0x16240728009079e 0x44002801d04aa 0x69410b808a8023)) (q (w 0x1894113822501e2 0x1cec28386450c96 0x7dc0fa81fb038a 0x7400d800e803b) (w 0x1f439d85410d0a 0xf440038011000a 0x8ec2c940098012 0x39415b8487044e)))) (q (q (q (w 0x192c112873b0a82 0x42558645038a 0x2400880050c86 0x3640ea81328003) (w 0x2600080050d86 0x1f9c1d583fb0055 0x135c1668664801f 0x1d438c87e70f7a)) (q (w 0x18cc02980bc8023 0xf2c00081170602 0x1cec34280050012 0x1e4c0d587d48037) (w 0x6c00881f30c02 0x400483cb0926 0xc00280a30c2e 0x14c20480f08023))) (q (q (w 0xf2c00880250c4a 0xc00080050012 0x24943c940118c8a 0x4d400785aa8037) (w 0x4944bd801b040e 0x424980111362 0x1400180090796 0x2400080c68013)) (q (w 0x3e00184ab000a 0x3e40fa81bf0b25 0x150432282050c96 0x3c07286430e76) (w 0x1400480030956 0x17cc16140018002 0x74c0ea81d90b86 0x105a004c6c301b2)))))) (q (q (q (q (q (w 0x1e140f9800f8e42 0x1c02586428023 0x190a003c3f30b5a 0x3ac13d401b800a) (w 0x141c1e08037003b 0x1bbc0e285df0e76 0x6c32081f7075e 0x131422a8005000e)) (q (w 0x6e00180010956 0x141c1e080170039 0xfcc2d685df0e76 0x7dc1d786ef038a) (w 0xf2c00d8008802f 0x245a004c003000a 0x4dc24f872503e6 0xf3c46c83e1026a))) (q (q (w 0x4400dc3f50a7a 0x1504002800907ea 0x2600180010e76 0x124429f83b30c15) (w 0x111c41a86330036 0x81c49c833b10d2 0x245c1ae828103e6 0x4d424f82870f1a)) (q (w 0xf3c1ef88d304a2 0xc1fa853d000a 0x74407240118002 0x190200dc1c50012) (w 0x422a801b002e 0x190c00184ab098a 0x26c3e1401b800a 0x1c7419981d303b2)))) (q (q (q (w 0x124c2d986c301b2 0xc00283cb0036 0x4400dc0090042 0x92419d88288023) (w 0x4424986c90056 0xc004801b07ea 0x16d400340098002 0x1942003c42b0a9e)) (q (w 0x1540d64011802e 0x4c410b817309f2 0x7dc00882250bda 0x115403e800703ea) (w 0x12ac39d85070d0a 0x140048001038a 0xc0c00640078006 0xf0400f846f08e6))) (q (q (w 0x190c072864b0c82 0x16b41d786ef000e 0x714002800907e6 0x36004864a800f) (w 0xb3425a80830f05 0x4c12484610852 0x7cc21585e70c1a 0xe3c4c5824e8023)) (q (w 0x64260839307fe 0x3ec31980ab06ba 0x4403280990b16 0x1c00085e70796) (w 0x7cc2f681a100de 0x16d411282a501ba 0x34002842b0a9e 0xc6c005400d8006))))) (q (q (q (w 0x86c228885700e6 0x27c100844b0642 0x6dc09289b10242 0x164228400b8d26) (w 0x118402f890d010a 0x2c31a829508a6 0x19040a181b70c4a 0x4841e589b10d26)) (q (w 0x1c000864301ca 0xc00680050012 0x40028032800f 0x2002c003000e) (w 0x260018007001e 0x1d9c0d881b50269 0x240f98917092e 0x1400380010006))) (w 0xc0008007002a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h23 h32 h40 h48 h55 h59 h61 h95 h97 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1407 32),Z2691,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z401 u104 104),(R u98 Z1827 98),Z2966,(R Z401 u104 104)⟩,⟨Z694,Z2077,Z3333,Z694⟩,⟨(R u82 Z1107 82),(R Z2299 u61 61),Z3733,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R u29 Z1502 29) 32),(R (R Z2748 u119 119) u125 125),Z4103⟩,⟨(R u65 Z452 65),(R Z1877 u33 33),Z3007,(R u65 Z452 65)⟩,⟨Z777,(R Z2114 u97 97),Z3493,Z777⟩,⟨Z1182,Z2362,Z3787,Z1182⟩⟩,⟨⟨(R u65 Z226 65),(R u32 (R Z1630 u31 31) 32),Z2787,(R (R Z4135 u48 48) u112 112)⟩,⟨Z542,(R u40 (R u34 Z1906 34) 40),(R (R Z3122 u123 123) u128 128),Z542⟩,⟨(R u87 Z962 87),Z2166,Z3579,(R u87 Z962 87)⟩,⟨(R u29 Z1242 29),Z2499,Z3829,(R u29 Z1242 29)⟩⟩,⟨⟨(R u15 Z302 15),Z1779,(R (R (R Z2909 u104 104) u119 119) u128 128),(R u15 Z302 15)⟩,⟨(R u15 Z622 15),Z1997,(R Z3229 u128 128),(R u15 Z622 15)⟩,⟨Z1023,Z2231,Z3641,Z1023⟩,⟨(R u82 Z1332 82),(R (R Z2642 u119 119) u123 123),Z3864,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1440,(R Z2697 u114 114),Z3928⟩,⟨(R Z405 u104 104),(R u98 Z1840 98),Z2977,(R Z405 u104 104)⟩,⟨Z719,(R Z2089 u33 33),Z3341,Z719⟩,⟨(R u82 Z1119 82),(R (R Z2323 u111 111) u125 125),Z3739,(R u82 Z1119 82)⟩⟩,⟨⟨Z172,(R u29 Z1509 29),Z2753,Z4109⟩,⟨Z486,Z1886,(R Z3017 u114 114),Z486⟩,⟨(R u32 Z789 32),(R u34 Z2122 34),Z3500,(R u32 Z789 32)⟩,⟨(R u32 Z1200 32),Z2374,Z3800,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1735 98),Z2794,(R (R Z4139 u48 48) u112 112)⟩,⟨Z565,(R u34 Z1922 34),Z3196,Z565⟩,⟨(R u18 Z974 18),(R Z2195 u59 59),Z3595,(R u18 Z974 18)⟩,⟨Z1271,Z2525,Z3839,Z1271⟩⟩,⟨⟨(R u15 Z318 15),Z1789,Z2921,(R u15 Z318 15)⟩,⟨(R u29 (R u15 Z632 15) 29),(R (R Z2010 u111 111) u119 119),(R u63 Z3266 63),(R u29 (R u15 Z632 15) 29)⟩,⟨(R u87 Z1053 87),Z2253,Z3684,(R u87 Z1053 87)⟩,⟨(R u27 Z1355 27),Z2652,Z3874,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u29 Z1464 29),Z2719,Z3939⟩,⟨(R u1 Z424 1),Z1854,(R Z2991 u50 50),(R u1 Z424 1)⟩,⟨(R u15 Z725 15),Z2096,Z3462,(R u15 Z725 15)⟩,⟨(R u87 Z1158 87),(R (R Z2328 u111 111) u125 125),Z3756,(R u87 Z1158 87)⟩⟩,⟨⟨(R Z191 u66 66),Z1546,Z2762,Z4114⟩,⟨(R u27 (R u15 Z518 15) 27),Z1893,(R Z3093 u59 59),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u82 Z907 82),(R u34 Z2134 34),Z3524,(R u82 Z907 82)⟩,⟨(R u87 Z1212 87),(R Z2381 u112 112),Z3806,(R u87 Z1212 87)⟩⟩,⟨⟨Z244,Z1746,(R Z2804 u114 114),Z4157⟩,⟨Z606,(R u98 Z1948 98),(R Z3201 u61 61),Z606⟩,⟨(R u82 Z998 82),Z2211,Z3615,(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),Z2594,Z3845,(R u18 Z1303 18)⟩⟩,⟨⟨(R u87 Z332 87),(R Z1794 u97 97),(R (R Z2935 u59 59) u61 61),(R u87 Z332 87)⟩,⟨(R u29 Z638 29),(R u40 Z2021 40),(R u63 (R u32 Z3273 32) 63),(R u29 Z638 29)⟩,⟨Z1076,Z2265,Z3696,Z1076⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2665,Z3882,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2732,Z3955⟩,⟨(R u65 Z446 65),Z1868,Z2997,(R u65 Z446 65)⟩,⟨(R (R u15 Z747 15) u31 31),Z2106,Z3467,(R (R u15 Z747 15) u31 31)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2339,Z3771,(R u95 (R u87 Z1166 87) 95)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1618 32),(R Z2779 u50 50),Z4128⟩,⟨(R u15 Z525 15),(R Z1901 u97 97),Z3112,(R u15 Z525 15)⟩,⟨(R u27 Z926 27),(R u98 Z2152 98),Z3574,(R u27 Z926 27)⟩,⟨Z1224,(R u63 Z2399 63),Z3813,Z1224⟩⟩,⟨⟨Z288,Z1764,(R Z2881 u55 55),Z4163⟩,⟨Z616,(R u40 Z1962 40),(R (R Z3225 u125 125) u128 128),Z616⟩,⟨(R u82 Z1009 82),(R (R Z2221 u111 111) u123 123),Z3632,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3854,(R u82 Z1323 82)⟩⟩,⟨⟨(R u87 Z345 87),(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),(R u87 Z345 87)⟩,⟨(R (R Z667 u79 79) u93 93),Z2065,Z3321,(R (R Z667 u79 79) u93 93)⟩,⟨(R u18 Z1087 18),Z2276,Z3721,(R u18 Z1087 18)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2680,Z3886,(R u32 (R u27 Z1400 27) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1412 32),Z2692,Z3914⟩,⟨(R Z402 u104 104),(R u98 Z1828 98),Z2968,(R Z402 u104 104)⟩,⟨Z703,Z2080,Z3335,Z703⟩,⟨(R u82 Z1109 82),(R Z2300 u61 61),Z3735,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u29 Z1503 29) 32),(R Z2749 u119 119),Z4104⟩,⟨Z455,Z1880,Z3010,Z455⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z2115 u97 97),Z3495,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u32 Z1196 32),Z2363,Z3789,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 (R Z1631 u31 31) 32),Z2788,(R (R Z4136 u48 48) u112 112)⟩,⟨Z547,(R u34 Z1910 34),(R Z3123 u128 128),Z547⟩,⟨(R (R Z967 u81 81) u91 91),Z2170,Z3589,(R (R Z967 u81 81) u91 91)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3830,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u15 Z305 15),Z1780,(R (R (R Z2910 u104 104) u119 119) u128 128),(R u15 Z305 15)⟩,⟨(R u29 Z628 29),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3235 63),(R u29 Z628 29)⟩,⟨(R u29 Z1032 29),(R Z2245 u48 48),Z3665,(R u29 Z1032 29)⟩,⟨(R u82 Z1334 82),(R (R Z2645 u119 119) u123 123),Z3866,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1441 u91 91) u96 96),(R Z2699 u114 114),Z3930⟩,⟨Z406,(R u98 Z1841 98),Z2978,Z406⟩,⟨Z720,Z2091,Z3385,Z720⟩,⟨(R u82 Z1120 82),(R Z2324 u111 111),Z3741,(R u82 Z1120 82)⟩⟩,⟨⟨Z176,(R u29 Z1510 29),Z2755,Z4110⟩,⟨Z497,Z1887,Z3071,Z497⟩,⟨Z814,(R u34 Z2125 34),Z3505,Z814⟩,⟨(R u32 Z1202 32),Z2375,Z3801,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),Z2795,(R (R Z4140 u48 48) u112 112)⟩,⟨Z593,(R u98 Z1936 98),(R Z3198 u61 61),Z593⟩,⟨(R u18 Z981 18),(R Z2196 u59 59),Z3596,(R u18 Z981 18)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3840,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R Z323 u23 23),Z1790,Z2932,(R Z323 u23 23)⟩,⟨(R u15 Z633 15),(R u40 Z2014 40),(R u63 (R u32 Z3268 32) 63),(R u15 Z633 15)⟩,⟨Z1059,Z2257,Z3686,Z1059⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2653,Z3875,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R u29 Z1468 29) u31 31),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R u1 Z426 1),Z1855,Z2992,(R u1 Z426 1)⟩,⟨(R u15 Z726 15),Z2100,Z3463,(R u15 Z726 15)⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2329,Z3763,(R u95 (R u87 Z1160 87) 95)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1547 u93 93) u96 96),Z2767,(R (R Z4115 u48 48) u112 112)⟩,⟨(R u15 Z519 15),Z1894,(R Z3094 u59 59),(R u15 Z519 15)⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),Z3525,(R u82 Z910 82)⟩,⟨(R u87 Z1214 87),(R u63 Z2394 63),Z3808,(R u87 Z1214 87)⟩⟩,⟨⟨Z275,Z1752,(R Z2805 u114 114),Z4158⟩,⟨Z612,(R u98 Z1950 98),Z3220,Z612⟩,⟨(R u82 Z999 82),(R (R Z2217 u111 111) u123 123),Z3616,(R u82 Z999 82)⟩,⟨(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3847,(R u82 Z1316 82)⟩⟩,⟨⟨Z333,(R Z1795 u97 97),(R (R Z2938 u59 59) u61 61),Z333⟩,⟨Z651,(R (R u40 Z2033 40) u48 48),Z3317,Z651⟩,⟨(R u18 Z1077 18),Z2269,Z3704,(R u18 Z1077 18)⟩,⟨Z1394,(R Z2673 u50 50),Z3883,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2736,Z3956⟩,⟨(R u65 Z447 65),Z1872,Z2998,(R u65 Z447 65)⟩,⟨(R (R u15 Z748 15) u31 31),Z2109,Z3488,(R (R u15 Z748 15) u31 31)⟩,⟨(R u95 (R u87 Z1169 87) 95),(R Z2351 u48 48),Z3773,(R u95 (R u87 Z1169 87) 95)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1623 32),Z2781,Z4129⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1903 u97 97),(R (R Z3118 u123 123) u128 128),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u27 Z937 27),(R u98 Z2154 98),Z3575,(R u27 Z937 27)⟩,⟨Z1227,(R u63 (R u15 Z2401 15) 63),Z3817,Z1227⟩⟩,⟨⟨(R Z296 u66 66),Z1765,Z2898,Z4164⟩,⟨Z617,(R u40 Z1965 40),(R (R Z3226 u125 125) u128 128),Z617⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3633,(R u82 Z1011 82)⟩,⟨(R u82 Z1325 82),Z2623,Z3858,(R u82 Z1325 82)⟩⟩,⟨⟨Z353,(R u34 Z1802 34),(R Z2962 u123 123),Z353⟩,⟨(R (R Z668 u79 79) u93 93),Z2067,Z3325,(R (R Z668 u79 79) u93 93)⟩,⟨(R u18 Z1089 18),Z2281,Z3722,(R u18 Z1089 18)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2681,Z3906,(R u32 (R u27 Z1401 27) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1413 32),Z2693,Z3917⟩,⟨(R Z403 u104 104),(R u98 Z1829 98),Z2969,(R Z403 u104 104)⟩,⟨Z715,Z2083,Z3337,Z715⟩,⟨(R u82 Z1113 82),(R Z2302 u61 61),Z3737,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u29 Z1504 29) 32),(R (R Z2750 u119 119) u125 125),(R (R Z4105 u48 48) u112 112)⟩,⟨Z471,Z1881,(R Z3015 u114 114),Z471⟩,⟨(R u32 (R u15 Z783 15) 32),Z2117,Z3496,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u32 Z1197 32),Z2364,Z3791,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1719 34),Z2789,(R (R Z4137 u48 48) u112 112)⟩,⟨(R (R Z559 u79 79) u91 91),(R u34 Z1911 34),Z3177,(R (R Z559 u79 79) u91 91)⟩,⟨(R u18 Z971 18),(R Z2191 u59 59),Z3591,(R u18 Z971 18)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3835,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u15 Z309 15),Z1781,(R (R Z2911 u104 104) u128 128),(R u15 Z309 15)⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u29 (R u15 Z630 15) 29)⟩,⟨(R u29 Z1043 29),(R Z2249 u48 48),Z3670,(R u29 Z1043 29)⟩,⟨(R u27 Z1343 27),(R (R Z2646 u119 119) u123 123),Z3868,(R u27 Z1343 27)⟩⟩⟩,⟨⟨⟨Z88,(R u29 Z1452 29),Z2700,(R (R Z3931 u48 48) u112 112)⟩,⟨(R u1 Z420 1),(R Z1850 u104 104),(R Z2989 u50 50),(R u1 Z420 1)⟩,⟨Z721,Z2093,Z3451,Z721⟩,⟨(R u82 Z1121 82),(R (R Z2325 u111 111) u125 125),Z3745,(R u82 Z1121 82)⟩⟩,⟨⟨Z184,(R u32 Z1513 32),Z2756,Z4112⟩,⟨Z498,Z1888,Z3086,Z498⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z2128 34),Z3517,(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R Z1205 u23 23),(R Z2376 u112 112),Z3803,(R Z1205 u23 23)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),(R Z2801 u114 114),Z4154⟩,⟨Z599,(R u98 Z1937 98),(R Z3199 u61 61),Z599⟩,⟨(R u18 Z983 18),Z2198,Z3613,(R u18 Z983 18)⟩,⟨Z1288,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3841,Z1288⟩⟩,⟨⟨(R u87 Z329 87),Z1791,(R (R Z2933 u59 59) u61 61),(R u87 Z329 87)⟩,⟨(R u29 (R u15 Z634 15) 29),(R u40 Z2017 40),(R u63 Z3269 63),(R u29 (R u15 Z634 15) 29)⟩,⟨(R u87 Z1065 87),Z2258,Z3690,(R u87 Z1065 87)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2655,Z3880,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R u65 Z437 65),Z1866,Z2994,(R u65 Z437 65)⟩,⟨(R u15 Z729 15),Z2102,Z3464,(R u15 Z729 15)⟩,⟨(R u87 Z1161 87),Z2335,Z3765,(R u87 Z1161 87)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1548 u93 93) u96 96),Z2768,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u27 Z522 27),Z1898,(R Z3096 u59 59),(R u27 Z522 27)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2148 98),Z3546,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u87 Z1215 87),(R u63 Z2396 63),Z3809,(R u87 Z1215 87)⟩⟩,⟨⟨Z277,Z1754,Z2859,Z4160⟩,⟨Z613,(R Z1955 u104 104),Z3223,Z613⟩,⟨(R u82 Z1000 82),(R Z2218 u111 111),Z3619,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R (R Z2616 u55 55) u59 59),Z3848,(R u82 Z1319 82)⟩⟩,⟨⟨(R u87 Z336 87),(R Z1796 u97 97),(R (R Z2959 u123 123) u125 125),(R u87 Z336 87)⟩,⟨Z653,(R (R u40 Z2037 40) u48 48),Z3318,Z653⟩,⟨(R u18 Z1081 18),(R Z2271 u112 112),Z3706,(R u18 Z1081 18)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z2678,Z3884,(R u32 (R u27 Z1395 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1500,Z2745,Z3959⟩,⟨(R u65 Z449 65),(R Z1874 u33 33),Z3003,(R u65 Z449 65)⟩,⟨(R (R u15 Z749 15) u31 31),(R Z2111 u97 97),Z3489,(R (R u15 Z749 15) u31 31)⟩,⟨(R u95 (R u87 Z1172 87) 95),(R Z2355 u48 48),Z3774,(R u95 (R u87 Z1172 87) 95)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 (R Z1628 u31 31) 32),Z2782,Z4131⟩,⟨(R u15 Z530 15),(R Z1904 u97 97),(R (R Z3119 u123 123) u128 128),(R u15 Z530 15)⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z2157 98),Z3577,(R (R Z940 u17 17) u23 23)⟩,⟨Z1235,(R u63 (R u15 Z2402 15) 63),Z3823,Z1235⟩⟩,⟨⟨(R Z298 u66 66),Z1777,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z298 u66 66)⟩,⟨Z618,Z1971,(R (R Z3227 u125 125) u128 128),Z618⟩,⟨(R u82 Z1012 82),Z2223,Z3635,(R u82 Z1012 82)⟩,⟨(R u82 Z1328 82),Z2630,Z3860,(R u82 Z1328 82)⟩⟩,⟨⟨Z382,(R u40 (R u34 Z1811 34) 40),(R (R Z2964 u123 123) u125 125),Z382⟩,⟨(R (R Z670 u79 79) u93 93),Z2070,Z3327,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1094 18),Z2283,Z3726,(R u18 Z1094 18)⟩,⟨(R u27 Z1403 27),Z2682,Z3907,(R u27 Z1403 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1436,(R Z2696 u114 114),Z3918⟩,⟨(R Z404 u104 104),(R u98 Z1839 98),Z2972,(R Z404 u104 104)⟩,⟨Z718,(R Z2088 u33 33),Z3339,Z718⟩,⟨(R u82 Z1115 82),Z2307,Z3738,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1507 29),(R (R Z2752 u119 119) u125 125),Z4108⟩,⟨Z472,Z1882,(R Z3016 u114 114),Z472⟩,⟨(R u32 (R u15 Z785 15) 32),(R u34 Z2119 34),Z3498,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u32 Z1199 32),Z2365,Z3793,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2793,(R (R Z4138 u48 48) u112 112)⟩,⟨(R (R Z564 u79 79) u91 91),(R u40 (R u34 Z1916 34) 40),Z3194,(R (R Z564 u79 79) u91 91)⟩,⟨(R u18 Z972 18),(R Z2193 u59 59),Z3594,(R u18 Z972 18)⟩,⟨(R u29 Z1254 29),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3837,(R u29 Z1254 29)⟩⟩,⟨⟨(R u15 Z315 15),Z1782,Z2912,(R u15 Z315 15)⟩,⟨(R u15 Z631 15),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3265 63),(R u15 Z631 15)⟩,⟨(R (R Z1046 u17 17) u23 23),Z2252,Z3683,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u27 Z1344 27),Z2647,Z3873,(R u27 Z1344 27)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u29 Z1453 29),Z2710,Z3938⟩,⟨(R u1 Z421 1),Z1852,(R Z2990 u50 50),(R u1 Z421 1)⟩,⟨Z723,Z2094,Z3460,Z723⟩,⟨(R u95 (R u87 Z1157 87) 95),(R (R Z2326 u111 111) u125 125),Z3749,(R u95 (R u87 Z1157 87) 95)⟩⟩,⟨⟨Z185,Z1545,Z2757,Z4113⟩,⟨Z512,Z1892,(R Z3092 u59 59),Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2131 34),Z3521,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u87 Z1211 87),(R Z2377 u112 112),Z3805,(R u87 Z1211 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2802 u114 114),Z4156⟩,⟨Z600,(R u98 Z1938 98),(R Z3200 u61 61),Z600⟩,⟨(R u82 Z997 82),Z2205,Z3614,(R u82 Z997 82)⟩,⟨(R u18 Z1297 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3842,(R u18 Z1297 18)⟩⟩,⟨⟨Z330,Z1792,(R (R Z2934 u59 59) u61 61),Z330⟩,⟨(R u29 Z637 29),(R u40 Z2018 40),(R u63 (R u32 Z3271 32) 63),(R u29 Z637 29)⟩,⟨(R (R Z1074 u81 81) u93 93),Z2259,Z3691,(R (R Z1074 u81 81) u93 93)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2656,Z3881,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R (R Z3952 u48 48) u112 112)⟩,⟨(R u65 Z443 65),Z1867,Z2995,(R u65 Z443 65)⟩,⟨(R u15 Z735 15),Z2103,Z3465,(R u15 Z735 15)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2337,Z3769,(R u95 (R u87 Z1163 87) 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1617 32),(R Z2776 u50 50),Z4127⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1900 u97 97),Z3111,(R u27 (R u15 Z524 15) 27)⟩,⟨Z917,(R u98 Z2151 98),Z3572,Z917⟩,⟨(R u87 Z1218 87),(R u63 (R u15 Z2398 15) 63),Z3810,(R u87 Z1218 87)⟩⟩,⟨⟨Z287,Z1763,Z2872,Z4161⟩,⟨Z614,Z1958,(R (R Z3224 u125 125) u128 128),Z614⟩,⟨(R u82 Z1007 82),(R (R Z2219 u111 111) u123 123),Z3620,(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),(R (R Z2619 u55 55) u59 59),Z3849,(R u82 Z1322 82)⟩⟩,⟨⟨(R u87 Z342 87),Z1799,(R (R Z2960 u123 123) u125 125),(R u87 Z342 87)⟩,⟨(R (R Z665 u79 79) u93 93),Z2064,Z3319,(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1083 18),(R Z2275 u112 112),Z3719,(R u18 Z1083 18)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2679,Z3885,(R u32 (R u27 Z1399 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 (R u29 Z1501 29) 32),(R (R Z2747 u119 119) u125 125),Z3960⟩,⟨(R u65 Z450 65),(R Z1875 u33 33),Z3004,(R u65 Z450 65)⟩,⟨(R (R u15 Z750 15) u31 31),(R Z2112 u97 97),Z3491,(R (R u15 Z750 15) u31 31)⟩,⟨(R (R u87 Z1178 87) u119 119),Z2361,Z3786,(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 (R Z1629 u31 31) 32),Z2783,Z4132⟩,⟨(R u27 (R u15 Z531 15) 27),Z1905,(R (R Z3120 u123 123) u128 128),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u87 Z950 87),(R u98 Z2160 98),Z3578,(R u87 Z950 87)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2488,Z3826,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z300,Z1778,(R (R Z2907 u119 119) u128 128),Z300⟩,⟨(R u29 (R u15 Z621 15) 29),(R Z1984 u55 55),(R Z3228 u125 125),(R u29 (R u15 Z621 15) 29)⟩,⟨Z1021,Z2226,Z3639,Z1021⟩,⟨(R u82 Z1329 82),(R (R Z2641 u119 119) u123 123),Z3861,(R u82 Z1329 82)⟩⟩,⟨⟨Z391,(R u34 Z1813 34),Z2965,Z391⟩,⟨Z671,Z2076,Z3328,Z671⟩,⟨(R u82 Z1103 82),(R Z2297 u61 61),Z3732,(R u82 Z1103 82)⟩,⟨(R u27 Z1404 27),Z2690,Z3908,(R u27 Z1404 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
