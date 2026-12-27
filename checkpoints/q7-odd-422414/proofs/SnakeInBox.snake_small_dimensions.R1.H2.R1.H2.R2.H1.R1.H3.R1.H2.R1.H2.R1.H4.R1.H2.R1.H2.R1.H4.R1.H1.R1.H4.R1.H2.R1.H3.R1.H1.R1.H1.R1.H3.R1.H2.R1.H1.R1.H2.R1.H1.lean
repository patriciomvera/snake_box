import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 101717107859607) (lf 133056343867619) (lf 102266795671606)) (node (lf 6789122479188201341064) (lf 1441187618913452080) (lf 112434676543674628493180980) (lf 128658296356966)) (node (lf 53328528744465) (lf 53331750412365) (lf 3162407) (lf 53328528744465)) (node (lf 3288702989) (lf 136903762043033) (lf 3424633) (lf 3288702989))) (node (node (lf 112161729937549) (lf 66524816023577) (lf 127008761233574) (lf 136351925076026)) (node (lf 120407194837147) (lf 1745101) (lf 1693419987324829752) (lf 120407194837147)) (node (lf 106113677893777) (lf 133605361361107) (lf 3350935) (lf 106113677893777)) (node (lf 96768768655502) (lf 120410617757850) (lf 119856431841296) (lf 96768768655502))) (node (node (lf 1269911) (lf 1414163272303001626) (lf 129207784521898) (lf 827470)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 139104664395965) (lf 8117414157133615939732)) (node (lf 100617059377319) (lf 16443449557) (lf 3359063) (lf 100617059377319)) (node (lf 63225878470707) (lf 123709890977949) (lf 126454038577176) (lf 63225878470707))) (node (node (lf 47830836371463) (lf 106115557187765) (lf 7584161841) (lf 14630649946)) (node (lf 18144022470673) (lf 5436448781) (lf 3514795) (lf 18144022470673)) (node (lf 15637815465) (lf 66526963769431) (lf 3539297) (lf 15637815465)) (node (lf 12416622771) (lf 1585320401323098192) (lf 100066161770526) (lf 12416622771)))) (node (node (node (lf 2617434119) (lf 100617260679318) (lf 893029) (lf 123157516910646)) (node (lf 7969822190145161560200) (lf 12953559225) (lf 136905641320629) (lf 15704391786)) (node (lf 88521357631633) (lf 62127843434513) (lf 3326251) (lf 88521357631633)) (node (lf 11879686315) (lf 136904298930329) (lf 3187075) (lf 11879686315))) (node (node (lf 43432789811215) (lf 106115288719529) (lf 136904835915977) (lf 119859653066816)) (node (lf 12550660251) (lf 56630687899719) (lf 16711884985) (lf 12550660251)) (node (lf 8265006124671490523280) (lf 14698602707) (lf 3506497) (lf 8265006124671490523280)) (node (lf 62126769446957) (lf 68725987057755) (lf 136349106503696) (lf 62126769446957))) (node (node (lf 1728667) (lf 103366643826842) (lf 139104127639725) (lf 917582)) (node (lf 1302559) (lf 50033081294923) (lf 2072769) (lf 1302559)) (node (lf 100067236446375) (lf 1540279456911474758) (lf 3539287) (lf 100067236446375)) (node (lf 133603213615283) (lf 121510733389981) (lf 86871887822876) (lf 133603213615283))) (node (node (lf 12282175639) (lf 103916399665309) (lf 1666395641519816786) (lf 126458870415456)) (node (lf 35736342749209) (lf 13758980237) (lf 3391773) (lf 35736342749209)) (node (lf 1400875) (lf 66526963769429) (lf 3244397) (lf 1400875)) (node (lf 16443187381) (lf 1585320401054597152) (lf 123155906297886) (lf 16443187381)))) (node (node (node (lf 109962438246537) (lf 35737953558569) (lf 1941733) (lf 138550679928886)) (node (lf 32437539397643) (lf 869298094524989600) (lf 9298276040563618513076) (lf 16643981424)) (node (lf 106113677910169) (lf 123709085524113) (lf 3424567) (lf 106113677910169)) (node (lf 12685025453) (lf 50033349713947) (lf 3416479) (lf 12685025453))) (node (node (lf 96217938927759) (lf 136901614297241) (lf 7315742795) (lf 12885819456)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 1711436585663037532) (lf 85837127663781805736280076)) (node (lf 434221) (lf 7852433491) (lf 3227973) (lf 434221)) (node (lf 11216124826914660876304) (lf 68725718605853) (lf 11678187544) (lf 11216124826914660876304))) (node (node (lf 99516339658901) (lf 35738222026805) (lf 925775) (lf 123159664394326)) (node (lf 1288046537603203086) (lf 14631403723) (lf 138555109933248) (lf 1288046537603203086)) (node (lf 3825606697) (lf 118211661586583) (lf 3490139) (lf 3825606697)) (node (lf 16308953267) (lf 139103322218653) (lf 10469621788) (lf 16308953267))) (node (node (lf 118209782161559) (lf 139100906021021) (lf 134156727894226) (lf 138553498501216)) (node (lf 53330676293663) (lf 14832738445) (lf 3440927) (lf 53330676293663)) (node (lf 129205167038635) (lf 66526963769369) (lf 3424627) (lf 129205167038635)) (node (lf 9002857885867424759956) (lf 15101305041) (lf 138549069316126) (lf 9002857885867424759956)))) (node (node (node (lf 5033517067) (lf 66524279136281) (lf 127008828350631) (lf 119859250413626)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 2039929) (lf 50029859659787)) (node (lf 123708011454623) (lf 12470512451469814947906) (lf 3391803) (lf 123708011454623)) (node (lf 8707709976289488486540) (lf 1558295504352788506) (lf 85771570872336) (lf 8707709976289488486540))) (node (node (lf 7674638256168252833928) (lf 9150449853405433594024) (lf 129207851638955) (lf 917571)) (node (lf 121506572181645) (lf 7047094345) (lf 16980549853) (lf 121506572181645)) (node (lf 1482925) (lf 14564368595) (lf 3359055) (lf 1482925)) (node (lf 106114751783057) (lf 53332555702301) (lf 117657945423896) (lf 106114751783057))) (node (node (lf 30238650343447) (lf 68723570860077) (lf 7584194665) (lf 123159932829786)) (node (lf 87971601760398) (lf 6241755211) (lf 3293443) (lf 87971601760398)) (node (lf 11342766217) (lf 118211594469526) (lf 3408225) (lf 11342766217)) (node (lf 7852171315) (lf 8265136760400524181660) (lf 128653330300956) (lf 7852171315))) (node (node (lf 118209782210711) (lf 9298023808194401697964) (lf 2007157) (lf 16643981413)) (node (lf 35736342732817) (lf 5302214727) (lf 3195173) (lf 35736342732817)) (node (lf 3288703019) (lf 136904298930391) (lf 3342709) (lf 3288703019)) (node (lf 1396146674501730326) (lf 1859683) (lf 1425486) (lf 1396146674501730326))))) (node (node (node (node (lf 1543626759) (lf 101167352135846) (lf 133056612303075) (lf 105565330604086)) (node (lf 7969714099905612644488) (lf 1441187618913452064) (lf 112434676557187076642734132) (lf 15435956326)) (node (lf 53330676293657) (lf 53331750412361) (lf 3309863) (lf 53330676293657)) (node (lf 7315267629) (lf 123709622493337) (lf 3449251) (lf 7315267629))) (node (node (lf 1171471) (lf 106115288719541) (lf 1908841) (lf 138550948364346)) (node (lf 12550643867) (lf 125358554317000) (lf 16712114409) (lf 12550643867)) (node (lf 123705863938193) (lf 14698586323) (lf 3375425) (lf 123705863938193)) (node (lf 96218677297294) (lf 1810525) (lf 123154966773776) (lf 96218677297294))) (node (node (lf 1466519) (lf 1414163272302936090) (lf 1941613) (lf 1876046)) (node (lf 8117414157133615939724) (lf 15638143177) (lf 1139544861982818492) (lf 8117414157133615939724)) (node (lf 127005338443943) (lf 16443482325) (lf 3408215) (lf 127005338443943)) (node (lf 102816619602099) (lf 139103053766869) (lf 10201464856) (lf 102816619602099))) (node (node (lf 47832447049751) (lf 106115557187757) (lf 7583965233) (lf 136354072559706)) (node (lf 35736342749213) (lf 7315496973) (lf 3547567) (lf 35736342749213)) (node (lf 12416524425) (lf 53332287348761) (lf 3162467) (lf 12416524425)) (node (lf 12685058227) (lf 12986944727638820388896) (lf 105563719991326) (lf 12685058227)))) (node (node (node (lf 4765048839) (lf 1515577) (lf 958565) (lf 15369420854)) (node (lf 1269787) (lf 12953526449) (lf 139104664576213) (lf 136355146301546)) (node (lf 106113677910173) (lf 62128917192721) (lf 3211569) (lf 106113677910173)) (node (lf 12684992683) (lf 136903761928345) (lf 3219847) (lf 12684992683))) (node (node (lf 43432789794827) (lf 106115288719513) (lf 136904835915945) (lf 123158187999296)) (node (lf 14698143899) (lf 127008023060679) (lf 136904835801273) (lf 14698143899)) (node (lf 319523) (lf 16309215443) (lf 3522881) (lf 319523)) (node (lf 35737416572945) (lf 53332555816989) (lf 138548129792016) (lf 35737416572945))) (node (node (lf 1728691) (lf 103366643761306) (lf 1135037413527748780) (lf 16241279054)) (node (lf 1288047087694594070) (lf 50033081278475) (lf 2040033) (lf 1288047087694594070)) (node (lf 126455515512999) (lf 1540279456911474710) (lf 3359067) (lf 126455515512999)) (node (lf 16308936883) (lf 139103053766813) (lf 100066027552796) (lf 16308936883))) (node (node (lf 14429659287) (lf 139100906021045) (lf 1666395641519816754) (lf 128657893703776)) (node (lf 53328528793625) (lf 14832771277) (lf 3490077) (lf 53328528793625)) (node (lf 10994736873683535806474) (lf 53332287332377) (lf 3309933) (lf 10994736873683535806474)) (node (lf 12685058197) (lf 12986944727638820388896) (lf 128653464518686) (lf 12685058197)))) (node (node (node (lf 1006739467) (lf 35737953558553) (lf 2007269) (lf 105565599039546)) (node (lf 50029725442059) (lf 614467) (lf 9150688575524852891828) (lf 16912449648)) (node (lf 123705863954585) (lf 1728595) (lf 3506487) (lf 123705863954585)) (node (lf 11879686285) (lf 1558296054712647754) (lf 3506557) (lf 11879686285))) (node (node (lf 10604380303) (lf 106115288703129) (lf 7181459531) (lf 136352327729216)) (node (lf 121508719730843) (lf 5436416071) (lf 1711436585663037500) (lf 121508719730843)) (node (lf 10773348927599370633250) (lf 7852466261) (lf 3293509) (lf 10773348927599370633250)) (node (lf 97318524526737) (lf 68725987057749) (lf 100065759117336) (lf 97318524526737))) (node (node (lf 117108525703317) (lf 35738222026797) (lf 876647) (lf 15369683030)) (node (lf 720663361889681550) (lf 15705145547) (lf 3162371) (lf 720663361889681550)) (node (lf 7046832169) (lf 118761685926086) (lf 3539291) (lf 7046832169)) (node (lf 16308986035) (lf 139103053717661) (lf 119857237147676) (lf 16308986035))) (node (node (lf 12282224791) (lf 106115557138589) (lf 134156727894194) (lf 917605)) (node (lf 18143888220177) (lf 5436465227) (lf 3490079) (lf 18143888220177)) (node (lf 129205167055019) (lf 123709622509781) (lf 3506547) (lf 129205167055019)) (node (lf 1499191) (lf 15101304993) (lf 639011) (lf 1499191)))) (node (node (node (lf 95118293082253) (lf 35737953542169) (lf 127558852821190) (lf 123157785346106)) (node (lf 50031738740763) (lf 1679561) (lf 1693419988130267224) (lf 50031738740763)) (node (lf 88521223381137) (lf 120410953392339) (lf 3440955) (lf 88521223381137)) (node (lf 96218744414351) (lf 120960977617098) (lf 86871082516496) (lf 96218744414351))) (node (node (lf 1237141) (lf 9150449853405299277976) (lf 129758144512202) (lf 14362001486)) (node (lf 121508719730829) (lf 14564270279) (lf 16980549821) (lf 121508719730829)) (node (lf 125356406571176) (lf 14832804051) (lf 3244369) (lf 125356406571176)) (node (lf 106114751766673) (lf 68725987057693) (lf 119856968712216) (lf 106114751766673))) (node (node (lf 47830836387863) (lf 68723570860061) (lf 7584194641) (lf 14630559834)) (node (lf 87421510402190) (lf 7315497035) (lf 3326211) (lf 87421510402190)) (node (lf 15637749927) (lf 1777753) (lf 3440993) (lf 15637749927)) (node (lf 3825639445) (lf 9298154428528259072156) (lf 10469900316) (lf 3825639445))) (node (node (lf 1253401) (lf 9298023808193998979228) (lf 68727597867123) (lf 16644874360)) (node (lf 53328528777233) (lf 5302214671) (lf 3227941) (lf 53328528777233)) (node (lf 4094009387) (lf 123709622509721) (lf 3252619) (lf 4094009387)) (node (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 15436464230) (lf 1396146124410372118))))) (node (node (node (node (lf 2617368583) (lf 101167352135830) (lf 827491) (lf 12214452278)) (node (lf 7969822190145161576596) (lf 1441187618913386528) (lf 139104933028083) (lf 136354877866086)) (node (lf 53330676293649) (lf 62128917192783) (lf 3326247) (lf 53330676293649)) (node (lf 7315365933) (lf 136903762026649) (lf 3506553) (lf 7315365933))) (node (node (lf 17043571204107) (lf 101717107974297) (lf 66528037642343) (lf 12885540928)) (node (lf 14698127515) (lf 1630279) (lf 16712114393) (lf 14698127515)) (node (lf 123708011454621) (lf 16309199059) (lf 3408193) (lf 123708011454621)) (node (lf 1450033) (lf 53332555817045) (lf 126453501706256) (lf 1450033))) (node (node (lf 1728663) (lf 1414162721943142426) (lf 110016382146554406048989228) (lf 15435874382)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 2072825) (lf 8117414155484147122316)) (node (lf 127005875314855) (lf 9003002018649834406036) (lf 3424599) (lf 127005875314855)) (node (lf 12282405043) (lf 121510733455517) (lf 136349643374616) (lf 12282405043))) (node (node (lf 47832446984199) (lf 106115557187741) (lf 62129722695729) (lf 138553095848026)) (node (lf 53328528793629) (lf 14832738507) (lf 3383707) (lf 53328528793629)) (node (lf 15637881001) (lf 66526426882121) (lf 3342691) (lf 15637881001)) (node (lf 16443154611) (lf 1585320401323098144) (lf 10603839518) (lf 16443154611)))) (node (node (node (lf 92919001391241) (lf 35737953558581) (lf 1876195) (lf 12214730806)) (node (lf 32437673631771) (lf 12953526433) (lf 139104664576181) (lf 138554169589866)) (node (lf 123705863954589) (lf 101553901283135817486237712) (lf 3359031) (lf 123705863954589)) (node (lf 11611234445) (lf 9150593986187843240136) (lf 3375485) (lf 11611234445))) (node (node (lf 43432789794823) (lf 101717107875993) (lf 1117020815994978472) (lf 15369502784)) (node (lf 14698373275) (lf 14362935495) (lf 1121530463204868280) (lf 14698373275)) (node (lf 352291) (lf 16309248211) (lf 3547567) (lf 352291)) (node (lf 62126769446953) (lf 68725718605909) (lf 85772107743256) (lf 62126769446953))) (node (node (lf 945853788618670228) (lf 102816283967642) (lf 925803) (lf 16643981390)) (node (lf 1288047087694594062) (lf 99740291179273090748661770) (lf 2040001) (lf 1288047087694594062)) (node (lf 3288670247) (lf 1540279456911376406) (lf 3391835) (lf 3288670247)) (node (lf 12550856883) (lf 123709890928797) (lf 102265050841116) (lf 12550856883))) (node (node (lf 100615985504407) (lf 103916399599773) (lf 1666395641519685682) (lf 15033303136)) (node (lf 35736342749201) (lf 14027432077) (lf 3359007) (lf 35736342749201)) (node (lf 102816082665643) (lf 66526963769417) (lf 3359091) (lf 102816082665643)) (node (lf 16443220149) (lf 15101305049) (lf 10604118046) (lf 16443220149)))) (node (node (node (lf 5033287691) (lf 66524816023607) (lf 1892455) (lf 12482887738)) (node (lf 50031738724379) (lf 680003) (lf 9298262528114529304756) (lf 138555109113976)) (node (lf 106113677910161) (lf 63227757764691) (lf 3522871) (lf 106113677910161)) (node (lf 12684992653) (lf 1558296054712647706) (lf 3383707) (lf 12684992653))) (node (node (lf 11678122127) (lf 106115288604825) (lf 7181262891) (lf 138551351017536)) (node (lf 103914654638229) (lf 7047028807) (lf 1711436585662906428) (lf 103914654638229)) (node (lf 1417385) (lf 5973385237) (lf 3342661) (lf 1417385)) (node (lf 106114751783081) (lf 53332555767837) (lf 105563317338136) (lf 106114751783081))) (node (node (lf 1237015) (lf 35738222026781) (lf 876623) (lf 14362214486)) (node (lf 87971601793174) (lf 1679437) (lf 3187075) (lf 87971601793174)) (node (lf 11879653543) (lf 118761685926038) (lf 3318163) (lf 11879653543)) (node (lf 1089973376620331187) (lf 139103053652125) (lf 123155772080156) (lf 1089973376620331187))) (node (node (lf 14429708439) (lf 106115557073053) (lf 134156727763122) (lf 1876080)) (node (lf 35736342732825) (lf 5436465223) (lf 3522847) (lf 35736342732825)) (node (lf 102266259734699) (lf 119311441764505) (lf 3539315) (lf 102266259734699)) (node (lf 1396146674501828646) (lf 15101272225) (lf 917539) (lf 1396146674501828646)))) (node (node (node (lf 112710479126669) (lf 35737953443865) (lf 127558852821158) (lf 126456320278586)) (node (lf 10671595675) (lf 1745097) (lf 1693419988130267192) (lf 10671595675)) (node (lf 106113677893785) (lf 133605092925651) (lf 3506491) (lf 106113677893785)) (node (lf 96768768688294) (lf 120960977617050) (lf 105562780467216) (lf 96768768688294))) (node (node (lf 1269909) (lf 1531963) (lf 129758144512170) (lf 14630469710)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 16980484317) (lf 6936696433977169445004)) (node (lf 1368103) (lf 16443416787) (lf 3162451) (lf 1368103)) (node (lf 106114751733905) (lf 123709890977997) (lf 123155503644696) (lf 106114751733905))) (node (node (lf 47832447000599) (lf 68723839311925) (lf 7584194609) (lf 15369715802)) (node (lf 1318945) (lf 6241787981) (lf 3350935) (lf 1318945)) (node (lf 12416589993) (lf 53332287348821) (lf 3490145) (lf 12416589993)) (node (lf 7852204085) (lf 9298167940976408625308) (lf 136349911810076) (lf 7852204085))) (node (node (lf 119307817394325) (lf 1581121) (lf 66528306159669) (lf 16912449637)) (node (lf 53330676293661) (lf 5302181903) (lf 3309861) (lf 53330676293661)) (node (lf 7315234859) (lf 136903762043081) (lf 3375481) (lf 7315234859)) (node (lf 101717107957927) (lf 133606435250403) (lf 15704899690) (lf 101717107957927))))) (node (node (node (node (lf 4764852231) (lf 101167352037526) (lf 860261) (lf 119858981978166)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 136905641320661) (lf 138553901154406)) (node (lf 88521357631641) (lf 53331750412305) (lf 3244331) (lf 88521357631641)) (node (lf 7315234829) (lf 123709622395033) (lf 3539321) (lf 7315234829))) (node (node (lf 17043571204103) (lf 136901614297269) (lf 108807456308923179341512744) (lf 117660629778496)) (node (lf 120409073885339) (lf 47834058006599) (lf 16712016057) (lf 120409073885339)) (node (lf 106113677861009) (lf 133605361377491) (lf 3440961) (lf 106113677861009)) (node (lf 35737416605713) (lf 53332555817037) (lf 9664593936) (lf 35737416605713))) (node (node (lf 1466523) (lf 103366643826858) (lf 139104127639757) (lf 15704342606)) (node (lf 8117414157133615890572) (lf 1663051) (lf 2072801) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 1761367) (lf 3490135) (lf 127005875364007)) (node (lf 12550840499) (lf 139103053766861) (lf 138548666662936) (lf 12550840499))) (node (node (lf 10671562903) (lf 139101174472891) (lf 1990771) (lf 15369764960)) (node (lf 18144022437905) (lf 15906480331) (lf 3244303) (lf 18144022437905)) (node (lf 15637749897) (lf 66526426882073) (lf 3211625) (lf 15637749897)) (node (lf 12685090997) (lf 1585320401323032608) (lf 119857371365406) (lf 12685090997)))) (node (node (node (lf 110511187435657) (lf 66524279136309) (lf 1908965) (lf 136351656640566)) (node (lf 50029859676187) (lf 12953460897) (lf 134706483601589) (lf 16241279088)) (node (lf 88521357598865) (lf 123709085556881) (lf 3408183) (lf 88521357598865)) (node (lf 15906218155) (lf 9150593986187708924056) (lf 3391869) (lf 15906218155))) (node (node (lf 9961593089371192508422) (lf 136901614297257) (lf 1925227) (lf 128655746220096)) (node (lf 85837127663781805736280084) (lf 15436677319) (lf 2072701) (lf 85837127663781805736280084)) (node (lf 811043) (lf 1744981) (lf 3178821) (lf 811043)) (node (lf 62126769446929) (lf 68725718605901) (lf 86871619387416) (lf 62126769446929))) (node (node (lf 10537345173) (lf 1548349) (lf 925799) (lf 16912449614)) (node (lf 1288047087694561294) (lf 129207314784459) (lf 1843393) (lf 1288047087694561294)) (node (lf 3825541159) (lf 1540278906820018198) (lf 3440987) (lf 3825541159)) (node (lf 133603213631667) (lf 123709890863261) (lf 105563585773596) (lf 133603213631667))) (node (node (lf 118208171548823) (lf 139100906021037) (lf 1666395090623021106) (lf 136354475212896)) (node (lf 53328528793617) (lf 15906611405) (lf 3408159) (lf 53328528793617)) (node (lf 129204361732267) (lf 53332287234073) (lf 3391859) (lf 129204361732267)) (node (lf 16443154581) (lf 123709890961569) (lf 136350046027806) (lf 16443154581)))) (node (node (node (lf 2885902347) (lf 66524279136297) (lf 128108608643239) (lf 117660227125306)) (node (lf 32437673615371) (lf 811075) (lf 9298276040562678857908) (lf 32437673615371)) (node (lf 123705863954577) (lf 63228026216531) (lf 3359035) (lf 123705863954577)) (node (lf 15906349229) (lf 1558296054712582170) (lf 83572547584016) (lf 15906349229))) (node (node (lf 114908697043081) (lf 136902151184537) (lf 130307900137643) (lf 639043)) (node (lf 121508719763613) (lf 5973352521) (lf 1711436585126035516) (lf 121508719763613)) (node (lf 1482921) (lf 7852433429) (lf 3342667) (lf 1482921)) (node (lf 97318524493969) (lf 68725987057741) (lf 10201186328) (lf 97318524493969))) (node (node (lf 17044108140551) (lf 68723839311931) (lf 843855) (lf 136353804124246)) (node (lf 87971601793166) (lf 5436448843) (lf 3227907) (lf 87971601793166)) (node (lf 12416524455) (lf 118761685827734) (lf 3375457) (lf 12416524455)) (node (lf 1482805) (lf 9298167940976811344076) (lf 126454307012636) (lf 1482805))) (node (node (lf 14429905047) (lf 139101174472861) (lf 133605831098546) (lf 16242221170)) (node (lf 53328528777241) (lf 5436465167) (lf 3178789) (lf 53328528777241)) (node (lf 128655344107691) (lf 123709622509769) (lf 3309941) (lf 128655344107691)) (node (lf 1396146674501828630) (lf 1013430876934635680) (lf 16912449571) (lf 1396146674501828630)))) (node (node (node (lf 112711552966797) (lf 66524816023593) (lf 127558852591782) (lf 12483166266)) (node (lf 102815008792731) (lf 1876169) (lf 1693419988130136120) (lf 102815008792731)) (node (lf 123705863938201) (lf 14430150867) (lf 3522875) (lf 123705863938201)) (node (lf 96768768688270) (lf 120960977551514) (lf 9664315408) (lf 96768768688270))) (node (node (lf 1466517) (lf 1414163272303001642) (lf 129758144315562) (lf 15033172046)) (node (lf 8117288054694580748428) (lf 13490512009) (lf 16980353213) (lf 8117288054694580748428)) (node (lf 10847144904496058220550) (lf 14832836821) (lf 3342675) (lf 10847144904496058220550)) (node (lf 1466419) (lf 139103322218715) (lf 15369175064) (lf 1466419))) (node (node (lf 30238650327047) (lf 68723839311901) (lf 7584161873) (lf 128657491050586)) (node (lf 18144022470681) (lf 7315529805) (lf 3449251) (lf 18144022470681)) (node (lf 11879653513) (lf 53332287348809) (lf 3514795) (lf 11879653513)) (node (lf 7852236853) (lf 1843297) (lf 138548935098396) (lf 7852236853))) (node (node (lf 119309428007049) (lf 35738222010417) (lf 112434528969722038816768052) (lf 16913309820)) (node (lf 35736342700049) (lf 12322785372643846045710) (lf 3326245) (lf 35736342700049)) (node (lf 4094042157) (lf 119311441666201) (lf 3408249) (lf 4094042157)) (node (lf 101717107957911) (lf 128658297356515) (lf 1425520) (lf 101717107957911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191234bc32706a5 0xa8a322c44f08a2 0x113c2ff42c18582 0x165427645fb8bf6) (w 0x32c34dc5230d33 0x1a7e03583548d3b 0x170a350c3710b81 0x1a8e348866d06e2)) (q (w 0x14aa352c09b0195 0x1a9e143852b89c6 0x1a8634286a10cd1 0x13cc14384e10a51) (w 0x1aae2c185808d53 0xff420d45278a4e 0x1abe1bf82a28d5b 0x1604358c5830ab5))) (q (q (w 0x127c359c3e90b03 0x1ade07883e88d6b 0x155a35cc04308ed 0x16542ab46bb8d32) (w 0x145e2ca85168d7b 0xc2c2d246bf8aae 0x155427e45a58d06 0xa64360c1330a66)) (q (w 0x1b160ab82048d87 0x19a6336844f0cd1 0x812363c20b0409 0x35a364c06903a2) (w 0x113c34246cb813a 0x138c27a46858d22 0x1b360b981a289eb 0x1b3e33083ab0bb5)))) (q (q (q (w 0x35a368c2550bb5 0x187a369c0d90082 0x1a0a30ec61d089e 0xe7236ac44d08a6) (w 0x26c06646d78156 0x3c407685a28db3 0x1b7608b80d88db7 0x7d236fc07901b5)) (q (w 0x7a424b46e1842a 0x3ac02c80ce8dc7 0x1b9e28b85228dcb 0x1072374c11901b1) (w 0x121423a46eb828e 0xa1434d80ce890b 0x163c2c885588ddb 0x1bc603780d88ddf))) (q (q (w 0x1572379c4e50b19 0x1bde29486f58abe 0x137c28846f987ce 0x13b637984ec89bf) (w 0x1492288c6bb07cd 0x152a379c58f0b22 0x1bf62ab86fb8b2a 0x146237fc4e10a39)) (q (w 0x1c0627785198b22 0x163237fc6ff0aa1 0x1be414247038df6 0x1abe1ba86ae8e0b) (w 0x127a383c5950a19 0x1c1c29147098a4e 0x1c360df82408e17 0x7e4387c4e10a25))))) (q (q (q (q (w 0x160c2a2471189e6 0xd3438ac4f10e27 0x15062ca85408e2f 0x137c27847198afa) (w 0x13cc38781fa8e37 0x1c7e0a382088e3b 0x155a390c3c70545 0x16442c747238a82)) (q (w 0x1c9611b80888b1f 0x19ba270c4e109e5 0x13ce304862b042a 0xa62329c6530275) (w 0x11442f247278a5e 0x114431247298bda 0x137427f472b8c62 0x76c36044dd8266))) (q (q (w 0x11c12341db8532 0x1b060b684ff8496 0x2a4396c06701a9 0x1cc637b82848e5f) (w 0x10fa399c32906a9 0xff421e473582e6 0x1ce61df839c8e6f 0x153229cc5950a71)) (q (w 0xff423b473b8b22 0x1cfe0a3841e8e7b 0x177a3a0c1470345 0x33a3a1c25704aa) (w 0x104c23847458d52 0xc7c1aa4747881a 0x113c344474986ea 0x11342fe445388a6)))) (q (q (q (w 0xec432c45fd8bfe 0x15c23a5c5d50ce2 0x160e28d85718b06 0x3522b6c5950ad9) (w 0x1d360378595820e 0xe741d082e505a5 0x12d4379828285a7 0xfaa3a8c25f0e9f)) (q (w 0x79c12443eb8b02 0x163c2bf475383c2 0xa0c37382408aff 0x1d5e2c484d28eab) (w 0x17ba3acc371093d 0x16442b7475b88f6 0x1d7616280108adf 0x23adc75b0be1))) (q (q (w 0x11b2269c4d509a6 0x6240bb44d588f6 0x84c10a85c482ef 0x138e271851e8ebf) (w 0xdc41f582190eb1 0x1006206840087d7 0x128228fc5170b19 0x5cc0cf47598b02)) (q (w 0x1d8e10a85e28ec3 0x3521e1c3c30e41 0x2b41ce4721808a 0x62c0c8819e8ecb) (w 0x1da60aa819e8ecf 0x14f23b5c1c10481 0x35229ec52f0b12 0x11ec327476d8232)))))) (q (q (q (q (q (w 0x18ce10c86328edf 0xd641aa82bb055d 0xfbe1f783548ee3 0xe7a0a5c6c50295) (w 0xef415146c5877a 0x1dd61de839a8ee7 0xa8a3bbc25b0b9d 0xfbc1ce4779867e)) (q (w 0x1dee172839c87df 0x1df61a082c50545 0xdce1b983770545 0x8ea3bfc3f501a9) (w 0xd9c24f4781826a 0x5260a4841c8f07 0x12da0a5c14b0411 0x14ba272c4e50b1a))) (q (q (w 0x14be14c80010eae 0x1ba23abc1cf0411 0x932374c0d70082 0x10341ff4785839e) (w 0x1e1e15d82ac87ff 0xfa2398c73107c9 0xc9c1aa47898616 0xf1c167839e8f17)) (q (w 0x1e361a18470878f 0x1cba190c321073a 0x1aec1f2478f8226 0xe823c9c0cb0f23) (w 0x16c065477b8ef6 0x1e5e0e784768f2b 0x8123ccc4190801 0x1644277479b838a)))) (q (q (q (w 0x1e7e38082428f3b 0x33a1bcc37906a9 0xa0a3d0c1f70e36 0x1c2414147a384be) (w 0xe4c272854a8e13 0xd3439183e889cb 0x15363ce854c8a97 0xe0e1c383830545)) (q (w 0x3341c3c6bb07d1 0x1e9601483070f3b 0x12823d3c08d0195 0x109621283710d66) (w 0x1ace33884c50cdd 0x1e5402d83630e2d 0xa8c18d82d08f53 0x1eae1d483968637))) (q (q (w 0x9ea3b4c7690345 0xf923d6c4cf098e 0x14da37ec3950dfa 0x416684db0a42) (w 0x1ec6223843a8f5f 0x35a3d9c10f01b1 0x43c06947b58142 0x1c3e38785468f6f)) (q (w 0xf923dcc71b03ed 0x33a2a2c5450d62 0x32a358c34b0e2a 0x1c5c0654387870e) (w 0xc0c1f4471780c6 0x14d629a82988f77 0xd523dec07706a9 0x1af428647bf8086))))) (q (q (q (q (w 0x1af637984b68a1b 0x14522a3c55f0a8d 0x164c25b45158a5a 0x902296c55d0abe) (w 0x44c06a455d84b6 0xabe15783528b27 0x1aee1f386bb0199 0x13923e0c0630195)) (q (w 0x15542bb44e5858e 0x120614c84810a66 0x17e23e1c2c70881 0x14c414c45f988a2) (w 0x17e62fc85fe8a63 0x1dd23e2c2ad0835 0x14cc14c4775859e 0x11dc0f284968a67))) (q (q (w 0x160424d41e588e2 0xa6629e82988f8f 0x7da29ec55f0aa1 0xb4421d455180c6) (w 0x1f2e29382828f93 0x1c223e6c51f0969 0xa406647cf8442 0x124e20984928fa3)) (q (w 0x124224ac4130929 0x104c37144918826 0x125e20984968dc7 0x112a216c40f0859) (w 0x104c3be444b8822 0x5ae096816a8827 0xb32213c407084d 0x102c24142cd8526)))) (q (q (q (w 0x11fe205847e8907 0xc62222c4090889 0x4ac09f4319852a 0x4be09783fa827f) (w 0x1eba1fdc06b0e91 0x136400042938526 0x136e26d800089b3 0x4ca000c4d70001)) (q (w 0x13e409944d789ee 0x13e627d813289ef 0x13a2099c4fd0265 0x157c27544e98b22) (w 0x13ee2c4856289d7 0x13da27ec5890a01 0x15ec00044f78b16 0x13e62bd84f88003))) (q (q (w 0x1362280c57b0a61 0x155429944d98aaa 0x141629085048a63 0x136a284c5210a11) (w 0xa5c09744db8a42 0x1034201412f880a 0x100e07787a4852f 0x1572202c0eb0f51)) (q (w 0x9541414521812a 0x127c38c834a8a67 0x157604787c08aab 0x11da2afc33b0f19) (w 0xe6219ec473067a 0x149c25045638a9a 0xc4c23a4527850e 0x16260df86c68af7))))))) (q (q (q (q (q (q (w 0x15522c5c7030729 0x162c25a455580ba 0xa0a2c5c25b012a 0x63c22545918d36) (w 0xd2a38cc4410d8f 0x8642aa474980ba 0x1114298856a8aab 0x159c2134185830a)) (q (w 0xec42c5442789ee 0x23c1d883948acf 0x1df62b8854e8b17 0xf8214cc2990631) (w 0x1bc1aa478d85ea 0xf4c1ea82a28f4b 0xf56081828287a7 0x1ea61ab804506a5))) (q (q (w 0x106a2b4c5690889 0xff40f2441b8556 0x1f4e1fe843a8f5f 0x11c23eac2ab06ad) (w 0x107a245c48b063a 0x123423947d78556 0x1f6e052839c8fb3 0x1c841ce47dd8626)) (q (w 0x12c23847218142 0x1bbc1f247df88e6 0x140c09f46ef896a 0x108415e841c8fc3) (w 0x99e133824a8fc7 0xff43e982e50f91 0x1f9e28880ca8fcb 0x11ca3f4c1d30499)))) (q (q (q (w 0x1320e4c48d0392 0x1241cf47eb809e 0xef416787750fdb 0x1dd60238204877b) (w 0x1fbe13181710495 0x80a3d4c2ab0f51 0xf1415147f1839e 0xbbc36343c58792)) (q (w 0x5aa21dc43b0882 0xf9a283c4f90a0e 0xeec12d852d8a5a 0x106e214841a8d8f) (w 0xe161c583850545 0xb0619f82eb0581 0xa0a175c7ed0735 0x95c142439b84ae))) (q (q (w 0x1ec616787b08fdb 0x12523f9c1cd0411 0xcb423b41ed83da 0x1fde02c80ca8feb) (w 0x106a3fcc1cf0491 0x13dc285441b87fa 0x6c05e41b18362 0x142e1b1874889ef)) (q (w 0x12c23a4c3c5073d 0x1aac23d849b08b2 0xf842ac855b0b1e 0x128423082868ab3) (w 0x1fee23d84b488c3 0xf622c0c58107c9 0x15fc24d47fd853a 0x156422d845f0962))))) (q (q (q (q (w 0x18c067455988f6 0x14c42bb847e8aff 0x1ef2199c1df0666 0x121c23847bd8656) (w 0x12dc19984b0890f 0x1ffe19583548667 0xe32353c6a70ac1 0xe721c6c29b0542)) (q (w 0x1f1c1f448018646 0x200e18b834a8f8f 0x3021a4c3170691 0x1c22402c249007e) (w 0x74c124480788f6 0x352405c0a31013 0x1bfc121480d80e6 0x20460df8202901f))) (q (q (w 0xe52409c2e90041 0x11443064815812a 0xb8419a81da902f 0x2c405781510302) (w 0x76e04e872c8303 0xdec1ab4335820e 0x206e0b987e89033 0x932307c2210c1d)) (q (w 0x1be43f6481d82e6 0xff4220481f8752 0x208e0dc81a09043 0x181235ec6bd0fd9) (w 0x25c26d4817902e 0xa0c0ee84b4904b 0xf3415141dd84ba 0x86c141425d879e)))) (q (q (q (w 0x78c12643cd84a2 0x182c09d48278496 0x20a61d586fc8c17 0xce61a0833908e1) (w 0x92a415c09b0805 0xff419c482d82e6 0x20c61d483e0905f 0x1e62419c7230d6d)) (q (w 0xcfc3b9479988ce 0x6840bb81a28ee7 0x20d60a1841c82ef 0x35a41bc257100d) (w 0xb4241cc09f021a 0x20ee220843d05ce 0x30e061803d018d 0x1c663e983fd0e31))) (q (q (w 0x182a41ec1430339 0x8241fc26304c2 0x210605f80c1032a 0xe72421c0fb0b91) (w 0x11e425648458786 0xa8c19f839c908f 0xd5415d88498ef6 0x78c13d484b86b2)) (q (w 0x812427c191109b 0xc9c23b48518462 0x21560a3820690a7 0x35242bc1030b75) (w 0xb0c20f485980ea 0x217615582a290b7 0x10fa236c1c108d9 0x7d2163c2c70886)))))) (q (q (q (q (q (w 0xaf41ab485f8382 0x1c1c0fa42bd8586 0x13040f648618a46 0xd54155884883db) (w 0xcfc1aa44c186b2 0x10c101431f863e 0x11d2431c2071093 0xb9c2204865808a)) (q (w 0x18c1a54441887a 0x178c077859c90cf 0xb3c36248698c56 0x17b404685da8d8b) (w 0xeec1f2486b8c3e 0x21be03187a090db 0x15ca396c0ab0e59 0x5b409d48718dea))) (q (q (w 0x18b6316813a90e7 0x1b8e239833d0dc5 0x19c43ac0a901b5 0x16062c0849e90ef) (w 0x203243cc7e30559 0x108243dc209008e 0xff420e487d87fa 0x22060f3824690ff)) (q (w 0x220e0ae81570339 0x5da442c26f09fd 0x10f20bbc1a302de 0x221e0b784498892) (w 0x1d9e0b687670495 0x1922440c1e11101 0x177a444c3070616 0x16ea2efc3a90756)))) (q (q (q (w 0x20a22ddc66306e2 0xc2c2124829812a 0x27442c44258202 0x216605488589117) (w 0x177c2e983bb0cc9 0x177e3b7864a8ba7 0x200a3b7c0430491 0x19c06945458a8a)) (q (w 0x5cc41d488d8152 0x15ee23c857a9077 0xa7e14f840f0f89 0x174c3a5440f881a) (w 0xc3c18882a28e97 0x1f1618283e6861f 0xe72447c00f0105 0xb0c21640a7814e))) (q (q (w 0x1ab2255c4ab02ca 0x1072161c2c30576 0x10b40a4442b8856 0x15520a4c13502de) (w 0x129c103455586ce 0xd841b385bc840f 0x17141b1866e9123 0xdc42dc45c59122)) (q (w 0x1cc43d45b98ca2 0x17142dc865690f7 0x16dc1b1863a8b8b 0x37e06f87f68caf) (w 0x1fde1d1839d0e95 0x17a2284c5090a6d 0x14de36d859b020a 0x1b6e12a80fd0e09))))) (q (q (q (q (w 0x7b21bbc3770ee5 0x14dc43441ed8686 0x16e644885b88a6f 0xa620f2c74703c9) (w 0x139c0174295852a 0x125c23940018002 0xc1c2d5402f867a 0x88c09d42998c9e)) (q (w 0x12c3b844e78452 0x1dce04e880c8e8f 0x21a603981d10411 0x10b2448c0f70b9d) (w 0x20323f1c41d0fc6 0x1b4a3bac0730eea 0x224e2d386d38062 0x10f244ac06d01a9))) (q (q (w 0xc2431f417582ea 0xc436e43098b46 0x225e12d87fa8dbb 0x226621e84410895) (w 0x108244dc67b0275 0x200c328442190f2 0x133c33646518cb2 0x162c38184b490f3)) (q (w 0xdce1e783728e07 0x19fa273c40d09cd 0x4ec33d867708f6 0x1036206813a8cef) (w 0x1a3a0e1c1c30275 0x136a33fc69308f6 0x9b40e1405780ae 0x1de244ec24d0496)))) (q (q (q (w 0x227e1aa83590576 0x932450c3671005 0x1dc10248a38082 0x229e0a38202914b) (w 0x15ee1ca857b0969 0x5cc454c1b51079 0x1e603c88549157 0x1032456c1c103ed)) (q (w 0x16da440c8811106 0x16fc09d48af88a2 0x22ce321813a9163 0xd8c401872307c5) (w 0xdc41f043e380ba 0x199e333813a916b 0x7e2193c3271095 0x23406f484b80c6))) (q (q (w 0x22de031871c81bf 0xa0a224c1710891 0x81245cc21301d2 0x219245dc1d110ca) (w 0x741eb48658086 0x11b245ec0c1017a 0xec4381446d862e 0x73c23a470384be)) (q (w 0x230602587be917f 0xe5a09cc1390f01 0x15ac2224781901e 0x230e1d98530901f) (w 0x13fa1eac22107a9 0x5cc21e8899032e 0xedc1d98534832f 0x22660a388628767)))))))) (q (q (q (q (q (q (q (w 0x231632a84510c75 0x1eea463c84910a9 0xedc46147bb86da 0x23260e382489187) (w 0x51c3f18165118d 0x2409f48c78dd6 0x85c10784dc8013 0x81c2538848841f)) (q (w 0x93c27f4207828e 0x129e01880d6842f 0x204226ec87108d5 0x10aa408c1470416) (w 0x15a2215c3fd0286 0x1cec2bd44f989f2 0x8c0d045698b1e 0x4ce46181328af7))) (q (q (w 0x14ba02fc05f09a5 0x4c19b8003056e 0xf941f384b505c2 0x2c405780cd0196) (w 0x13ac27086f50b1a 0xeec120851d0a2e 0x2f2009c25b011a 0x1d7404040af8326)) (q (w 0xeac40a4193810a 0xcc6198848285c3 0x1daa19bc4fd09ad 0x1daa241c5230a2e) (w 0x11ba275c56109c6 0x15e4097846b0662 0x26c2b443318aca 0xff4210452f8752)))) (q (q (q (w 0x26c386852e8af3 0x8c0b487408a5f 0x1d7600780868e1b 0x218a3fac1d10fe9) (w 0x114c34041418282 0x8542e544538daa 0x1a541d486628d03 0x9340c5827a8dab)) (q (w 0x6842fc48718492 0x694011813d1187 0x23360d582869197 0x1ee43e048cf8422) (w 0xc0c2a547b980c6 0x1982153c2a706be 0x113432448d1889a 0xc142d348d388aa))) (q (q (w 0x1e4a444c8890b3e 0xc1c31e4793811e 0x23561f283e90752 0x5b40cfc1b3033d) (w 0x1d7c30785b291af 0x1d7c31985b48b67 0x15741d587908c1f 0x9bc13586668abb)) (q (w 0x1d7e1d587928c67 0x16823c8c7150afd 0x1a4a2d0c5ab0752 0x19822d5c5db04be) (w 0x14d23c9c5db011e 0xed626d83b9076a 0x126a1dcc14510c5 0x61246cc40b080e))))) (q (q (q (q (w 0x61625884b505be 0xb7e2fd83fd0bf9 0x1662258c01d017d 0x17722fdc0fd020a) (w 0x85432646818d02 0x85444d48db8c0a 0xc5c237460b8c16 0x18e436148dd8382)) (q (w 0x2fa361c5f50ce6 0x173a13cc279032a 0x62409d48df81ca 0x39407785988313) (w 0x2384421859a91c3 0x238607287a69087 0x1572070c0e10ba9 0x40c318455d81ca))) (q (q (w 0x3ac2da48e38b86 0x40c2d748e581e2 0x3942d648e781e2 0x3dc2e448e981d6) (w 0x4ea474c8e90b5e 0xdc432648eb8cea 0x197409d48ed8b6e 0x16a41b885968cbb)) (q (w 0xf941f388ed060e 0x20840c787d28b53 0x171c1b88694831f 0x17441dd864e86e3) (w 0xf941d482988d2b 0xeec2ed429987d2 0xea41b848ef8d26 0x176a14cc2990b52)))) (q (q (q (w 0xa421b8c5c301ee 0x1a92090c1210376 0x2352478c8030e2a 0xa642d086650b76) (w 0x9d409042998b52 0x1686150838e8243 0xd541ac82bb071d 0x16a6034879a871f)) (q (w 0x5160a281610839 0x16ee2e183630ca9 0x13e2332c0ab1019 0x39400944098812) (w 0x13e61fe84708027 0x1d7a374c1190dd1 0x19fc3c1475f81ca 0x1e6e2e186910caa))) (q (q (w 0x9023a3c7470409 0x5f411f48d589c6 0x1f8e0a387e282fb 0x185e30b83610c35) (w 0x191434184570c91 0x168c07085e88c8b 0xea41f240e19086 0x23ce04682409087)) (q (w 0x114431f48f584b6 0x225e1d8889691ef 0x199a47cc169047d 0x194e329889b06c2) (w 0x1a4432a83610cd9 0x185e30b862091f7 0x1dba47ec0ef0f11 0x9d409d476f8082)))))) (q (q (q (q (q (w 0x22960e888a491ff 0x17e2345c44d0d15 0x240e32289019132 0xe3a482c4510d21) (w 0x74403b84750682 0x1602483c32b0f7a 0x2f423c88e90fee 0x114020803b10ca)) (q (w 0x241c43d82090b8a 0x82c26784c903a2 0x634144822b051a 0x674273816f052e) (w 0x19143f1828b028e 0xee48182290bf2 0xec0c6c68b0d21 0x1f8c0ce84e702de))) (q (q (w 0xa2c2fc8645028e 0x19a401dc9030452 0x1134335422b899e 0x8ac0a3819d02de) (w 0x8a401d866d0cce 0x17e448182230516 0x239c2f1403b899e 0x4042ce422391ca)) (q (w 0xa36084880c8457 0x822226c0310f65 0xc409444e78096 0x19a60e682488ccf) (w 0x202115c22b0b69 0x2312345c04f0236 0x1ece1ad836106aa 0x2f23f1c8df0bc5)))) (q (q (q (w 0x73412648df8236 0x1aac23048e982e6 0x11862b0855b0a56 0xfa4231845f0a4d) (w 0x3c42e4446188c2 0x1792293c7e301fa 0xe723f1c62501e2 0x9c433449038796)) (q (w 0x241e08388948cd3 0x17e210fc21f1199 0x11ec37748cd91d2 0xaec15f80868ddf) (w 0x1bbe12d86ee810f 0x2426023804908ed 0x242e08281030b2d 0x1672486c55f07ad))) (q (q (w 0x17ee2fd85cf01f6 0x147414185890481 0x3a42db45898a52 0x68c0ae8872921f) (w 0xcac23b48738342 0x2ac400491183a2 0x244e19487649003 0x165a2c1c5830ed5)) (q (w 0xd9c2db491581f2 0x3d407f8598922f 0x1ffe03a87fe9233 0x170a48ac9150b59) (w 0x1b5a48dc5a701fe 0x11ec3a746d7865a 0x217434b447b84be 0x217609e885e8d2f))))) (q (q (q (q (w 0x180a48ac9191229 0x6fc47c460f8c1e 0x234c228868891f3 0x246604d83948d13) (w 0x18ba3f1c7e30c7d 0x17ae2f5866b01e2 0xf6a42bc8570c51 0x1f941fe82ef0abe)) (q (w 0x22e402c869c87b7 0xa6c14e83d69173 0x16f407f85a287af 0x1154317490b9216) (w 0x234432f462f8c4a 0xff4177890c8cbf 0x14443e848d18fca 0x115434647d1860e))) (q (q (w 0x1a24323490d8c9e 0xc4c272464791a6 0x110c2af81e50876 0xe8c32287e507fa) (w 0x139631282570877 0x10ec22882570c61 0x191221dc64709ca 0x133c21d44e591a2)) (q (w 0x18f221dc64709ca 0x10ec272c66108a2 0x2344208825c8877 0x191c3f2841b07b6) (w 0x14ba208c6450876 0x1144327441b8a32 0x1046208843b8d26 0x1982297c4510d25)))) (q (q (q (w 0x167a2afc63d060a 0x234631285e501da 0x18ac2ea80e30bd1 0x1ae41aa45278a4e) (w 0x18fc22a866a8d73 0x1c4638880ca8cd7 0x20a39fc73f0bf1 0x1f9248ec04f00d6)) (q (w 0x122c1ec44bd897a 0x1f963f283fd05de 0x19123fec29b0ff9 0x10462088647097a) (w 0x8ae485822b0c55 0x19b225ec6d10c61 0x16cc14346d191ee 0xc1618288e291ef))) (q (q (w 0xf6e32383db0c89 0x162e2e8858b0bc9 0x247e30a84510c3d 0x85c14144118822) (w 0x202c05987e8842f 0x2ce323817307b6 0xf6e17782e50e69 0xabe19d833f055d)) (q (w 0x2ce2fc80b30821 0x2ca19dc3db0bf1 0x131c3f243db898e 0x3f433647358166) (w 0xcec1ec47e58bb6 0x191c39a8411055e 0x202a157c3db0ffa 0xabc20880b304e2))))))) (q (q (q (q (q (q (w 0x35433380da8167 0xcee2ef864c855f 0xf6644b851f0a41 0xf6e120851f0ff5) (w 0x104617d82f30d75 0x155c06682f707cd 0xe5c2a986fb09ea 0x6fc3aa44118822)) (q (w 0x51c42a82090416 0x1f7c244813a8a3f 0x199e38a834e8bbf 0x18ec302886f0bc9) (w 0x1c5637f88148d77 0x1cd6277873b0729 0x193c31e83170b15 0xa4067458b8c76))) (q (q (w 0x1f7e22685f88eab 0xfa206cc07501b1 0x82c48047fd8dee 0x5bc14b480b8506) (w 0x20560d9819d0842 0x502437c08d0199 0x1144325489782ba 0xb0401c464b8d1e)) (q (w 0x2ec01c42c18106 0x2ee36985f88073 0x352347c1730ed1 0x137c42549218222) (w 0x200c314484b89e2 0x228e0e688a29247 0x2496056804505a5 0x17e2493c70f0699)))) (q (q (q (w 0xc5c1cc4929833a 0x160e2c1846c9257 0x187a496c1730bf1 0x1d042fc492f8382) (w 0x24ce0a385f89263 0x183a49ac1a30bf1 0xc5c1ca45b38b66 0xa8c1e188008c1f)) (q (w 0x186c29985d48787 0x3a445c461b8c56 0x85e0b982169003 0x5aa45cc8db0c49) (w 0x6416c82cd0a12 0x90448c839902f6 0x15cc271853d048a 0x5ae04d846f0aea))) (q (q (w 0x5ee32383fd0c89 0x67a166c3b10ad1 0x3a43ca419f82de 0x142607185d085b3) (w 0x12c210bc2170bf1 0x1aa40664569879e 0x5b413184fe8ae7 0xc2e18583e684c7)) (q (w 0x109a354c3ab072d 0x1d64436415382a6 0x9b4134813a884f 0xd741af85348eb3) (w 0x24661b183e88f2b 0xd8c1f487231005 0x1aa604a86a89007 0x14ca176c2ed017d))))) (q (q (q (q (w 0x51c322493781c6 0x220c0c888ea9273 0xea49dc1e7033a 0x8b4475403b899a) (w 0x24e43f9493d844a 0x164249fc0731273 0x8c3b780cf049e 0x82c02a867510e6)) (q (w 0x170c49f85ed01d2 0x24e410082290c62 0x24e2114c93d11d6 0x8a611481e70ede) (w 0x91a2c8c69d0505 0x7fc114816d1276 0x24e20ffc9390402 0xffc3cb42299146))) (q (q (w 0x5cc3f88147008a 0x7fc0cd884887ff 0x514229469d9272 0x19d40d082030386) (w 0x7fc1ff829702da 0x8a434e81731272 0x5140a38452828b 0x1e020a2c22902e6)) (q (w 0xec42ec41c384ae 0xe0c1fb41ff8d1a 0x198404d861e8407 0x114e472862a8453) (w 0x23d22ecc81d0bf1 0x70406f868d8e02 0x1a7638788ac81bf 0x1c3e1b3805d069a)))) (q (q (q (w 0x1e06456870b0735 0x223a3cbc2fd0699 0x27c12548498236 0x100441d409f84e2) (w 0x9c60b981b7107a 0x20404282c50ef1 0x1de605180bc858b 0x16f42f480e908a5)) (q (w 0x5142ff42238446 0x17fe491862688a7 0xa12313c5bb0cd9 0x19b2439c6310b56) (w 0x1982184c8890612 0x1d4c09d488f8a8a 0xffc2fc48e582ae 0x248e38f85f887ff))) (q (q (w 0xd3249cc1470841 0x1e9a49dc36300ba 0x6e42fc468d8d1a 0x22ec47282088f4f) (w 0x1e140c581cf10ca 0x1fe645f80490ff2 0x804432c9230c89 0x243c2f24201839e)) (q (w 0x8141ff88a29177 0x1c220e7c1cf0402 0x11e431d80e906ce 0x1cc3fc80770bca) (w 0x93c01d86250c86 0x8bc2db864d0ede 0x228c0c588b3045a 0x1fc4105876f03ce)))))) (q (q (q (q (q (w 0x17e20e7c1cf0eae 0xd841f242018d82 0xffe3b780da845b 0x49c0de82350521) (w 0x89611285a8837b 0x15a2146c09d0519 0x3bc3e841238246 0x141e09685068ad3)) (q (w 0x1c3a0a9c40702a5 0x2842ca44078432 0x9bc135840c8143 0x17863b185e08b53) (w 0x1b8231dc6f70459 0x6942bd46e18e16 0x1c2604a85d48af7 0x332387c08f0821))) (q (q (w 0x3022a6c3950a9a 0x58441e427984f2 0x235c2fc4757906a 0x18f404d86148ec7) (w 0x74c23b45e58bca 0x17842f747d18656 0x18c410a86908bc3 0xd0424b47f18c1a)) (q (w 0x1fe610a839a8683 0x1a2a41ac2571001 0xea432748a380d6 0x173412f8622917f) (w 0x22fc31e45cd8e86 0x1af612b86bc8e87 0x11bc45fc1bf0e3d 0x235e23383f90802)))) (q (q (q (w 0xf82472c4c90d25 0x168a182c3e5060a 0x17ec2ea862b01f2 0x168e1c0835481f3) (w 0xf941f483030765 0x5c0bc85068607 0x60200bc241047e 0x1bfc3b54181856e)) (q (w 0x17ee0e083d88767 0x17e237fc3170aa9 0x1cd4065490f905a 0x174412a86248e6b) (w 0x20c0228344927f 0x38c2ed434580a6 0xec2e749418bda 0x172e10c82210b96))) (q (q (w 0x193245dc8bb0c49 0xbd435b4943920a 0x155c2788713069a 0x6041f246b78d32) (w 0x155c142828307ce 0x13bc34c84e90a46 0x172c2d6418184aa 0x25161fe89088b97)) (q (w 0xc7419e83390f7d 0xce607a85d4863b 0x1132121c7cd0485 0xc42fc433d80ce) (w 0x169c07685ec8bab 0xb0c15147bf8c62 0xf143ed42c3905e 0xb642e147cd8646))))) (q (q (q (q (w 0x1a923edc5ed0452 0x1f3a4a3c39b0d36 0x11442e845b98b72 0x229425487bc8f9f) (w 0x229628b823e8953 0x20b23e7c7cf0bb5 0x17e2426c81d109a 0x11542e849498ece)) (q (w 0xcf619e85f89297 0x253619681cb08ed 0x11c41ce84b903c9 0x796484832d0642) (w 0x12e606e80d50a4d 0x21c24a7c2f307cd 0x119425947538ea6 0x118c29644658502))) (q (q (w 0x129427c445d88ba 0xc408480d888c7 0x9ce13988fe894b 0x129a296c10d0ee5) (w 0x44c44a4117822e 0x2256085888a90e3 0x21ba47fc21903f1 0x1c7a437c8f50e02)) (q (w 0x1b442a48f583c2 0x1fce0a387f280db 0x22624a8c0a91099 0x55420f48998462) (w 0x644440415582c2 0x51c0ce88a7048e 0x107e01d872a848f 0x170a4a9c0950b9d)))) (q (q (q (w 0x255e2db895588a2 0x192a2d8c6d30b61 0xea40e146d390fa 0xe941d387268387) (w 0x16f42d888e690fb 0x192a2d8c0dd1216 0x106c32545bd90a6 0x170c02e860c8837)) (q (w 0x214c367888e90a7 0x1644ab488f8cda 0x11de23b864a91cf 0x226a242c4850c95) (w 0x2566413824b04de 0xf923f4c7e90c95 0x132c293495b8f66 0x1426284862492bb))) (q (q (w 0x1ca43e780e30e55 0x15043cb857e92bf 0x18c2b0855709ea 0x258602a88548f2f) (w 0x18c22d8c5b10b69 0x3a42cb47db8fb6 0x3b42d745978b36 0x902076c59701fe)) (q (w 0x13e207fc09b04ae 0x5a2cbc7af091e 0x166e0a881c1041a 0x33c17e82f70a95) (w 0x16c1b182fd8d6e 0xc1c28887548a97 0x144639b864a860f 0x16be19d86950b01))))))))) (q (q (q (q (q (q (q (q (w 0x192a0e5c1cb0c95 0x123c32544898912 0x1236246864a891f 0x192a239c4730c95) (w 0x11d4325447188e2 0xff61fe864a88eb 0x1252249c4670925 0x74c325449588ce)) (q (w 0xa5e233829683a7 0x192a192c3250c95 0xcac325432d865a 0x124623384908657) (w 0x192a0eac46703a9 0x119c20041d183a2 0xc86190864a8803 0x192a34ac7af0c95))) (q (q (w 0x1ab4325448b8916 0x1cde3e9864a8d5b 0x192a3aac7bd0c95 0x1c6432547af905e) (w 0x7b623381ec8e33 0x192a3dec8090c95 0xbc32546e38dc6 0x19fe233867e805f)) (q (w 0x192a33bc4670ced 0x1e2c32547d38fb2 0xc9e193864a8f17 0x192a0e4c1c90c95) (w 0x1b2432547d99042 0x10ae215864a8d93 0x192a16fc2df0c95 0x119c3cd418f831e)))) (q (q (q (w 0x13e627c864a8f37 0x192a404c9110c95 0x242432547f58fea 0x2ce059864a9043) (w 0x192a35cc6b90c95 0x1ffc32546978d2e 0xcee233833a8fff 0x192a36bc6d70c95)) (q (w 0x177c32547858f0a 0x205623388148bbf 0x192a138c46704e1 0x21fc325473d8e7a) (w 0x73e0e7864a905f 0x192a166c2cd0c95 0x1f443254487890e 0x21fe4a6864a8fa3))) (q (q (w 0x192a484c9450c95 0x206c32542c38586 0xc7618e864a9037 0x192a254c4a90c95) (w 0x118c32541e583ca 0x21a6434864a88c7 0x192a2bcc5790c95 0x165c325417b82f6)) (q (w 0x119e23385ae8b2f 0x187a2d7c1790509 0xe2c3ae464b897a 0x1d76228866c8717) (w 0x103445584011035 0x5cc054882704c6 0x2a413381971223 0xf72133c64702e6))))) (q (q (q (q (w 0x1dec1f7831f097e 0x19b218fc913016e 0x69414283090ffa 0x1e641ad877f033a) (w 0xc7c41d835906aa 0x37413384510e56 0x93c06d803110b2 0x2a4126804b09fe)) (q (w 0x27c3e743ef80ea 0x69439887430756 0xfd41ad819d0c7e 0x10041ac83550832) (w 0x189418f883b0c7a 0x216406e826707de 0x93402584ff049e 0xc7e32380750152))) (q (q (w 0xc7e18f81730c8d 0x1eb41aa807d0251 0x5b402681eb016a 0x1fa40e987bd0656) (w 0xc442c8267063e 0x136054807501b6 0x130203ec21508f5 0x148205ac0ab0652)) (q (w 0x37444541eb8e2a 0xc7e024835484cf 0x234c170865b0b35 0xd543ff83130652) (w 0xcac34a43ef8702 0x19e40c684550b36 0x8541f7867b11b6 0x14ac27186fb0506)))) (q (q (q (w 0xfbe1fd85610aae 0x11ee29187071159 0x342290c7230691 0x114430a463d8e3a) (w 0x168614d85a08cb7 0x68233dc6dd0bf1 0x1b760a181b70062 0xfda091c1230705)) (q (w 0x14e02980b9061e 0x80a05cc1e70471 0x3c12e801d006e 0xe0c0298082806f) (w 0xff40cb4053803a 0x8e624185328407 0x196238ac9530c51 0x1bd43b583e70e12))) (q (q (w 0x196629185290a2e 0x173c1f3809509d5 0x1964141861b0c52 0x85404a866289d7) (w 0x138c3b587150d02 0x13ac27983e70ac2 0x1f2c24e44eb83e6 0x240fa44f3842a)) (q (w 0xaec42d400983ee 0xaee26485b083eb 0x17fe2ff81030ca1 0x12bc1b183670d65) (w 0xd8e1e888c50576 0xc5c1c982f30c49 0x1b44081885707c2 0x150c2a0873b0aae)))))) (q (q (q (q (q (w 0x231415d83630bfe 0xf4426483a30796 0x189422888e286c7 0x175406943678206) (w 0xd9c315890b013a 0xaec06e836300aa 0x34e1e884c90446 0xf4406e888b0445)) (q (w 0xce2069c4c901a6 0x224431541038206 0x131c081c5b10206 0xc9a069c4c901a6) (w 0xaee2de88210086 0x193219cc1e303a9 0x1e341a4436388ce 0x153c37d87130aae))) (q (q (w 0xbe4290883086cf 0xc5c1b3839305e6 0xe521e8c3a905e7 0x176a1b3c31706ce) (w 0x1eda233c61f1052 0xecc17045218062 0x187c2ed860d0c96 0xece32b863e85c3)) (q (w 0x23a22a7c6d50cdd 0x131446382970152 0xab444080868b7b 0xfc2d48155055e) (w 0x20b40ce809f0086 0x108414b8173103a 0x17e426384c90152 0x23ac07e8460810f)))) (q (q (q (w 0x18cc329862d0c16 0x13fc41389590f9e 0x132426284c7013e 0x118444d409f8152) (w 0x18cc06e862d11d6 0x35c2e285b304d6 0x27c0cd887707fe 0x132426284c70152)) (q (w 0x17e42de80870286 0x13fc0cd83fe810f 0xf94368409f8152 0xa0a135c5290dea) (w 0x2a441342af842a 0xa3c05480d687ff 0x16f604f81a0851f 0x22c22ffc1111119))) (q (q (w 0x22242e9865d07c6 0x98441f80dd022a 0x16f406b866b04ca 0x17fc37480a9124a) (w 0x23140d088750286 0x21c14787610076 0xf8e14b8420851f 0xa7a2dec8ab0286)) (q (w 0x9842de813b081a 0x16f64888296853f 0x16f4210819b09fd 0xf8a147c28f053e) (w 0x1254256429f82e6 0x1e1c15684d1053a 0x3540b08155021a 0x209c4268043081a))))) (q (q (q (q (w 0xa5c0548881103a 0xa3c043819d0842 0xec44a54155853e 0x4ea0b0c90d03fe) (w 0x66c20781ff87fe 0x191a0aac1550286 0x2544317429f8ec2 0x584492865e87ff)) (q (w 0xa14292858f0ff6 0xffc40e818d121a 0x9a40f1829f034a 0x35c06e80db049e) (w 0x16e42df41618152 0x18b433b889b0276 0x6343478646831b 0x58413d8839020e))) (q (q (w 0x93c05480d701ba 0x191c04f86cc82c3 0x21c147815502c2 0x5cc34781fe810f) (w 0x17e40aa840f0c8e 0x17343bb8634813f 0x63631d82ae82c3 0x1e9208bc1170bf1)) (q (w 0xf0405341e386f6 0x19d42288642814f 0x8541b0846083ff 0x1a9404d856284f7) (w 0xa7e0788630851f 0x5860b085cd0c25 0xbaa1ffc8330695 0x7fc151440f859e)))) (q (q (q (w 0x12560ff86ae8547 0xe0a18dc1ff0635 0x7fc34a438383fe 0x4ee0ff813a8ac7) (w 0xe121e2c1ff0789 0x7fc1e9438583fe 0x16e60ff884487a7 0xc3a260c1ff0981)) (q (w 0x7fc44e430f83fe 0x16fe0ff889e8b7b 0x1d22193c1ff064d 0x7fc34b45cd83fe) (w 0xdce0ff83728ba7 0xb0212ec1ff04b9 0x7fc2ef42c183fe 0xf0e0ff83c28bbf))) (q (q (w 0x6222ffc1ff0eb1 0x7fc162418983fe 0xb0e0ff82c2858b 0x1f32139c1ff04e5) (w 0x7fc2cb460b83fe 0x2d60ff80b48b2f 0xda091c1ff0245 0x7fc029403783fe)) (q (w 0xaee0ff82ba80a7 0x23fa0ffc1ff06ed 0x119424e437780ba 0xf1405280c088cb) (w 0xe6c2cd87ec893b 0x1d5c09d461384ae 0x80c0b981c90892 0x114431b41c987fa))))))) (q (q (q (q (q (q (w 0xff43fa42038c72 0xf861d183e08893 0x129a30dc3fd118d 0x954479462b8212) (w 0xb3c18d839c8c5b 0xa1c2bd80ce859f 0x22fa18dc52b09ea 0xb4438c457b80aa)) (q (w 0x132c263842d0536 0x56e36986ad02b6 0xff422082d10fb1 0x158c19582ac885b) (w 0x1f2414d86338996 0x18d6263815b07fa 0xff431a82a10f91 0x131c15087188c6b))) (q (q (w 0xa862168635086e 0xa84263863302b5 0x131c14d871882b7 0xa862168635086e) (w 0x56a216c19b0bf1 0x264066415b8542 0x80c02b402b8056 0x26613488c880af)) (q (w 0x54a134c1450c3d 0x54e250849f08fa 0x4ea150c30f07ed 0x5cc3478767104e) (w 0x10de3cf80ca82e7 0x16d42ce80e70bc5 0x26c21b40e781da 0x414353830a81db)))) (q (q (q (w 0xe9c1d28480820b 0x3d4299430b8406 0x1e2c3d882c2886f 0xb0c3ea448187fa) (w 0xcac1aa42c38546 0x5d40a1813a8b6b 0xa6c0a441758292 0x1bd41d5895a8293)) (q (w 0x126c3e385850abe 0x3143e786d11286 0x59404080dd0976 0x108c0a4813b02ce) (w 0xfc23c8175105e 0x202423b84f90396 0xd6c410832b0fa2 0xb9426285b50b42))) (q (q (w 0x1104223873705d2 0x1204161815b0536 0x158a062c3fd0916 0x5261fe832b063a) (w 0x183434887f90c3d 0x118a0b2c6930c62 0x3140a485b50656 0xd7423f8184818b)) (q (w 0x155c1f38843056e 0xea427786990b1e 0x131434941678406 0x165c24684f882eb) (w 0xa6e1dd86ee830b 0x13c438982f51275 0xfa43cb8728856f 0x8c04581728587))))) (q (q (q (q (w 0x32a174c57f0f82 0x19b218ec1f70e36 0xeae1d183bf045a 0x21215ec2bd0fad) (w 0xdec08f891d02c6 0x5c427f4163809e 0x9c4019417184da 0x13b425b42718d1e)) (q (w 0x17b44a085ab019a 0xb8c20444238d26 0x17d421180b103ba 0x13bc2c784e90b56) (w 0x176c34987a302a2 0x33434c852310e6 0x108c0c1827d0bda 0x33434c852310e6))) (q (q (w 0x203a0a8c5ed04fa 0xb6c00a818709b2 0xe5c05884b70006 0x1bec274858f0196) (w 0xec429185250d32 0x131c33640b18406 0x18c432588008307 0x61c06f88e4830f)) (q (w 0x37e30f85db0bda 0x1324349801310f1 0x176c2f686730bea 0x2b4052861f0382) (w 0x1fc20c3c2030156 0x1f0449b86550b46 0x147428b84e10a46 0x61c31889410c5a)))) (q (q (q (w 0x10404580df0b86 0x176c05585ed0092 0x2b430f81c1014a 0x21e44af41878c1a) (w 0x7762ed85ed01ca 0xb6e32289090c8d 0x11c020871f030d 0x61e16d85f90c8a)) (q (w 0x19b410c80eb0b01 0xd6c1be81ff0d22 0xf0433641ff8746 0xb8e2f681dd01d6) (w 0xa8c0ff85d30c89 0x170c23a84790686 0x1d403580430bda 0x61c1ce877b064e))) (q (q (w 0x128c3564327865a 0x1026322864709f2 0x1022211c4cd0c61 0x155c2a0834d054a) (w 0xe8c42985bb07ca 0x19541968187073a 0xf72220c60d064e 0xab414e84c50142)) (q (w 0xa761ce877b0812 0xa72156c7df1111 0x1834193829d80ce 0xcb40c3866d0882) (w 0x15fc17b86488813 0x60421144638bda 0x19cc2fa85db10d6 0x80c336861f0746)))))) (q (q (q (q (q (w 0x8dc1cd86308303 0x3c04484778416 0xf14027811b0d26 0x1a6429181811206) (w 0x1dec1c2861f073a 0x11da0c0c32d030e 0x1a4c00780890a56 0xf14027811b0ac2)) (q (w 0x118c43583e71206 0x187c1d181810f82 0x195433685ed070a 0x61c3bd839d064e) (w 0xc1c3244181865a 0x17b403181810b4e 0xe8c33684410812 0x19541968187073a))) (q (q (w 0x606265860d064e 0x61c266829d11c5 0xc9c265866d065a 0x1c9214ec1810c1a) (w 0x3c42d38631001e 0x19b41c2804f01de 0xb8c1e283c10b86 0x37414e85ed03ba)) (q (w 0x61c1ce877b0302 0xd0423a4181865a 0xb8e4818692853b 0x5940c689030c95) (w 0x1584295860d0c62 0x7920b2c691045a 0x6060c0818d82f6 0x6060c0817b0fe9)))) (q (q (q (w 0x61c0c081d30bb1 0x6060c3832d05a6 0x3c432a854b0b85 0x147c32243278cda) (w 0x774325886b0683 0xe1601d86310c3e 0x7f449e88150c89 0x46c13c83c9058a)) (q (w 0xec021803f0302 0x12c0c38903038a 0x19140a3817683fb 0x24f41dc864482ef) (w 0x7f4019817711d6 0x17e40e28043070a 0x69421c819c82ef 0x191436d81470842))) (q (q (w 0xe841ce82d30746 0x176c3368309006a 0x241c06d8871021e 0xec31881770cca) (w 0x187c0258043030e 0xe8c262816482ef 0x138c00b41fd873a 0x1b6c22a85610356)) (q (w 0xc240fe88ef07ce 0x44c318864b0cda 0x192430f86731242 0x7f62ed80dd0b4e) (w 0xe7433683a30ad1 0xa443786930e72 0x176c0fe85ed10d6 0x3742d386490c3e))))) (q (q (q (q (w 0x69c0d5813283fb 0x95c37682a7060e 0x18c433680630052 0x47408f85ed0d26) (w 0x3740fe81071206 0x19cc2fa85a70326 0x1834324861f030e 0x1a342ed41338406)) (q (w 0x1a320fec0dd0236 0x1274153c5db03ba 0x6fc0fe8081001e 0x7f62f68043007e) (w 0xe8c162812702c9 0xe741c581dd0cda 0x16e448184c70ef6 0x17b403181fd0d26))) (q (q (w 0x6fc0c38133089a 0x187c0258043007e 0x75c09b83390c1a 0x17e40c081d503c2) (w 0x19b2093c65502ee 0x15f445a879b0e72 0xbd428987070dea 0x1a4410c840703ee)) (q (w 0x187c1ce83a3099a 0x4ce2e186550c92 0xf0433686270609 0x148c1d184370bb6) (w 0x144c383839d0dea 0x4cc318821303ee 0x6fc0c3860d10a6 0x19240c0861f0096)))) (q (q (q (w 0x4ce09385c30caa 0x1a4c313826b0735 0x6cc26284cb0456 0x220c0ce88eb0476) (w 0x108410583a30872 0x21540a383a1073a 0x18c432486890c8a 0x12c02181870076)) (q (w 0x4cc0e281270c3e 0x13043b841278bf2 0x4ca0b2c1870267 0x5de02581338086) (w 0x12c0218165024d 0x12c0c38132824f 0x59615385ec8267 0x77407880a70cd9))) (q (q (w 0x71606e80d50bda 0x61c025892d05a5 0x10f4455840083ab 0x23ac22581d50bf2) (w 0x1dec0e381810fde 0x71e0c3804b05a6 0x12b410588610505 0x105c26583dd067e)) (q (w 0x1f40ce8691027a 0xe8c0df85db109e 0x93c31886930c1a 0xc9c2f6407d8802) (w 0x2dc4408155058a 0x100403e80a702e2 0x1dec0b9882d032e 0x6042fc8631038a)))))))) (q (q (q (q (q (q (q (w 0x19240e68765007e 0x49c09981c705a6 0x24b40c380430096 0x49c0c3804b05a6) (w 0x17e425f882c80fb 0x12c169876500fa 0x1a2203ec127030e 0x19fc34840a78bb2)) (q (w 0x1640748780816f 0x37a0aac2130267 0x1ac2df40df90d6 0x17e441682d2838b) (w 0x61c12481870096 0x61c0538648838f 0x1f40f6839c814f 0x61c0e380a70096))) (q (q (w 0x29e093807d8302 0x161c39c84cb0f35 0x51c453820b0636 0x170c074865500b6) (w 0x1c7c022803b0c62 0x6040c385f90c8a 0x19120e3c0a70bda 0x1a405381d58e3e)) (q (w 0xde01b805283af 0x14e0e381d70bf1 0x65401b8813073d 0x47c1e080c1017e) (w 0x131c3494195809e 0xe720b2c165038f 0x5941e08195008a 0x59603e861f030e)))) (q (q (q (w 0x1a4a0cac4cb0d21 0x131c31887f10266 0x170c30684cf0996 0x18340e0806302ca) (w 0x60403e861f00a6 0x1b92029c6550bda 0x183416182b705ee 0x189c07586310076)) (q (w 0x17b432485c3064e 0x15fa099c66d0caa 0x83446580170e02 0xe6c12b87ed029e) (w 0x5e33984c50d26 0xe7420783230545 0x1c043164165878a 0x211c23541d791c2))) (q (q (w 0x148c3c0856d0416 0x10a426280170d26 0x3c40eb85db02ca 0x10841fc84cd0c62) (w 0x19b40c3835b11f6 0x60403e861f0382 0x234c322865500c6 0xb0a00bc13d0c8e)) (q (w 0x1adc07880cf05ee 0x1e441a641d780c6 0xb0c0f0c2f505ee 0x8cc47541f780c6) (w 0x7d404441fd846a 0x13c0b2811d001e 0x6740b781fd03ba 0x7dc07785a70372))))) (q (q (q (q (w 0x4f400b81d70c62 0x19542f68649030e 0x191402981330cda 0xe7200bc5f90c8e) (w 0xd3418982f507c2 0x3c430941d78696 0x133426286310d26 0x146429181d711f6)) (q (w 0x143c38385470dea 0x234c00b81fb0a26 0x61c33981c100c6 0x19542f6861f0c92) (w 0x60403e80530cda 0x18340348864802f 0x29c0298133002e 0xdf405b81fe802f))) (q (q (w 0x240c1e282ab06a6 0x1dc2e1860d01be 0xe743bd84c1038a 0x61c00b83290c8a) (w 0x5e2f6807d0302 0x15442980b50ca9 0x1a8a029c645002e 0x5fc1588153021a)) (q (w 0x1a4447b83c30506 0x1e0434984c5078e 0x191c0c385f501ba 0x15f400b864908ae) (w 0x1c1c29184370bb6 0x60403d8053115a 0x1f430f860d0426 0x1143c082e2814f)))) (q (q (q (w 0x29c25380d51236 0x1c1c29184370bb6 0x1ec1098053115a 0x1f430f8181030e) (w 0x29e30680170bf2 0x166a06fc47b0a65 0x23bc36d83e70d7e 0x18c433987f1098a)) (q (w 0xed20bfc5db0c1a 0xfa41f3809106be 0x19428b86f50ed6 0x14cc06f85230a52) (w 0x1954336830902fe 0x37408985db0c96 0x1cb429080a1016a 0x183405385c300ce))) (q (q (w 0x187c0c386730bea 0x234c322818100fa 0x80c31880170bf2 0x1cc09388648123) (w 0x1952050c01700fa 0x2d4336862703ae 0x151c32481870eda 0x14c45685130dea)) (q (w 0x170c10c807d0c3e 0x191404884cd0d22 0x2843068181002e 0x1e6c06983aa814f) (w 0x11403a839d0caa 0x1c1c37a857d014e 0x14c10c88ad0a26 0x187c0c081870b86)))))) (q (q (q (q (q (w 0x1334348860d00fa 0x14e00b80a10122 0x24402980671241 0x14e0c380170142) (w 0x176c336809505c1 0x35411e81070226 0x195418b80671242 0xf9a03ec0530cc2)) (q (w 0x18c436780fd055a 0x19b2048c5db1242 0x19c02980910b26 0x1aa2048c0670b2a) (w 0x15e430f819b0f86 0x1a0c323881b07fa 0x44c2ed866d08ae 0x192406a80db020e))) (q (q (w 0x1bec03380530cc2 0x1922050c5570bf2 0x19b4367839305f2 0x187c397878f020e) (w 0x28418b807d069e 0x2442ab85410df6 0x1f632a80530cc2 0xb2426d87950691)) (q (w 0x183c1c9809305f2 0x2842a086fb062e 0xc2436783e70aae 0x41c08985db0cda) (w 0x113432480d501ba 0x195403e80650bf2 0x14c33086730bea 0x196101860d00ce)))) (q (q (q (w 0xfbc06284c509d5 0xf9c36d86470c8a 0x176c33683090d9e 0x1d3425e80dd0226) (w 0x134226861f01aa 0x19c490863100a6 0x1962fc80650c1a 0x192c04a81bf11a9)) (q (w 0x51413481d50ac2 0x1b3c184803507ce 0x43c06d866d0bb6 0x2034438890701ba) (w 0x14c330892100ca 0x11c432406580ce 0x246033806500fb 0xec436781830d25))) (q (q (w 0x2742ed80530cc2 0x7ac0e3409380ca 0x2860e08661062e 0x242405081e30ca9) (w 0x187c02486450c8e 0x2742ed80530152 0x24c048860d00ca 0x23ec11b80848143)) (q (w 0xd9c16d40a786b6 0x22c3308347014e 0x2392053c6490cda 0xa6c34840d384b6) (w 0xd6c1c0869301f6 0x11341aa84c90b4e 0x29c32a82db0bf2 0x12401e80670222))))) (q (q (q (q (w 0x176c02980a90c3e 0x19b40498065013a 0x253c354403d8142 0x1dac28e853d0dea) (w 0x192c3f282db014f 0x19b4324803d0c62 0x24430680930142 0x2a404e861f0bb6)) (q (w 0x14c33080650116 0x1960a38868807b 0xc4c0fd81bf0e79 0x15e4429850b027a) (w 0x145430685c30caa 0x2462ab85410ac2 0x2462049c0750189 0x24632a85c30122))) (q (q (w 0x24406e81011125 0x191c0ad80930cda 0x19401e85c300a6 0x12241bb86908123) (w 0x72c2a484730a2a 0x195409e813b1276 0x1084018819f0dba 0x5ec18482f50126)) (q (w 0xf42e186490c8e 0xf7c04880650c1a 0x2860ad86468123 0x24602980910cda) (w 0x14cc34982cd0a49 0x744263864b012a 0x14c330814504d2 0x191207ec6310bb6)))) (q (q (q (w 0xdc41f240918122 0x2442fc41278d9e 0xea417986488123 0x198447184c90d26) (w 0x24e20a2c5bb0caa 0x154429856d11ae 0xc2448c88030aae 0x170c32285f90c56)) (q (w 0x51432a83df062e 0x14c3308091007a 0x19fc2aa4145813a 0x183426584c70d22) (w 0x274086880d02ff 0x198418b81450cda 0x170c048865500a6 0x10433d409d807a))) (q (q (w 0x7344324117822e 0x1514233888f00aa 0x19b431386cf06e2 0x195418b803d022e) (w 0x27402986610122 0xec094880c822f 0x189c233888f0152 0x198432a83170cda)) (q (w 0x170c2d380f300a6 0x812094c5db007a 0xec0e684c70ea6 0x191428f8034828b) (w 0x51430f864b012a 0xec039863101b6 0x169c07980530cc2 0x4a42ed803d0b86))))))) (q (q (q (q (q (q (w 0xd6048809d022e 0xd406dc31702fd 0x195404e81170252 0x198401e85c30122) (w 0x7cc06d403580a6 0x36c432860c81b7 0x4a401a8041008e 0x198432a809d022e)) (q (w 0x24401e85c300a6 0xe442838244806b 0x235c0d581a70596 0x15b41e6828705fe) (w 0x155c29584e30a72 0x19b418483e90ac2 0x192401d86310ce6 0x2762d385f904d2))) (q (q (w 0x131c2ed83d90d25 0x2741bc810d0d22 0x3741ad82a50dd6 0x82c25580230062) (w 0x1b7c406835506b2 0x11c025826910aa 0x234c43285f9037e 0x170c02986610c8a)) (q (w 0xd403a8091007a 0x84c04a8238813b 0x43431885db0c96 0x45e30f80dd0232) (w 0x1a4426385fb0d25 0x3542ed804906f2 0x14c33081171116 0x1d4048803d0b86)))) (q (q (q (w 0x183401a804d0c3e 0x192a08bc5f9013a 0x22c053c0a701a6 0x3542ed86cf06e2) (w 0xf402986611116 0x187c32480750122 0x2743068035009a 0x34e08b866d0bf2)) (q (w 0x176c3678095014d 0xe6a053c61f0cc2 0xcda08cc3a90df2 0xa1c4678009034e) (w 0x11f42b0852b0a2a 0x1a4435186b507d2 0x84c08c8693098a 0x129431885a70612))) (q (q (w 0x34c06e80a7112a 0x187c0e081170cda 0x192422b85f9009a 0x14c33086730bea) (w 0xd4048803d0b86 0x198201ac09d0c1a 0xdec1aa409d81b6 0x29e32a806b0656)) (q (w 0x34e157869b0afd 0x14c050c0a10c89 0x23ac0f48474822f 0x19540ab81390656) (w 0x15402d82050412 0x74401d80350bda 0x8a441a41298b86 0x1dc1a041398c3e))))) (q (q (q (q (w 0x17b4114803b0c62 0x51630f8053006a 0xaa434883650691 0x134c023872710a2) (w 0xeb41d7801504f2 0x13c08f82250746 0x1b64307892b00c2 0x151c29e86a50fb6)) (q (w 0x19cc2fa858909c2 0x17e428f8683095e 0x198401a85ed0452 0x187c12b8053022e) (w 0x1954101803b0c62 0x187c12b85f9028a 0x141a030c03b0c62 0x87410d85230b5e))) (q (q (w 0x170c34c8019086a 0x32c0768591051e 0xc5c030805500d2 0x45c33981450caa) (w 0x17b411482570bf2 0xec318861f006a 0x6622980530cc2 0x71a030c0a30cd1)) (q (w 0x1f405f40198032 0x3740348037009e 0x18c42f680e90b86 0xd401d80190f7e) (w 0x9741f6884880fb 0x1a402787bf00fa 0x17b400c80e90b86 0x6601d8631006a)))) (q (q (q (w 0x19fc30f856f08d9 0x219c34880a30a86 0x17b41ad83890246 0x13c00c860d006a) (w 0x198408b8317098e 0xfc401c407d80a6 0xfdc1a2830e8073 0x34044815d0072)) (q (w 0xe608f826d11d6 0x13c3b780370ef1 0x2642488039023e 0x131c02781170146) (w 0xfec15040378996 0x160c1ed86550746 0x187c11482570382 0x17b40298661006e))) (q (q (w 0x1a4c00c860d006a 0x47c26586910cfe 0x133c3188117098e 0xdec03e8654806f) (w 0x10cc1494037806e 0x24ac0138029004a 0x187c11488dd01a2 0x9e03186610bea)) (q (w 0x19fc13287f1093d 0x9c05184c70182 0x13d439d856f0afa 0x219c2a485430a82) (w 0x1a4416a83cf062e 0xdec1c483830caa 0x17b4029866106b6 0x45c00c860d006a)))))) (q (q (q (q (q (w 0xdc2d3811f009e 0xf3c17683f6804f 0x1b0401087788073 0x19fc3a785f9049e) (w 0x1a4431887f10f7e 0x45c01a84cb099e 0xe8c26386930032 0x13c01380391082)) (q (w 0x8608f80a3006e 0x1fc43df87810d25 0x133c26584c70c62 0x17b403180210c3e) (w 0x643068117006a 0xafc40c4021806e 0xe648e81630022 0x9c010865500d6))) (q (q (w 0x191a010c11f006e 0x2012013c8c1103a 0xd6c1b98807049e 0x4e42fc80a3004e) (w 0x36c32a40378d26 0x45c029809c80fb 0x842e180190c1a 0x1a4407480368133)) (q (w 0x132c31887f1098e 0x17b404c8655099e 0x643068053006a 0xde01085c3022e) (w 0x1a4c09c80a3004d 0x17e402984c707ea 0x8409286310b86 0x17b401b80190c1a)))) (q (q (q (w 0x70418e4027806a 0x1f201bc61f0452 0x183401085c3004e 0x14c33081170032) (w 0x8633f81948033 0x1a444a0867f0ea1 0x133c26586310fe2 0x198426386930762)) (q (w 0x7cc02980190bb6 0x82c3a34027806a 0x2c42fc839b0a3e 0x17b43c985f502a2) (w 0x18c42d580351282 0x198434983b10076 0x115403b85db00a6 0x64229861f0c92))) (q (q (w 0x1c0a03ec0270c1a 0x1f432a83170042 0x17b42ed86610d26 0x183401d863100a6) (w 0x131c01a8019004e 0x9e03185908043 0x20042c881290c19 0x17b43c9807b0442)) (q (w 0xd4010895f00a6 0x131c2d584cb0d22 0x1ee26786310032 0x894017871f05bd) (w 0x9a017c1d100d2 0x9e318860d0fe2 0xbc10580fd0295 0x9c0e880690d92))))) (q (q (q (q (w 0x16ac03d85c3014e 0x132c263863112be 0x643c98021099e 0x6601a85ed00a6) (w 0x8603481d110c9 0x1954313805b0ebd 0xe3a017c5c30cda 0x14fc18c832f0952)) (q (w 0x3341cb801500ae 0x15842ab84f50df6 0xd6c093875f0dfa 0xd1c19580770eaa) (w 0x17d42ed86cf005e 0x18c407880530cc2 0x19b401a85ed0076 0x5601085c30032))) (q (q (w 0x19143d7871f0bf9 0x1dc3aa84a9071e 0x8400c81d10656 0x128415a830a805f) (w 0x1a441108783080a 0xf9427886ab0ce6 0xb6434c85571086 0xf3426280f10caa)) (q (w 0x210c34980610c3e 0xb6434c85230aae 0x5401786550c4e 0x18c407880210b86) (w 0x17b402986610076 0x5600c866d006a 0x8633083a902e9 0x15dc222813102cd)))) (q (q (q (w 0xccc29884310ad6 0x131434987ab05ae 0xf943f3835f06ba 0x1cec2c785570042) (w 0x19cc3e084ef0d32 0x1954031866d0cc2 0x108a010c2030932 0x19b4029802101e2)) (q (w 0x17b400a860d0032 0x10c14e4021806a 0x9dc3458089008a 0x47402781bd001a) (w 0x210c472402f826e 0x3bc3e086990aae 0xe3420940578b4e 0x22f4020868b010a))) (q (q (w 0x72c0f8848d091e 0x15c017827311d6 0x15742ed811d009e 0x64336802111f6) (w 0x5430680530cc2 0x15e01a85ed0caa 0x64c1488041015d 0x15c09a812104ea)) (q (w 0x15742ed811d009e 0x64336802111f6 0x5430680530cc2 0x15e01a85ed0caa) (w 0xf9442181d90615 0xacc3558557093e 0xe1c3dc84f10d32 0x16e03187c10e2e)))))))))) (q (q (q (w 0x3c1a183d3092d 0x11c02482c108ea 0x6c06380bd0082 0x16c07785a70376) (w 0x8d411981fd04e6 0x19cc08e80570416 0x15742ed804f0d22 0x64336802111f6)) (q (w 0x5430680530cc2 0x15e01a85ed0caa 0x18c43f880f100b5 0x186348860d0ce6) (w 0x170c075821900b5 0x1a4447d806100ae 0x198433986550042 0x19b401a85ed00a6))) (q (w 0x8600a860d0032 0x210c0ec82b90615 0x155c24f84a107ca 0xc7427886990d56) (w 0x2bc0cb070e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23576488605834182997917702),(4,93702598165047054264844328),(9,2535548817783202240660741470543901),(10,100612965269530),(11,14698135664),(12,1843312),(16,117655395500058),(19,5030513005690957106148773049131034),(21,10551947481160811274251),(23,614076596945508035991717421170),(26,1302640),(27,4422025842051427950707680817176598),(28,557138307605500927637458174096),(29,1581239),(30,10671562864),(38,118210050777247),(41,1794160),(43,1349350269887736214376938461898709597021224982),(47,117570471175457090184601610),(50,1040432130981879922),(54,8523224525002308313241),(60,8523364137141049614495),(67,614088082847680094081622728819),(72,10671243376),(73,1058472920454783090),(79,8523359635189951357043),(80,15101280370),(89,121510666362994),(90,1040451924875534486),(91,1135043453391888496),(92,9150449855604658192552),(93,10738720913),(97,990895282853224588),(98,1058472920454709362),(105,299607786041985620508739362830),(108,118208238706830),(111,284745856257174233466464870422),(112,1008893188419747873),(115,864778000075456545),(124,1008911880117420065),(127,94905288935630121780789279),(129,1008911880117485601),(130,34155733486830477442940945),(140,309514329630138468605683499040),(151,194620672491619),(153,1008923974879608944),(157,12081004712),(159,1324114368224616454),(160,101167352111273),(164,9298276035065322070130),(168,41873886874213373051508871978371203086),(169,511804786755282129721090455014657052999714),(170,37783174906860529969782809),(173,1058472921126355058),(176,1135012671697158205),(178,1058466322378367130),(181,2332739577330310856690096788619295),(184,129205167038621),(185,1058448728514576526),(186,16711123056),(187,120410953113754),(189,1859698),(190,11585046203638290464813),(192,14697775216),(194,9150643533480057020530),(196,98967926169768),(198,16644792434),(199,1058472919582482546),(201,55616786528941771532173456),(203,1135036313881764015),(216,277328793864097631546246447120),(225,309514329630111447007919161370),(227,15100510320),(228,1058472918575865970),(229,12148170866),(231,102816619053134),(233,12550824050),(237,87971601817753),(240,217903744039531901117022855190),(241,1013428127752511641),(242,136354610241650),(245,37782326473739374294351901),(246,134705007009907),(251,391218372112324635200472743967),(254,869296444452053104),(256,12617998509),(257,67),(259,1121524415823536303),(263,123617129618052973334986786),(267,11806974655895244832800),(271,11806461178465904492561),(273,1008911880251703329),(276,981886980864598043),(277,1008911879848984609),(278,12987052816778924843040),(289,37783211921946417352228890),(291,69823841746828046554751146),(302,123709890822301),(305,106115422871725),(307,118208171581473),(312,71032435525044950306898035),(313,106115557032093),(317,36574175444400187866800160),(326,100615985537169),(327,27506087995559712257204246),(330,34458075595187426402336840),(331,15705333875),(332,871585959134110364018242494496),(333,309521584070576445756839034909),(335,864752707616120863),(337,14228750536),(343,11806461178467179749408),(349,124259512541298),(350,1040449724912812182),(352,4482848325663525781442146834940040),(354,66800678634040638034854036),(355,129204025663563),(359,71032509456158425735561370),(361,128657559011482),(372,708172733763010338040922243103),(373,14765744330),(382,240186967199484584104573526038),(385,8276094665860160089353458796740640),(388,15033565265),(389,2515308503280075556285756197109812),(391,123709286916241),(398,16926990841650492131721238),(399,118761685475478),(400,1017933926604423282),(402,14295916658),(405,14430134386),(406,14698569842),(408,8276139231400080858977336694308914),(410,10671595673),(411,10884029392041627942946),(413,1135043453391888462),(414,10671562897),(433,5111781285532056648456095901614112),(444,1121520016703504534),(449,123709622419609),(451,29319698112917294823981078),(473,1008923974476439630),(478,129207717552333),(482,121510733349021),(488,37783175050993312446734415),(489,139103053611165),(490,11806461196059701379097),(491,1135030266232520905),(497,1053969320760361075),(501,299616551934913576221182001177),(509,14430150809),(510,129208120270962),(511,240186967199498103152007438358),(513,3579064710499651502097),(518,124806650757288),(520,29319845736435318991872026),(525,1032479775902164654429017956383),(527,1499200),(528,127008761364646),(530,36574175471427282584936465),(531,309521583664748076135027572765),(533,9187537021625127215218),(534,11476983951),(541,2064508),(548,1058472920723415154),(558,37783101264017565484982304),(560,36574175444400737622622240),(562,63145956778113885530151118148204986424),(566,111829918476942290041921591),(568,134155586912370),(569,134155586650226),(570,134154512908402),(577,11843327642267988451354),(578,1139547609016713330),(579,1121520566325100658),(585,1117027411990839411),(586,119311441690777),(595,788217906391629969),(600,66498483964537087903039633),(604,8265006121922577219617),(606,864776897878794299),(608,8523382168583801094294),(618,13651153631026661179442),(619,14315123789751604543522),(620,1823994135250550790),(621,1842008533760032774),(622,1589834447854518322),(623,3449143),(624,3514655),(625,3547451),(626,1785946),(627,116010759012502),(633,36574286156377732552253472),(634,3547423),(635,56825896815999337094086801),(637,3187043),(638,3186983),(639,12617998506),(640,14647165200672710262850),(642,3350823),(644,864776895596863519),(646,2892087),(648,1062978720179241074),(650,3547447),(651,3383611),(652,3416379),(655,4685689757393953241241532473016346),(659,1008911880251736097),(661,3547457),(662,123707340349597),(663,16912449615),(666,15052993570294320398402),(667,1008911880251637793),(670,3514715),(678,27808651527870649867649038),(679,9298276029017134923869),(680,11437373169657520209951),(684,37783396492999085485949016),(687,119853277724753),(689,76171477279255118197964914),(691,4612208486017445355549),(694,3383667),(695,3416435),(696,3449203),(697,19647110820264355939172366),(700,1058472920387731570),(701,1040432130980995095),(703,10551929453568162258958),(705,287236849089221411937397956634),(709,856730677555863145197710762062),(711,3416445),(717,52174531574135881825911143057186021425),(722,1035907085978312785),(724,1139535512979595432),(728,1008911879848075288),(729,1116998272919207993),(734,6899906535768945041562),(738,1117015867252736089),(741,702645112874147868),(742,986399382491603098),(746,10671497359),(748,129205167079578),(751,1121520563573293170),(752,9150449851754554531870),(754,981886983951990811),(757,8634085138376321482785),(764,174),(765,37783396492986988307603485),(767,103916399558813),(773,120410819068061),(775,12765664863547799822362),(779,9150593984536695742522),(781,9150643533478245032050),(782,15436562490),(789,788217356501598353),(790,11584848044704326213661),(791,15705047104),(798,16624574865262352122691598),(802,230),(803,234),(813,12483174458),(819,1292580927314640918),(834,16644882552),(836,1917007),(837,6789108968389319205000),(839,1058448728514699406),(844,3383583),(846,12654984380961251581974),(847,118761685926041),(848,9150621011629736509529),(849,1117015863091658841),(850,10551947470165694996502),(853,3449209),(856,26599578134303431016497166),(858,36574286124865180886564896),(860,1017932277471658098),(861,529893348768457662137108791310),(862,37782916774043986778521632),(865,33853022344527157685223464),(866,1058469622188712090),(867,37782916796570231252451357),(869,87971601817742),(872,1835104),(873,1058472919313989746),(875,120960977199218),(876,10551947470165694996494),(877,29319845686888028321480733),(880,11843354666614263267366),(881,9298276030114432434290),(883,2629947),(888,968361891486441614),(889,3121473),(890,3514721),(891,2892097),(893,3383643),(895,36574286205931623916429337),(898,29319845686888028388589600),(899,3383607),(901,2629943),(902,1040432130980929551),(903,29319845736435318991872029),(904,16926990787607296603275286),(905,3449175),(912,990912325283471517),(916,1294366),(917,1572928),(918,120407261962393),(920,29319845722916825407553568),(921,120411020517526),(922,27808651527870649867649046),(925,3416411),(927,127558852591799),(928,1040432130981970062),(929,1135026959375114318),(930,19647110820264355939139598),(933,1135030266030686301),(935,37783211921949166198521888),(939,1040455770481967273),(941,9298275992726473170974),(942,15033172047),(944,1058448728581857422),(945,102815948218510),(948,96218677321870),(949,11585073225236054728730),(953,100616052662429),(954,101167351988383),(957,120410617782426),(958,3039579),(960,309519768837001462063827255318),(962,842273747041992818),(964,12987016787981636993041),(967,123707608785049),(971,106690950599804599530684447),(972,124807925784691),(974,29319698112917294823981070),(976,16926990841650492131688462),(979,12953460881),(980,127008090284233),(985,945838393240854617),(986,986376289995956366),(988,26296202859679909463449626),(989,12987052816778052313120),(991,864777999538323489),(992,10551929453568162258970),(994,12987016787981905813536),(999,1277980),(1001,1139534962686836850),(1006,120960977182803),(1007,87421443293329),(1008,1819510327235371014),(1009,1008911880251097121),(1011,29319845686869884500394006),(1012,102815746965618),(1013,7748434238013682426006),(1014,11806479192865622065184),(1016,1116998272918880313),(1017,1040434330542137494),(1019,9298167934925336166493),(1020,96718677800160054364004384),(1029,11806956639297712128032),(1032,1040432130981044275),(1034,69823362077433436214272115),(1035,1490998),(1039,309514329630138468605683433504),(1041,869290946491195534),(1042,123615100291544634567647238),(1043,102816485294234),(1045,29319808829436374502596625),(1051,309521584070535900715809177632),(1053,1058470171877269679),(1054,1040428282691272873),(1057,12987070831177367224352),(1060,65289410557456870878118033),(1061,10588822942266880737311),(1063,9298023808193931911324),(1065,819738702582046743),(1066,1040432681274695830),(1070,11437733490063571353655),(1071,11437499272096421175334),(1072,1445686270402904102),(1073,12349530278),(1078,12987070831177165439005),(1085,100616455323807),(1086,117269494288334069109948482),(1087,124259512262770),(1088,8375664084311025746090),(1089,101716571013289),(1090,139100771688618),(1091,1139539913509036205),(1093,118208238706845),(1098,118210453299357),(1099,100617193644201),(1100,1121523313090617497),(1104,103367622207080622914215958),(1105,7932928700348474990728),(1106,1860019635412680746),(1107,1040432681274720431),(1108,1040437628540108969),(1110,11437499272096421175318),(1111,10201473048),(1113,98967590600782),(1115,10588822941716789379103),(1116,1116998272918601785),(1117,864778000074915873),(1121,11812520078),(1122,1753174),(1123,1117019716348993711),(1125,3288653839),(1126,129205167120538),(1128,864777999538044961),(1129,107),(1132,206716307021912),(1135,56825306493165181198278796),(1139,83566574952471),(1142,1116976276981882958),(1143,1134992875521319005),(1144,284753715345052498618726211606),(1146,8523229028602338467990),(1148,1414228700761129019),(1149,1117015867252408409),(1150,12987016787981636984849),(1152,15503655095),(1154,16643981391),(1156,129208119681138),(1159,129205234262170),(1162,702645114417717281),(1163,684613669787197518),(1166,7969961801733878521992),(1167,1523770),(1169,127005875388566),(1171,1400667868462891030),(1172,11812552870),(1174,15772115115),(1175,837732760126152755),(1176,127005875323022),(1177,15503646887),(1178,11409866894),(1182,833266547921461360),(1183,864776895597092923),(1185,2031736),(1187,309512515282083774287235506198),(1188,102815948292238),(1194,10201194520),(1195,1245208),(1198,1121501870935998497),(1199,105563720744993),(1200,1040432681274695703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x74c0ef82410c3d 0xae423a830b037e 0x127c25083e908f2 0x1a6428c86ab0aae) (w 0xcac33984ef09e2 0x19b41d486910042 0x16e02986610032 0x14ec01580250619)) (q (w 0xe9443e850100be 0x1eec32440618406 0x19cc2fa83e900c2 0x11c2030c2d50cc2) (w 0x1aac24f847902f6 0x16c06680610ab6 0xcac02a8355092a 0x1a4402b80590b86))) (q (q (w 0x14c33080190cda 0x183401a85ed0ce6 0x192202bc021002a 0xd42f686610822) (w 0x16e02980190cda 0x15c34984c90fe1 0x14c330805b0752 0x15e00a80190cda)) (q (w 0x7402980b30185 0xd5424a80ef0b4e 0x170c010832b00d6 0x17b407285db01d6) (w 0x37400c866d006a 0x7f4017405b80ae 0x176c02d827504e6 0x39431885c30b4e)))) (q (q (q (w 0x15c07880eb01de 0x6433680350bda 0xd6c34f86a2805f 0x841958019005e) (w 0x1cec16b8396805f 0x1cd43f384ef052a 0xdac1b783a90196 0x12142e1869301d6)) (q (w 0xd5402a804300d6 0x17b4330867306b6 0xd1c00c866d006a 0xbc02980210656) (w 0x155c421817480af 0x3ac02c80cb0d32 0x170c1c0869e80b7 0xcac017805700b6))) (q (q (w 0x198400a860d0042 0x19b401a85ed00a6 0x80c26c40158032 0xbe10184da8043) (w 0x209202bc2030a69 0x80c009405b8406 0x17e101805e8027 0xc0a000c2030001)) (q (w 0x80c43e40618406 0x19140e4864680d3 0x1f602685f880f7 0x21a044c0e50e1d) (w 0x199c3e0404d809a 0x1fc18f408780c6 0x2663b085f880ff 0x27602b8505027d))))) (q (q (q (q (w 0xda053c4830509 0x1b4201bc21300b2 0xcc418981c306f2 0xac17d802f0732) (w 0x33400181c108ae 0x5e432480cb00aa 0x15c429e86610bea 0x1f0446282af0a36)) (q (w 0x83413e81f30fe2 0x138428b85230506 0x187c053876b0a3a 0x9402f40038452) (w 0x83400184d70362 0x33406582830422 0x147428b84e10a46 0x17d4339876b014e))) (q (q (w 0x16da001c2290c3e 0x167a017c64d0432 0x11442d340af8062 0x2ce08080b18b3e) (w 0x2cc06e80310d95 0x3ac39480f70f9e 0xcd44ab40318bf2 0x3bc05840b38062)) (q (w 0x1f3a059c0b30e52 0x2c605980b101f6 0xf7c018833d0b61 0xa7c2f640b38162) (w 0x11c27b813a817f 0xcec35a40478396 0x86418484510162 0xc431583628197)))) (q (q (q (w 0x1264228863f0196 0x1d405a40cb8432 0xcec22880b680eb 0x2de497860c816b) (w 0x95c04d84110c49 0x36e02c831c81a3 0x13941d4852f0e85 0x36e10c80da81db)) (q (w 0x36a077c8f510a9 0x1b9c15740db8382 0x17c03440f78ed6 0x1bd401587bb00bf) (w 0xea42fb867d09c2 0xc601889568057 0xc4034c4cf0da1 0x3411a88a28063))) (q (q (w 0x1fc16040fd8062 0x4ec00d80c311be 0xa44119806b009e 0x9cc07e80dd0062) (w 0x1b4200dc7a701fa 0x6c3e784cf01ca 0x1ac0c9401b8e52 0x3740288233026e)) (q (w 0x133c00d80e10062 0x1fe035803080a3 0x6d40ac80330341 0xc406e81930102) (w 0xd52061c07f0036 0x4ec024801f092a 0x8d414480c1018e 0xc406e807f0186)))))) (q (q (q (q (q (w 0x144267801b01c2 0xafc1ab401f8bf2 0xf141bf807f0106 0x6c070803101ba) (w 0xf5a07ec01f099e 0x30c2fc41018992 0xc40808011046a 0x3f400f84cf0036)) (q (w 0x6640b786468023 0x8d42fc80510276 0x20c24a82f105de 0x440408289003e) (w 0xa2c01880dd00fe 0x37403f80110102 0xc4070804f0062 0x1f7a008c4cf0036))) (q (q (w 0x3ec057401b80de 0xf436887cf08a2 0x133c37885f9066a 0x4601880dd0022) (w 0x7e1ca877d09a9 0x173a018c04901a9 0xf648a859d01e6 0x6840d1815d0311)) (q (w 0x17e203fc5f900a3 0x6c07c4083836e 0x30e13380110206 0x4401ec03d12ad) (w 0x1bc01881e281e7 0x30c13380dd01e6 0x175406e80d88063 0x11443df40318062)))) (q (q (q (w 0x2fc336406f91a2 0x12c205fc01108a2 0xfec1aa82a30092 0x17aa061c06b009e) (w 0x4ec0c58455087e 0x3402480bd03ce 0x37448e8355010a 0x443f1804f00d6)) (q (w 0x44268400d8062 0xbbc172800d0702 0x9741e982a3003a 0xdfc424400d87f6) (w 0xdec05f87e2810b 0x374042800d0186 0x13c03580310022 0x14dc1bd8038801b))) (q (q (w 0xc400880dd001a 0x38c394400d80d6 0x344af40398f9e 0x62006c0310022) (w 0x88c45d808588a2 0x360088031001a 0x222a008c68f0bf1 0x140fd40318212)) (q (w 0x18c34c87070afe 0x2fe0e081fa817b 0x17e206cc2630bf1 0xbe404340f382da) (w 0x193418b809b051e 0xba42fc40878cc6 0x3f60b985f881f7 0x17e2080c1430bf1))))) (q (q (q (q (w 0x84281410981de 0x9fc2cd4117827e 0x2fe03180be823b 0x185430b83d10c45) (w 0x17b208fc8c50c32 0x178c2f785e108c2 0x18c04386208243 0x48e12b8582810f)) (q (w 0x13ba028c05110a9 0x1b2092c2570836 0x18c40b406d8462 0x1f14116864c824f) (w 0x4c619b80088253 0x19e209ac84b0afd 0x3bc028413791b2 0x1540118051828e))) (q (q (w 0x4fe02a851e8273 0x1eca0a2c03300a1 0x3fa038c07109ce 0x13bc28c89471022) (w 0x53409840ff8d4a 0x14a4289828710be 0xc7412982510056 0x18440e0821501ee)) (q (w 0x10441d485f70cfa 0x95c07b402b8136 0xac33886090263 0x4fc07f402b8136) (w 0x231207fc09b04ae 0x4fe02a8063018a 0x193a0a5c0ff0bf1 0x185432686050ff2)))) (q (q (q (w 0x1c4476414d8c4a 0x15407741578c9a 0x20ac03886a281df 0x51c48284510b4e) (w 0x169c47d882a80e3 0x1c42fc415d88a2 0x4e43ce407182ba 0x4e60a38157070e)) (q (w 0xd840b5857b07fd 0x231c46283f9062e 0x1c432685f90272 0x191c21783090136) (w 0x1dc02840718da2 0x1eec0a9857280a3 0x155c129820b0f66 0x147c42a84e70d56))) (q (q (w 0x1b6403b84f10d32 0x26c20a80510046 0x2582028c5f5028e 0x23ec09982fd127a) (w 0x1a4402888c5102a 0x17e4064814708a2 0x82c03b885480a3 0x51c326815708c2)) (q (w 0x5ac2bd88f080ef 0x1dc462831706c2 0x192446383f911a6 0x1b4402885f90c9a) (w 0x3fc297405180e2 0x14427240718bf2 0x6ac3614051923e 0xa4201857306da))))))) (q (q (q (q (q (q (w 0x46c3d480c28053 0x31c0f7849280ef 0xdd4223801d0986 0x169c08d8077092a) (w 0xe8c1d283a70052 0x94c12888c50822 0x1ee42e1824f097a 0x2dc01b80f70c8e)) (q (w 0x241404d860d0fe2 0x1054482802b08a2 0x414012805e803b 0x1dc2cf81af0ae6) (w 0xd6c1b687a907a6 0x16dc49f88c50c9e 0x9ec0988461063a 0x22e40e080db01ee))) (q (q (w 0x19042f9864d0c0a 0x247c04d801d0c92 0x7627286d100a2 0x193a012c4c700e1) (w 0x940a58029898e 0x71a012c01d123e 0x247c04d860d0262 0x2414228801d004a)) (q (w 0x181409880288057 0x247c04d802b0c9a 0x76272801d004a 0x7407880190cd9) (w 0x32422887e2804b 0x1192014c025003a 0x14ac2be858d0416 0x6fc2ba856d114e)))) (q (q (q (w 0x193c0b5846904ae 0x231c26383f90676 0x114446985f90c9a 0x3446283170cb6) (w 0x13940148025003a 0xcec091864e8057 0x196c04d8451098e 0x205c272800d118a)) (q (w 0x7401280290056 0x5ec463401d8e56 0x8a400a40258bf2 0x186c2fc4015803a) (w 0xae22880148053 0x1c441a8813d0da5 0x5ec09f80c50d72 0x1184462835b0c8e))) (q (q (w 0x18fc30288b904f6 0x32401585e50c9a 0x28400e8015004a 0x9ec4624015803a) (w 0x5600a872a804b 0x1f8a015c8c70bf1 0x74064815b0eba 0x540788647002a)) (q (w 0xedc1f340158e56 0xb3c2e6401d8602 0x14615583c5006f 0x17e22880530029) (w 0x2312038c20b10c5 0x1de326836102ae 0x51c03b807108c1 0xda03bc64d0c92))))) (q (q (q (q (w 0x174415e83cb014a 0x22b4316813d00aa 0x704383851710be 0x15bc3ee846e806f) (w 0x13f409780090a1e 0x24fc26b83cb09f6 0xabc0d481ad04a2 0x231401b8523050e)) (q (w 0x181445c81c104f6 0x17cc32685f900ee 0x105402f86490c82 0x134448f8015085e) (w 0xd8417e40378da2 0xa601b802880bf 0x2314093805f1209 0xff400a80290576))) (q (q (w 0x9202fc75d006e 0x192401486050576 0xff402f864d0c7e 0x1e02012c015006e) (w 0x1ac399402980c6 0x96012872a806f 0x544349870d0485 0x3242fc8451016a)) (q (w 0x12d202fc7cf011a 0xcec327880b0de6 0xf041df816100be 0x247c17580150746) (w 0x17e00a8025085e 0x22ca046c0850049 0x225c0d9874501de 0x6740118033034a)))) (q (q (q (w 0x51c21c80710e82 0x2342fc80c9118e 0x1e04297405f80be 0x239c1bd873280e3) (w 0x205c10a807100aa 0x12ca046c015004a 0x95c2c784f308b2 0x53419d864f0a4a)) (q (w 0x131c04686490c0a 0x17c4a18025123e 0x2de2638024811b 0x205c031821500e1) (w 0x22e4014864e80e3 0x247c05b80710c0a 0x17c4a1808d118a 0xff448483208053))) (q (q (w 0x131c196856280bf 0x9400a802900be 0x3c43ae40258e56 0xa601280c90fc6) (w 0xfdc188860b061d 0x22ea02fc3c10706 0x374037805f12aa 0x32407187cf01d2)) (q (w 0xa400a8025077a 0x4a434840158e56 0x543234025845a 0x15c1b480608053) (w 0x2fa00ec01d0f76 0x1c1c05e80210fc2 0xa140538523012e 0x14340fc40218382)))))) (q (q (q (q (q (w 0x17e0a285f880af 0x412014c0290c89 0x1ac3f54061835e 0xe5c16384b680d7) (w 0x1c6117814080df 0x45a046c9090739 0x157a05bc14f0256 0x7ea05ec3e91086)) (q (w 0x2de0e088ad016e 0xacc00582dd0139 0xd341f483e5062a 0x205a005c6b1026e) (w 0x53c005409d8076 0x137c3898557017e 0x1e8427886990d56 0x2e0e080630afe))) (q (q (w 0x428986f511f9 0x7ea000c097016e 0x160028007124e 0x1aac264833b0935) (w 0x1f041c384f108be 0x7dc2f986490002 0x105400580050192 0x64a180630382)) (q (w 0x27400083611285 0x7841f44001918a 0x180430b879700c6 0xec1ef80010c2a) (w 0x245c3264001918a 0x60008068800b 0x161c411851510b9 0xf7c35a849f0612)))) (q (q (q (w 0x2940bb806a800f 0x1ae3e7800b8652 0x132432785b70536 0x1644a1818d0002) (w 0x137202cc03b102e 0x762b2801d025e 0x16404bc45100a5 0x2e005802e80b3)) (q (w 0x2c00340b78f42 0xa6c3e780b70046 0x17e426480b50c9e 0xec40b81c10002) (w 0x1e02c8943031a 0x163c12c817d0965 0x1e84277820f0a32 0x16c1c3400b819e))) (q (q (w 0x74005802d05ee 0x11442fa86730d26 0x10544a18059000e 0x70426480b511a6) (w 0x1e0c6803b102e 0x193c476801300d5 0x70426486410be6 0x1c04b803b102e)) (q (w 0x1a448f818d0002 0x19242ac864e8003 0x250c26480ed0822 0x1e00084e50136) (w 0x1a7a005c361010d 0x193c476801f0626 0x132407684110c9a 0x1c1ad800b118a))))) (q (q (q (q (w 0x139404e809b0382 0x8a2003c91f0002 0x13d43e085e508a2 0x52446280250ac2) (w 0x1324064864701da 0x1a40008007013a 0x1e05086d08003 0x7aa000c4cd0001)) (q (w 0xa24345400b8762 0xe8c1ce80c1008a 0x13c007864f0ab2 0x16dc1b081650992) (w 0x114432685d1014a 0x2c407280eb002e 0x37406486d10c8e 0x1334000800d118a))) (q (q (w 0x11b43be860e801f 0x26c26480b501da 0x34462803b102e 0x247c26686d109ca) (w 0x3e2678001001e 0xa44371803f008d 0x1f3c2bc814304e6 0x17e40dc84cd0992)) (q (w 0x1b4432380e50162 0x400680dd02f6 0x632284cf001e 0x22bc029400f8e52) (w 0x32c4a140138e5a 0x2ac02980130b8a 0x132403a85f90e5a 0x4e32284cd001e)))) (q (q (q (w 0x1f3c32785fb0c99 0x247c01a889508a2 0x4c264872909ca 0x2f4297401d8002) (w 0x943a1854f06c2 0x139405a846c803f 0x47c00f85570ada 0x4c264801d118a)) (q (w 0x7e2009c6d1099a 0x1540338515005e 0x4a406a813d0ac2 0x2424462842108a2) (w 0x132407680930122 0x1914368817b031a 0x191c00984cd001e 0x1a8a009c03b102e))) (q (q (w 0x171a00ec8ed08a2 0x250c35a829b0432 0x133405a87cf003a 0x42c08884c9123e) (w 0x4c00781150612 0x172c212401f8da2 0x16642d685d70bba 0x86422c8426804b)) (q (w 0x1a1c35085c10d8e 0x113c2d2844f004a 0x96342861d006a 0x17409e802f00ad) (w 0x2314210829912ae 0xff4228809303ca 0x138c47c8472805b 0x110c2b084790a22)))))))) (q (q (q (q (q (q (q (w 0x96c363886d07d6 0x1a4c47786a30d22 0xff4016861f0b86 0x42c01283090f9e) (w 0x43948111022a 0x1334264801f0026 0x17e2000c6470da2 0x1da42fc401382de)) (q (w 0x9641e85f8803f 0x17e2016c8830bf1 0x1e42fc402f9076 0x11e44085f8808b) (w 0x17e2027c42b0bf1 0x20542fc4057894e 0x16e44385f880b3 0x17e2034c7570bf1))) (q (q (w 0x1fcc2fc406b832e 0x21e12385f880f3 0x17e2026c04d0bf1 0x1942fc409784e2) (w 0x1ee03d85f880cb 0x17e2036c06d0bf1 0x2bc2fc40a19152 0x2be44c85f88157)) (q (w 0x17e205bc2070bf1 0x1dc2fc407180e2 0x3600688c480ef 0x406e80bb0161) (w 0x133c04e86d1001e 0x3e087872c8003 0x1cb204ec1db01f1 0x117405340b18226)))) (q (q (q (w 0x40c2ea87b4814f 0x2ee06e872d0456 0x15fc05f88cb0fd9 0x145c27084df0a46) (w 0x1e0205ec51d0a36 0x154205fc21300ba 0x482060c2830e16 0x30e2f785e906c2)) (q (w 0x432280150e51 0x31e083888a818b 0xcda00ec01d0da1 0x87c1ea800904a6) (w 0x169c2e1852b0a2a 0x102c23e85610bea 0x250c35a83e908c2 0xc2406385b3003a))) (q (q (w 0x70420a81f30062 0x25407b40098da2 0x250c3e78255003b 0x1d439584e50012) (w 0x1914000891f018a 0x250c13d80348013 0x231439580c30da2 0x7cc3228001002a)) (q (w 0x43444540098012 0x250c2fd843a8063 0x247c01887cf09ca 0x19140628075098e) (w 0xf0439040318012 0x44c2db4095821a 0x22c02a805d01aa 0x24fc2e880f701be))))) (q (q (q (q (w 0x250c042805d842a 0x10ea061c8c5012a 0x250c0028837098e 0x214c34e88a0800b) (w 0x76c00284510b86 0x7cc086894309ca 0x12f400e85da800b 0x250c272805d08a2)) (q (w 0x8544a14005800a 0x247c39580c3000a 0x23140048001018a 0x1b9c14040058062) (w 0x230c0b481a5047e 0x2cc3684009926a 0x140628001003b 0x2d437f89568063))) (q (q (w 0x76c04a84e5098e 0x3d44ab405d9286 0x1f3a04ac7cf0162 0x131c05a843b0ace) (w 0x17404a84e5062e 0x314018891f0e56 0x1400680dd0002 0x61402587d2800b)) (q (w 0x16c21081010276 0x24c394400d87fa 0x19140028001002a 0x360028645001a) (w 0xff426881e502b5 0x143228001001a 0x1902006c4c5000b 0x8408e867308a2)))) (q (q (q (w 0x30411f8211025a 0x70421780f1017a 0x117401a401584ae 0x1f3c18483bb0db6) (w 0x2fc4ab8335001e 0x95c00a87290176 0x1b4421d891f0e56 0x191400684150002)) (q (w 0xe0401b400f918a 0x1cac394815512ae 0x403a843b123e 0x3c0068645000a) (w 0xc04d80a6801f 0x1cac39480ed01a2 0x427286d10876 0xe006891f085e))) (q (q (w 0x2c4ab83350f9d 0x4f4430400b817e 0x255c10980090506 0x472004c01b0baa) (w 0x158422e84e30ce6 0xc241f38119103e 0x10ec07682570012 0x70439584e50da2)) (q (w 0xc5c005843a8013 0x24462872b09ca 0x448f80030382 0x1caa001c00d085e) (w 0x3c439440098002 0x74005c0090da2 0x132c00780010006 0xc942434003800a)))))) (q (q (q (q (q (w 0x1af422e8180801b 0x4c1d185110886 0xcb443f813b011a 0xff4368843b04ae) (w 0x131448f872b009e 0x43228003000a 0x10ec09286a4801f 0x1cac007800709ca)) (q (w 0x4fc00284c50002 0x19140018729123e 0x1cc419a83b2800f 0x1dec1d183dd08ba) (w 0x1144484832d0dae 0x3e21d82570da2 0x4c16882e70a21 0x3400785df031e))) (q (q (w 0x247c39580930122 0xff42628001009e 0x1c0018645000a 0x2c003c0050996) (w 0x354033822a8017 0x4005890900ae 0x1c06e80030c8a 0x8aa001c0050996)) (q (w 0x162ea80dd013a 0x191a003c00109a1 0x116c36d40038006 0x95c1dd845d0d7a) (w 0x3600188168017 0x230c0c482271201 0x3e49980711262 0x4e14b80b70839)))) (q (q (q (w 0x5600080290e51 0x1e003801b898a 0x2dc05280510e7d 0x42402c813a803b) (w 0x3a010c93300be 0x8402a80cf0046 0x1f3c2918699003a 0x95c038800b1016)) (q (w 0x247c394814b09ca 0x52c27280530c8a 0x247c39486d10c8a 0x1c00680090876) (w 0x112427240078036 0x247c39486450296 0x1c00680090876 0x1da003c6470036))) (q (q (w 0x34004864508a2 0x182005c007006a 0x11407680ab0416 0x191403a8451001e) (w 0x342628009000e 0x1bdc3c4401b8016 0x95c1d980ab1016 0x114421d806d001e)) (q (w 0x131400d891f0c8a 0x340058009000e 0x1e3688007006a 0x202c29188a5123d) (w 0xb40b484c702c2 0x42408981bf0476 0x2404039887b1246 0x14b420f89330002))))) (q (q (q (q (w 0x1c00a800d0c8a 0x3e2003c0070996 0x24cc43d40098ee6 0x205c00a864501ba) (w 0x1912005c003000e 0x205c0008223015e 0x132c0058003000e 0x8c43ba400d8016)) (q (w 0x3c1468102801f 0x374000800901ba 0x342658003102e 0x984000c0070016) (w 0x1e49680008007 0x2004c0ad0001 0x28c000400b8152 0x3e1258000801b))) (q (q (w 0x200ac24d0001 0x9bc000401b81e6 0x861368000803b 0x2014c78f0001) (w 0x13fc00040318fd2 0xbe0178000806f 0x2022c9490001 0x804000404f8b7a)) (q (w 0x11e023800080a3 0x2029c7630001 0x1e140004055919a 0x176487800080b7) (w 0x202fc5d90001 0x4400040618bfe 0x19e10b80008023 0x2036c0d90001)))) (q (q (q (w 0x16a40004073839e 0x1de04c800080eb 0x2046c1cd0001 0x1ac0004091910a) (w 0x1e603c800080d7 0x2043c0870001 0x1f40004093904e 0x136026800080fb)) (q (w 0x204ac09f0001 0x3ec000409981fa 0x2760b880008137 0x204bc0970001) (w 0x7c09d400180f6 0x178a00fc093008a 0x13d414286030f82 0x3407040458a56))) (q (q (w 0x4ec113886280f7 0x27e038801b085a 0x7609d801d00a1 0x24a2028c21500cd) (w 0x191a033c15f02b2 0x1c32340a380be 0x20604080e6814b 0x284049806d0275)) (q (w 0xca053c0a50c8a 0x191400e80250106 0x7605280930132 0x18c31e808f0c51) (w 0x114435d406381a6 0xfcc16285b30153 0x205a055c6c5073a 0x2ac39488c500c6))))))) (q (q (q (q (q (w 0x10641ac84d10032 0x6443e78929027a 0x6fc05c813b013a 0x93c04c80231286) (w 0xfc049804b00ba 0x29c00e806b0086 0x6632280a3014a 0x6400ec0830049)) (q (w 0x29432280990066 0x244049813a8033 0x6600c864680c7 0x27428480850a4d) (w 0x1ac049840d0e52 0x8401c406380c6 0x3c049813b0c5e 0x6405380a500c6))) (q (q (w 0xfc02180808073 0x9401680670106 0x29c00c80dd0072 0x6605280a30c8a) (w 0x1d6c2e483b10e9d 0x178c2f085e70be2 0xe610a8134805b 0x4201fc0090031)) (q (w 0x4601280830066 0x250c39586e100a1 0xda012c13d102e 0x4401f802f00ea) (w 0x1032028c645014a 0x1caa001c06d0006 0x1a642918817055e 0x24d40118943019a)))) (q (q (q (w 0x104024835880c7 0xb404580630f32 0xbc32280110006 0x93c00c80a5001a) (w 0x1caa024c051007e 0x8c4a188170072 0x11442c54039918a 0x1dc0d280450aa6)) (q (w 0x9c031813d0072 0xc0168049118a 0xfc017808b049e 0x640528011001a) (w 0x29401b80510c8a 0x133c03d40118c8e 0x11c00182910f4e 0x1324050806d00d6))) (q (q (w 0x257a001c0dd0c8a 0x29400c8003001a 0xe00086470022 0xa5c003808d010d) (w 0x1e32280030056 0x1c1fe868900e5 0xe32280030056 0xcfc256820b0151)) (q (w 0x18402c83dd082e 0xcc035801d0276 0x1dec26081ed05a6 0x6fc0258023073a) (w 0x7c2658043002e 0x13140498015001e 0x1e05286450006 0x3a008c021001d))))) (q (q (q (q (w 0x22dc04d401580c2 0xc5c047854c802f 0x4ea00bc0170c0e 0x1c323809d012e) (w 0x231400b87288033 0x24a409e879906b2 0x1f3c011884f0e96 0x6fc02580430996)) (q (w 0x1ac02f809900ba 0x29400184c5099a 0x24c3238019000e 0x163c0374007814a) (w 0xa1429185250df6 0x22412f864908ba 0x1ca4272843b0da2 0x1f3c3a5808b0e56))) (q (q (w 0x191c26284cd0996 0xc0038009001a 0x7409d4007814a 0x132c25c8537013a) (w 0x26266805f0086 0x5426584cd0a4d 0x1c004829700d2 0x263228003014a)) (q (w 0x36266800d12b9 0x24c0048003000e 0xc003800d014a 0x13c42740078002) (w 0x4c01d805f00ba 0x16c26280711252 0x218c113807f013e 0x1c32280031266)))) (q (q (q (w 0xc02080788007 0x2001c645000e 0xc322801b009a 0x6fc0128928800f) (w 0x25401b805f0322 0xc053800700fa 0x18ba004c6470c8a 0x10c02f8029122a)) (q (w 0x37402b80d501f2 0x1f404a80110012 0xc3228007014e 0xa003c0070062) (w 0x2c00340098016 0x2e26680078006 0x1cac368845d0e09 0xd418487f70876))) (q (q (w 0x132c127804b0baa 0xdc02f809d0132 0x1f404a801b098a 0x462ea8052801b) (w 0x24003800d0c8d 0x1e32280030016 0x1401080290079 0x1c06e80d7001e)) (q (w 0x6c004800b0022 0xc03e8645012a 0x1541f140018002 0x24cc001807d0012) (w 0x403286450002 0x6450006 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h67 h69 h73 h95 h97 h103 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1375,(R (R Z2538 u81 81) u97 97),Z4034⟩,⟨Z612,(R (R Z1628 u31 31) u64 64),Z2990,Z4153⟩,⟨Z795,Z2013,Z3498,Z795⟩,⟨(R u18 Z1088 18),Z2259,Z3860,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1413,(R (R Z2646 u119 119) u123 123),Z4063⟩,⟨Z648,(R u98 Z1739 98),(R (R Z3096 u59 59) u64 64),Z648⟩,⟨Z817,Z2096,Z3613,Z817⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3908,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1470 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),(R Z4106 u103 103)⟩,⟨Z720,(R u98 Z1836 98),Z3222,Z720⟩,⟨Z948,(R u98 Z2157 98),Z3716,Z948⟩,⟨Z1248,Z2359,Z3934,Z1248⟩⟩,⟨⟨Z530,Z1527,(R u55 Z2866 55),(R Z4129 u120 120)⟩,⟨Z779,(R u34 Z1918 34),Z3337,Z779⟩,⟨(R u82 Z1009 82),Z2229,Z3764,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R (R Z2456 u47 47) u64 64),Z3964,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z4041⟩,⟨Z617,(R u128 Z1645 128),Z2995,(R Z4158 u120 120)⟩,⟨Z805,Z2021,Z3525,Z805⟩,⟨(R u82 Z1103 82),Z2268,Z3866,(R u82 Z1103 82)⟩⟩,⟨⟨Z309,Z1425,Z2681,Z4069⟩,⟨(R u73 Z656 73),Z1754,(R u128 Z3116 128),(R u73 Z656 73)⟩,⟨Z829,(R u73 Z2103 73),Z3618,Z829⟩,⟨Z1197,Z2332,Z3916,Z1197⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R (R Z1496 u95 95) u125 125),Z2788,(R (R Z4110 u103 103) u120 120)⟩,⟨Z724,Z1854,(R u128 (R u127 Z3294 127) 128),Z724⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2191 u47 47) u59 59),Z3724,(R (R Z964 u67 67) u81 81)⟩,⟨Z1268,Z2364,Z3940,Z1268⟩⟩,⟨⟨(R u73 Z541 73),Z1532,(R (R Z2933 u59 59) u61 61),Z4135⟩,⟨Z783,(R u98 Z1938 98),Z3452,Z783⟩,⟨Z1023,Z2235,Z3813,Z1023⟩,⟨(R u82 Z1329 82),(R (R Z2460 u47 47) u64 64),Z3972,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1399,(R u98 (R u82 Z2586 82) 98),Z4049⟩,⟨Z626,(R Z1653 u95 95),Z3013,(R Z4163 u120 120)⟩,⟨Z809,Z2055,Z3575,Z809⟩,⟨(R u82 Z1113 82),Z2294,Z3875,(R u82 Z1113 82)⟩⟩,⟨⟨Z334,Z1430,(R u55 Z2703 55),(R Z4075 u120 120)⟩,⟨Z695,Z1799,(R (R Z3198 u61 61) u64 64),Z695⟩,⟨(R u18 Z894 18),(R u34 Z2125 34),Z3635,(R u18 Z894 18)⟩,⟨(R Z1205 u23 23),Z2339,(R Z3922 u23 23),(R Z1205 u23 23)⟩⟩,⟨⟨Z497,Z1501,(R u63 (R u55 Z2814 55) 63),Z4115⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R Z1900 u69 69) u97 97) u103 103),(R u128 (R Z3316 u120 120) 128),(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z981 18),Z2211,Z3739,(R u18 Z981 18)⟩,⟨(R u73 Z1277 73),Z2371,(R Z3949 u103 103),(R u73 Z1277 73)⟩⟩,⟨⟨Z548,Z1536,(R (R Z2959 u123 123) u125 125),Z4140⟩,⟨Z787,(R u98 Z1949 98),Z3463,Z787⟩,⟨Z1058,Z2242,Z3837,Z1058⟩,⟨Z1337,(R u128 Z2475 128),Z3980,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1404,Z2636,Z4055⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),Z3071,Z633⟩,⟨Z813,(R Z2088 u9 9),Z3591,Z813⟩,⟨Z1126,(R (R Z2302 u47 47) u61 61),Z3896,Z1126⟩⟩,⟨⟨Z405,Z1442,Z2745,(R Z4095 u120 120)⟩,⟨Z715,(R u34 Z1811 34),(R u128 Z3215 128),Z715⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),Z3680,(R u82 Z910 82)⟩,⟨Z1216,Z2344,Z3929,Z1216⟩⟩,⟨⟨Z518,Z1509,(R u55 Z2860 55),Z4124⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1910 34),Z3325,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z999 82),(R (R Z2222 u111 111) u123 123),Z3759,(R u82 Z999 82)⟩,⟨(R u18 Z1297 18),Z2377,Z3956,(R u18 Z1297 18)⟩⟩,⟨⟨Z557,Z1548,Z2965,Z4149⟩,⟨Z791,(R u55 Z1970 55),Z3489,Z791⟩,⟨(R u18 Z1077 18),Z2255,Z3849,(R u18 Z1077 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2488,(R (R Z4022 u23 23) u103 103),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u97 97),Z4035⟩,⟨Z613,(R (R Z1629 u31 31) u64 64),Z2991,(R Z4154 u120 120)⟩,⟨Z796,Z2016,Z3505,Z796⟩,⟨(R u18 Z1089 18),Z2262,Z3861,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1421,Z2647,Z4064⟩,⟨(R u73 Z650 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 Z3108 128),(R u73 Z650 73)⟩,⟨Z818,(R u73 Z2097 73),Z3614,Z818⟩,⟨(R (R Z1181 u95 95) u119 119),Z2329,Z3909,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1471 u31 31) u61 61),Z2753,(R Z4107 u103 103)⟩,⟨Z721,(R u98 Z1839 98),(R Z3228 u125 125),Z721⟩,⟨Z950,(R u98 Z2160 98),Z3718,Z950⟩,⟨Z1262,Z2361,(R Z3936 u120 120),Z1262⟩⟩,⟨⟨Z531,Z1528,(R u55 Z2869 55),Z4131⟩,⟨Z780,(R u34 Z1924 34),Z3339,Z780⟩,⟨(R u82 Z1010 82),Z2230,Z3765,(R u82 Z1010 82)⟩,⟨(R u82 Z1319 82),(R Z2457 u47 47),Z3966,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1394,(R u34 (R u18 Z2561 18) 34),Z4043⟩,⟨Z618,(R u128 Z1650 128),Z2997,Z4160⟩,⟨Z806,Z2031,Z3546,Z806⟩,⟨(R u82 Z1107 82),Z2269,Z3868,(R u82 Z1107 82)⟩⟩,⟨⟨Z315,Z1426,Z2682,Z4070⟩,⟨(R u73 Z657 73),Z1780,Z3117,(R u73 Z657 73)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u73 Z2106 73),Z3619,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1199,Z2333,Z3917,Z1199⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R (R Z1497 u95 95) u125 125),(R Z2805 u120 120),(R Z4111 u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),Z1867,(R u128 (R u127 Z3296 127) 128),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2193 u47 47) u59 59),Z3733,(R (R Z966 u67 67) u81 81)⟩,⟨(R u73 Z1271 73),Z2365,Z3944,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 Z542 73),Z1533,(R (R Z2934 u59 59) u61 61),Z4136⟩,⟨Z784,(R u98 Z1942 98),Z3456,Z784⟩,⟨(R Z1046 u23 23),Z2236,Z3816,(R Z1046 u23 23)⟩,⟨(R u82 Z1331 82),(R Z2461 u64 64),Z3976,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1400,(R u98 (R u82 Z2587 82) 98),Z4050⟩,⟨Z627,(R u34 (R u1 Z1666 1) 34),Z3015,(R Z4164 u120 120)⟩,⟨Z810,Z2064,Z3578,Z810⟩,⟨(R u82 Z1114 82),(R (R Z2297 u47 47) u61 61),Z3878,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z1432,(R u55 Z2712 55),Z4077⟩,⟨Z707,(R u34 Z1800 34),(R (R Z3199 u61 61) u64 64),Z707⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2131 34),Z3639,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1211,Z2341,Z3923,Z1211⟩⟩,⟨⟨Z498,Z1502,(R u63 (R u55 Z2817 55) 63),Z4117⟩,⟨(R Z771 u95 95),(R (R (R Z1901 u69 69) u97 97) u103 103),Z3317,(R Z771 u95 95)⟩,⟨(R u18 Z983 18),(R (R Z2217 u111 111) u123 123),Z3741,(R u18 Z983 18)⟩,⟨(R u73 Z1280 73),Z2374,Z3951,(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 Z550 73),Z1538,(R (R Z2960 u123 123) u125 125),(R Z4145 u120 120)⟩,⟨Z788,(R u55 Z1961 55),Z3465,Z788⟩,⟨Z1064,Z2250,Z3840,Z1064⟩,⟨Z1341,(R u128 Z2477 128),(R Z3993 u103 103),Z1341⟩⟩⟩,⟨⟨⟨Z287,Z1406,(R (R Z2641 u119 119) u123 123),Z4056⟩,⟨Z634,(R u98 Z1735 98),(R (R Z3092 u59 59) u64 64),Z634⟩,⟨Z814,Z2091,Z3593,Z814⟩,⟨Z1167,(R (R Z2323 u111 111) u125 125),Z3897,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1446,(R (R Z2747 u119 119) u125 125),(R Z4103 u103 103)⟩,⟨Z717,(R u98 Z1827 98),(R u128 Z3216 128),Z717⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z2148 98),Z3691,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1222,Z2345,Z3930,Z1222⟩⟩,⟨⟨Z519,Z1510,(R u55 Z2862 55),Z4125⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1911 34),Z3327,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z2223,Z3760,(R u82 Z1000 82)⟩,⟨(R u18 Z1302 18),Z2380,(R Z3957 u120 120),(R u18 Z1302 18)⟩⟩,⟨⟨Z565,Z1552,Z2966,Z4150⟩,⟨Z792,(R u55 Z1974 55),Z3491,Z792⟩,⟨(R u18 Z1081 18),Z2256,Z3854,(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2511,(R Z4028 u23 23),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),(R Z4038 u103 103)⟩,⟨Z614,(R (R Z1630 u31 31) u64 64),Z2992,Z4156⟩,⟨Z797,Z2019,Z3506,Z797⟩,⟨(R u18 Z1094 18),Z2265,Z3863,(R u18 Z1094 18)⟩⟩,⟨⟨Z302,Z1423,Z2652,(R Z4067 u103 103)⟩,⟨(R u73 Z651 73),Z1746,(R u128 Z3109 128),(R u73 Z651 73)⟩,⟨Z819,(R u73 Z2100 73),Z3615,Z819⟩,⟨Z1182,Z2330,Z3912,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1473 u31 31) u61 61),Z2776,(R Z4108 u103 103)⟩,⟨Z722,(R u98 Z1840 98),(R u128 (R u127 Z3291 127) 128),Z722⟩,⟨Z952,Z2166,Z3719,Z952⟩,⟨(R u73 Z1264 73),Z2362,Z3938,(R u73 Z1264 73)⟩⟩,⟨⟨Z532,Z1529,Z2872,Z4132⟩,⟨Z781,(R u98 Z1936 98),Z3341,Z781⟩,⟨(R u82 Z1011 82),Z2231,Z3774,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R (R Z2458 u47 47) u64 64),(R Z3969 u103 103),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z184,Z1395,(R u98 (R u82 Z2577 82) 98),(R Z4046 u120 120)⟩,⟨Z621,(R u128 Z1651 128),Z2998,Z4161⟩,⟨Z807,Z2034,Z3572,Z807⟩,⟨(R u82 Z1108 82),Z2270,Z3873,(R u82 Z1108 82)⟩⟩,⟨⟨Z318,Z1428,(R Z2699 u120 120),Z4072⟩,⟨(R u73 Z663 73),(R (R (R Z1794 u67 67) u97 97) u103 103),(R Z3121 u123 123),(R u73 Z663 73)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u73 Z2109 73),Z3620,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1200,Z2335,Z3918,Z1200⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1499 u95 95) u125 125),(R u63 (R u55 Z2808 55) 63),(R Z4112 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),Z1875,(R u128 (R u127 Z3297 127) 128),(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z971 18),(R (R Z2195 u47 47) u59 59),Z3735,(R u18 Z971 18)⟩,⟨(R u73 Z1273 73),Z2368,Z3945,(R u73 Z1273 73)⟩⟩,⟨⟨Z544,Z1534,(R (R Z2935 u59 59) u61 61),(R Z4137 u120 120)⟩,⟨Z785,(R u98 Z1944 98),Z3460,Z785⟩,⟨Z1051,Z2240,Z3833,Z1051⟩,⟨(R u82 Z1332 82),(R u128 Z2473 128),(R Z3977 u120 120),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1401,Z2594,(R Z4053 u103 103)⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z3016,Z4167⟩,⟨Z811,Z2067,Z3579,Z811⟩,⟨(R u82 Z1119 82),(R (R Z2299 u47 47) u61 61),Z3881,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z1437,(R u55 Z2716 55),Z4078⟩,⟨Z709,(R u34 Z1802 34),(R (R Z3200 u61 61) u64 64),Z709⟩,⟨(R u82 Z906 82),(R u34 Z2132 34),Z3641,(R u82 Z906 82)⟩,⟨Z1213,Z2342,Z3925,Z1213⟩⟩,⟨⟨Z512,Z1503,(R u63 (R u55 Z2820 55) 63),(R Z4120 u120 120)⟩,⟨(R (R Z773 u95 95) u111 111),Z1905,Z3318,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z997 82),(R (R Z2219 u111 111) u123 123),Z3756,(R u82 Z997 82)⟩,⟨(R Z1283 u81 81),Z2375,Z3952,(R Z1283 u81 81)⟩⟩,⟨⟨(R u73 Z551 73),Z1540,(R (R Z2961 u123 123) u125 125),(R Z4146 u120 120)⟩,⟨Z789,(R u55 Z1964 55),Z3467,Z789⟩,⟨(R (R Z1070 u69 69) u81 81),Z2253,Z3841,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u128 Z2480 128),(R Z4009 u120 120),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z288,Z1411,(R (R Z2642 u119 119) u123 123),Z4059⟩,⟨(R u73 Z645 73),(R u98 Z1736 98),(R (R Z3093 u59 59) u64 64),(R u73 Z645 73)⟩,⟨Z815,Z2093,Z3595,Z815⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3903,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1447,(R (R Z2748 u119 119) u125 125),(R Z4104 u103 103)⟩,⟨Z718,(R u98 Z1828 98),(R u128 Z3217 128),Z718⟩,⟨Z917,(R u98 Z2151 98),Z3697,Z917⟩,⟨Z1225,Z2357,Z3931,Z1225⟩⟩,⟨⟨Z522,Z1513,(R u55 Z2863 55),Z4126⟩,⟨Z777,(R u34 Z1916 34),Z3328,Z777⟩,⟨(R u82 Z1007 82),Z2224,Z3762,(R u82 Z1007 82)⟩,⟨(R u18 Z1303 18),Z2381,Z3959,(R u18 Z1303 18)⟩⟩,⟨⟨Z604,Z1606,Z2969,Z4151⟩,⟨Z793,(R u55 Z1977 55),Z3495,Z793⟩,⟨(R u18 Z1083 18),Z2257,Z3858,(R u18 Z1083 18)⟩,⟨Z1369,Z2525,(R Z4029 u23 23),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z4040⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),Z2994,Z4157⟩,⟨Z804,Z2020,Z3521,Z804⟩,⟨(R u18 Z1095 18),Z2267,Z3864,(R u18 Z1095 18)⟩⟩,⟨⟨Z305,Z1424,Z2670,Z4068⟩,⟨Z654,Z1751,(R u128 Z3115 128),Z654⟩,⟨Z820,Z2102,Z3616,Z820⟩,⟨Z1196,Z2331,(R Z3914 u120 120),Z1196⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1495 u95 95) u125 125),Z2787,(R Z4109 u103 103)⟩,⟨Z723,Z1852,(R u128 (R u127 Z3293 127) 128),Z723⟩,⟨Z961,Z2170,Z3722,Z961⟩,⟨(R u73 Z1267 73),Z2363,Z3939,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 Z539 73),Z1530,Z2912,Z4134⟩,⟨Z782,(R u98 Z1937 98),Z3385,Z782⟩,⟨(R u82 Z1012 82),Z2233,Z3794,(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),(R (R Z2459 u47 47) u64 64),Z3971,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z185,Z1398,(R u98 (R u82 Z2583 82) 98),Z4048⟩,⟨Z622,(R u128 Z1652 128),Z3001,(R Z4162 u120 120)⟩,⟨Z808,Z2052,Z3574,Z808⟩,⟨(R u82 Z1109 82),Z2275,Z3874,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z323 u23 23),Z1429,Z2700,Z4074⟩,⟨Z694,(R (R (R Z1795 u67 67) u97 97) u103 103),Z3177,Z694⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3632,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1202,Z2337,Z3919,Z1202⟩⟩,⟨⟨(R u73 Z486 73),Z1500,(R u63 (R u55 Z2811 55) 63),(R Z4113 u103 103)⟩,⟨(R (R Z749 u31 31) u47 47),Z1886,(R u128 (R u127 Z3300 127) 128),(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z972 18),(R (R Z2196 u47 47) u59 59),Z3737,(R u18 Z972 18)⟩,⟨Z1274,Z2370,Z3946,Z1274⟩⟩,⟨⟨Z545,Z1535,(R (R Z2938 u59 59) u61 61),Z4139⟩,⟨Z786,(R u98 Z1948 98),Z3462,Z786⟩,⟨Z1053,Z2241,Z3835,Z1053⟩,⟨(R u82 Z1334 82),Z2474,Z3979,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1403,Z2624,Z4054⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),Z3017,Z632⟩,⟨Z812,Z2076,Z3589,Z812⟩,⟨(R u82 Z1120 82),(R (R Z2300 u47 47) u61 61),Z3895,(R u82 Z1120 82)⟩⟩,⟨⟨Z392,Z1439,Z2736,(R Z4079 u103 103)⟩,⟨Z713,(R u34 Z1810 34),(R (R Z3201 u61 61) u64 64),Z713⟩,⟨(R u82 Z907 82),(R u34 Z2137 34),Z3670,(R u82 Z907 82)⟩,⟨Z1214,Z2343,(R Z3928 u103 103),Z1214⟩⟩,⟨⟨Z517,Z1504,(R u63 (R u55 Z2823 55) 63),Z4122⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1906 34),Z3321,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z998 82),(R (R Z2221 u111 111) u123 123),Z3758,(R u82 Z998 82)⟩,⟨Z1288,Z2376,Z3955,Z1288⟩⟩,⟨⟨(R u73 Z554 73),Z1542,(R (R Z2964 u123 123) u125 125),Z4148⟩,⟨Z790,(R u55 Z1968 55),Z3488,Z790⟩,⟨(R (R Z1074 u69 69) u81 81),Z2254,Z3848,(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2483 u111 111),Z4015,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z293,Z1412,(R (R Z2645 u119 119) u123 123),(R Z4061 u120 120)⟩,⟨Z647,(R u98 Z1737 98),(R (R Z3094 u59 59) u64 64),Z647⟩,⟨Z816,(R u73 Z2094 73),Z3596,Z816⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),(R Z3906 u103 103),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1469 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),(R Z4105 u103 103)⟩,⟨Z719,(R u98 Z1829 98),(R u128 Z3219 128),Z719⟩,⟨(R Z940 u23 23),(R u98 Z2154 98),Z3706,(R Z940 u23 23)⟩,⟨Z1235,Z2358,Z3933,Z1235⟩⟩,⟨⟨Z529,Z1516,(R u55 Z2865 55),Z4128⟩,⟨Z778,(R u34 Z1917 34),Z3333,Z778⟩,⟨(R u82 Z1008 82),Z2228,Z3763,(R u82 Z1008 82)⟩,⟨(R u18 Z1306 18),Z2435,Z3960,(R u18 Z1306 18)⟩⟩,⟨⟨Z611,Z1617,Z2989,Z4152⟩,⟨Z794,(R Z1980 u47 47),Z3496,Z794⟩,⟨(R u18 Z1087 18),Z2258,Z3859,(R u18 Z1087 18)⟩,⟨Z1370,(R (R Z2537 u81 81) u97 97),(R (R Z4030 u23 23) u120 120),Z1370⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
