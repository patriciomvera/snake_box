import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 1745101) (lf 2040033) (lf 1161964990027087878)) (node (lf 1279072875734867994) (lf 14564368595) (lf 3473755) (lf 1279072875734867994)) (node (lf 129204361732267) (lf 6376087631) (lf 113260167282716) (lf 129204361732267)) (node (lf 101167352135846) (lf 110016824868412175078228012) (lf 123159127523406) (lf 101167352135846))) (node (node (lf 945853788618670228) (lf 1663051) (lf 3244315) (lf 945853788618670228)) (node (lf 88521357631641) (lf 1777753) (lf 3309929) (lf 88521357631641)) (node (lf 20267261994) (lf 128658297356515) (lf 126454441230366) (lf 20267261994)) (node (lf 136901614182553) (lf 1666395641519816754) (lf 138552827412566) (lf 136901614182553))) (node (node (lf 14429708439) (lf 761933) (lf 3522863) (lf 14429708439)) (node (lf 1876149) (lf 12765570287955625001034) (lf 3252619) (lf 1876149)) (node (lf 11289920813158069854242) (lf 128108608643271) (lf 119858445107246) (lf 11289920813158069854242)) (node (lf 103366643826858) (lf 139104664576213) (lf 138553498501216) (lf 103366643826858))) (node (node (lf 50029859659787) (lf 925793) (lf 3506497) (lf 50029859659787)) (node (lf 3825541159) (lf 123709890978005) (lf 10200834072) (lf 3825541159)) (node (lf 16443154611) (lf 1925227) (lf 138550679928886) (lf 16443154611)) (node (lf 139100906021045) (lf 1711436585663037500) (lf 16644980850) (lf 139100906021045)))) (node (node (node (lf 113811198828687) (lf 56630687883271) (lf 3187075) (lf 113811198828687)) (node (lf 157236471259162) (lf 16443482325) (lf 3408225) (lf 157236471259162)) (node (lf 128654538801323) (lf 6375989279) (lf 16644276252) (lf 128654538801323)) (node (lf 1515577) (lf 139104127639725) (lf 128656685744206) (lf 1515577))) (node (node (lf 47830836387863) (lf 58829174300683) (lf 3440927) (lf 47830836387863)) (node (lf 123156108116120) (lf 123709622509781) (lf 3457387) (lf 123156108116120)) (node (lf 96218744414351) (lf 860261) (lf 16644292638) (lf 96218744414351)) (node (lf 33539064487963) (lf 134706483585203) (lf 128657491050586) (lf 33539064487963))) (node (node (lf 31337759301653) (lf 1695823) (lf 3424567) (lf 31337759301653)) (node (lf 30239724199943) (lf 121510733439179) (lf 3375485) (lf 30239724199943)) (node (lf 16308936883) (lf 127558852821158) (lf 102266795671606) (lf 16308936883)) (node (lf 1548349) (lf 9298276040562678857908) (lf 2031717) (lf 1548349))) (node (node (lf 10671595675) (lf 14430150867) (lf 3260741) (lf 10671595675)) (node (lf 12416524455) (lf 139103053766869) (lf 117657945423896) (lf 12416524455)) (node (lf 12685058197) (lf 1630361895557480490) (lf 123157785346106) (lf 12685058197)) (node (lf 1135011022027194524) (lf 16980549853) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 1269909) (lf 127008023060679) (lf 3293443) (lf 1269909)) (node (lf 88521357615247) (lf 12617996333166656798742) (lf 3162467) (lf 88521357615247)) (node (lf 11879686315) (lf 15101304993) (lf 100066161770526) (lf 11879686315)) (node (lf 3825639449) (lf 202317723697256) (lf 119861129461846) (lf 3825639449))) (node (node (lf 47832447049751) (lf 129206509478091) (lf 3178789) (lf 47832447049751)) (node (lf 811043) (lf 136904298930391) (lf 3375473) (lf 811043)) (node (lf 96218677297294) (lf 1908965) (lf 13825064995) (lf 96218677297294)) (node (lf 1414163272303001626) (lf 134156727763122) (lf 138553095848026) (lf 1414163272303001626))) (node (node (lf 7969822190145161576596) (lf 13893189774) (lf 3440955) (lf 7969822190145161576596)) (node (lf 100617059377319) (lf 120410617757850) (lf 3359103) (lf 100617059377319)) (node (lf 16308986035) (lf 1621353597059760168) (lf 119858981978166) (lf 16308986035)) (node (lf 8389107771) (lf 136905641238745) (lf 16644882534) (lf 8389107771))) (node (node (lf 14698127515) (lf 133605361377491) (lf 3244363) (lf 14698127515)) (node (lf 15637881001) (lf 139103053766813) (lf 126454038577176) (lf 15637881001)) (node (lf 31339772796951) (lf 129758144512170) (lf 131953878499386) (lf 31339772796951)) (node (lf 2621496) (lf 139104664395965) (lf 2621496) (lf 2621496)))) (node (node (node (lf 1728663) (lf 126458200129735) (lf 3482023) (lf 1728663)) (node (lf 87971601793174) (lf 118761685926086) (lf 3424615) (lf 87971601793174)) (node (lf 15906250925) (lf 63229100089443) (lf 119857371365406) (lf 15906250925)) (node (lf 101717107875993) (lf 1990771) (lf 128657222615126) (lf 101717107875993))) (node (node (lf 100615985504407) (lf 128656686547147) (lf 3162411) (lf 100615985504407)) (node (lf 1482921) (lf 136903762043033) (lf 3424627) (lf 1482921)) (node (lf 1466419) (lf 1612345848116297798) (lf 2031651) (lf 1466419)) (node (lf 103916399648923) (lf 13724936101521842143284) (lf 128657893703776) (lf 103916399648923))) (node (node (lf 32437673631771) (lf 794703) (lf 3350935) (lf 32437673631771)) (node (lf 100067236446375) (lf 68725718605853) (lf 3473791) (lf 100067236446375)) (node (lf 7852204085) (lf 136904835915977) (lf 126456051843126) (lf 7852204085)) (node (lf 4094009373) (lf 1121530463204868280) (lf 138554169589866) (lf 4094009373))) (node (node (lf 120409073901723) (lf 5973385299) (lf 3490135) (lf 120409073901723)) (node (lf 58827831894059) (lf 6510338135) (lf 138548666662936) (lf 58827831894059)) (node (lf 1396146674501828630) (lf 68727060930667) (lf 16107044931) (lf 1396146674501828630)) (node (lf 1459221260487196738) (lf 2072825) (lf 1459221260487196738) (lf 1459221260487196738))))) (node (node (node (node (lf 2617434119) (lf 125358554317000) (lf 1974497) (lf 2617434119)) (node (lf 121508719763613) (lf 16443416787) (lf 3490139) (lf 121508719763613)) (node (lf 129205167038635) (lf 6376087583) (lf 119857237147676) (lf 129205167038635)) (node (lf 101167352135830) (lf 132507057873101) (lf 13825253454) (lf 101167352135830))) (node (node (lf 10537345173) (lf 50033081294923) (lf 3490077) (lf 10537345173)) (node (lf 123705863954589) (lf 53332287348821) (lf 3342697) (lf 123705863954589)) (node (lf 20267261990) (lf 133056343867619) (lf 128653464518686) (lf 20267261990)) (node (lf 1116994424628740264) (lf 1666395641519685682) (lf 123159932829786) (lf 1116994424628740264))) (node (node (lf 14429905047) (lf 14832738507) (lf 3277107) (lf 14429905047)) (node (lf 125356406571176) (lf 12765570287955625000986) (lf 3449251) (lf 125356406571176)) (node (lf 102816619602099) (lf 128108608643239) (lf 123156980039726) (lf 102816619602099)) (node (lf 103366643826842) (lf 139104664576181) (lf 15436914790) (lf 103366643826842))) (node (node (lf 50031738740763) (lf 1728595) (lf 3522881) (lf 50031738740763)) (node (lf 7046766631) (lf 123709890977997) (lf 100065759117336) (lf 7046766631)) (node (lf 12685090997) (lf 1630362445917470794) (lf 113262180548666) (lf 12685090997)) (node (lf 103916399599773) (lf 1711436585662906428) (lf 16913465468) (lf 103916399599773)))) (node (node (node (lf 11678236815) (lf 12027664488512300269574) (lf 3195139) (lf 11678236815)) (node (lf 157236471259158) (lf 1761367) (lf 3490145) (lf 157236471259158)) (node (lf 128655344107691) (lf 1843297) (lf 138548935098396) (lf 128655344107691)) (node (lf 3825655861) (lf 130307900154029) (lf 131955220676686) (lf 3825655861))) (node (node (lf 47832447000599) (lf 58829979607051) (lf 3473695) (lf 47832447000599)) (node (lf 319523) (lf 136903762043093) (lf 3539307) (lf 319523)) (node (lf 96768768688294) (lf 893029) (lf 138549069316126) (lf 96768768688294)) (node (lf 33539064422427) (lf 133605898215603) (lf 131956025983066) (lf 33539064422427))) (node (node (lf 119309428007061) (lf 1504253957890457670) (lf 3522871) (lf 119309428007061)) (node (lf 56628540203047) (lf 120960977617098) (lf 3391869) (lf 56628540203047)) (node (lf 12550856883) (lf 127558852591782) (lf 12214362166) (lf 12550856883)) (node (lf 4094124085) (lf 16712114409) (lf 2031845) (lf 4094124085))) (node (node (lf 102815008792731) (lf 133605361361107) (lf 3293509) (lf 102815008792731)) (node (lf 15637749927) (lf 121510733455517) (lf 119856968712216) (lf 15637749927)) (node (lf 16443220149) (lf 130307900137643) (lf 12483076154) (lf 16443220149)) (node (lf 21475328056) (lf 16980549821) (lf 21475328056) (lf 21475328056)))) (node (node (node (lf 1466517) (lf 127008023109831) (lf 3326211) (lf 1466517)) (node (lf 88521357582479) (lf 12617996332616565440534) (lf 3342691) (lf 88521357582479)) (node (lf 12684992683) (lf 15101272225) (lf 102265185058846) (lf 12684992683)) (node (lf 3825541145) (lf 16175177905) (lf 123159664394326) (lf 3825541145))) (node (node (lf 10671562903) (lf 129207314784459) (lf 3227941) (lf 10671562903)) (node (lf 434217) (lf 123709622509721) (lf 3457393) (lf 434217)) (node (lf 132503030849709) (lf 1941733) (lf 15033172003) (lf 132503030849709)) (node (lf 1414163272302936090) (lf 133605831098546) (lf 15033213024) (lf 1414163272302936090))) (node (node (lf 972878684850667668) (lf 13893157006) (lf 3473723) (lf 972878684850667668)) (node (lf 127005338443943) (lf 1810525) (lf 3383707) (lf 127005338443943)) (node (lf 3825639475) (lf 1621357445551783976) (lf 123157516910646) (lf 3825639475)) (node (lf 68723570860085) (lf 136905641238713) (lf 138553901154406) (lf 68723570860085))) (node (node (lf 120409073885339) (lf 14698602707) (lf 3457359) (lf 120409073885339)) (node (lf 1400875) (lf 123709890928797) (lf 128653061865496) (lf 1400875)) (node (lf 31339772698647) (lf 129758144315562) (lf 16644522042) (lf 31339772698647)) (node (lf 581699) (lf 139104127525053) (lf 581699) (lf 581699)))) (node (node (node (lf 1466523) (lf 14564270279) (lf 3514795) (lf 1466523)) (node (lf 87971601793166) (lf 118761685926038) (lf 3457383) (lf 87971601793166)) (node (lf 15906349229) (lf 106993846205060452603936802) (lf 123155906297886) (lf 15906349229)) (node (lf 136901614297257) (lf 64329148555315) (lf 131955757547606) (lf 136901614297257))) (node (node (lf 118208171548823) (lf 128657491853515) (lf 3359023) (lf 118208171548823)) (node (lf 1876137) (lf 1794139) (lf 3539315) (lf 1876137)) (node (lf 32439284441139) (lf 1612345848116297766) (lf 16912449571) (lf 32439284441139)) (node (lf 103916399583387) (lf 139104933028083) (lf 131956428636256) (lf 103916399583387))) (node (node (lf 50029859676187) (lf 925775) (lf 3375425) (lf 50029859676187)) (node (lf 126455515512999) (lf 68725987057749) (lf 3506559) (lf 126455515512999)) (node (lf 7852236853) (lf 136904835915945) (lf 128655075131446) (lf 7852236853)) (node (lf 8389107757) (lf 2072701) (lf 133057014022256) (lf 8389107757))) (node (node (lf 14698373275) (lf 7852433491) (lf 3539287) (lf 14698373275)) (node (lf 58827026554891) (lf 6510338127) (lf 86871887822876) (lf 58827026554891)) (node (lf 1396146674501730326) (lf 68726792478765) (lf 2031683) (lf 1396146674501730326)) (node (lf 1679561) (lf 2072817) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 2885902347) (lf 1630279) (lf 138555110064352) (lf 2885902347)) (node (lf 1302559) (lf 14832836821) (lf 3318163) (lf 1302559)) (node (lf 129205167055019) (lf 6376054863) (lf 123155772080156) (lf 129205167055019)) (node (lf 101167352037526) (lf 132507057873069) (lf 15369617486) (lf 101167352037526))) (node (node (lf 1237015) (lf 58829979639883) (lf 3359007) (lf 1237015)) (node (lf 123705863954585) (lf 53332287348761) (lf 3359083) (lf 123705863954585)) (node (lf 166029410254886) (lf 133056612303075) (lf 131951999451166) (lf 166029410254886)) (node (lf 1116994424494424216) (lf 1666395090623021106) (lf 15369715802) (lf 1116994424494424216))) (node (node (lf 118209782210711) (lf 15906480331) (lf 3359031) (lf 118209782210711)) (node (lf 1368103) (lf 12765570287955624935450) (lf 3187075) (lf 1368103)) (node (lf 12550840499) (lf 127008828350631) (lf 131953073193006) (lf 12550840499)) (node (lf 103366643761306) (lf 134706483601589) (lf 16107044965) (lf 103366643761306))) (node (node (lf 50031738707979) (lf 63228026216531) (lf 3547567) (lf 50031738707979)) (node (lf 7046897705) (lf 139103322218715) (lf 102264782405656) (lf 7046897705)) (node (lf 12416622741) (lf 1630362445917470762) (lf 117660227125306) (lf 12416622741)) (node (lf 139100906021037) (lf 1711436585126035516) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 13825720463) (lf 118211393167559) (lf 3227907) (lf 13825720463)) (node (lf 1288081172555055126) (lf 12617996333166656897094) (lf 3514795) (lf 1288081172555055126)) (node (lf 4094009387) (lf 1585320401457348696) (lf 10603487262) (lf 4094009387)) (node (lf 3825655849) (lf 9298226494919463764140) (lf 16644685902) (lf 3825655849))) (node (node (lf 30238650327047) (lf 99739700883462732043010058) (lf 3490079) (lf 30238650327047)) (node (lf 352291) (lf 119311441764505) (lf 3244397) (lf 352291)) (node (lf 96768768688270) (lf 958565) (lf 12214255651) (lf 96768768688270)) (node (lf 32439015923739) (lf 134156727894226) (lf 133055537627226) (lf 32439015923739))) (node (node (lf 119309428072601) (lf 113813078204559) (lf 3359035) (lf 119309428072601)) (node (lf 56628003266567) (lf 120960977617050) (lf 3416479) (lf 56628003266567)) (node (lf 133603213631667) (lf 127008761233574) (lf 113261912113206) (lf 133603213631667)) (node (lf 4094124077) (lf 16712114393) (lf 16912449637) (lf 4094124077))) (node (node (lf 120407194837147) (lf 14698586323) (lf 3342661) (lf 120407194837147)) (node (lf 12416589993) (lf 139103053766861) (lf 123155503644696) (lf 12416589993)) (node (lf 1499191) (lf 129207851638955) (lf 126456320278586) (lf 1499191)) (node (lf 21475328056) (lf 16980484285) (lf 21475328056) (lf 21475328056)))) (node (node (node (lf 1269911) (lf 117661570236615) (lf 3350935) (lf 1269911)) (node (lf 87421577519247) (lf 119311441748167) (lf 3359079) (lf 87421577519247)) (node (lf 15906218155) (lf 123709823844512) (lf 113260301500446) (lf 15906218155)) (node (lf 101717107974297) (lf 16175145137) (lf 15369683030) (lf 101717107974297))) (node (node (lf 12282175639) (lf 129207314800843) (lf 3309861) (lf 12282175639)) (node (lf 10773348927599370633250) (lf 136903762043081) (lf 3482023) (lf 10773348927599370633250)) (node (lf 132503030849705) (lf 2007269) (lf 15435874339) (lf 132503030849705)) (node (lf 1414162721943142426) (lf 2007157) (lf 15369764960) (lf 1414162721943142426))) (node (node (lf 1269787) (lf 6510207053) (lf 3506491) (lf 1269787)) (node (lf 127005875314855) (lf 68725987057755) (lf 3408255) (lf 127005875314855)) (node (lf 7852171315) (lf 132506789404873) (lf 12214640694) (lf 7852171315)) (node (lf 68723570860061) (lf 16712016057) (lf 131957099724906) (lf 68723570860061))) (node (node (lf 12550660251) (lf 16309215443) (lf 3359063) (lf 12550660251)) (node (lf 58827026571307) (lf 123709890863261) (lf 131951596797976) (lf 58827026571307)) (node (lf 30239992635415) (lf 129207784521898) (lf 138550948364346) (lf 30239992635415)) (node (lf 614467) (lf 1139544861982818492) (lf 614467) (lf 614467)))) (node (node (node (lf 1728667) (lf 15638012103) (lf 3547567) (lf 1728667)) (node (lf 87971601760398) (lf 118761685827734) (lf 3539303) (lf 87971601760398)) (node (lf 1433647) (lf 106994141352965631956762658) (lf 10604027934) (lf 1433647)) (node (lf 136901614297241) (lf 64329148424243) (lf 133055269191766) (lf 136901614297241))) (node (node (lf 118209782161559) (lf 630859) (lf 3408175) (lf 118209782161559)) (node (lf 1482925) (lf 51133398212635) (lf 3309941) (lf 1482925)) (node (lf 63225878470707) (lf 1612345848116068390) (lf 100067235512366) (lf 63225878470707)) (node (lf 102816351084699) (lf 136905641320661) (lf 133055940280416) (lf 102816351084699))) (node (node (lf 50031738724379) (lf 7584096333) (lf 3408193) (lf 50031738724379)) (node (lf 126456052383911) (lf 68725987057741) (lf 3539327) (lf 126456052383911)) (node (lf 12416622771) (lf 8855486620552901755048) (lf 131953610063926) (lf 12416622771)) (node (lf 8389107741) (lf 68727329366077) (lf 16644964464) (lf 8389107741))) (node (node (lf 1286173) (lf 7852466261) (lf 3359067) (lf 1286173)) (node (lf 90067113590792198824411146) (lf 6510338079) (lf 100066027552796) (lf 90067113590792198824411146)) (node (lf 1396146124410372118) (lf 68727060930637) (lf 117661569302606) (lf 1396146124410372118)) (node (lf 1745097) (lf 2072801) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 5033385995) (lf 56630687948871) (lf 3162371) (lf 5033385995)) (node (lf 1288081172555055126) (lf 16443449557) (lf 3375457) (lf 1288081172555055126)) (node (lf 102266259734699) (lf 6376054815) (lf 131951865233436) (lf 102266259734699)) (node (lf 100617260679318) (lf 139104127639757) (lf 126457662455886) (lf 100617260679318))) (node (node (lf 30238650343447) (lf 50033081278475) (lf 3408159) (lf 30238650343447)) (node (lf 123156108132508) (lf 53332287332377) (lf 3391851) (lf 123156108132508)) (node (lf 97318524510351) (lf 827491) (lf 133051511095326) (lf 97318524510351)) (node (lf 1531963) (lf 134706483716307) (lf 126458467762266) (lf 1531963))) (node (node (lf 1253401) (lf 15906611405) (lf 3408183) (lf 1253401)) (node (lf 30239724216359) (lf 12765570287405265141786) (lf 3219847) (lf 30239724216359)) (node (lf 133603213615283) (lf 127558852821190) (lf 16644423726) (lf 133603213615283)) (node (lf 102816283967642) (lf 9298262528114529304756) (lf 16108003440) (lf 102816283967642))) (node (node (lf 10404369013426366930954) (lf 133605092925651) (lf 3178821) (lf 10404369013426366930954)) (node (lf 11879653543) (lf 123709890977949) (lf 113259898847256) (lf 11879653543)) (node (lf 16443187381) (lf 1630362445917274154) (lf 119859250413626) (lf 16443187381)) (node (lf 139100906021021) (lf 16980549869) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13825851535) (lf 127007486189767) (lf 3260675) (lf 13825851535)) (node (lf 88521357615255) (lf 12617996333166656897046) (lf 3539297) (lf 88521357615255)) (node (lf 7315365933) (lf 15101305049) (lf 95668115193886) (lf 7315365933)) (node (lf 3825655833) (lf 9298240007367613317292) (lf 138552290541646) (lf 3825655833))) (node (node (lf 47830836371463) (lf 120410416455883) (lf 3522847) (lf 47830836371463)) (node (lf 417827) (lf 123709622509769) (lf 3285391) (lf 417827)) (node (lf 96768768655502) (lf 1876195) (lf 12482723875) (lf 96768768655502)) (node (lf 1414163272303001642) (lf 134156727894194) (lf 16644784218) (lf 1414163272303001642))) (node (node (lf 828750302635278484) (lf 13893189830) (lf 3391803) (lf 828750302635278484)) (node (lf 56628540137479) (lf 120960977551514) (lf 3539325) (lf 56628540137479)) (node (lf 16308953267) (lf 1908841) (lf 117659958689846) (lf 16308953267)) (node (lf 4094124061) (lf 16712114361) (lf 131956831289446) (lf 4094124061))) (node (node (lf 12550643867) (lf 16309199059) (lf 3211591) (lf 12550643867)) (node (lf 15637815465) (lf 121510733389981) (lf 10201374744) (lf 15637815465)) (node (lf 31339772796967) (lf 129758144512202) (lf 128655343566906) (lf 31339772796967)) (node (lf 2621500) (lf 16980353213) (lf 2621500) (lf 2621500)))) (node (node (node (lf 1466519) (lf 126457663258823) (lf 3449251) (lf 1466519)) (node (lf 720663361889681550) (lf 119311441649815) (lf 3408231) (lf 720663361889681550)) (node (lf 12685025453) (lf 1859683) (lf 117658348077086) (lf 12685025453)) (node (lf 136901614297269) (lf 132506990739632) (lf 126458199326806) (lf 136901614297269))) (node (node (lf 14429659287) (lf 119860593524939) (lf 3326245) (lf 14429659287)) (node (lf 1417385) (lf 119311441666201) (lf 3391859) (lf 1417385)) (node (lf 131953275011240) (lf 1892455) (lf 16107044899) (lf 131953275011240)) (node (lf 103916399648939) (lf 13724904574675183108148) (lf 126458870415456) (lf 103916399648939))) (node (node (lf 17044376608779) (lf 7584096335) (lf 3522875) (lf 17044376608779)) (node (lf 127005875364007) (lf 53332555816989) (lf 3441023) (lf 127005875364007)) (node (lf 4094107701) (lf 132506789404841) (lf 15369420854) (lf 4094107701)) (node (lf 8389107765) (lf 136904835801273) (lf 16644915306) (lf 8389107765))) (node (node (lf 14698143899) (lf 16309248211) (lf 3424599) (lf 14698143899)) (node (lf 58827831877675) (lf 6510338139) (lf 16644243480) (lf 58827831877675)) (node (lf 1396146674501828646) (lf 1941613) (lf 15033172035) (lf 1396146674501828646)) (node (lf 811075) (lf 3129438) (lf 811075) (lf 811075)))) (node (node (node (lf 1728691) (lf 15638143177) (lf 3383707) (lf 1728691)) (node (lf 87421510402190) (lf 118211594469526) (lf 3178857) (lf 87421510402190)) (node (lf 166029410254886) (lf 133606435250403) (lf 15369224222) (lf 166029410254886)) (node (lf 136901614280857) (lf 1666395641519816786) (lf 16644751446) (lf 136901614280857))) (node (node (lf 12282224791) (lf 7315497035) (lf 3457327) (lf 12282224791)) (node (lf 1876141) (lf 50033349713947) (lf 3342709) (lf 1876141)) (node (lf 11289668611578937106466) (lf 1612345298024710182) (lf 117659421818926) (lf 11289668611578937106466)) (node (lf 846779546229620890) (lf 136905641320629) (lf 16644833376) (lf 846779546229620890))) (node (node (lf 32437673615371) (lf 794701) (lf 3473729) (lf 32437673615371)) (node (lf 126456052433063) (lf 68725987057693) (lf 86871619387416) (lf 126456052433063)) (node (lf 12685058227) (lf 9150666052578913616040) (lf 16644489270) (lf 12685058227)) (node (lf 103916399665309) (lf 1711436585663037532) (lf 138554572243056) (lf 103916399665309))) (node (node (lf 10478164998020038606868) (lf 7852499029) (lf 3391835) (lf 10478164998020038606868)) (node (lf 102816082665643) (lf 6376087639) (lf 102265050841116) (lf 102816082665643)) (node (lf 828762948696850582) (lf 68727060930605) (lf 119860592590926) (lf 828762948696850582)) (node (lf 1876169) (lf 2040049) (lf 1876169) (lf 1876169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16fc2f2c2570b19 0x9d414c45e78bba 0x134c24a45e9841a 0x10962698424892b) (w 0xdc14d45eb88b6 0x17be269845a8bdb 0x118a2f8c00b04a1 0x106c2304463883a)) (q (w 0x15a22f9c42d03e2 0xc7c1a345f580c6 0x17e613a829e8bef 0x10ea15bc2b70405) (w 0x109424345fb89a6 0x17fe26d83f68bfb 0x1806045842d0836 0x180e20f84d107ed))) (q (q (w 0xfdc24384d309a1 0x1136269844c8c0b 0x126a303c2610a49 0x182619f849b8832) (w 0xb2a21dc5ef0875 0x6240c1460b846a 0x183e109824e8c1b 0x60a308c0eb06bd)) (q (w 0x1752309c035029e 0x1074217461584c2 0x10cc26084ac885f 0x41409843818702) (w 0x185e065811e895b 0x141a30cc2610b55 0x174230dc5ab05ae 0x73c283461d87f2)))) (q (q (q (w 0x27400a809a8c3f 0x54403a81c28c43 0x189613085708c47 0x18a61fd86278ad2) (w 0x16fc315c2610bb9 0xfec317c3f90c5b 0x18ce01281828c63 0x18d617b82f90b21)) (q (w 0x168a31bc0770599 0x18d631a859305fe 0x146231cc0630111 0x146a31dc2f705fa) (w 0x18f631d85a30606 0x27a31fc0f90241 0x7440f54641808a 0x190e0b383c883d7))) (q (q (w 0xd22322c44d08b5 0xeec1d8464781ae 0x7bc2f5808a8c93 0x193601d80988c97) (w 0x1532327c0090135 0x122a29ec53d0012 0x1946230848b891a 0x1122329c4b508e5)) (q (w 0x133422e4417882e 0x19560f784498996 0x11f232bc2ff0a31 0x106c22a465989a6) (w 0x1976266844e8cb7 0x196c2414427884e 0x193632686348cb7 0x10dc0fc841508d9))))) (q (q (q (q (w 0x135e26b83f68cbf 0x1986176822f059d 0x15fa156c2ad056d 0x10fa15bc5410012) (w 0x199609186638832 0xc142c9466788be 0xcc04c466985f6 0x160400485428cd7)) (q (w 0x15f4004853e8cdb 0x150a336c66d05f2 0x1682337c53f05f2 0x15f2338c52b060e) (w 0x145a339c515060e 0x19ce3398309060a 0x19d62da82f70b49 0x19de2e082f70b61))) (q (q (w 0x116c33cc4d30889 0x19f609c81b08cf7 0x10a423bc4c308ed 0x11d626984748cff) (w 0x1362214c4170851 0x10fe1fb843f096a 0x107422046818246 0x61a341c1230883)) (q (w 0xbb4101468581ae 0x1a1e26684ca85db 0x7e220dc41b0859 0x105421b468988ce) (w 0x6c0e04415816a 0x1a2e07f8437838a 0x146a346c0750cd5 0xeba347c30705f2)))) (q (q (q (w 0x19440f74691866a 0x15a417c85648d27 0x1a5e139829a8d2b 0x60a34cc009013d) (w 0xe0405a469b8036 0x6c432e84468703 0x10404c444782fa 0x1a7e18f83708d3b)) (q (w 0x262350c66703dd 0x133423f46a380ee 0x1a9618f83b288ff 0xd2a329c6530855) (w 0x14fa353c0d306ae 0x94a29fc50f060e 0xc1c2ca46a98016 0x195c28b45958a3e))) (q (q (w 0xc1c18185908caf 0x35c09846578cae 0x7440e7850a8d57 0x7bc2f784d08d5b) (w 0x1abe0ee84d187ee 0x1ac629483030b5d 0x1ace29483090b19 0x1ad629483070b3d)) (q (w 0x145a35bc5f30115 0x1a3e347859305fa 0x1ae62db82fd0a41 0x1aee29383190a45) (w 0x16f435ec3190b71 0x16d235dc6bb05fa 0xeb235fc51f05fa 0x136a360c32f066a)))))) (q (q (q (q (q (w 0x52c0c144db891a 0x106620c84b28d87 0x14142e082d90b45 0x129626984a48967) (w 0xb42269c66703e1 0x134a333c22104c6 0x116c0f846c58196 0x130c25c441f883e)) (q (w 0xbdc36282b68973 0x11240f642b785f6 0x774363c3e30893 0xd8c25284c88d93) (w 0xe36199838c8d97 0x1b360ae81630385 0x19160f686450361 0x168a367c1c70ac9))) (q (q (w 0x101a368c5810602 0x421886d3898a 0x3d407d86d5816a 0x12de26684b681f7) (w 0xcfa36bc0f90249 0x116c0f746d9818a 0x48421d81ee8db7 0x236fc1d10dbb)) (q (w 0x1112203c409080e 0x107e0bd8409883e 0x7ba222c1110215 0x19541f146e183a2) (w 0x102620481788dc7 0x13da372c0830151 0xbec2c646e7831e 0xbec2bf46e98b7e)))) (q (q (q (w 0x6d2368c6d105ee 0x107422b46eb827a 0x115e0c784e8883b 0x1322191c32f0645) (w 0x96c2dd46ed889a 0x160417c857c8ddf 0x19a431a82350de3 0x1bd6130858a8de7)) (q (w 0x1bde17d82fd0a29 0x1bdc2c083090a35 0x1be631e82350def 0x191609e81cf0c89) (w 0x94237dc26109e9 0xbf428846fd8122 0xba417646ff8aa6 0xb42176c2cb05d3))) (q (q (w 0x1bd42c0470180ee 0x1bc633486f08e07 0x1c1603d827305a1 0x5e2383c0190131) (w 0x143a33dc1ed0cf6 0xb32287c54305fa 0xbf4291470980f6 0x12d4254470b8b72)) (q (w 0xda4229c4530953 0x16f42b480f90dd6 0x44c08b812c8e1b 0x1c46073812c8e1f) (w 0x6ca389c13d0361 0x129a229c36708a6 0x83c12944a7899a 0x1c5e18c83688e2b))))) (q (q (q (q (w 0x26238cc41d035d 0xbdc2b4471b8152 0x1dc03a871d8ace 0x16dc17b85a68e3f) (w 0x16e417b85a88b4f 0x1c8601584ec8b53 0xb42391c0770b5d 0xde41f24725846a)) (q (w 0x1ca600e82ce8e4f 0xc44383472b8596 0x1cb603b82cf05a2 0xa6c10682a90405) (w 0x86c10b472f853e 0xa7210bc29f0536 0x692398c2af041a 0x9c4168473382ce))) (q (q (w 0x126626184988e6b 0x60a261c3130131 0x80a39bc0db01d2 0xa14101473985c6) (w 0x1cf600482508e77 0xb3439fc0150535 0x1d0e03b809e8e83 0x90c31b47458082)) (q (w 0xaa415782028e8f 0x1d2e00e829a8e93 0x1ce23a6c0b70349 0x7404c474f85c2) (w 0x1b2e36583e48ea3 0xd223a9c4a906cd 0x1cdc0c3475581b2 0x119a3acc01b0eaf)))) (q (q (q (w 0x119e0fc80010da6 0x1b4e1f8816b0791 0x1d6e2c683010b5d 0x71a3aec14d030d) (w 0x197c05a475f829a 0x166c182858a8cbf 0xc8619783208ec3 0xc323b1c21b0429)) (q (w 0x9c414d46938d26 0xb3414483ac8ecb 0x294346426b84d6 0x1da611a824e8ecf) (w 0xb322fec5fd0619 0xeca3b5c2d10486 0x1814186476d829a 0x1dbe23f84d48c0b))) (q (q (w 0xb543b8c3f70582 0x89c233477385ee 0x10a404542238446 0x7740f6422782f2) (w 0x119e03c81c28853 0x6b61b481ad0749 0xd8a3bac36d038d 0x164043436386f2)) (q (w 0x17041fc85be8eef 0x1dee109829e8ef3 0xdba388c7110261 0x1dfe118877d870e) (w 0x2323c0c14d075d 0xd22046c48d085a 0x7e2216c0d506ae 0x136c23c446d88da))))))) (q (q (q (q (q (q (w 0x122418644db87ee 0xfda244c4cb099a 0xb5430244cb89aa 0x1e0e021829a89ab) (w 0xfda3c2c0170535 0x864127478789b2 0x151613085448f13 0x11e23c5c4010a85)) (q (w 0x107426e4479891a 0x92a0dac3f7036a 0x1364239c4b508e6 0x123c2318428896b) (w 0x112e232844a89b3 0xfda232c1d50361 0x10042a344b5896a 0x1e3e06d81808f1b))) (q (q (w 0x80a043c031010d 0x1334265426f84de 0x1e4610a8346899b 0x18461a386110699) (w 0x70a227c4cd089d 0x15143c544cd82d6 0xd76075835c8a8b 0xf22235c46b03f1)) (q (w 0x1e2e1d683b302c2 0xd4a2a2c5450a8d 0x38e19c833f01c6 0xce62a383ff0a89) (w 0x11f21a9c48d0905 0xfc04c447d8bde 0x15161b687888907 0xdba26cc4d90619)))) (q (q (q (w 0x113c0d845ef846e 0xfdc3b782c2889f 0x1e2610982988edf 0xf1a3c9c18f03e1) (w 0xcd432143c7866a 0xf2619a83c88c87 0xe3a1afc33106bd 0xa24369438f8666)) (q (w 0x8b60fa822c8da7 0xee21a8c32906a1 0xcb41db43b9865a 0x5060578140876f) (w 0x3f2057c0af027d 0x7cc10540fd815a 0x7ce058831c827f 0x1a3a058c0b10635))) (q (q (w 0x193431e420b8cda 0xc7617e86388637 0x3ea15bc2b70c75 0x7d411140fb815a) (w 0x88e17b84d483eb 0x2208c4110001 0x102c00044138826 0x103620680008817)) (q (w 0x2d2000c40f0001 0x10cc05a440f8862 0x2d621a80b48863 0xfda0fcc46903f1) (w 0x123421143f789ba 0x10ce26284908847 0x102a21ac4c50871 0x1304206440b898e))))) (q (q (q (q (w 0x10c62608430881b 0x7e2000c4af0001 0x121420841f9895e 0x10e6242846a8823) (w 0x7ca209c4590825 0x7dc05841f383ee 0x7ce19381f28163 0xc92058c3270161)) (q (w 0xcd436941f7865e 0x82e334820a864b 0x1192043c307010d 0x73c0f6433580ba) (w 0x89e013822688b3 0x422232c0190ead 0x71c0e184698226 0x116a242c01d08d7))) (q (q (w 0xa4045448d8c06 0x12be02d80868923 0x13061d782830765 0x93a239c4730901) (w 0xbc20944818476 0x76c20a44c58116 0x13561108250898f 0x7c226ec4850761)) (q (w 0x2342ff463b891a 0x193613183b0811b 0x6ca07bc0f70cbd 0xfc0c146698dda) (w 0x4e4306466d829e 0x84c02085f88c1b 0x125e34384968da7 0x7b2376c46303d9)))) (q (q (q (w 0xe74161448d891a 0xe3a1cec3e3066a 0x1e5e1ba8795822a 0x18ca3ccc02b051d) (w 0x9b416646338272 0xdfc1be865e8f37 0x197e131829a86ff 0xe7616c805d0739)) (q (w 0x1dc2232c01f08c9 0xec14d4771844a 0xa7400c82988f3b 0x1e8618f878a8f3f) (w 0xeb23d1c31f06dd 0xdba1e0c3c104ce 0x128a3d2c3830466 0x194418644a3882a))) (q (q (w 0xd3410e83488ca3 0x1ea6018808a8f4f 0xf223d5c1cf0d25 0xbc14947ad82d6) (w 0x1ec60e884d08f5f 0xa32017c02f03e9 0x7c24241f5840e 0x1e7e108879e890b)) (q (w 0x6023d9c0250cbd 0x6240f647b5829a 0xbbc17582028f6f 0xdd4123879485df) (w 0x6240f8479586de 0x1eee1c1836e8f73 0x1ef615a82ab0405 0xb323dfc359068d)))))) (q (q (q (q (q (w 0x8cc3be47c180e2 0x103c21a80fc8efb 0x135c25c839e81fb 0x10d60a58186873f) (w 0xdc23e1c16b078d 0x12941b147c5862e 0xf5c1a181848f8f 0x136c13281f48687)) (q (w 0xf5e13b83b283eb 0x136e12382450595 0xec23e4c14d0385 0xeba3e5c3bf028e) (w 0x1f3e1d687cd803e 0x93a3c7c14d0f1d 0x7541ce47d18462 0x1f4e3ca872a873b))) (q (q (w 0x182a3eac213068d 0x8bc30747d78502 0x1f6e117872a8fb3 0x1e623eec115020d) (w 0x8d43e94799854a 0x1f7e17782ce8fa7 0x1e2410980190539 0x1f5e14287d68fc3)) (q (w 0x183a3f1c20f049d 0x8c43dd460f846a 0x8d4394860a8f77 0x10e425e83b68e53) (w 0x90e121873a876f 0x56e0ad827d076d 0xf7a13ec2750f05 0xb420adc3e502b6)))) (q (q (q (w 0x93a1efc27700f6 0x9d414d44bd852a 0x1f960a881c68f07 0x1dea3f3c2770f81) (w 0x18423f4c01d002a 0x1efa3f5c347043e 0x5440e147bf841e 0xa623f7c06f0fdb)) (q (w 0x17416147f1841a 0x1fd618f86108fe7 0xf9c1e480bd071d 0x1fde130855287cf) (w 0x1fe60e481c50a91 0x1fee1fd82610ab9 0x55436347fd8ac2 0xfe40a0856102a6))) (q (q (w 0x153c2af844304ca 0x98c13c879d03f2 0x6c416282c3047a 0x15542a5844d0cb2) (w 0x50602e86db0542 0x54e0f786e10ff1 0x154c201825b0ab9 0x3cc09041f984b2)) (q (w 0x118c2208153047b 0x196622d86e082a7 0xfda36dc4010abd 0x154c17c87f982a6) (w 0x1b6c2a987fd0db6 0x20060e784d08fff 0x1a403a84fd0a92 0x1b6c2a982f90ffe))))) (q (q (q (q (w 0x136616f84d88fff 0x14f23fbc7f70ab9 0x14f63ff81f983f2 0x7240e881c30a91) (w 0x154403b87f88fff 0x93416847f98446 0x1dc401c273053e 0x3c3fc82f70aa2)) (q (w 0x14f42a78041023a 0x3ec2ad47f98ffa 0x55c07080cd0efe 0x7c409081230ac2) (w 0x116c220815303de 0xc8c101860307ee 0x3c3f0820d0ab2 0x4742aa854b0aae))) (q (q (w 0x154417b8269053a 0xa6c00e827504e6 0x14f42a780410542 0x1b6c2a940cd8ff2) (w 0x71a066c0cd02a7 0x3340fc453d820a 0x7e618f8374819b 0xb642a983fd0ac1)) (q (w 0x1dc2a8454b85ae 0x5043d5455785ee 0x15442a4854b039e 0x1dc03a84fd0152) (w 0x18842ab830b00d2 0x153a0a0c153019a 0x15420a9c2f90082 0x154c16982d50c6e)))) (q (q (q (w 0x50404f80190db6 0x1fec2a94549819a 0x5043ff454b8db6 0x138c152854e8aaf) (w 0x27a310c0330082 0x154c066814102a6 0x155c34941538db6 0x152c2b08549002e)) (q (w 0x3340a0809f0c42 0x50636d855302a6 0x75c0f6815907c5 0x5660e481ee82a7) (w 0x80a2a4c0610821 0x71a179c2f505e6 0xeb217ac1c502be 0x80a2a5c2870502))) (q (q (w 0x4140e245578fa2 0x1dfe18f854a8c43 0x4b23d5c0a7009d 0xcc04f47f98266) (w 0x37409847fb80ee 0x1e943ca47fd8e22 0x1ce614287388f4b 0x111609784450261)) (q (w 0x94a3ffc0d30691 0x91411b48058012 0x20261ba880786e2 0x1e5a405c0eb01b9) (w 0xf5a3cbc7a3063e 0xefc1d7480d82a2 0x3cc36e480f828e 0x11040904811838e)))))))) (q (q (q (q (q (q (q (w 0x16c18180889027 0x19841078202902b 0x3cc12383728cc3 0x6cc30586f90406) (w 0xec42268321050e 0x7b42de845b0766 0x6c02a86bf0c8a 0xa7c106829b0fd2)) (q (w 0x1a3c37b8273002a 0x15a40388505039e 0x13b20d9c63d00f6 0x19160c785bf0572) (w 0x9cc00a829b0366 0x6ce37f868f0c7a 0xdcc1f180f30cd1 0x1492334c321076a))) (q (q (w 0x98428d481787f6 0xb3240dc5251033 0x314091481d85d2 0x2086021868e903f) (w 0x13240c384950db1 0x1b661ff8528892b 0x208e28d82610a4a 0x209614d801505a1)) (q (w 0x1bda413c3b507b1 0x10c42384829849e 0x1e2415585be8863 0x1bdc347882305fa) (w 0x11c63de85be8557 0x1fa439a882b845e 0x18f441182fd0f12 0x20b637b868f0d7e)))) (q (q (q (w 0xd1c10f87d90405 0x1da4155882d03ee 0x1a3c35f82130f12 0x20a2155c63d0dee) (w 0xa6431e86f71056 0x208c17e86bf0d1e 0xec40ea86688f13 0x1ec00d85690766)) (q (w 0x170416982ef0a0a 0x136c17682cb00aa 0xbf435f822f0ed6 0x1e2410682ab1046) (w 0x136e31e868f0dee 0x1be43eb873f0e69 0x83426d82030c7a 0x1afc34786f70f12))) (q (q (w 0x152c3c284c08cd3 0x80c33483210a97 0x83415586bf09b6 0x136e34786f70f12) (w 0xa6c334c2850599 0x143a39ac0170036 0x15a402c870d0ffa 0xbf435c86bb0e16)) (q (w 0x143e0e386ff1046 0x1baa0acc1590385 0x10740ac856900b2 0x3cc1b484ab08c6) (w 0x1bfc110824d0a1e 0x141400a882105a2 0x16f414282eb0536 0x1aec385882305fa))))) (q (q (q (q (w 0x1cd415586b909b6 0x1a3c31e86f70f12 0x54238829a82b3 0x18f435f8159059a) (w 0x1a3c100882305fa 0x1be43eb882482b3 0x1bdc347863d02b2 0x8bc3d2860a82b3)) (q (w 0xbae1ff85be850b 0x1c9a238c82305fa 0x75423885bb092a 0x1ec00d81b30ad2) (w 0xb4c1778505002a 0x170410282d10596 0xbb414286bb0e16 0x8340ac8203045e))) (q (q (w 0xbf435f868f0f12 0x1bdc31e83231046 0x56615586b909b6 0x17020d9c18f0d89) (w 0x9cc0ac428586c6 0x12720acc68f0c7a 0x110409242ab8d06 0xbb607c86de824b)) (q (w 0x2436882730e01 0xd8e0ac811d0416 0x1d1c238c6690405 0x10414d829f0436) (w 0x474105827300ee 0x16d40ac80090da2 0x63c33d436386c6 0x12760af81e8892b)))) (q (q (q (w 0x73c24a44ab822e 0x143e0c7840889b7 0x56436887450de1 0x1b94166460b86c6) (w 0x125409c81c30032 0x27c01984ed004a 0x5641b1856900f2 0x18f401f81408c7b)) (q (w 0x15a41b18079013e 0x1040ac463d82b2 0x19a438f809e8cd3 0xd8c31e86350cf7) (w 0xd8c33d463d82b2 0x5c0e1467b82b2 0x1e4347c09f0d07 0x18f40e4867b0c6a))) (q (q (w 0x18f62b4836302b2 0x18f40ac871f0135 0x2dc085463d86c6 0x19ee22287fd01ba) (w 0x1ae61b182530c15 0x4f40be86790cb1 0x80c13585c10b7a 0x1ae41078345103a)) (q (w 0x8bc22280c50cf6 0x10401285b50de6 0x5401f85530032 0x564305863d034e) (w 0x182c0ac873d06c6 0x19661b181590e86 0xa6c35cc04d0151 0x1a400d801d0306)))))) (q (q (q (q (q (w 0x182c12982130cf6 0x196431a863d034e 0xd8c0ac809d013e 0x8c415680a88c7b) (w 0x1a400e829b04a2 0x18d431e809d013e 0x16d41b1860b0cb2 0x63c20f42ad82b2)) (q (w 0x18d402082ac86c7 0x562156c1590cb2 0x18f6368860b8e8a 0x56432cc0410d45) (w 0x85a351c6f10da2 0x9c41d946bb84e6 0x1b5608686d48d7f 0xbe417d860b0af9))) (q (q (w 0x1ba2305c6d1055a 0xbec2be80a90572 0xbbc16646df85f2 0xbec2c286d10dbe) (w 0x9cc14f829b0436 0x56430580910126 0xab417c82fb0afa 0x11c2305c6a30da2)) (q (w 0xa7c14d876b0436 0x1b4403b81588dbf 0x11c63b584708dcb 0x27a374c0d70309) (w 0x182c375c009007e 0x70c2b246f782b2 0xda237cc1c903a2 0x8841f185990736)))) (q (q (q (w 0xb4416980f3020a 0x12943438709038e 0x4f422d845d0aca 0x125637c849503da) (w 0x12542d083f90b3d 0x1bdc2a7802508ae 0xcc2748019002e 0x5643058009013e)) (q (w 0x125615682f90b3a 0x168422b86f90d8d 0xb341da83e905a6 0x6401984950762) (w 0xab417c854f002e 0x5643058009013e 0x182c00487450dee 0x115e0ac807702b2))) (q (q (w 0x1c8a24ac6b90305 0x125433d82310f7a 0x1fa400d8075013a 0x169400e829b00d2) (w 0x5643058009013e 0xbe417b84570b22 0x564305873d055a 0x56417c85910082)) (q (w 0xab615682f708ae 0x56402087e90131 0x36222bc6350da2 0x12561a3834d01d6) (w 0xec18d82b90e95 0x5640c784eb0b5e 0x10404e431b8c6a 0x18d40ac831b056e))))) (q (q (q (q (w 0xade22b85a70b46 0x56402287590131 0xc6e22b8635055a 0xade18d82b70aa1) (w 0x154a18dc0f90b71 0x48c06280cb030e 0x73c0f7845b0bf6 0x1c7c034801b0a0a)) (q (w 0x115c2d380410132 0xbdc2a1863502b2 0x154a15bc2ad056e 0x120c0ac44578c8a) (w 0x129615b815900ee 0x71c11a831b0ad1 0x17ec09080f305a2 0x13b40c781f108b6))) (q (q (w 0x26401980170032 0x5642528553056e 0xada18dc2ad0a86 0xc6c252c15900ee) (w 0x1bc4372869c8637 0x16da18dc1590636 0x1f741b7459d892a 0x1dc04d436f86ea)) (q (w 0x129404c81588b43 0x169602084e8894b 0x182e0ac80950905 0x1b3a322c2130699) (w 0x17ec09080f301f2 0x8d40f8859908b6 0x10400c820b05a2 0x5c18d82f9031e)))) (q (q (q (w 0x182c0a082b7012a 0x169204ac1590d46 0xc6c17c80950066 0xcfa04ac4a502b2) (w 0x2542d0420b840a 0x125204ac2b702b2 0x125c1f142b78426 0xec418b83b5067e)) (q (w 0x1240bb431b8766 0x108c20b84ed00fe 0x16fc22a84510572 0x16f409e8335088e) (w 0x15416c81d50636 0x23c14f82050536 0x32c2d1809502b2 0x154c3bc82ad0a86))) (q (q (w 0xab43ab85a70a0a 0x12604a8159011e 0x20203fc3f90b5d 0x4f40d884550846) (w 0xb7c0ea831b0b5a 0x32c02a807f0cee 0x154415682f70a82 0x81402482f70a06)) (q (w 0x742d38757053e 0x1fa438f80690036 0x56404782ad00ee 0x19a404f4049812a) (w 0xe8a024c1590092 0xbdc275407f896e 0xbdc2a0408189da 0x4f40bb431b8a86))))))) (q (q (q (q (q (q (w 0xcc43ea85c282ef 0xbdc2a843a3865e 0xab418d44238aa6 0xa5614a82528637) (w 0x16b221dc43b023d 0x16ba223c5bd05ee 0xd2a228c5bf05ee 0xbec2da44978426)) (q (w 0x87414e42fb8b0a 0x12431e44a5843e 0x15060ea85068093 0xe921f8c3f10f85) (w 0x129c25b83690cce 0x150e18c8617087a 0x1aea2d0c11b071d 0x12404a81590126))) (q (q (w 0x84423845a58da2 0xa72238c29f0536 0x9cc23842118422 0x24436882fb0b4a) (w 0x2540ac80490126 0x200c1fc845085f7 0xbec04a80930122 0x7da2d2c1590092)) (q (w 0x24440145ad84ea 0x12417d80950126 0x7c14d45c382b2 0x72404081c30572) (w 0x1b840f7818f0e3a 0x17ec22d84510d8a 0x24c04880cb0246 0x564024831b012a)))) (q (q (q (w 0x9341b740818b86 0x53c00f8323053e 0x20406687570296 0x25404982ad0b4e) (w 0x1242e1815905f6 0xa04252855688a3 0x84c3bd87e10696 0x2540ac809308a2)) (q (w 0x19dc024867505f6 0xd32140c5a50b86 0x1146109877b0b5a 0x1d5c0a582ed0e39) (w 0x11442d38081019a 0xc6c33b82810b52 0x25404982ad0b86 0x16940ac804905f6))) (q (q (w 0x3cc0e486dc8103 0x1c74066c1c70386 0x125418b83a5027a 0x84c04882ad02da) (w 0x9d4223801f04c6 0x56404982fb0ef6 0x48c21e84b7012a 0x12418d8081018a)) (q (w 0x60c0c484d28503 0x1dec00f82810846 0x2540498081018a 0x56402482fb0636) (w 0xc641b785a88503 0x52c2d380c5067e 0x8140a784470646 0x1d5c00f829f049a))))) (q (q (q (q (w 0x204156828101be 0xbec04a81590126 0x31418d82ab0092 0x24c17d88030102) (w 0x2540ac80490122 0x124156866e8093 0x1dc00c809e8103 0x62406284d281bf)) (q (w 0xb4400f8183030e 0x1bc437982508503 0x8f40e342ab8092 0x143c22d81390bf6) (w 0x9843bc42ed8f26 0x8f41b942fb83a2 0xddc1bc85b90de6 0xc6e13080810092))) (q (q (w 0x6340638177076d 0x10e425083510166 0xf841c8827f0482 0x20419b831b07ca) (w 0x19e42fd85b30aee 0x106422e868708b6 0x1de417d81ef08be 0x48c04040b384c2)) (q (w 0xbec0f7845b0bf6 0x32c05985b6818f 0x154c1308081018e 0x48404040b384c2) (w 0xbec0f7845b0bf6 0x2440498280818f 0x3e42dc86f304a2 0x18d43788095018e)))) (q (q (q (w 0x2cc13080810092 0x5c0c0409182b2 0x60a04ac1850127 0x70a059c019003e) (w 0x52c06640c78296 0x1a540ac80790102 0x33602486350122 0x16e40fb85430b39)) (q (w 0x16f41688235049a 0x4e40a8801f01e6 0x20415681c3038a 0x18d4048869500f2) (w 0x56437880cd0aa6 0x1b2a0bbc2610092 0x170418c828186f2 0x7dc24a83ef0b6e))) (q (q (w 0x8d412682d30b72 0x16f416882cd0442 0x1e41568151003e 0x33431a80910d2a) (w 0x98402481590de2 0x72440881770392 0x56403c808102ee 0x12431a80910d2a)) (q (w 0x1e423481c68103 0x27c15582ad002e 0x24434a80790102 0x1a0c024863502b2) (w 0x1a5403c8081013e 0x12431a81590122 0x166c17c85ba8103 0x16da040c0810092)))))) (q (q (q (q (q (w 0xbe417540918196 0x641d840cd8102 0xffc066859e82b3 0x6ba024c0490102) (w 0x16ba040c13b03a6 0x33617f80490802 0x12209dc13d09b5 0xde41f041778802)) (q (w 0xaae03a809e83a7 0xab61b8824506e9 0x16ea17dc25b0ac5 0x2442a942ff84b2) (w 0xc6e0ee85048123 0x15c429280590a0d 0x10e61c283708847 0x145421ec2570a35))) (q (q (w 0x16840e244478a4a 0xfda228c2ad06e2 0x12860e884698e32 0x19aa252c079038d) (w 0x96c28a44b780ee 0x136e28f80c289a7 0x77416c84490e4d 0x134e26985248893)) (q (w 0x190a2a1c0ff0185 0x4aa2abc3af0982 0xcc15540dd81ba 0x27400480da8557) (w 0x167600f82d081b7 0xd322d0c7a70429 0xc7c1a445a5863e 0x16a60b181c08b4f)))) (q (q (q (w 0x4aa2d6c01d0761 0xd322e1c0ed01d2 0x9842e345fb840a 0x18d612d85dc8c17) (w 0x18f6080838906e1 0x190e07f870f0389 0x1bd22d4c15d0b51 0xb5c285466784b2)) (q (w 0x29404e466985aa 0x15fc12b85aa8cdf 0x19de13a82168ceb 0x8e6168876b0471) (w 0xb06160820508e5 0x11ce38186670ddd 0x1632134c2690405 0xb7c2d8467984b2))) (q (q (w 0x2022334c6690a06 0x4141ba4695820a 0x19361da864c86eb 0x12ca34ec0750135) (w 0x16b43f644b38cd2 0x19a61bc85228b5b 0x170a351c1010871 0x1462085c0b70216)) (q (w 0x86c2fb46b985aa 0x34c1b7421f843e 0xecc1df815109b6 0x2a367c31f075a) (w 0xd6c1a4825101a6 0xefc10184db0462 0x1f3418f851f077a 0x9ba368c20f063e))))) (q (q (q (q (w 0x1b4408a87a30462 0x9ba368c20f0a3e 0xc7c28f86d1055a 0xd6c1a4426f841e) (w 0xe2c36784db0da3 0xefc10182310f46 0x147c13783ad077a 0x1d52137c20f063e)) (q (w 0x2dc080838b86be 0x9be13785288d9f 0x149236ec3fd1031 0x100c28d46e584b6) (w 0x145412d82590a4a 0xd54101426f84de 0xefc3e743558706 0x1bbe0c184948707))) (q (q (w 0xe0e18f83830a51 0xea41e483d30ddd 0xe0c26d81010506 0xd3400c85f701d6) (w 0x7c1d7831f04de 0x12521d4c31f07b6 0x1b7429243d3829e 0xea429586dd87f6)) (q (w 0x136c08083d30766 0xc7c1a680eb0706 0x1302080c26f0bee 0x10e41aa84db0292) (w 0x17dc1a680eb0a3e 0xc7c080837104de 0x7f41de87f48707 0x1e2c1ac82028753)))) (q (q (q (w 0xeb426d83890752 0x3ac28f801f0292 0xdc413785f7069a 0xe0c18f8101055a) (w 0x136c1c483c88753 0x2f41e1838e8713 0x130410183590712 0xab41c183a9075e)) (q (w 0xd34075810106e2 0x147c18f826f0bee 0x9be0c7863a8203 0xd6618c86090f0d) (w 0x167c27b82a50b7d 0x139c152857c8707 0x16e415284f28713 0xef608085268753))) (q (q (w 0xf4e07780eb025d 0x8ee0fd823b04a1 0xfc221cc2af0e71 0xcc41ae43f18512) (w 0x136e184808886bb 0x1ea228fc3030c71 0xccc1aa4609860e 0xd56360878a8667)) (q (w 0x7d21dbc32d076d 0xcac1bf41f58602 0x131618384c486ff 0x1e6225ac3090969) (w 0x5442d642f985f2 0xc0618087708b5b 0x18e626083c9075d 0x17da360c2d30599))))))))) (q (q (q (q (q (q (q (q (w 0x8d412846ef842a 0xfc0a781868de3 0x86611d82188de7 0x1e9c1af423b900a) (w 0xe404c46f58692 0x1bde08383708073 0xe3a1a8c4a306a1 0x30a251c371055a)) (q (w 0x16841a646f98b96 0x1a6401f869a8b43 0x8941b4469b807e 0x1c0600a81c28dff) (w 0x30a385c14d0aad 0x50c061470d865e 0xa0e14183c68e1f 0x70a07ec10d01f9))) (q (q (w 0x104a086c07b0b3a 0x78c387405780ae 0x702209c1c7038a 0x86c39d459d829a) (w 0x61a38cc29b053e 0x71a38ec0d7002a 0x4641b8471f802a 0x540c141198946)) (q (w 0x1cd611082d08e47 0x60239cc0430305 0x98c360473b81ae 0xb0c32683e28d83) (w 0x149c08085228c9b 0x16a42e1870c8203 0x16a60f081c28a4f 0xf92266c4cd0f01)))) (q (q (q (w 0x13da39fc37903ba 0xb24127417782ee 0x161406147438532 0x114e07c84528b0b) (w 0x13a6018802709d1 0x139428980290ac9 0x138c014854e89cb 0x4941fb44e389d2)) (q (w 0x32c2e841258196 0x9c436f44e98abe 0x71c1b6876c84e3 0x153e03d83df04ee) (w 0x159638583cf0f01 0x7b236fc3cf0761 0xe4c08c4745831e 0x5640c1439386e2))) (q (q (w 0x5c0ac4747829e 0x1d2e0a683b082b3 0x147a3a6c0bd0e99 0x9842c94755885e) (w 0x164e1ff859b0802 0x262263c1d7098d 0x46c21b47598d06 0x1dc608283710946)) (q (w 0x167a3bcc0190ed9 0xb6c23645938b26 0x24c37442db85ba 0x1ffa16ec0d70127) (w 0x3c4049478186ae 0x24e32380d70dea 0x1e161a483d30de9 0xf861bc865507c1))))) (q (q (q (q (w 0x1c2232ac0690cd5 0x12a41b2478984ee 0x1e660a581c68f17 0x1b423d2c05f080d) (w 0xbf424646d181a6 0x19cc11a8656891b 0x1f0e00486f08f53 0x1936343847f0c99)) (q (w 0x15f23e6c2e30fb5 0xb4203457d84b6 0x1f5e16b87f28fab 0xdba1dcc27b0771) (w 0x1e9420747db846a 0x11a607c84688fbb 0x2c41d083b90749 0x105421980b1897e))) (q (q (w 0x32c34043b9881e 0x2c624980b08867 0x193225fc4e30a2d 0x60a28bc2d500c6) (w 0x19f428b45578aae 0x3e40d7451780c6 0x1a0618c83a48cfb 0xc6426584a706d1)) (q (w 0x57c0b181808feb 0x6060a783d682bf 0x18221ebc0d10129 0xb542d748098836) (w 0x9842ef48118bc6 0x103421080669033 0xa8c12f846c80cf 0x10860c681f0881b)))) (q (q (q (w 0x14021f1c2d507c5 0x18242b0450183ba 0x614331881e9043 0xd2a411c0250f0e) (w 0x1b9c2af482586b6 0x138c01584de9053 0xb5c2fe428b8516 0x106c40a44af895e)) (q (w 0x19fe33f86088bfb 0x14aa40ac6090a49 0x7742ef46b98d72 0x208c300482b8a0e) (w 0x20b6151846c9047 0x7c406281890309 0xc42a8482f8246 0x105420645918b22))) (q (q (w 0x20c626382da881b 0xcfa419c13d089d 0x95c2c74835862e 0x1960328410906f) (w 0x1046030822b058d 0x175a088c1110185 0x175241cc57301f2 0x14aa41dc57101f2)) (q (w 0x30a28fc5750a3e 0x81c2e7483d8b8e 0x178c16f8508907f 0x210e15284f09083) (w 0x16c2422c8370bbd 0x18c2d8451f8a3e 0x1e7c30848478aea 0xcdc10983a30fd6)))))) (q (q (q (q (q (w 0x17962f285dc8f3f 0xa723f5c4650535 0x1c8c0e148498426 0x161e12b85868e47) (w 0xa9627a82a50b35 0x120a1d4c3a90b31 0x28432a484b80ee 0xa2e0b6828a8cab)) (q (w 0x1dda3ebc2f70fad 0xc0c20842fd85fa 0x104600b87008607 0x153a266c1430999) (w 0xca41a8454f82a2 0x3f605680fc86a3 0x124226ec15109b9 0xbdc2574491860a))) (q (q (w 0xc261848600895f 0xeb217bc2f70a2d 0x3140bf4517863e 0x1dde1bc85b88e03) (w 0x142a426c6630c7d 0x18fc2ec484f80ba 0x108e21184da90a3 0x6c226dc2610b81)) (q (w 0xa8432f485380b2 0x215607981ae8cbf 0x1ce242bc14b0e71 0x10c34b4859829e) (w 0x133626686388d2f 0x216e0a687370eb9 0xf8e16a848907c5 0x10d2244c01f030d)))) (q (q (q (w 0x1ac3ac47378e6e 0x217e23282cc90bb 0x10d221dc43b03dd 0x4143cc48618086) (w 0x219617882cc90c7 0x219e01f86990cf1 0x692434c2f10a11 0x8406881650096)) (q (w 0x9d442c827d030e 0xe2025c043029e 0x62441141658142 0x52c39b41a58c76) (w 0x9943404737807e 0xc841fd84cc8d03 0x13360a681c7020a 0x85c00f87b90e71))) (q (q (w 0x118c3db87468f73 0xc341f1848f076a 0x4aa3dbc2d503a2 0x14a411c13501a2) (w 0x741d9421b8436 0xfec2f148598036 0x1c060c4870090d7 0x15cc435c6e110d5)) (q (w 0x18ac39b860308b6 0x6942a3473790ce 0xbda0d2c7370a52 0xc7217bc65d03a2) (w 0x8243d7431d8836 0x55405784430002 0xd4c25c8303074a 0x17fc26b839f08f2))))) (q (q (q (q (w 0x69c43185d70632 0x9942bd853902da 0xc74230886a8003 0x17442cf80010ae6) (w 0x18ac0d287370a52 0xa52000c5af0bc2 0x6fc14f829d0252 0x12341ac81c9040a)) (q (w 0x10d42eb8189018a 0x10c0a5886310ae 0x7b430681b0815f 0xc320aac46108aa) (w 0xd4c24582c30cbe 0x178c0e882d502aa 0x2bc2b9806307f6 0x14a42e880010086))) (q (q (w 0x178431581a50e6e 0xbc14940018b5e 0x7d410382a3096a 0xbe2ff847904ca) (w 0xbc2cf80430f71 0x42c6860308b6 0x17442e485390bc2 0x62d787370a52)) (q (w 0xe0c0f681890c25 0x74417b87b708ba 0x12c1fd85730bc6 0xc2c2d78001099a) (w 0x18ac0d287370a52 0xbe06685928003 0x19f2025c0a30139 0x116c0c3844d0272)))) (q (q (q (w 0x3e421d81ef018a 0x148c1838598815f 0x2be0e780ae82ab 0x69602485cb0e91) (w 0xd520d8c4010d69 0x9d41d941bf8802 0x2bc28441f5829e 0x1492057c5730bae)) (q (w 0x122104c59b060e 0x9a439742958362 0x8bc2e582698e62 0x1cac17181a48587) (w 0x1a5c10b82b10586 0xa54024804304e6 0xa5420086b0852b 0x1dc3cd42958092))) (q (q (w 0x916122872a8587 0x167c17bc3050b19 0x1dc375885e8607 0xc444254305852a) (w 0x12418282950617 0x1d8417b857c860b 0x11435d42f7860a 0x100414a830505ee)) (q (w 0xc1601782f78092 0x11437584c30fd5 0xc4c06880da863b 0x6c14d8757030e) (w 0x114024831d003a 0x2be057854681b7 0x36e18280db0529 0x12414ac4010eb5))))))) (q (q (q (q (q (q (w 0x12420182f701b6 0x114c06b853e81b7 0x5400d81d1030e 0x1c24166851300aa) (w 0x1ea40aa822101b6 0x1aa217bc6570e56 0x7dc1018093041e 0xde417b827704da)) (q (w 0x1cac3d4822f02aa 0x10042c98671060e 0x165432b804907fa 0xbde10480db0ce6) (w 0x1e9c220881f0a7d 0xf9418b84cf0126 0xc1c27d81dd0d96 0x8841bc84010b26))) (q (q (w 0x83c3b4824f02aa 0xb8417386710406 0xbdc16982e505c6 0x165432b80490412) (w 0x12420180db0ce6 0x8d424280ae82ab 0x1bac39586370146 0x100401f80771096)) (q (w 0x122057c1550092 0xbc0aa80af0616 0x1242008302805f 0x10c2fc402f805e) (w 0x100c30840af83ee 0xabc3a487d1015e 0xe8c10987e10562 0xbc06d83370092)))) (q (q (q (w 0x36e1398708815f 0x1a5a0aac0af0d65 0x1dc02280490986 0x1242008155005e) (w 0xbe02480af052a 0x2be02484010d65 0x6920aac22f0e91 0x12f416541a5845e)) (q (w 0x12420081a50413 0x9cc3a041a5815e 0x1ac402481b1034a 0x6c61188748834b) (w 0x69602484010349 0x12fa14ac27706a9 0x172c101428b8516 0xbde15882af0597))) (q (q (w 0x151c0ee84e90d41 0xc0e01785e30a12 0xc3c3a1820d0595 0x12417082e30802) (w 0xa52057c1a5015e 0x2bc35a41a58642 0x100435880490802 0x1e43ac40af8092)) (q (w 0x72435681dd0aea 0x23c1664295815e 0x1242018634811f 0x23c14d42cb8b1a) (w 0xc54047c273015e 0xec3a8879c85c3 0xb0e16182028077 0x12405288290851))))) (q (q (q (q (w 0x19ea171c0af005e 0x201414b869900ea 0xa5e057802f0012 0x2bc182c0410f05) (w 0x142422485dc860f 0x1b9c2d785e30bae 0xff405180a50617 0xbc05781410806)) (q (w 0x1fa4261430f8092 0xc4e02480af0082 0xc4c1908275037d 0xff416583070552) (w 0xec05741bf8092 0xff418a82f30616 0xc3c01780af0282 0x151a01dc0490806))) (q (q (w 0xa5c37385d10d8a 0x7dc3cf803b0566 0x50420182cb037e 0x172c024802f015e) (w 0x8c402082688077 0xc0c05780490e7a 0xa6c00e80990146 0x2bc1fe87e10082)) (q (w 0x9a62e581bf8092 0x1e3427b81b30ba1 0xc4c0d8873d0092 0xb2c01d82690566) (w 0x12401780af0282 0x1d3c170403b8b96 0x8220d8c0490076 0x172c3a781b102aa)))) (q (q (q (w 0xee16580490076 0x55605786fd059d 0xb0a0d8c2770c6d 0x124057874f0f9a) (w 0xec2c980cd0596 0x6ce0d880ae8077 0x120201dc5cb0075 0x164c157820d037e)) (q (w 0xec0ff81fb0092 0x23a066c75b019a 0xec15780cd0622 0x33405786590092) (w 0x6fe38382cc811f 0x33402483110361 0x201424a41b1815e 0xec057802f041e))) (q (q (w 0x1f1c22d42098596 0x175c2ee82e30632 0x178c2f085090ba2 0x8d40d881f70412) (w 0x100c18881550442 0x28c16580cd07fa 0x2ba0aac049015e 0x6c60aa80cd096e)) (q (w 0x17742f182950501 0xb9c20185090bae 0x9dc16682d305ca 0x93c18b822100ee) (w 0x12410782090ed2 0x554165803b015e 0x7f40d24209819a 0xee10480cd0076)))))) (q (q (q (q (q (w 0x12401d82350e59 0xee16580cd015e 0xea0d2c1b30199 0x33402481a505ca) (w 0x2417685468077 0x4ec2b980790136 0x157c2f085090056 0xb2c057802f0b3e)) (q (w 0xb9c01d8155011e 0xbe0bb80cd0092 0x2bc0178077037d 0xbe0d88155019a) (w 0x157201dc3b50d8d 0x1004017408f8e7e 0x213c2d8402f8092 0x26e01786008093))) (q (q (w 0x1702057c6670b71 0x95c2b440cd908a 0x55601787b08277 0x18e2092c02f0249) (w 0x11ca0bbc0c1065e 0x19a429241a58802 0x6ce12b85c08363 0x18120dfc7770b75)) (q (w 0xbc4004209805e 0x9a6017830c841b 0x482140c5010b1d 0x51c2a14295887e) (w 0xbc14a8338828f 0x7140a381c2852b 0xa5e0218186828f 0xa6c14e82630581)))) (q (q (q (w 0x1bc3e442af805e 0x158c09d85708583 0xb0e06988248277 0x153427386510f25) (w 0x1702165c02f0b02 0x6cc2c741bf837e 0x173c065855c8367 0x173c092855c85c3)) (q (w 0xb8e01786b6824b 0xbc3b742ed804e 0x22e017808a85e7 0x222146c02f0519) (w 0xbc1624089805e 0xa460178290858b 0xa3a149c02f0525 0xbc163428f805e))) (q (q (w 0x92e017824a858f 0x1aba181c02f0c95 0xbc3494307805e 0xc3601786028617) (w 0x135a187c02f07ed 0xbc2654311805e 0xc5601785fe8627 0x6d218ec02f0f0d)) (q (w 0xbc04641b5805e 0xe76017839c811b 0x1fca1cfc02f0941 0xbc1ac43a3805e) (w 0x9be017826e86b3 0x11a21fbc02f089d 0xbc2684429805e 0x110e017864c887f))))) (q (q (q (q (w 0x10ca224c02f0fe9 0xbc26c4433805e 0x89e0178226889b 0x18ea227c02f1065) (w 0xbc1f14453805e 0x6017800087c7 0xa42017c5fd0629 0xa2c288429188f2)) (q (w 0xefc061428b89c6 0x196c1d143bf8f9e 0x1156405812a8747 0x11b2234c18f05d9) (w 0x17ac04442a7854e 0x12360c482e28903 0x60c14d81610505 0x122c134416187f2))) (q (q (w 0x38436a428388c2 0x48c09080050006 0x10bc220808b0112 0x119410b400382ae) (w 0x11360c4844c842f 0xd42232c3ff0bc1 0x7ba1a8c39101ca 0xe23181f10006)) (q (w 0x12862318441105d 0x6120b0c16107b1 0xa740b0821d06ba 0xc4a0b0c2b9033a) (w 0x3e40da421d8d0e 0xd760a5871e836b 0x4da25ac12904a5 0xe142284137872a)))) (q (q (q (w 0x994179438586e2 0xb1e13282c688a3 0x175a25bc67f0525 0x67c06144bd8632) (w 0x194c125419f8342 0xb6422141a18116 0x12fe23c82928497 0x222261c003061d)) (q (w 0xc4a265c3150836 0x1bb4187407f80fe 0x133e3a9831c899b 0xc72268c2d504d1) (w 0x83c3b444d78952 0x133e11284ce89b3 0x224045802d00ad 0x87610e83e480af))) (q (q (w 0x872148c2910629 0x18ac2dd421d83a2 0x60a1f2c3f907fa 0x171c387883d02c6) (w 0xc1c2ef44e381a2 0x138c0f184e98a0e 0x6c06383e587ca 0xf961f280ff0382)) (q (w 0x20f436181970bb9 0x34621a80d107ca 0x35c00c83210ed9 0x26a1f2c1050f6a) (w 0x149406884e3804a 0xda2068c0d1007e 0x72421f436989ae 0x1406426831c89af)))))))) (q (q (q (q (q (q (q (w 0x22229fc755061d 0x62c0c681cd0fba 0x114c21f842f005a 0x22a2a1c30f0136) (w 0x39c2564547804e 0x7122b1c105025a 0x89a0f3c1e700d6 0xac2874227831e)) (q (w 0x6540a181828afb 0x12de01884b68b2b 0x4ac2ccc1330185 0x16da0a1c1431046) (w 0x1b0414745c78d7a 0x17ae18884770412 0x149429581b10721 0x17f615285ba8bf3))) (q (q (w 0x146a2ffc82b03dd 0xffc23946018d72 0xdc2302c4010c07 0x22c292460d820a) (w 0x18ee014809a8c23 0x192e07486cd0185 0x2432780150139 0x14ac0e985228c9b)) (q (w 0x74e186809b0992 0x18ce046863307ed 0x21040f6844308b9 0x78c0e480550b5e) (w 0x1c3434588630a9e 0x6540cc885b0642 0x184c01a81890aca 0x1422221c5e3029a)))) (q (q (q (w 0x1bc1da88410d92 0x1a1418f846b09ba 0x184c01a81890aca 0xfec27b85e3029a) (w 0x110c27b454f87fe 0x110e1ff83fb0a9e 0x74259803b0e95 0x14f40f181c900f6)) (q (w 0x3a406181890d16 0x60c42d85950642 0x5340bb8557030e 0x170401a83ff07f6) (w 0xee22184ed07f6 0xed428284b30d91 0x11ac26e806f00f6 0x155c0c1831f0312))) (q (q (w 0x13b401d80350d0a 0x5341fd84430b82 0x192c0c3403b87fe 0x44c0a681590e8e) (w 0x16ba221c7c90ebe 0xed419283e30f12 0x7422143e38392 0x11340c144438e96)) (q (w 0xf8c16084110a12 0x9f41c142c1829a 0x5dc22182c10542 0x11c17585e3029a) (w 0x100c1ff83fb0076 0x11e0c484528077 0x5de1ae81130821 0x3cc1f2843b0671))))) (q (q (q (q (w 0x60c06281c906ba 0x60c208814d008e 0x1632160c14d008e 0xd7408985850336) (w 0x1d743da841102c6 0x1c3434842c18582 0x1d7c089864b07c7 0x10ee0b180e9029a)) (q (w 0x5341d783eb0ac9 0x1376342800a889b 0x146427d824b0a55 0x116c22e84250112) (w 0x15403d807503da 0x72421d83eb03c6 0x110c0b3870d0312 0x61c0c180e9065e))) (q (q (w 0x137412941ed829a 0x1a2c311885b068a 0x110c0b3870d03da 0x61c0c180e9065e) (w 0x21643e441ed829a 0x5340c181ed089a 0x4241b685f083db 0x5dc1ae803f07ca)) (q (w 0x15121b6c1ed0ef2 0x74a084c109063e 0x7f408480d1020a 0xfac1b683cf0792) (w 0xfc0bb83b502d6 0xcbc021844306ba 0x9420881c90ef2 0xee01d82c103da)))) (q (q (q (w 0x60c0c3843b0f91 0xf8c0614109829a 0x74e15482f682ef 0x9120f6c3bb0759) (w 0x2411d4245848e 0x91e082812c8477 0x58210bc043042d 0x4141c2403d807a)) (q (w 0x46e08d838c82c3 0x1c32154c0f10695 0x12da0f0c1e503c2 0xa427541e584c6) (w 0xbde1c785ee8583 0xd7613a81510765 0x16042dc81bf099d 0xb542c7436d8b46))) (q (q (w 0xeee01b8020870b 0x1ab427f81dd0ae9 0xe161c2857e87c7 0x162a1f2c1350b31) (w 0xb6c1344425907e 0x10ee32d871285b7 0x1740f7847d0589 0x17142bc800280bb)) (q (w 0xaa43da42c58a6e 0x38419d40d581aa 0x53c38e40e181ca 0xaa618f885881cb) (w 0x185a133c2670a95 0x106c18a433b81f2 0x11360a8853c8887 0x87e3bf821f0405)))))) (q (q (q (q (q (w 0x8fc08784310459 0x171c142410f8656 0x140a116c5bb0b72 0xa1616385b1060e) (w 0x6140c380f10e1d 0x9842fe40f18662 0xb1e118836e830b 0x15a41b7c1550b81)) (q (w 0x11f61cf85de8863 0x1db400e80190211 0x137603d8798896f 0x13fe00c80150e49) (w 0x141c20082610a09 0x1274310450387fe 0xe541a4449d8a7a 0xb341f48354872b))) (q (q (w 0x216413b826b075a 0xd56281850884d7 0x1b821d6c3e30999 0xf3428b43e98902) (w 0x140e42185b68903 0xe22a2c0d70b41 0x62c0f54039814a 0xe7c1cd83b68a97)) (q (w 0xc74254808106ca 0xf8413f830f083a 0xde410e824103a2 0x7ac0c6824101ee) (w 0xf8413f830f08c6 0x14e41bc821d03a2 0x15cc2eb85c90af6 0x15cc18784630a96)))) (q (q (q (w 0x15cc0d5843e8103 0x87600f823881ef 0x176a0c9c19308a5 0x1782120c26108ca) (w 0x90612085bd0802 0x9c04681a902f1 0x23213fc30f0896 0x63c266439b80aa)) (q (w 0x11960ce8182876f 0x10d22a5c15d0d09 0x39c1a5443581ae 0x45c29340e781de) (w 0x153e0c484cc8697 0x7022abc0090b41 0x35c095873b0696 0xec41e787328697))) (q (q (w 0xb3c11081ac879f 0x6b643282f104c6 0x1760e882d900b9 0x902278c43309e1) (w 0x1afc120457f8b4a 0x13d4015855c8b0b 0x166639085528b2b 0x169614982650b5d)) (q (w 0xe5a2dec26105c1 0x18242c945db871a 0xb9617282cc8bc3 0x9022f8c3b30481) (w 0xbc29446238c92 0x16bc037850900ea 0x154265402f80f6 0x192e26b84368c93))))) (q (q (q (q (w 0xfac143c2870f59 0x1946082864a8c9f 0x9642ee84030b7d 0x2412cc58d04b6) (w 0x195e3f282408ca7 0x104232cc6770481 0xa6414f83b10c9e 0x177214fc15104ea)) (q (w 0x1eb41f082010bb6 0xfac19083410bc6 0xed40e485d70766 0xf861f587ac8767) (w 0x21641d784c10fda 0xe9c1d943eb82a2 0xe9c0f283b0874f 0x157c102864b01fe))) (q (q (w 0x7962cf82490076 0xfac0f2839b0fd9 0x544294859f0062 0x796124803b0abe) (w 0x794109832106b9 0x192c09386530ca2 0xc404d412784b2 0xec1cdc55f03cb)) (q (w 0xa7c2cf82490a52 0x49e12c8653024e 0x5fc0cc81950185 0xa42af84f70296) (w 0x5fe01285cb0062 0x8c23680570a11 0xe84131827b0042 0x81419f8175074a)))) (q (q (q (w 0x9429c85c90af6 0xbc127802709ee 0x12e424c88610abe 0x88418a841b0622) (w 0xc742548365047e 0x1744120831906d2 0x3fc0bf859f0c8a 0x7dc09486530a52)) (q (w 0x3cc32885d7024e 0x222010c2590c96 0xe9416885af057e 0x8840108139003e) (w 0xc541b484b90836 0x19142e883190622 0x175c0bf859f005e 0x3fc07986530a52))) (q (q (w 0x90412c864b0252 0x26c328812703ee 0x10fa010c6530a52 0x1c32017c5710c3e) (w 0xf1428b405783be 0x1a7c12041278f42 0x5260a4824082ff 0x9020cac3c30481)) (q (w 0xec41204199875e 0x9ee18f8240847f 0x90214fc399078d 0xe640fb415182a2) (w 0xafe1d5824083ef 0x90213bc2770481 0x534120427584ea 0x53e0a78240829b))))))) (q (q (q (q (q (q (w 0x90218fc3990645 0x1e8412043238eba 0xd961e08240867f 0x9021d3c5f70481) (w 0x130412043ab8cda 0xec63d18240875f 0x9021d9c7cf0481 0x1e3c120427d84fa)) (q (w 0xf0e1ef82408783 0x9021e2c5e90481 0x1e5c12043c78fce 0x1306407824087bf) (w 0xfc227bc80d0481 0x1fb412043f18732 0x16b62d682408b3f 0x9022edc70b0481))) (q (q (w 0x1bbc12045e98c72 0x16762ce82408bef 0x90231cc7b50481 0x1d94120464f8f96) (w 0x9c613882408ca7 0x9022b2c5650481 0x7e4120415982b2 0x196e3c4824083f3)) (q (w 0x902309c6130481 0x7d412045178a2e 0x6060c0824083eb 0x90232ec8590481) (w 0x51c120465f8fde 0xc161828240828f 0xf2334c75f0481 0x1b7c120403d8732)))) (q (q (q (w 0xefe1df82408733 0x9020f6c1ed0481 0x1f2412045a78b4e 0xee01d82408cdb) (w 0x902125c24b0481 0x424120417782ee 0x35606a82408213 0x9021aec35d0481)) (q (w 0x87c12042a98552 0x19c63698240843f 0x902226c44d0481 0x394120426784ce) (w 0x12de25b824081cb 0x902135c26b0481 0x1bcc12044818902 0xf3e1e782408ce7))) (q (q (w 0x90233bc6a50481 0x49c12043eb87d6 0x90630f8570824f 0x96230fc3190dfd) (w 0x1d402086990c0a 0xcd61d1833484b3 0x1e2a1d1c82908a5 0x164233dc31d0632)) (q (w 0x102233ec0250d0a 0x13d42ae818f027a 0x1a4607983688cff 0x68a349c0610111) (w 0x3dc0d7416382c6 0x2dc07f80dc81ef 0x3ee06480fa8347 0x161432e801704e1))))) (q (q (q (q (w 0x16160a08510835f 0x30a0f5c18903d5 0xcc43c843d387a6 0x12b40fb41ff83fe) (w 0x19760e683b88663 0x1f5a0ffc32f03fd 0xe242c0432f8876 0x10ee01284a08713)) (q (w 0x16fa17cc26505f1 0x1d4431469f9022 0xfec1fc809303ee 0x155e2ab87848d43) (w 0x1c6c10a85270435 0x5c00981e101ce 0x188409581e70012 0x7dc08284ad0a7a))) (q (q (w 0xff41fd80750aae 0x1be20f0c33907f2 0x79e03a83f905ea 0x79c09482ab0745) (w 0x1a840f080d307f2 0x4a434741e18672 0x4da0f3c075086e 0x24097834901de)) (q (w 0x135c0f3413783ee 0x12fe25f83148437 0xbd209bc21b026d 0xe4c386821b80ea) (w 0x4dc08282470ac6 0x7dc2d041378012 0xf621c9c105048f 0x85420281fd053e)))) (q (q (q (w 0x3bc07380a30ec6 0x5c38683e50132 0x149c29e82f5093a 0x7fc2d081f700ea) (w 0xe4c0f0812b026e 0x30a073c1e1026e 0x34c09481ff0436 0x39e0f0813701ce)) (q (w 0xa42077c1e70959 0x164c15583830bf6 0x16920ffc0ef03ee 0x102409c84670bf6) (w 0xc4423b88290abe 0x29434e421b8b26 0x3bc0fb81ff0436 0xa0411285ae83ff))) (q (q (w 0x1e403585d7050a 0xc4c23f809f00aa 0x1ac01281fe80d7 0x10fc0f380ef0b26) (w 0x784073813709ae 0x3be052847280d7 0x78403581370c09 0x35c198854483cf)) (q (w 0x78409b80e703ce 0xde433d41378672 0x79e20085ca83c3 0x30405f83ff0df1) (w 0x79c2da860b0176 0x2fe1fc85de8177 0x80a060c5bd0121 0x2ec17441e78176)))))) (q (q (q (q (q (w 0x80e05d833e83ff 0x1ef2061c0bb0185 0x2ec177421b8176 0xa1605d881c8503) (w 0x1982148c0bb08e1 0x2ec121429f8176 0xba605d84128487 0x9c2177c0bb0e31)) (q (w 0x2ec3ef42718176 0x51e05d81468663 0xefa0cfc0bb033d 0x2ec088433f8176) (w 0x50e05d81428223 0x87a1c9c0bb07c9 0x2ec093421f8176 0x6be05d81ae824f))) (q (q (w 0xf4a1dfc0bb0871 0x5cc22940bb8176 0xf961ff857a87a7 0x8fa209c21b0fc1) (w 0x8f42524325864a 0xac615887e08873 0x15dc1f282610af1 0xaa413b872487cb)) (q (w 0x6400b867688e3 0x10042bd447f8d32 0x151609a812e895b 0x12322abc1cf10a5) (w 0x1236342873b004a 0x218a1f2c4ad07c9 0x12d41b844ad80f6 0xf7c1d9823707ce)))) (q (q (q (w 0xff41af81fb03fa 0xe9c07584030802 0x3ae13d84950afe 0x53c05e83fd0bd1) (w 0x35c13d84b7020e 0x2f6200857f01d6 0xeca1afc14f075d 0x5fc156833307ce)) (q (w 0x3ac1af8401017a 0x8da05ec27b074e 0xab40fc81e7041e 0xe2a075c0bd04f6) (w 0xe3c08c812d016e 0x53c11b824d0806 0x2f415681f902fe 0x9ec07583af03fa))) (q (q (w 0x79a075c3fd0802 0x85208cc20f0462 0x4b6200820304ea 0x9ec08c85ef03f6) (w 0x4661d883fd017a 0x41c06180bb0ffd 0x10040a781490d9e 0x17bc201824d02a2)) (q (w 0x4640fe8201075e 0x3ac05e827b0762 0x41e20183de8177 0x2ec1b583fd0402) (w 0x4b405e411981d6 0x41a05ec11907fa 0x2ec1b583fd03f6 0x10041e4410781d6))))) (q (q (q (q (w 0xb1c25b80d90172 0xecc0f383fd0252 0x41c05e825104f6 0x46407580bb06d6) (w 0x2e41ad83c881b3 0x4b419f86f4825b 0x1eec06c83b30692 0x46408381e7017a)) (q (w 0x3ac1fe80bb022a 0x34c2a240bb84f6 0x15e02b8146817b 0x22206cc3850595) (w 0x10c14840eb8be6 0x30a083c21704e6 0x4142b1864305ea 0x170432f831a822b))) (q (q (w 0x88c40c41198392 0x1df410f412d830a 0x8420bfc27b0ca6 0xa6a0c2c1e7043e) (w 0x34c061420184ea 0x8461fd86cf0dee 0x85e10482d70ce9 0x87e0fd83fb0d9d)) (q (w 0x87c061835708e5 0x17c40a482110b4e 0xfe413a835d03ea 0xab41c383b10462) (w 0x5fc0c280bb03f6 0x80a0bfc27b06ca 0x61613d827504ce 0x61410082750901)))) (q (q (q (w 0x1554001417f82fe 0xc2409180ab07a6 0xf9418e8663061e 0x49c0ca8516830b) (w 0x6562818596824f 0x4d41cb83fb0719 0xc6434841f5816e 0x1652101c59f086e)) (q (w 0x110c308421181de 0x8c621985ce843f 0x8de3f082b90f3d 0x1492133c1210671) (w 0x11aa156c0770c92 0xad42ee42c781a2 0x8140d08524856b 0xad41e282990b16))) (q (q (w 0x5c11f828903ce 0x1dac13880250082 0xab416682d10442 0xa942f541a184ee) (w 0x6842cd82ad0b2a 0x7b409c847c854b 0x20ec1b483170be2 0x1c9434c85d50672)) (q (w 0x88401986670ae2 0xab42dd82a505a2 0xc410f41ed84ee 0x166c0f6821f8a4a) (w 0x1774200855d0342 0x7441da86e28343 0x177c13b814f047e 0x188c2ee41ed8ae2)))))))))) (q (q (q (q (q (w 0xab416682d303da 0x68613b81a1029e 0x6840a887750be1 0x7b6156827705a2) (w 0x195c16180ff02ed 0x79c107864f08d6 0x1dac166823f0512 0x17c40f683210472)) (q (w 0xab40d0815104ee 0x18ec27a41778bba 0xb1418741a18b36 0xa2620085dc83db) (w 0x116c1fc86e10bbd 0xa962ee8571061a 0x29a101c2030b9d 0x13c04181e905ca))) (q (q (w 0x10dc2e1822709ea 0x20f434c85250aba 0x17743688202856b 0x4e441e82b5036e) (w 0xb4411087090026 0x1c940fb85d5028a 0x5c15681770296 0x14a101c01f054a)) (q (w 0x13d41a3824307aa 0x3742ee82270f7e 0x3fc3218117049a 0x149410180b70d16) (w 0x5c00981390d32 0x52c2ae82d10e12 0xab439281f7054a 0x3ea029c177003e)))) (q (q (q (w 0x108409081230316 0xc3422d85c508a6 0xce41f2831d0cc6 0x157439285d500a6) (w 0xab400f82a50296 0x3760d0852480a7 0xa5207dc64b0549 0x8e407d80f3020a)) (q (w 0xa94156801f00a6 0xd640ba829281f7 0x9440048814822f 0x11242ae841b0442) (w 0x1754163846b062a 0x5dc2e7831f0fa6 0x166c15681c701e6 0x68640485248243))) (q (q (w 0x4740e380ff026e 0x15742cd8177055a 0x6842ae420381f6 0x67c1ec41a18b36) (w 0x165415085dd0682 0xa7c149828d0f2a 0x11ac089824f040a 0x7c1f88009094a)) (q (w 0x434128826304da 0x5dc15682d1059e 0x67e0d084790b36 0x8d4101805308d5) (w 0x21520cfc2ad033e 0x12ec1b981d5083a 0xe9428382450bbe 0xc5c19881e703fe))))) (q (q (q (w 0x5dc2b887db09b2 0xab4164826d04c6 0x75628085d48343 0x5dc2b8813d0342) (w 0x7dc24a41ff8672 0xb4412681770e4a 0x52c1634203855a 0x31436b8571044f)) (q (w 0xce41268203069a 0x198c0fb85d505a2 0x5dc1568725063a 0xa042a085de8407) (w 0xb341018715050a 0x177a101c571055a 0xd9c1bb83dd07ea 0x1fc16783b50442))) (q (q (w 0x12a4101826303fe 0x20ec214831d0392 0x15c409e82ad0baa 0x1c920ffc33902ee) (w 0xab40ff87290342 0x6860bb8571027a 0x7fe27a84650bb9 0x7c292809b0052)) (w 0xab434c82730b36 0x298032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150621008333282426977),(1,15975330764082246860831),(16,136351992635535),(20,72543629801155368376983664),(23,131953878859888),(28,1013410532143874201),(29,102816619053134),(30,75264487744112170787610739),(35,185),(36,9298140883638609731611),(37,1013397337870090382),(41,1080984320985161840),(43,562081301574764766021884788850),(46,562999986166915101),(50,122407096840672632358789126),(51,222849156487367541195838406662),(53,41210753635845696407498759588218298414),(63,63779392602162),(64,9150639005135713214519),(67,1288077325875011610),(68,19193389082),(69,19193389078),(70,2080587798),(71,940906972121243738287561424925),(72,8486511180284925698087),(73,9150666051479267631279),(74,12349530278),(77,253974),(87,1080992568463442026),(88,1010270902270495160034423898162),(89,14161477815),(90,14905419600110310195234),(93,1058472921126355058),(94,1085494515534733454),(95,136905304801392),(96,8855473106452396498983),(97,12081004712),(99,103366643867802),(102,1135039062526771324),(104,1080966727188471920),(106,8523287577596651708530),(108,5111721883151878844492222063902798),(109,120960977658043),(110,1080981568917536880),(111,120410684514446),(112,1612345298024603689),(113,108816532138533191588528198),(114,1040432130981847154),(115,4685766513304089212805740812460078),(117,3758350362),(119,1080977171072409753),(120,8597025012095827361942),(123,94909827262511470151614491),(125,131956093640816),(126,247606446115881703097323814922),(128,1040418382992457758),(131,8080642291466648273050),(132,842273745968218226),(133,1053944579802652841),(134,120410080772283),(135,2211005499581924213504224828604426),(136,98967926169768),(138,1058448728514576526),(139,6936868843000473018281953585455155),(140,9298167922278133399613),(141,1135037413930401981),(144,5111761500860393194996253494493296),(146,8855473083357954695210),(147,9150643533480057020530),(150,76171182081800993067769947),(155,69823362131476081516896302),(157,1080987069697179706),(159,1468220762757849094),(160,12215115830),(161,72844680538322124993282214),(163,6936818041063652671602),(164,12148170866),(166,102816619585650),(167,12282388594),(168,12550824050),(169,1711543788650594357),(170,1024059),(172,16375799922),(173,7707625168855826912316079257256002),(175,103916131229862),(176,76170997623352613364146330),(177,1116996623853338792),(178,824246153520562329),(187,131956093108336),(191,1058472920454709362),(192,124259512279154),(194,100060860112927),(201,335897),(202,8486511197880870289497),(204,134155586650226),(207,8701748001008970314938574265827440),(208,594281042403671528460327452727),(209,8486344547104082747565),(210,16712073422),(214,503678055741790088286143465109240276279323),(215,124259512541298),(216,8855491084563197567006),(217,1135030265225117809),(218,481917599077490714),(223,9298240005718076661856),(233,123709622509772),(234,1080992560946044975),(240,4612203994514123972650),(242,5838921759),(243,14228750536),(245,175934276608059),(246,131948911910943),(249,194621209362531),(250,8892384613397849039017),(251,15705333875),(252,1058472919582457970),(255,8855261411978995695640),(256,118761685434482),(260,6510313560),(261,1612398074918617126),(262,483357),(264,594273485252032695143051747351),(267,8855419053355559485469),(268,70730646931632093518160014),(269,136903762043084),(270,1053962723153830042),(271,1080950779504418871),(273,68725987041368),(275,8855491100510008852592),(278,7342856270845887814182767992504394),(280,1080990361922756655),(283,8855477611153751400601),(284,1053962723422486682),(285,70730646931632093517963423),(286,20268277807),(287,134154512908402),(288,1080966175620202557),(291,8634116675671562698867),(293,1032495794575179479080858001434),(300,118210050777247),(307,20268302378),(308,193520556802136),(309,136354610241650),(311,450585),(312,986406526230118514),(314,14430134386),(315,14698569842),(317,129208120270962),(318,118761685704818),(319,2250768520160596975641),(320,121510733349021),(321,176478126571608),(323,1135043461982658749),(324,16107970672),(325,963870386419859479),(327,1540279456911474710),(328,8523382168583801094294),(331,118209782366374),(338,16107651184),(339,123314123386405014953541657),(340,129208119681138),(341,102815008759950),(342,131956093444208),(343,65289927034732198289334346),(344,1121523315909517519),(347,8523413693780991590574),(351,124808731189362),(352,8043465012764586795031),(353,1121523314097250473),(365,123323420671525002857349186),(366,127005942538415),(368,8855473083357954695207),(369,3758350358),(372,6899906535768945041562),(373,16175071328),(374,30790016819225),(375,995413729243398294),(377,50583642456090),(378,102816485294234),(379,623994324019996184319509495980),(380,103367400765086945107173401),(381,113262180835386),(382,10551974491763392094230),(383,131956428636239),(384,481935743771099215),(385,4026785814),(386,118761685508210),(387,1024029),(388,5301854230),(389,53332488683580),(390,413),(391,432),(392,420),(393,416),(394,428),(398,424),(399,15436898419),(400,15705358563),(401,842273746773524594),(402,9150580471538992431218),(407,2332717292293651395036583345496090),(410,37782326473739374294351901),(412,1425454),(413,11142315362309506523183),(417,75264229494205337832972438),(421,69823841746828046554751146),(424,911158025053400114022767231010),(425,3514715),(426,1277980),(428,517972787932479526),(430,124259243876466),(433,30239120105494),(436,58830449360938),(438,623994323983093688972834766890),(439,138553498271803),(442,1058470170803527855),(447,309519165997517728723721584674),(448,2515288693821595256373964144181282),(449,1117015867252736089),(452,8265105228602035347534),(457,132503232192687),(458,1085494518957351078),(460,1121511768352768114),(461,136351656370207),(462,940939013525403965817992208413),(463,68723436568618),(465,16644489368),(468,8634085150470546735193),(469,101167351980146),(470,138550948626488),(471,124259109585010),(475,4026982425),(476,503638508409663170661393010583121042931746),(477,7933045805483725889684),(478,1058472916629209118),(479,1013431426891849943),(480,69520134538887693346340978),(481,120410080764018),(483,120960977182834),(487,7748465774756885626994),(489,3691307031),(491,101167352111273),(496,136355885252797),(497,138550948626493),(498,67),(500,68723436412954),(501,136354609979506),(507,32989308665882),(515,1751936541212622854),(516,30790016974870),(517,1769950939722104838),(518,2028481147634597923328545819787298),(519,14315123789751604543522),(520,12617998487),(521,1121523315238363340),(522,15089887040847405711394),(523,3449143),(524,3481969),(525,3514655),(526,3547451),(527,30790016876566),(528,21475287081),(529,708174244883314844923282972703),(530,8855473096552094556231),(531,2580767),(534,1085494518957400233),(535,3547423),(536,138553499009120),(537,6912663599),(538,1040434330542137494),(540,11142819811655247192111),(541,238056548720663),(542,1008893185533534238),(543,60),(544,3547439),(546,1053944579131490446),(547,1080987069696950302),(548,517972787932512298),(549,3547447),(550,1058448728514576498),(551,517946946456313882),(552,517964540790104090),(553,56),(554,8597218666330316988586),(555,8265118744350733107257),(556,175925820325917),(561,3547457),(562,1121496924475826326),(563,986391685037965471),(564,3691241497),(566,1837523629186318402),(568,1058472920723611762),(569,16107962574),(570,3383639),(571,3449175),(572,3514711),(575,71032915230462858631528562),(577,100616052662426),(578,128657021952174),(580,116010759012502),(581,3514721),(582,1040432131183337503),(584,1288077327485624345),(586,1040455772025569454),(587,1044962121573064870),(588,3449191),(589,3481959),(590,76170997447705630625464474),(592,238056549564463),(593,9298240006267967209642),(594,986391134678106271),(595,3416427),(596,3481963),(597,1135011021960126620),(598,1058466321506164911),(599,29319808829440772280672285),(601,1135030266030686301),(603,124257364795506),(604,3449203),(606,1117021358166696035),(607,47834259308566),(608,1121520564580032626),(609,450396249775161375),(610,123623216985055448724135946),(611,15089999657227509891106),(613,253978),(614,491576),(615,486447589735653418),(616,1585335794821455960),(617,131955221053470),(618,13892698187),(619,189),(621,138553498501233),(622,120409074098346),(625,1237023),(626,7896044219949998620695),(628,138554572505200),(632,1035911480870297624),(635,124259512311922),(639,129207314800791),(647,30239925411862),(655,10552672637127211860092),(659,8375664084311025746090),(670,1058448728716075162),(671,6107389983),(673,3689646084756601061407),(675,157233854013465),(676,122407096840658888262115334),(677,8523229028602338467990),(679,1515580),(683,1414162721943052317),(690,9298176929482153582706),(702,47832447205401),(706,12214255646),(707,1035941171577012321),(712,8043744286519219970071),(713,1753174),(714,8855256894083166822423),(716,8264961083723387428887),(718,846779546565165170),(719,103366643630194),(720,1040455773099507878),(723,1058473471284396146),(724,1139513522210095258),(726,134153036587122),(737,101716571013289),(739,8634112177563386011744),(749,76171477238698530483658866),(752,157244524519455),(754,136355549659233),(755,136355549806798),(757,8080367511959618904086),(758,118761685926041),(760,124258908258418),(761,2351160),(762,8264979067335235330075),(763,71032952232058840738758770),(764,111230473644551597720403998),(766,8855446079355061403737),(767,1441290435331063920),(768,9298167939323516395550),(769,16711942350),(771,131951999328286),(772,157236001693727),(774,1062978719843836079),(775,1058472920723677391),(777,101167351930994),(778,131957099675745),(779,1360143716006092842),(780,131956025860186),(781,8855419025868775497821),(782,16980426854),(783,109412029908202684592807978),(784,1058449279075868826),(786,131953878376506),(787,131956429242426),(788,139103254822970),(789,16644964449),(790,16644964576),(791,16980508896),(792,2072800),(793,6789226010846232305690),(794,16644964431),(795,120960977617055),(796,842274297670320242),(798,1139539913509036205),(799,166033436925999),(800,968374535870169230),(801,842269349196808334),(802,1040455773166624934),(803,1044962122311065775),(804,1269791),(805,1532074),(806,113811198836895),(807,1121511768487010418),(808,15772115119),(810,10671595673),(811,102815746965618),(812,1035946125620854898),(813,120960977428594),(814,4125806660891960694058131874778857705832775714),(815,103366643654770),(817,3481903),(818,28521652262),(820,842273747041992818),(821,87971601793177),(822,846779546565034098),(823,1013397337601654926),(824,1040449725315407986),(825,100616455315570),(826,1080983771161567322),(827,1058472920119394418),(828,16644685921),(829,517973337956999210),(830,571994192503022884788084400151),(831,72542264476330953554747414),(832,111829881547431942942285874),(833,103366643630231),(834,1040432131183337622),(835,3416445),(836,1747451636638908482),(837,103366643802285),(838,102815075917977),(841,157236269932555),(842,8670987648019868377263),(843,120411020517559),(844,932341340804694166),(845,932346290217803935),(847,1135043460573380701),(849,1085496717980590253),(851,1085494517078286505),(853,1040432130981970062),(854,138548934582331),(864,120406858768467),(870,102816753819802),(872,1121523315976298665),(876,16174530590),(877,15100985398),(878,16979836958),(880,21475860539),(882,131951999180830),(883,136349642858551),(884,1040432681274695830),(888,129207314800782),(893,131951596675096),(896,824256598410469415),(897,131956429406286),(898,120410953302203),(900,120960977617083),(904,96218677321870),(907,13355960682153647882282),(913,846779546632380594),(914,1058466323049865370),(915,14020088508102268911676),(916,129207382008015),(922,120410617364555),(924,118209849516210),(925,1040432681274720431),(927,14020088508102268911645),(930,175925887426585),(934,136351858401432),(947,123707608785049),(948,129207314800838),(949,120410617782426),(952,9298240006267967332527),(953,563003285842837578),(957,1040449725517127830),(960,1085494518957334697),(962,74962256293718159898493070),(969,21475287065),(975,9150666051479267893455),(978,117570471193471488694116358),(981,67706635011892872198930580),(985,118761684885527),(989,1085496717980852429),(991,1121523315976560841),(992,120960977617053),(993,1058466322848276639),(994,129758144053347),(1001,9298240006267967594703),(1002,117570471175457090184601610),(1004,1040451924875927757),(1005,8670987648569691291822),(1008,127008090284239),(1009,127007486197961),(1012,127008023109787),(1016,972895731106570441),(1019,131956429209654),(1020,1085463729074946190),(1021,120407194804366),(1022,1035927981598785678),(1025,8080642292014457733263),(1027,8670987648019868508330),(1032,1135043460169736285),(1033,29058523178),(1035,139098825031710),(1036,138554572243041),(1037,131956429013022),(1040,10552672617331841228831),(1043,1121523865061097589),(1046,123314123386405015691821122),(1048,309515236545922655807124865058),(1050,1612413468081176614),(1051,1135020364117450849),(1052,1117021362930966571),(1059,9298140900131283918875),(1060,1040450275608486038),(1061,120408805474463),(1064,11142968456277848973359),(1067,118210050850999),(1070,846779545021571229),(1073,1058448729051619482),(1074,1139531116342124698),(1076,1139547059999432732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149401481e50ab9 0x166c00c82ad0d32 0x1bc4242402984e6 0x119a005c0290016) (w 0x2e00f800b09ae 0xa419c81a10461 0x75419c41a18016 0x61c1a2876883ab)) (q (w 0x1f6c0d0831f0aba 0xa400f801903aa 0x2e0bb800b0ae2 0x17fa014c03705dd) (w 0x1efc0cf828108c2 0x13d41f780290242 0x72426685dd031e 0x1dac0bb81f70386))) (q (q (w 0x1c94113855d0e12 0x14c15282ad0016 0xab407d81c28017 0x71c07981248053) (w 0x2c1568291020e 0x7fc2ae4037823a 0xdc2cd80310922 0x106c2928309004a)) (q (w 0xde005858b062a 0x10e2029c11d04cd 0xde01b831d0cc6 0xdc19c853d0471) (w 0x149201bc2ad0016 0x14f419c810783da 0x87c2ae4121855a 0x9cc2cd8121044e)))) (q (q (q (w 0x12fa090c2ad006e 0x34407384250422 0x98c0bb800f023a 0x26400582730b36) (w 0xdc06f8019055a 0xa409084a50226 0xc642ea402981f6 0x37e1fe85de806f)) (q (w 0x39e29281e50b35 0x44e17e84270aad 0x157401a84650c55 0xa242dd80dd01ce) (w 0x7ac2ef40dd81f6 0xab401788650e72 0x116c06e827301f6 0x39e0148571061a))) (q (q (w 0x106c292854709e9 0x108a090c55d062a 0x39c09083bb0046 0x162c15683150836) (w 0x3ec29280290016 0x262011c0dd04e6 0xcc00580dd81de 0xba073c2ad0046)) (q (w 0x28c23940ef8052 0x2c42580ef0147 0x9433f40fb8046 0x2c15680a30132) (w 0xa42b880fb01ce 0x2e077802302ee 0x8e019869901b9 0x9a40c581d90819))))) (q (q (q (q (w 0x121c0f881ef0842 0xf942e2853708b6 0x141c2dd861b061a 0x2c33580a1014a) (w 0x902014c59b0aba 0x2840f7800f0556 0x28c00780968147 0x8c019830d08b6)) (q (w 0xcc4248230801f 0x177204bc55d0672 0x3c04b80a38572 0x902007c0290046) (w 0xa84026830b10ae 0x18aa011c00b0c36 0x8c13e8849007a 0xcd42ef40238b76))) (q (q (w 0x52c132857107f2 0x16ac2328139029e 0x8c2cd85dd0016 0x186c28384830066) (w 0x3c01c85bb02ca 0x3c01c84730016 0x1d4034802e801f 0x35c339400f801e)) (q (w 0xa6020817e8047 0xce2017c26f09e9 0x131201cc3e50986 0xf94344403d87ca) (w 0x25e1f2846c809b 0x102a052c3e5080d 0xf940ad40dd87ca 0x3be1f2837e81cf)))) (q (q (q (w 0x1f5207dc3e50a91 0xf943d2412187ca 0x19e1f28066824b 0xa032c3e500c9) (w 0xf94153400387ca 0x5961f2854282b7 0xb6a0bbc3e51059 0xf94261417f87ca)) (q (w 0x67e1f28830830f 0x7ba05fc223017d 0xb8420f41a188ba 0x19a20eac55d0672) (w 0x2fc2ee41d980de 0x2c2d582010542 0xc8205fc2890b76 0x2fc00a835d089a))) (q (q (w 0x17c4102883483d7 0x5f415c81390532 0x177420b849909ea 0x7541708311031e) (w 0x942e781eb0672 0xec2ae80bf0032 0x28c3f041d58492 0xf442ee40a383aa)) (q (w 0x5ec11f80c5092e 0xc4420484170272 0x28c27a818f0fc2 0x157405f8019004a) (w 0x28e0ea82490076 0x28c2c5840105fd 0x1d42cf40a38bba 0x58631e8160817f)))))) (q (q (q (q (q (w 0x1aa0bdc0750229 0x14bc0c3406b84b2 0x55429541d58ad6 0x14a0f6c51303d7) (w 0x110404481ef0356 0xc54187841b08c6 0x6ae1f1843e80a7 0x1320ffc4330a41)) (q (w 0x204c187404d814a 0x60c0128302814b 0x8060a681c9008e 0x11c0a6c14d0e45) (w 0x11c1d542018402 0x222100c2010a56 0x199418e4203908e 0xfdc0b8808c8423))) (q (q (w 0xa3c360826882e3 0x116c23084750916 0x89e0628358843f 0xce2118c54b0dd1) (w 0xc247424185ba 0x9cc03887248487 0x59c0ae823e80e3 0x37606e846e82bb)) (q (w 0xce20b3c0c502f9 0x3b40884245888a 0x113a076c12f0262 0x2042f1413187c6) (w 0x93632683388103 0x93e04687b305e5 0xda20bcc44b02f1 0xce2002c005000e)))) (q (q (q (w 0xa2c04d40078266 0x3fe07f833884cf 0xce2134c6430671 0x45419c426d8586) (w 0x15c0f18146822b 0x9f6002808880af 0xce2142c7f90671 0x17d42d1428986ea)) (q (w 0xa3e3048558851b 0x22a099c1330345 0x20842c941a38876 0x2b4055811e8523) (w 0x2b607686e88157 0x175a149c20d0a11 0x8c4056429586d2 0x6241d640ad81ae))) (q (q (w 0xa6629f85728463 0x172429c81650abd 0xa7e1fe858e82cb 0x114c19c818905b9) (w 0xa96297856b030e 0x178a075c06301d5 0xcac1c842a787fa 0xa642d742ab8652)) (q (w 0xab601a86848533 0x10540adc15b02fd 0x16fa0bfc2550322 0x5542f141918cf2) (w 0xb0e0498338856b 0x1a14244801b0e49 0xa04394401b81ae 0x6e27f801a858b))))) (q (q (q (q (w 0x75619c805303a9 0xb1e14c81910036 0xc408982c50a11 0x16fc307813d0b26) (w 0x1f8c16385730abe 0x11c40c88299046a 0x164a089c2990322 0x74c34b42c583ca)) (q (w 0x1a5c14c41d38466 0x178c02a83e88467 0x8cc1df83fd059e 0xa64089857303a6) (w 0x6a401e80b08227 0x17c0f781d10396 0x132c22d841b0972 0x15cc18683150622))) (q (q (w 0xf61b083370a72 0x164a02fc155053d 0x15ca01ec113007a 0xf601e80b182ca) (w 0xf413d81810531 0xfec15a403d8162 0x5542ec41138ae6 0xce402982a482cb)) (q (w 0xf40fb81130126 0x1e7c2c9839b00a7 0x64401e81f70226 0x53c15683ce8353) (w 0xe416e810b04ee 0xf429c85c90532 0x42e17883c68073 0x116201cc1a90071)))) (q (q (q (w 0x116c02c81cf02e2 0xe40584171861a 0x16cc29981868073 0x6a6016808a8163) (w 0xe20e9c4030071 0xf8c0f7423387fa 0xc3422d82e7053f 0xb3415f848c854b)) (q (w 0x754265809300aa 0xe41198403054a 0x177a029c29900a6 0x20436d409382aa) (w 0xf40e982330bba 0x177201cc0530072 0x21a4167403d8102 0x14e044805500b2))) (q (q (w 0x15402c81ad0a09 0x14fc2d740818112 0x8d402941ad8c52 0x16fc18a841b0bca) (w 0x14e1fd81ad0ae6 0x15a20e9c3fb0c55 0x74c2e385b90102 0x106c25c84a7035a)) (q (w 0x14c18a83110626 0xad42b940538072 0xc5420d82028103 0x14c04041ad82aa) (w 0x74e0aa881880a7 0x15ca029c2a700a5 0x14e02981d582aa 0x18e2b980630b5d))))))) (q (q (q (q (q (q (w 0x1642f1810b0a11 0x132c02980630ae6 0x13340c4863280a7 0x18e0ed843e80b3) (w 0xb5411182a1049d 0x80e19081808217 0x9c2029c1d500a5 0x57406141d589c6)) (q (w 0x8ce1ff805282bb 0x74402c427188e6 0x66e0cd83d680b3 0x26a0e8c39f0ba5) (w 0x75416242998b22 0x4fa0eac4cb00aa 0x376018802d01ba 0x157a09fc4330ad9))) (q (q (w 0x1f842e842a587fe 0x32c09142a78542 0x13e417c85b08197 0x98c39a8368855b) (w 0xafe18884b9074a 0x16ba153c2a70705 0xb1e2b985e3073a 0xce2082c1050671)) (q (w 0x4bc19c412b8256 0x4d609a8338825f 0xce206bc0d70671 0x2419c41298252) (w 0x34e06983388013 0xf02164c7110671 0x1a9c19c42cb823a 0xb463fe8338859f)))) (q (q (q (w 0xada16dc11d0929 0x170c19c411d823a 0xb7634a8338856f 0xce2172c6a30671) (w 0x1a6c19c42e78d32 0xbce355833885e3 0xce211dc23b0671 0x1a2c19c42f98c8e)) (q (w 0xbfe293833885fb 0xce2181c7810671 0x51c19c431b90c6 0xcc63688338828f) (w 0xce2199c4550671 0x14f419c43358c42 0x5860b08338867f 0xce2068c0d10671))) (q (q (w 0x1cec19c43418c1a 0x50e0a18338868b 0xce21a3c3930671 0x113419c417b82f6) (w 0x3960728338869b 0xce21acc7710671 0x10d419c435f893a 0xd9e328833886cb)) (q (w 0xce21a5c34b0671 0x19f419c40218042 0xdc63c2833886d7 0xce2099c1330671) (w 0x1ac19c425984b2 0xdce23f833880d7 0xce21bac4ad0671 0x15c19c40bd817a))))) (q (q (q (q (w 0x7d60fa833880af 0xce2011c0230671 0x1f0c19c40ed81da 0x66e0cd833886ff) (w 0xce2056c0ad0671 0x14c294401b8036 0xe0e050824c8673 0x10cc1c2c4530dce)) (q (w 0x15cc2e8820d0a12 0xfec1c3c5e70672 0xe360e783548717 0x1ab425982a10615) (w 0xb9c0348077060a 0xe2c04043058082 0xad62b982b507fa 0x1762d7805d0a11))) (q (q (w 0xee2185c3f90569 0x4f40e680cb0a6a 0x10842298157027e 0x1104186845b087e) (w 0xe2e18884b9061e 0xc9e19683270741 0xcf403f834f104d 0xa7414d820504c6)) (q (w 0xc3c225817d004a 0x23203fc3110932 0x103c0b980cf024a 0x10fc15c81cd00fe) (w 0x63c0c584f90bc2 0x174c21084530312 0xc9c0aa852b0a76 0xc4422d842f0972)))) (q (q (q (w 0xc2c15a830d061e 0xf8a03fc627027a 0x63c27c843f0706 0x1fc185845302aa) (w 0x554066407f8c4e 0x189c185807f019f 0x10bc0aa851e80ff 0x5541c54125861e)) (q (w 0x4f418884b9064e 0x1fc1b0813f02fb 0x178214dc2b50802 0x14ac0b8850b00e2) (w 0x1c60aa830f085e 0xc3c217830b0a3d 0x189c185807102aa 0x1c6313830b019e))) (q (q (w 0x1c20b8c6e10a55 0x4ea038c2b50802 0xdfc066c0cd02aa 0x4b2196c0710616) (w 0xc1410683550706 0x189c0aa85c10b62 0xcb4038829b0616 0x4b613784f880e3)) (q (w 0x1c618580710199 0x4fc0aa84330ba5 0xad4200830b00e2 0x63c015817880e3) (w 0x33615684f908f6 0xf8c2858049065d 0x16c413280cd0706 0x1262ba813d0b82)))))) (q (q (q (q (q (w 0x1c615a83ff00e1 0x1d12066c1550259 0x14ac27c818f04fe 0xa4a096c30d08b6) (w 0xe041a84179870a 0x12c412e820d839a 0x172429c830d087e 0x114c0c6818b0bba)) (q (w 0xcdc1b085730b7e 0xff403883fb07b6 0x7e640381f884ff 0x168400c809f0252) (w 0x9ac0618373024e 0xb9418180290552 0x9ac05d409f84f6 0x27e13d809f080a))) (q (q (w 0xfe405dc27f0101 0x1de03b82e6824f 0x10fc210818b0cb9 0x4f4193853b08a6) (w 0xc4422d84b902aa 0x189419b8361061a 0xffc09380710862 0x49e05d84010176)) (q (w 0x1f4c092c1250c4d 0x49c05d827b07f2 0xd84080827100e2 0xd42080c071024e) (w 0x63425882a301de 0xc3411181d703b6 0x15d42b3843f08a6 0xfe419b852f0ae2)))) (q (q (q (w 0x832077c0710176 0x114c210825d0396 0x14ec2e685df087e 0x55418684b108b6) (w 0xa42c9843101de 0xfe419b83610fa6 0x49c03880bb04f6 0x3be09d80718202)) (q (w 0x2ec07783f9019d 0xffc05d840100e2 0x1b409840718176 0x940b3406d80aa) (w 0x1c400482e7048a 0x3be1fe807e8177 0x173a07ec1d701f9 0x10040294037806e))) (q (q (w 0x1b603680ba8203 0x2ee2c9860902e1 0x100401ec0710079 0x113a03fc0ef00fe) (w 0x4f4187841d01ee 0x3de09f807e81df 0x12e409e83270715 0x49e188807f01ee)) (q (w 0x3dc093833b0c39 0xf6c03f830f0882 0x3dc0be807e824f 0x3e419d81d08263) (w 0x49c07b8131027a 0x1fe187844100fe 0x142207bc3f90ae5 0x1b9c29481cf0caa))))) (q (q (q (q (w 0xe6229803901de 0x1f8411b86fb08ad 0x3dc1fc803881df 0xac417d40f980fe) (w 0x144c31385e100a6 0xc3c217807f0ae2 0x4c613881ea824f 0x5b409880ef0175)) (q (w 0x10bc186845b03ee 0x63c07c8071061e 0x100403f812708a6 0x2ee03f81270072) (w 0x49e31384010ae5 0x33a098c1550365 0x114c0c7816d01de 0x112c03640cf83ee))) (q (q (w 0x122036c13d061e 0x24c098806d02aa 0x3e403f80cf0b26 0x12609380bb00e2) (w 0x49c02484010071 0x76c1a8403980fe 0x3dc2ba804986f2 0x15c40f8843f0316)) (q (w 0x1fc19b852f0ade 0x1c418684b108b6 0x3e431f816480db 0x1c4187844100da) (w 0x12c41a840398072 0x10fc186818b03b6 0x39c104406d88a6 0x9740c684c9033e)))) (q (q (q (w 0xde4229843f061a 0x14c0bc852880ff 0x43a049c5e7024e 0x6d414a800500ca) (w 0x124c064816f03e6 0x95c08f8351016a 0x20e40c581cd082a 0x175c21085c90b7e)) (q (w 0x11040558453087e 0xc34187845b0962 0x49c01c80710126 0x162ee8387066e) (w 0x12032c2b90fc1 0x6bc28f409387f2 0xc3c21783210072 0x17840388093010a))) (q (q (w 0x49c0aa830f085e 0x334050829e8073 0xc3422d8127049a 0x24c01c80bb8a56) (w 0x55404985df106e 0x1941624039824e 0x49c0428271025a 0x2ec0498039000a)) (q (w 0x24c2ef88370126 0x49c1b7812702aa 0x110442840058126 0x24c093830f02aa) (w 0x14aa002c00500e2 0x19433884f908d2 0xf41fe80048073 0x79a002c0050802)))))))) (q (q (q (q (q (q (q (w 0xfec002403d841e 0x1c607a861680cb 0x216187842f04f9 0x141ff80650101) (w 0x1a41c684cc800b 0xbc431581890ad2 0xce40a0803f05ce 0x1a41734065800a)) (q (w 0x24e00287f68103 0x2b205dc0050281 0x6b431240ad807e 0xfe418f87d303da) (w 0xa3402c40c980ca 0x3242b4851b0b82 0x19404983f90fa6 0x32605d8059863e))) (q (q (w 0x204178819d0151 0x24064803f013a 0x19202cc06500b2 0x2c2d5409d87f2) (w 0x189c29f843104c2 0x27431381eb013a 0x2a604080a8813b 0x11602280810355)) (q (w 0x8ea03bc03f00ed 0x1dc02c83f9008a 0x1160498065013a 0x60a02cc19d0c25) (w 0x53c27f82770732 0x24c1fc81250406 0x2ec040c065008a 0x164054824c813b)))) (q (q (q (w 0x114040809d007e 0x65c120404580ca 0x66c179812f0222 0x12243bd405981ae) (w 0x144c171802509ca 0x125c02183428103 0x10e06b87e10c8a 0x206c17180eb0581)) (q (w 0x20402185930036 0x35c1208189033a 0x6e03280450126 0x7dc1a483d50481) (w 0x11404980d70036 0x16405d801b80ca 0x194022801b0012 0x53c02383448037))) (q (q (w 0x6e02280930036 0x10e00285850202 0xc3c23183fd02e1 0x11600d80530a26) (w 0x11402cc4010035 0xff41638354808b 0xc3420e83530992 0x12c03b830f062a)) (q (w 0x114004801b007e 0x572025c0590086 0x19cc00e874d01d2 0x19bc025840105e2) (w 0x114004803f05ce 0x94a00dc01b0086 0x2405640438432 0x6c1198510808b))))) (q (q (q (q (w 0x12e0028141000a 0x16600d83ff0671 0x178a032c3fb0035 0x944034822100ba) (w 0x15cc01f82e70012 0x12c032805906fe 0xbc4034823080bb 0x17403b80430c82)) (q (w 0x164004804b00ca 0xce202cc01b07fe 0xffc02c804b008a 0x142c2401b8036) (w 0xfc250400580a6 0x1419c803f861e 0x1c0408f40058036 0xffc002401b88a6))) (q (q (w 0x1260ab8048808b 0x12e15580ab030d 0xfe431381d30861 0x142008045000a) (w 0x17a022c473000b 0x96c0228127000a 0x114093815501be 0x12022c3ff000b)) (q (w 0x69c002c0450226 0x1411a83c2808b 0x1411a8289063e 0x175a02cc47300a7) (w 0x1408682210892 0x3cc26b805d8ba2 0x17440f085e280bf 0x6fc33d40658bba)))) (q (q (q (w 0x78441040698b6e 0x7842c340818b26 0x8740e34093906e 0x86c3f8409d800a) (w 0x36c139822f0502 0xa3a054c0050e0a 0x164c187842f0102 0x14840f0852a8103)) (q (w 0x2a40058081015b 0xc642e9400b81e6 0x88416983690e7e 0x13241aa870501b6) (w 0x20400280f3061a 0x2e00584e901e6 0x2c040c0ad0a49 0x3cc31680590c2a))) (q (q (w 0x1a42dc400b8c5e 0x164317800b00d3 0x514002400b81e6 0x2b60ef80048153) (w 0x1205dc1030009 0x54400240c9820a 0x1ee03d8004819b 0x12039c0730009)) (q (w 0x6f4002407980f2 0x36e0dc8004819f 0x1203ac0750009 0x704002406f80de) (w 0x3a60e2800481bf 0x12075c1c30009 0x3fc00240ef838e 0x3de0a5800481eb)))))) (q (q (q (q (q (w 0x1207cc1b70009 0x6ec00240ff83c6 0x40e34680048203 0x12082c7670009) (w 0xb2c002410d8646 0x44632b8004821f 0x12089c4c10009 0x16b4002412585ba)) (q (w 0x4b61348004824f 0x12097c6cd0009 0x1a0c00241318bb6 0x4f617480048277) (w 0x1209fc4110009 0x18e400241458b3a 0x54632780048297 0x120aac5a90009))) (q (q (w 0x1594002415785fa 0x59617f800482bb 0x120b3c4f70009 0x114033416d8cb6) (w 0x31e063800480cf 0x120b8c31b0009 0x51c00241798cbe 0x5f642e8004828f)) (q (w 0x120c1c6690009 0xcfc002418b866a 0x5860b08004833b 0x12068c0d10009) (w 0x19b4002419f8682 0xee01d8004834f 0x120a1c1430009 0x35400241098212)))) (q (q (q (w 0x6ae1ae800481ab 0x120bdc17b0009 0xd3400240f181e2 0x6ce26e8004835b) (w 0x120dac3590009 0x12dc00241b786be 0x6ee1b280048373 0x120dec3670009)) (q (w 0xd2c00241bf87d6 0x70e32580048383 0x120e2c2f50009 0x4cc00240218042) (w 0x71e2cf80048267 0x120e5c2590009 0x4dc002406b80d6 0x7361ba8004826f))) (q (q (w 0x1202bc0570009 0x45400241cf83b2 0x46608c8004822b 0x120e8c2010009) (w 0x53400240a38146 0x1605f8004829b 0x2ba022c04501f9 0x222057c00b00b2)) (q (w 0x6a415d807d00ce 0xda4114830f085e 0x14dc2c580370bfe 0xc3422d80930aba) (w 0x2bc31780690102 0x2e00580f300b2 0x272033c2c90185 0x13c133407d8c92))))) (q (q (q (q (w 0x1dac15b82ef0106 0x5c00980c30f82 0x3a407780ff003e 0x200a009c073038a) (w 0x22404d8055004a 0x1ce187842f05a2 0x23a033c12d00cd 0x15842ad84fd05be)) (q (w 0x1cc2c986090aa6 0x10bc18684c90026 0x18b400583f9061e 0x111a009c81b00b2) (w 0x164005801300fa 0x16419081668017 0x984034400b8016 0x1ec0c080c302aa))) (q (q (w 0xc8407980f501ee 0x18b40cd805901a2 0x2e00581b30016 0x14a2009c4d701d5) (w 0x154187842f0112 0x172039c01300b3 0x32403980f901e6 0x1f625e85d080bb)) (q (w 0x176039805d0199 0x14c03d800d0229 0x1dac19981f480e7 0x3bc00f83470186) (w 0x17403d8133038a 0x2a02ec0730016 0x31a005c05d07fe 0x2e005805d89ae)))) (q (q (q (w 0x31c0e4854f0165 0x2a039c1cd0472 0x3241b6400b80f6 0x132c303408181e6) (w 0x127c071408f80aa 0xdc04d812101ba 0x14dc2e285cf0aba 0x126c124806104c2)) (q (w 0x186418f81b5063a 0x181c187842f0112 0x44201bc62f0016 0x18601b80c9011e) (w 0x23e187842f0521 0x156c12e837901cd 0xb540f285550aba 0x1a1c14c808f0446))) (q (q (w 0xc840d585930626 0x97434380e6811f 0x14ac0d883130412 0x23c292851d0c02) (w 0x18bc005803700c2 0x82c14e403788e6 0x164c012845702e6 0x126c304808b03e2)) (q (w 0xc3c18e8463085e 0x18b41fc81b5062e 0xdc2db851b0aa6 0x1c9c15e808880c3) (w 0x1a4116822b008a 0x17042dc85b30b76 0x23c08c843e811f 0x168c28d862d07f2))))))) (q (q (q (q (q (q (w 0x12a418684c9085e 0xc3c2318421063a 0xdc2a9800b00c2 0x18618f8124806f) (w 0xda047c4d506d1 0x3cc047409387f6 0x840e1807d0bae 0x9e404b407d837a)) (q (w 0xdec11084150ee6 0x97c21080e704a2 0x20442eb822302a6 0x14e401085af0bc6) (w 0xc3423184c90b92 0x2c0de8093061e 0xdc1ff855f00fa 0x13203ec03705d6))) (q (q (w 0x1a4c12a830104f2 0x16342eb82230352 0x172429c85e31022 0x157c187842f0b5e) (w 0x1f400580930a52 0xdc1ff85bf037a 0xa5c1028226806f 0x175c06782530086)) (q (w 0x70c00080210ba2 0xdc00581bd0b7e 0x187c07981c2809b 0x17442d7858d0bae) (w 0x6f4005831d0952 0x6f419081b9009a 0xffc0da404d806e 0x984068407d87f2)))) (q (q (q (w 0x23e01b804d07fe 0x4a406181970129 0x112049c19b01ea 0x126c229843f01c2) (w 0x16cc2e08069063a 0x16dc2dc85c7010a 0xfe4047851b07fe 0x116026831f00fa)) (q (w 0x1540e4824b0341 0x5140e781d106aa 0x53c06483f9033a 0x1a419081b880d3) (w 0x114005808f0b46 0x6da005c037009a 0xfb431b80990106 0x67c0c5801f002e))) (q (q (w 0xde03c8161033a 0xc7c01b805f0385 0x240bd40378016 0xb5c228404580c2) (w 0xdc022823a809b 0x179202fc00b0396 0x1954156406187f6 0x89418087730966)) (q (w 0x16bc132855f0bae 0x11dc2c980610b1a 0x1860e580450622 0x81c3408265022d) (w 0x16dc2d185b90b02 0x11dc25c80610aa6 0x1142c9805f0622 0xde00581cb006e))))) (q (q (q (q (w 0xdc00580750359 0xc8401b81be808b 0x1dc0394037808a 0x11601b800b00f2) (w 0x1142df80750001 0x652000c0370016 0x17ac25483a90e2e 0x1fec2f88593063a)) (q (w 0x72c168801701e6 0x88401280530642 0xb9c00c800904a2 0x128a00bc00b00f2) (w 0x67c16683f307fe 0x62c18f801f02c2 0x406481ad033a 0x200fc00b00f2))) (q (q (w 0x5e00b80018c06 0xcc0e483b709d9 0x2c03c82e70276 0x8e413181168067) (w 0x2742e380f3057e 0x81c2dc855300f2 0x11e42db85930b02 0x71a01bc1cb062a)) (q (w 0x1e401b804589ae 0x2c2a98033003e 0x4540214017802e 0x5c00081cb0012) (w 0x17400580750016 0x19a000c00b00ea 0x100c0da400b838a 0x200bc31f07fa)))) (q (q (q (w 0x1942eb401f87fa 0x400b801f01e6 0x3a200bc0010806 0x11400b801f89ae) (w 0x14640d884ce802f 0xce291852b0a2a 0x42008059002d 0x4200801700ea)) (q (w 0x5b413b83248003 0x34c0108370802f 0x3d400080a90186 0x33400980c903ee) (w 0x2a01bc01f0026 0xc0c061400b8042 0x178a021c0f502aa 0x2b4029c355060e))) (q (q (w 0x10c18180c301d6 0x401b80c903ee 0x2a4061404381ea 0x401b81f70606) (w 0x70c064804301ea 0x1f84143823e8087 0xa9c257405d84ea 0xd540538159009e)) (q (w 0x58c02b816b02d2 0x16bc2df80bd0186 0x100c19b80210abe 0x1742c981bf01ea) (w 0x334294801707f6 0xdc0008043038e 0x5ac13a823e802f 0x30c00680bc809f)))))) (q (q (q (q (q (w 0x3d401b8001009e 0xe5a006c04301d6 0x8540fd804f8236 0x30c1ab8135059e) (w 0x3ac0068053015a 0x32401b800107f6 0x10c066801701ea 0x1142006c0430222)) (q (w 0x5e28c852b05b2 0xdac27e804d0aa5 0xde2c9808d0062 0x702006c0590019) (w 0xb0c0fb80c901ee 0x562021c001001a 0x35410a81fd07c2 0x4340d3812f0186))) (q (q (w 0x3d401d82490296 0x13606b814f052e 0x35c02180470295 0x4fa021c001001a) (w 0xd2406180f102be 0x32407a81f7085a 0x4006804301ae 0xd140b28394808f)) (q (w 0x11c0958143000e 0x4006804301ae 0x704072804c808f 0x11c0a782410262) (w 0x4006804307f6 0x30c0548012801b 0x3406481f70662 0x93a021c0f50002)))) (q (q (q (w 0x85c33a82a100b6 0x32407980330102 0x11e03d80428067 0xde2c98037002d) (w 0x12cc01b87e90065 0xfe4023806f06aa 0x10c20080cf00aa 0x7e00f800d0002)) (q (w 0x13ea019c0870db5 0x146200bc033002e 0x164c25984510996 0x164c18a841b002e) (w 0xfe4037807b0fd2 0x7c02a8001001a 0x10043248446802f 0x5e006801f002e))) (q (q (w 0x11200fc1a50019 0xa2c0464033802e 0xe641e6881b00a2 0x740088127014e) (w 0x10041098179002a 0x5c067810100aa 0x7c000800d04da 0xde01980f50186)) (q (w 0x33406f806f03d1 0x5e2021c00d07f2 0x1eac133404781fe 0x7400883991036) (w 0x5c023840101b6 0x400687e9002a 0xcc00b804302ae 0xca008c01f006e))))) (q (q (q (q (w 0x340088151003a 0x4600683ff002e 0x6740c5813d0955 0xb8c01281ba802f) (w 0x7c422f84190bf2 0x5c0fb82f9069e 0x6240cd83f90306 0x65c07680930256)) (q (w 0x406b800d012a 0x540dd40178022 0x560008011002e 0x4ac00a80070185) (w 0x2540cb80ed0126 0x3400880d70336 0x1ac02240078002 0x2c003800101ea))) (q (q (w 0x3600c82e68017 0x2a008c075000d 0x4ea005c00700ea 0x11cc00382e709ae) (w 0x1c03a800b0802 0x3d401082848017 0x41ff81cb026e 0x1200ac00b000e)) (q (w 0x2410a81fb009e 0x2f41ab8135059e 0x27c0e580f50186 0x400a83fb07fe) (w 0x442002c00b000e 0x54003800500ea 0x8fc0068190800b 0x51c201814902d6)))) (q (q (q (w 0x541ff80050172 0x1c03a800b000e 0x5c40048246800b 0x4dc07a801105e6) (w 0x1406b80070396 0x1c00280230002 0x198c11e40018002 0x32c2884005863a)) (q (w 0x12c402540078a42 0x2618e8663061a 0x2e2968555030d 0xc743318009000d) (w 0x260008007820e 0xe29685550005 0x362e884330001 0x14b42aa81870a21))) (q (q (w 0x56006855e8023 0x2004c00907fe 0x8440004017823a 0x5d419381868033) (w 0x2ac18884b90032 0x404d830f0882 0x761e981228033 0x400880190db9)) (q (w 0x26c220801c8023 0x200cc001061e 0x15542968511030e 0x3cc3e283a0803b) (w 0xf74052812302de 0x1b4229843f06ee 0xc4425c830f0882 0xffc00c84d2803f))))))))) (q (q (q (q (q (q (w 0xaba00cc0190a52 0x16fc11282090542 0x48a010c5af0d3e 0xc5c13183a502ea) (w 0xc42c980170ef6 0x26c22084b9004a 0x64000830f0622 0xb407d40178012)) (q (w 0xcdc00f4019816a 0x4429580010a1a 0x5c29280170012 0x7c00b86d8803f) (w 0x14940d8806c803f 0x7c004850d066e 0x1b6400880170a56 0x56a004c01d002e))) (q (q (w 0x10bc0d14011898e 0x10fc2588048802f 0x133200ec30d08a6 0x122c12a817f0022) (w 0x5c1874011862a 0x171200fc001002f 0x61c194832b0722 0x3cc09f801a8047)) (q (w 0x421f81c901be 0x6e187844101ee 0x2ac18684b10045 0x8e18784410002) (w 0x3a2004c01b0011 0x421f81c9000a 0x2002c00900ea 0x3040914009807e)))) (q (q (q (w 0x1632016c30f0882 0x9ec0d540338c6a 0x1413d81be806f 0x9402a8108807f) (w 0x10e002808b0112 0x116273818f0a99 0x13c2023c1850001 0x5740594027804e)) (q (w 0x140a7827b0cee 0x12e2f980428093 0x7a408f80f3039d 0x53405c80b7018a) (w 0x4002810f0296 0x1340c4804a809b 0x124021842b0cc6 0x153402282ec8093))) (q (q (w 0x1442022c04709ce 0x114023c4df04de 0xec21e8816808b 0xc5420d8043000a) (w 0x18c008404b808a 0x146c0c9804b0a56 0x10c286851d09be 0x1401d83150836)) (q (w 0x112008c401008a 0x442944043803e 0x1401440118086 0x10400280110cb2) (w 0x9ec0b340298022 0xb841b14041800a 0x13b42be85528087 0x164c009813904ae))))) (q (q (q (q (w 0x1654021401380f2 0x4009855d09ea 0x1e4a009c0110b26 0x15341c4802b043e) (w 0x104009858109ce 0x44014859300f2 0x7ec1ad85f68027 0x44c05d82f70186)) (q (w 0x10613d81f904f6 0x13b42a9809106c5 0x1662021c00104ae 0x1572021c04304ae) (w 0x10e021802f805e 0x10c2c0838901b1 0x164c1fc80130082 0x52009c0050052))) (q (q (w 0x28a009c013007e 0x56381800504b6 0x14cc2dc801d0b81 0x163c00e85888053) (w 0xa601482570a62 0xbc01483370085 0x542c9801307f2 0x163c03f8588802b)) (q (w 0x542c185310b02 0x141fc802f0282 0xffc1d180130022 0xcc20080138746) (w 0x42009c0130806 0xe8a004c0130012 0x24008c2490076 0x1342009c3f9000a)))) (q (q (q (w 0x138427580158486 0xe423484ed09de 0x104c3ec82b10002 0xa63f082a1000a) (w 0x15442a980150ac1 0x4014852d0aaa 0x1f6415882490076 0x1f8415080050826)) (q (w 0x146c1418792802b 0x5426f85110c02 0x104c3f087d90542 0x24124803b0562) (w 0x1f4a009c013000a 0x26c023401584f6 0x92401d80130516 0x2a009c0050012))) (q (q (w 0xec04d8001004e 0x4c00480050492 0x24124803b008e 0xebc01e4013800a) (w 0xec00080cd05b6 0xe8a013c0050492 0x24124803b0026 0xf2c2d34013800a)) (q (w 0xd8c09c80c50332 0xa6002827b0a1e 0x16ec2ef82230b55 0xac014402f8bfa) (w 0x63426381768053 0x114c21f822306fa 0x13e427684eb00da 0xbc01484ef09c2)))))) (q (q (q (q (q (w 0xffc1fc8337002a 0x13ca00ac0050b26 0x138427c84f5003a 0xfe419b801504de) (w 0x50433883ff0802 0x24124803b0026 0x140084013800a 0xb2008c0090026)) (q (w 0x400282490076 0xffc20080090022 0x24124803b0746 0xc242c64009800a) (w 0x1401b40118062 0x164c0f283bc8027 0x400580050026 0x40038005077a))) (q (q (w 0x92400f8446800f 0x1e00280070076 0x442c9401587fe 0x1532008c0150026) (w 0x460008011030a 0x9ec00887bb004d 0x2a008c007000a 0x540088001001a)) (q (w 0x122006c0150a52 0x14a4006800707f6 0x17b2003c00707fe 0x36002800904ea) (w 0x4600384030045 0x4428883bd03fd 0x1b92008c0050002 0xec0038403003e)))) (q (q (q (w 0x8a003c0050022 0x1fc295401187fe 0x1474286852507f2 0x148c28d8511000a) (w 0x461ff80070022 0x752009c3fb0045 0x56000800b000a 0x942eb80210b19)) (q (w 0x4c00a80110136 0x2044104401d800e 0x743f082a10162 0x4c00a80110002) (w 0x5601182a5058a 0x6bc2c981e50015 0x1c0008321000a 0x63400c401d802a))) (q (q (w 0x26c038810b02a6 0x178c2d7869f08a6 0x174429c85bf0bae 0x198c186845b0b92) (w 0x7942c98001063a 0x7400983130d0e 0x2c0088015000e 0x1e00885290002)) (q (w 0x1192005c001002e 0x140a78009006a 0x16003800b0a52 0x42c981e50005) (w 0xacc0064001861e 0x600280010012 0x1400084010a51 0x40c00440018036))))) (q (q (w 0x10fc0ee84da8007 0xc0508355001e 0xe000800907f2 0x18b2002c0a102f9) (w 0x1400440038006 0x14240ee85e2800b 0x118c0f781c9000a 0x431883ff061e)) (w 0x2400081050006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h31 h32 h55 h59 h60 h61 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u98 Z1739 98),(R u128 (R u127 Z3296 127) 128),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 Z2145 98),Z3738,(R (R Z695 u6 6) u16 16)⟩,⟨Z1053,(R u63 Z2396 63),Z3949,Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),Z2778,Z4105,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z455 73),Z1852,Z3445,(R u73 Z455 73)⟩,⟨Z804,Z2223,Z3799,Z804⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2537 u81 81) u97 97),Z3975,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1440,(R (R Z2934 u59 59) u61 61),Z4123,Z1440⟩⟩,⟨⟨(R u73 Z551 73),(R u40 (R u34 Z1916 34) 40),Z3543,(R u73 Z551 73)⟩,⟨(R u82 Z914 82),(R Z2297 u61 61),Z3854,(R u82 Z914 82)⟩,⟨(R Z1259 u9 9),Z2623,Z4024,(R Z1259 u9 9)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2997,Z4140,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z633,(R u40 (R u8 Z2031 8) 40),Z3618,Z633⟩,⟨(R u18 Z972 18),Z2356,Z3920,(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),Z2700,Z4049,(R u82 Z1323 82)⟩,⟨Z1533,(R (R Z3199 u61 61) u64 64),(R Z4165 u60 60),Z1533⟩⟩⟩,⟨⟨⟨Z346,Z1766,Z3318,Z346⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 Z2160 98),Z3759,(R (R (R Z748 u7 7) u16 16) u31 31)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u63 Z2402 63),(R Z3959 u60 60),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1394,Z2788,Z4109,Z1394⟩⟩,⟨⟨Z519,Z1868,Z3463,Z519⟩,⟨(R (R Z829 u72 72) u96 96),Z2250,Z3806,(R (R Z829 u72 72) u96 96)⟩,⟨Z1167,(R u34 (R u18 Z2557 18) 34),(R Z3979 u60 60),Z1167⟩,⟨Z1453,Z2948,Z4128,Z1453⟩⟩,⟨⟨Z568,Z1958,Z3575,Z568⟩,⟨Z934,Z2307,Z3873,Z934⟩,⟨(R u73 Z1271 73),(R (R Z2642 u119 119) u123 123),Z4034,(R u73 Z1271 73)⟩,⟨Z1500,Z3017,(R Z4149 u60 60),Z1500⟩⟩,⟨⟨(R u73 Z645 73),(R u73 Z2094 73),Z3637,(R u73 Z645 73)⟩,⟨(R u82 Z998 82),Z2361,Z3929,(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),(R (R Z2726 u55 55) u61 61),Z4056,(R u82 Z1331 82)⟩,⟨(R Z1552 u96 96),(R u128 Z3215 128),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),Z1780,Z3325,(R u73 (R u65 Z437 65) 73)⟩,⟨Z752,(R Z2195 u59 59),Z3765,Z752⟩,⟨(R u82 Z1103 82),(R u128 Z2477 128),Z3964,(R u82 Z1103 82)⟩,⟨(R u32 Z1406 32),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4114,(R u32 Z1406 32)⟩⟩,⟨⟨Z531,Z1881,Z3488,Z531⟩,⟨(R u18 (R u1 Z840 1) 18),Z2255,Z3826,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 (R u82 Z2583 82) 98),Z3993,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),Z4132,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z614,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3593,Z614⟩,⟨Z948,(R (R Z2328 u111 111) u125 125),Z3880,Z948⟩,⟨(R u73 Z1280 73),(R (R Z2671 u36 36) u60 60),Z4040,(R u73 Z1280 73)⟩,⟨(R u32 Z1504 32),Z3111,(R Z4156 u60 60),(R u32 Z1504 32)⟩⟩,⟨⟨(R u73 Z651 73),Z2102,Z3665,(R u73 Z651 73)⟩,⟨(R u82 Z1011 82),Z2365,Z3934,(R u82 Z1011 82)⟩,⟨Z1344,(R (R Z2748 u119 119) u125 125),Z4061,Z1344⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),Z3222,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1796 u67 67) u97 97),Z3335,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z3787,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2499,Z3971,(R u82 Z1115 82)⟩,⟨Z1428,Z2912,Z4119,Z1428⟩⟩,⟨⟨Z544,(R (R Z1901 u69 69) u97 97),Z3517,Z544⟩,⟨(R u82 Z907 82),Z2259,Z3837,(R u82 Z907 82)⟩,⟨Z1235,(R (R Z2615 u55 55) u59 59),(R Z4013 u60 60),Z1235⟩,⟨Z1479,(R Z2991 u60 60),Z4136,Z1479⟩⟩,⟨⟨Z621,(R u40 (R u8 Z2020 8) 40),Z3613,Z621⟩,⟨(R (R Z964 u67 67) u81 81),Z2339,Z3884,(R (R Z964 u67 67) u81 81)⟩,⟨(R u18 Z1303 18),Z2681,Z4044,(R u18 Z1303 18)⟩,⟨(R u32 Z1514 32),(R Z3121 u123 123),Z4161,(R u32 Z1514 32)⟩⟩,⟨⟨Z660,(R u34 Z2119 34),Z3722,Z660⟩,⟨Z1038,(R u63 Z2388 63),Z3939,Z1038⟩,⟨(R (R Z1364 u31 31) u59 59),Z2755,Z4095,(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u128 (R u127 Z3291 127) 128),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 (R u127 Z3298 127) 128),(R u1 Z102 1)⟩,⟨Z713,(R u98 Z2151 98),Z3739,Z713⟩,⟨Z1058,(R u63 Z2398 63),Z3951,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),Z2782,Z4106,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z486 73),Z1854,Z3456,(R u73 Z486 73)⟩,⟨Z807,Z2224,Z3800,Z807⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2538 u81 81) u97 97),Z3976,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R Z1442 u96 96),(R (R Z2935 u59 59) u61 61),Z4124,(R Z1442 u96 96)⟩⟩,⟨⟨(R u73 Z554 73),(R u98 Z1936 98),Z3559,(R u73 Z554 73)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z2299 u61 61),Z3861,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1262,Z2624,Z4025,Z1262⟩,⟨(R (R Z1496 u95 95) u125 125),Z2998,Z4142,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z634,Z2064,Z3619,Z634⟩,⟨(R u18 Z974 18),Z2357,Z3923,(R u18 Z974 18)⟩,⟨(R u82 Z1325 82),(R (R Z2721 u55 55) u61 61),Z4053,(R u82 Z1325 82)⟩,⟨Z1534,(R (R Z3200 u61 61) u64 64),(R Z4167 u60 60),Z1534⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R Z1768 u36 36),Z3319,(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z2170,Z3762,(R (R (R Z749 u7 7) u16 16) u31 31)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2435,Z3960,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u32 Z1395 32),Z2789,Z4110,(R u32 Z1395 32)⟩⟩,⟨⟨Z522,Z1872,Z3464,Z522⟩,⟨(R u18 (R u1 Z833 1) 18),Z2252,Z3809,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3980,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1455,Z2958,Z4129,Z1455⟩⟩,⟨⟨Z607,(R (R Z1984 u7 7) u55 55),Z3579,Z607⟩,⟨Z935,(R (R Z2323 u111 111) u125 125),Z3874,Z935⟩,⟨(R u73 Z1273 73),(R (R Z2645 u119 119) u123 123),Z4036,(R u73 Z1273 73)⟩,⟨(R u32 Z1501 32),(R u128 Z3108 128),(R Z4150 u60 60),(R u32 Z1501 32)⟩⟩,⟨⟨Z647,Z2096,Z3639,Z647⟩,⟨(R u82 Z1000 82),Z2362,Z3930,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2736,Z4057,(R u82 Z1332 82)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R u128 Z3216 128),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z440 65) 73),Z1789,Z3327,(R u73 (R u65 Z440 65) 73)⟩,⟨Z755,(R Z2196 u59 59),Z3774,Z755⟩,⟨(R u82 Z1107 82),(R u128 Z2480 128),Z3965,(R u82 Z1107 82)⟩,⟨(R u32 Z1411 32),(R u128 Z2900 128),Z4115,(R u32 Z1411 32)⟩⟩,⟨⟨(R u73 Z539 73),Z1886,Z3491,(R u73 Z539 73)⟩,⟨(R u18 Z891 18),Z2256,Z3829,(R u18 Z891 18)⟩,⟨Z1212,(R u98 (R u82 Z2586 82) 98),Z3999,Z1212⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),Z4133,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z615 u68 68),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3594,(R Z615 u68 68)⟩,⟨Z950,Z2329,Z3881,Z950⟩,⟨(R u18 Z1290 18),(R (R Z2673 u36 36) u60 60),Z4041,(R u18 Z1290 18)⟩,⟨Z1507,Z3112,Z4157,Z1507⟩⟩,⟨⟨Z654,(R u73 Z2103 73),Z3684,Z654⟩,⟨Z1023,Z2368,Z3935,Z1023⟩,⟨Z1349,(R (R Z2750 u119 119) u125 125),(R Z4063 u60 60),Z1349⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3223,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z449 65) 73),(R u98 Z1827 98),Z3337,(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2219 u111 111) u123 123),Z3789,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2511,Z3972,(R u82 Z1120 82)⟩,⟨Z1429,Z2921,Z4120,Z1429⟩⟩,⟨⟨Z545,(R (R Z1903 u69 69) u97 97),Z3536,Z545⟩,⟨(R u82 Z909 82),Z2276,Z3841,(R u82 Z909 82)⟩,⟨Z1236,(R (R Z2616 u55 55) u59 59),Z4015,Z1236⟩,⟨Z1481,Z2992,Z4137,Z1481⟩⟩,⟨⟨Z622,(R u40 (R u8 Z2021 8) 40),Z3614,Z622⟩,⟨(R (R Z966 u67 67) u81 81),Z2341,Z3885,(R (R Z966 u67 67) u81 81)⟩,⟨(R u18 Z1306 18),Z2682,Z4045,(R u18 Z1306 18)⟩,⟨(R u32 Z1515 32),Z3177,Z4162,(R u32 Z1515 32)⟩⟩,⟨⟨(R u73 Z663 73),(R u34 Z2125 34),Z3724,(R u73 Z663 73)⟩,⟨Z1039,(R u63 Z2390 63),Z3940,Z1039⟩,⟨(R (R Z1366 u31 31) u59 59),Z2762,(R Z4099 u60 60),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1735 98),(R u128 (R u127 Z3292 127) 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z1746,(R u128 (R Z3316 u96 96) 128),(R u1 Z211 1)⟩,⟨Z724,(R u98 Z2154 98),Z3756,Z724⟩,⟨Z1064,(R u63 Z2399 63),Z3952,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),Z2783,Z4107,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,Z1866,Z3460,Z512⟩,⟨Z810,Z2230,Z3801,Z810⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2539 u81 81) u97 97),Z3977,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R Z1446 u96 96),(R (R Z2938 u59 59) u61 61),Z4126,(R Z1446 u96 96)⟩⟩,⟨⟨Z557,(R u98 Z1937 98),Z3572,Z557⟩,⟨Z917,(R Z2300 u61 61),Z3866,Z917⟩,⟨(R u73 Z1267 73),Z2636,Z4030,(R u73 Z1267 73)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3001,Z4145,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z638,Z2076,Z3620,Z638⟩,⟨(R u18 Z985 18),Z2358,Z3924,(R u18 Z985 18)⟩,⟨(R u82 Z1328 82),(R (R Z2722 u55 55) u61 61),Z4054,(R u82 Z1328 82)⟩,⟨Z1535,(R (R Z3201 u61 61) u64 64),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z1777,Z3321,(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R (R Z750 u7 7) u31 31),(R Z2191 u59 59),Z3763,(R (R Z750 u7 7) u31 31)⟩,⟨(R u18 Z1081 18),(R (R Z2458 u16 16) u64 64),Z3961,(R u18 Z1081 18)⟩,⟨(R u32 Z1399 32),Z2804,(R Z4112 u60 60),(R u32 Z1399 32)⟩⟩,⟨⟨Z529,Z1874,Z3465,Z529⟩,⟨(R u18 (R u1 Z836 1) 18),Z2253,Z3813,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2561 18) 34),Z3983,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,(R (R Z2959 u123 123) u125 125),Z4130,Z1464⟩⟩,⟨⟨Z610,Z1997,Z3589,Z610⟩,⟨Z936,(R (R Z2325 u111 111) u125 125),Z3875,Z936⟩,⟨Z1274,(R (R Z2646 u119 119) u123 123),Z4038,Z1274⟩,⟨(R u32 Z1502 32),(R u128 Z3109 128),Z4151,(R u32 Z1502 32)⟩⟩,⟨⟨Z648,(R u73 Z2097 73),Z3641,Z648⟩,⟨(R u82 Z1007 82),Z2363,Z3931,(R u82 Z1007 82)⟩,⟨Z1341,Z2745,Z4059,Z1341⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u128 Z3218 128),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1794 u67 67) u97 97),Z3328,(R u73 (R u65 Z443 65) 73)⟩,⟨Z761,Z2198,Z3784,Z761⟩,⟨(R u82 Z1109 82),(R (R Z2483 u104 104) u111 111),Z3969,(R u82 Z1109 82)⟩,⟨Z1423,(R u128 Z2903 128),Z4117,Z1423⟩⟩,⟨⟨(R u73 Z541 73),Z1892,Z3495,(R u73 Z541 73)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2257,Z3830,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1215,(R u98 (R u82 Z2587 82) 98),Z4005,Z1215⟩,⟨(R (R Z1473 u31 31) u61 61),Z2965,Z4134,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z618,(R u40 Z2013 40),Z3595,Z618⟩,⟨Z952,Z2332,Z3882,Z952⟩,⟨(R u18 Z1297 18),Z2679,Z4042,(R u18 Z1297 18)⟩,⟨Z1510,(R u128 Z3115 128),Z4158,Z1510⟩⟩,⟨⟨(R u73 Z656 73),(R u73 Z2106 73),Z3716,(R u73 Z656 73)⟩,⟨Z1027,Z2370,Z3936,Z1027⟩,⟨Z1355,(R (R Z2752 u119 119) u125 125),Z4064,Z1355⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3228 u125 125),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z450 65) 73),(R u98 Z1828 98),Z3339,(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z3792,(R (R Z775 u95 95) u111 111)⟩,⟨Z1129,Z2512,Z3973,Z1129⟩,⟨Z1430,Z2922,Z4121,Z1430⟩⟩,⟨⟨Z548,(R u40 (R u34 Z1906 34) 40),Z3538,Z548⟩,⟨(R u82 Z910 82),Z2285,Z3848,(R u82 Z910 82)⟩,⟨Z1248,(R (R Z2619 u55 55) u59 59),Z4017,Z1248⟩,⟨Z1490,Z2994,Z4138,Z1490⟩⟩,⟨⟨Z628,(R u40 Z2025 40),Z3615,Z628⟩,⟨(R (R Z967 u67 67) u81 81),Z2343,Z3886,(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1316 82),Z2696,Z4046,(R u82 Z1316 82)⟩,⟨(R u32 Z1516 32),Z3195,(R Z4163 u60 60),(R u32 Z1516 32)⟩⟩,⟨⟨Z671,(R u34 Z2131 34),Z3733,Z671⟩,⟨Z1044,(R u63 Z2392 63),Z3944,Z1044⟩,⟨(R (R Z1367 u31 31) u59 59),Z2767,Z4103,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1736 98),(R u128 (R u127 Z3293 127) 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z1763,Z3317,(R u1 Z212 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z2157 98),Z3758,(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 Z2401 63),Z3957,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2787,Z4108,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z518,Z1867,Z3462,Z518⟩,⟨(R (R Z827 u72 72) u96 96),Z2236,Z3803,(R (R Z827 u72 72) u96 96)⟩,⟨Z1158,(R u34 (R u18 Z2551 18) 34),Z3978,Z1158⟩,⟨Z1447,Z2946,Z4127,Z1447⟩⟩,⟨⟨Z565,(R u98 Z1948 98),Z3574,Z565⟩,⟨Z922,(R Z2302 u61 61),Z3868,Z922⟩,⟨Z1268,(R (R Z2641 u119 119) u123 123),(R Z4032 u60 60),Z1268⟩,⟨(R (R Z1499 u95 95) u125 125),Z3016,Z4146,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z643 u9 9),Z2093,Z3632,(R Z643 u9 9)⟩,⟨(R u82 Z997 82),Z2359,Z3928,(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),Z4055,(R u82 Z1329 82)⟩,⟨Z1536,(R u128 Z3214 128),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z1778,Z3323,(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z751,(R Z2193 u59 59),Z3764,Z751⟩,⟨(R u18 Z1094 18),(R u128 Z2473 128),Z3963,(R u18 Z1094 18)⟩,⟨(R u32 Z1400 32),Z2805,Z4113,(R u32 Z1400 32)⟩⟩,⟨⟨Z530,Z1880,Z3467,Z530⟩,⟨(R u18 (R u1 Z838 1) 18),Z2254,Z3823,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 (R u82 Z2577 82) 98),Z3985,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),(R Z4131 u60 60),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R Z612 u68 68),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3591,(R Z612 u68 68)⟩,⟨Z937,(R (R Z2326 u111 111) u125 125),Z3879,Z937⟩,⟨(R u73 Z1277 73),Z2647,Z4039,(R u73 Z1277 73)⟩,⟨(R u32 Z1503 32),(R u128 Z3110 128),Z4154,(R u32 Z1503 32)⟩⟩,⟨⟨(R u73 Z650 73),(R u73 Z2100 73),Z3644,(R u73 Z650 73)⟩,⟨(R u82 Z1009 82),Z2364,Z3932,(R u82 Z1009 82)⟩,⟨Z1343,(R (R Z2747 u119 119) u125 125),Z4060,Z1343⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R u128 Z3219 128),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1795 u67 67) u97 97),Z3333,(R u73 (R u65 Z446 65) 73)⟩,⟨(R Z772 u111 111),Z2205,Z3786,(R Z772 u111 111)⟩,⟨(R u82 Z1113 82),Z2488,Z3970,(R u82 Z1113 82)⟩,⟨Z1424,(R (R Z2908 u104 104) u119 119),Z4118,Z1424⟩⟩,⟨⟨(R u73 Z542 73),(R (R Z1900 u69 69) u97 97),Z3496,(R u73 Z542 73)⟩,⟨(R u82 Z906 82),Z2258,Z3835,(R u82 Z906 82)⟩,⟨(R (R Z1234 u72 72) u96 96),Z2594,Z4009,(R (R Z1234 u72 72) u96 96)⟩,⟨Z1478,(R Z2989 u60 60),Z4135,Z1478⟩⟩,⟨⟨Z620,(R u40 Z2019 40),Z3596,Z620⟩,⟨Z961,Z2333,Z3883,Z961⟩,⟨(R u18 Z1299 18),Z2680,Z4043,(R u18 Z1299 18)⟩,⟨(R u32 Z1513 32),Z3117,(R Z4160 u60 60),(R u32 Z1513 32)⟩⟩,⟨⟨(R u73 Z657 73),(R u73 Z2109 73),Z3719,(R u73 Z657 73)⟩,⟨Z1032,(R u63 Z2385 63),(R Z3938 u60 60),Z1032⟩,⟨(R (R Z1363 u31 31) u59 59),Z2753,Z4085,(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z452 65) 73),(R u98 Z1839 98),Z3341,(R u73 (R u65 Z452 65) 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2222 u111 111) u123 123),Z3793,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2525,Z3974,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1436,(R (R Z2933 u59 59) u61 61),(R Z4122 u60 60),Z1436⟩⟩,⟨⟨(R u73 Z550 73),(R u34 Z1911 34),Z3540,(R u73 Z550 73)⟩,⟨(R u82 Z912 82),Z2294,Z3849,(R u82 Z912 82)⟩,⟨(R Z1256 u9 9),(R (R Z2620 u55 55) u59 59),Z4023,(R Z1256 u9 9)⟩,⟨(R Z1494 u95 95),Z2995,(R Z4139 u60 60),(R Z1494 u95 95)⟩⟩,⟨⟨Z632,(R u40 (R u8 Z2026 8) 40),Z3617,Z632⟩,⟨(R (R Z969 u67 67) u81 81),Z2345,Z3919,(R (R Z969 u67 67) u81 81)⟩,⟨(R u82 Z1319 82),Z2699,(R Z4048 u60 60),(R u82 Z1319 82)⟩,⟨Z1532,(R (R Z3198 u61 61) u64 64),Z4164,Z1532⟩⟩,⟨⟨(R Z694 u16 16),(R u34 Z2134 34),Z3735,(R Z694 u16 16)⟩,⟨Z1051,(R u63 Z2394 63),Z3945,Z1051⟩,⟨(R Z1388 u95 95),Z2768,Z4104,(R Z1388 u95 95)⟩,⟨(R u98 Z1737 98),(R u128 (R u127 Z3295 127) 128),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
