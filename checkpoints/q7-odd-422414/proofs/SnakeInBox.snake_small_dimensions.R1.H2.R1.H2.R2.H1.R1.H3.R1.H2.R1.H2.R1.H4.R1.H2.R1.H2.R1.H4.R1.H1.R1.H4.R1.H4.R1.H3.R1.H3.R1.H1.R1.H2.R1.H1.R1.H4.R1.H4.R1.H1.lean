import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2576631 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614297241) (lf 15638257831) (lf 105564793733166)) (node (lf 14161191059) (lf 1679561) (lf 132507057856689) (lf 131955220676686)) (node (lf 96218610196615) (lf 113813078204559) (lf 8389615723) (lf 96218610196615)) (node (lf 132503030849709) (lf 66526426882073) (lf 85771570872336) (lf 132503030849709))) (node (node (lf 11208351879) (lf 1540266) (lf 136904835670185) (lf 13087719478)) (node (lf 118207768879239) (lf 127007083520135) (lf 16443662547) (lf 16241279072)) (node (lf 15637749927) (lf 114912858284177) (lf 139104060407996) (lf 15637749927)) (node (lf 11289920812058490978322) (lf 1802442) (lf 85772107743256) (lf 11289920812058490978322))) (node (node (lf 909820592747806859) (lf 16980091053) (lf 1062978719843958954) (lf 12885729344)) (node (lf 121508719730837) (lf 8560262142083443769480) (lf 139104933028021) (lf 133056611369066)) (node (lf 8633859947400709554314) (lf 16309182611) (lf 8658067521) (lf 8633859947400709554314)) (node (lf 12685058197) (lf 6376054863) (lf 138548666662936) (lf 12685058197))) (node (node (lf 11745222791) (lf 12953559225) (lf 8855504637150434525356) (lf 15435874371)) (node (lf 1466531) (lf 13758980237) (lf 1117025763931635894) (lf 1466531)) (node (lf 97318524510351) (lf 52232641470487) (lf 3195205) (lf 97318524510351)) (node (lf 12282290327) (lf 827491) (lf 11678277678) (lf 12282290327)))) (node (node (node (lf 1597575) (lf 106115288604825) (lf 15503777959) (lf 117659421818926)) (node (lf 945853788350218387) (lf 1876173) (lf 132506990739632) (lf 14362083414)) (node (lf 100617059360903) (lf 113813011087502) (lf 68727329366109) (lf 100617059360903)) (node (lf 106114751783057) (lf 136903762043093) (lf 105562780467216) (lf 106114751783057))) (node (node (lf 13356032135) (lf 68723839311925) (lf 1925227) (lf 15369420854)) (node (lf 12282159239) (lf 8486466154191170060422) (lf 16309313715) (lf 15704342629)) (node (lf 15637881001) (lf 941365585509941392) (lf 1056863) (lf 15637881001)) (node (lf 12282388627) (lf 53332555767837) (lf 105563317338136) (lf 12282388627))) (node (node (lf 43431850270727) (lf 139100905971869) (lf 68726792478797) (lf 131954281152576)) (node (lf 1286297) (lf 13893214411) (lf 9298262528114529304756) (lf 136355548954736)) (node (lf 11611234445) (lf 14832804051) (lf 8657969249) (lf 11611234445)) (node (lf 279253966913945638) (lf 576514084926357592) (lf 105563585773596) (lf 279253966913945638))) (node (node (lf 7600842263877932630150) (lf 1597507) (lf 7584211047) (lf 16107044931)) (node (lf 1417379) (lf 14832738445) (lf 576527280542253112) (lf 1417379)) (node (lf 96768768688294) (lf 423386749323591702) (lf 3162439) (lf 96768768688294)) (node (lf 66524816023607) (lf 1876195) (lf 1597603) (lf 66524816023607)))) (node (node (node (lf 1335443) (lf 9150449853405433594024) (lf 66527500754985) (lf 126455514972206)) (node (lf 47832447000599) (lf 47834058006599) (lf 67627817787491) (lf 131955757547606)) (node (lf 8486285992611741450374) (lf 62128917192783) (lf 4722929499900524331068) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 136903762026649) (lf 9664462864) (lf 132503030833297))) (node (node (lf 110512261177481) (lf 68723570745373) (lf 4501501008774590709802) (lf 133053121708086)) (node (lf 1253401) (lf 14564270279) (lf 2007157) (lf 16644874360)) (node (lf 96218878664843) (lf 63227757764691) (lf 1007679) (lf 96218878664843)) (node (lf 7852171315) (lf 16980353237) (lf 117657945423896) (lf 7852171315))) (node (node (lf 9731956871) (lf 4228309039) (lf 139104396091627) (lf 13825065027)) (node (lf 1581209) (lf 15772278987) (lf 2040023) (lf 138555109113976)) (node (lf 15906349229) (lf 16443449557) (lf 3285391) (lf 15906349229)) (node (lf 101717107957927) (lf 1859683) (lf 117658213859356) (lf 101717107957927))) (node (node (lf 11879456911) (lf 811075) (lf 7449960527) (lf 16644595832)) (node (lf 1876137) (lf 4058707078566841499718) (lf 16712114361) (lf 1876137)) (node (lf 1450033) (lf 14430134471) (lf 3211625) (lf 1450033)) (node (lf 66524279021593) (lf 1892455) (lf 1876003) (lf 66524279021593)))) (node (node (node (lf 9597689991) (lf 9150449853405299277976) (lf 132506789404841) (lf 136351119769646)) (node (lf 10268893319) (lf 98531217785703672605851654) (lf 549502933931933778) (lf 1876064)) (node (lf 7046897705) (lf 62128917192721) (lf 139104127525053) (lf 7046897705)) (node (lf 7084346957107568115856) (lf 14832787659) (lf 131951059927056) (lf 7084346957107568115856))) (node (node (lf 13624254603) (lf 16980123837) (lf 129758144512202) (lf 13087801408)) (node (lf 12416393365) (lf 15638077641) (lf 139104933028083) (lf 133056342933606)) (node (lf 11745452171) (lf 16309199059) (lf 576527829895462974) (lf 11745452171)) (node (lf 12148170901) (lf 16980353181) (lf 128653061865496) (lf 12148170901))) (node (node (lf 113811198713999) (lf 576496490592567352) (lf 139104127639725) (lf 786499)) (node (lf 417827) (lf 8634004080183119200394) (lf 1990839) (lf 417827)) (node (lf 4058562945784431853582) (lf 1761367) (lf 3326245) (lf 4058562945784431853582)) (node (lf 12416639127) (lf 8634112179769926238370) (lf 131951865233436) (lf 12416639127))) (node (node (lf 1204243) (lf 1859779) (lf 7449731119) (lf 13825212494)) (node (lf 1026919682631073954) (lf 4058707078016750108686) (lf 136905641238713) (lf 1026919682631073954)) (node (lf 62126769446957) (lf 972895731106496662) (lf 3252619) (lf 62126769446957)) (node (lf 106115288719513) (lf 495452590436827174) (lf 16241680498) (lf 106115288719513))))) (node (node (node (node (lf 1138823) (lf 106115288703129) (lf 128108608413863) (lf 11677491246)) (node (lf 12013723795) (lf 1745097) (lf 132507057660081) (lf 133054732320846)) (node (lf 127005338443943) (lf 114363102478534) (lf 8255332459) (lf 127005338443943)) (node (lf 106114751783081) (lf 66526963769429) (lf 10939924496) (lf 106114751783081))) (node (node (lf 13355835527) (lf 12617924778) (lf 9150666052579048063144) (lf 113261912113206)) (node (lf 118209782161559) (lf 127007486173319) (lf 16443662515) (lf 16643981408)) (node (lf 12416589993) (lf 132505178595473) (lf 1139544861982818492) (lf 12416589993)) (node (lf 12282405043) (lf 1720522) (lf 10939990040) (lf 12282405043))) (node (node (lf 918828891648401546) (lf 16980091037) (lf 129207784521898) (lf 15369502784)) (node (lf 990895282651824268) (lf 1663051) (lf 139104664330421) (lf 136355146301546)) (node (lf 7315365933) (lf 8929188018558074372242) (lf 8658034801) (lf 7315365933)) (node (lf 16443220149) (lf 53332555800657) (lf 10940022812) (lf 16443220149))) (node (node (lf 13892706439) (lf 12953559217) (lf 9298226494919463764140) (lf 15436636262)) (node (lf 1859747) (lf 14832771277) (lf 2039929) (lf 1859747)) (node (lf 97318524477583) (lf 52232641372183) (lf 3227973) (lf 97318524477583)) (node (lf 828762948696850582) (lf 860261) (lf 12215148598) (lf 828762948696850582)))) (node (node (node (lf 1204363) (lf 136902151184553) (lf 1044962122311188646) (lf 11677728814)) (node (lf 117110136283283) (lf 1876181) (lf 132506990543024) (lf 15369683030)) (node (lf 127005875364007) (lf 1712209) (lf 4722929499901061333084) (lf 127005875364007)) (node (lf 132504104607919) (lf 119311441764505) (lf 13087408144) (lf 132504104607919))) (node (node (lf 92919001325703) (lf 68723839311917) (lf 58830516477995) (lf 126456051843126)) (node (lf 14429642887) (lf 1646665) (lf 16309182643) (lf 15705350250)) (node (lf 8560118009301034123400) (lf 1080978823360118928) (lf 1056831) (lf 8560118009301034123400)) (node (lf 16308953267) (lf 68725987057741) (lf 10201096216) (lf 16308953267))) (node (node (lf 43433863553039) (lf 9298023808193998979228) (lf 68727060930637) (lf 133053792796736)) (node (lf 1286289) (lf 129206509478091) (lf 9298276040562678857908) (lf 138554572243056)) (node (lf 15906218155) (lf 16443416787) (lf 8657969217) (lf 15906218155)) (node (lf 279253966913945622) (lf 576514084926357584) (lf 10469531676) (lf 279253966913945622))) (node (node (lf 1187857) (lf 581699) (lf 7584211023) (lf 16107724912)) (node (lf 1482915) (lf 15906480269) (lf 576527279736946744) (lf 1482915)) (node (lf 96768768688270) (lf 423386749323493398) (lf 3162451) (lf 96768768688270)) (node (lf 66524279136297) (lf 1908965) (lf 13825761358) (lf 66524279136297)))) (node (node (node (lf 1597587) (lf 9150449853405433594008) (lf 108807456308923179341512744) (lf 128654538260526)) (node (lf 10268893331) (lf 56630151028807) (lf 67627817787443) (lf 133055269191766)) (node (lf 8486322021408760414342) (lf 53331750412305) (lf 139104664527069) (lf 8486322021408760414342)) (node (lf 132504104607913) (lf 136903761928345) (lf 15369109520) (lf 132504104607913))) (node (node (lf 110512261243017) (lf 12953559221) (lf 130307900334251) (lf 136351656640566)) (node (lf 48929945346057) (lf 15638012103) (lf 68727597867123) (lf 16913309820)) (node (lf 129204361732267) (lf 12470386349580669698066) (lf 909407) (lf 129204361732267)) (node (lf 4094107701) (lf 14832803997) (lf 10201333784) (lf 4094107701))) (node (node (lf 113809185431687) (lf 1432179870104207406) (lf 132507057873101) (lf 13826023502)) (node (lf 1581201) (lf 13893197963) (lf 2039991) (lf 1581201)) (node (lf 15906218125) (lf 14564368533) (lf 3350935) (lf 15906218125)) (node (lf 101717107957911) (lf 63229100089443) (lf 10469769244) (lf 101717107957911))) (node (node (lf 14026940559) (lf 1630403) (lf 7449960495) (lf 16912449603)) (node (lf 1482925) (lf 4058644027621966921742) (lf 16712016089) (lf 1482925)) (node (lf 35737416622097) (lf 118211661586583) (lf 3309929) (lf 35737416622097)) (node (lf 106115288719541) (lf 495453140528414790) (lf 15436374118) (lf 106115288719541)))) (node (node (node (lf 10134560903) (lf 12685041835) (lf 136905372803273) (lf 138550143057966)) (node (lf 12282175639) (lf 118211393167559) (lf 549502933931933746) (lf 15435874400)) (node (lf 11879653543) (lf 132505178595533) (lf 139104597410012) (lf 11879653543)) (node (lf 8855234388183685070992) (lf 14765670602) (lf 133050571571216) (lf 8855234388183685070992))) (node (node (lf 11476787339) (lf 12685058205) (lf 129758144512170) (lf 113262583201856)) (node (lf 14564139161) (lf 14027399305) (lf 139104664576213) (lf 136354877866086)) (node (lf 15772016811) (lf 14295916691) (lf 8658067577) (lf 15772016811)) (node (lf 16443154611) (lf 1135028616360984732) (lf 131951596797976) (lf 16443154611))) (node (node (lf 11745222795) (lf 576496490592567344) (lf 139104396091597) (lf 1597536)) (node (lf 811043) (lf 14027432139) (lf 1892567) (lf 811043)) (node (lf 4058562945784431820814) (lf 48934106587207) (lf 3277107) (lf 4058562945784431820814)) (node (lf 100617327796375) (lf 8929260084949279064226) (lf 133051376877596) (lf 100617327796375))) (node (node (lf 3422740499) (lf 11953940565911115726914) (lf 1974385) (lf 15369617486)) (node (lf 1368103) (lf 114912858300615) (lf 136905641107641) (lf 1368103)) (node (lf 62126769446953) (lf 1777753) (lf 3187075) (lf 62126769446953)) (node (lf 136902151184567) (lf 15638257891) (lf 16644333688) (lf 136902151184567))))) (node (node (node (node (lf 1204359) (lf 136902151184565) (lf 15504007367) (lf 13087653934)) (node (lf 14161207443) (lf 1876169) (lf 132506789224625) (lf 136353267253326)) (node (lf 100616656707719) (lf 114363102478478) (lf 2072701) (lf 100616656707719)) (node (lf 97318524493969) (lf 66526963769417) (lf 95667175669776) (lf 97318524493969))) (node (node (lf 11208417415) (lf 1458346) (lf 9150634525732254580904) (lf 117659958689846)) (node (lf 12282159251) (lf 7896134315035445444742) (lf 134706483585203) (lf 16912449632)) (node (lf 11879653513) (lf 132505178579089) (lf 1056891) (lf 11879653513)) (node (lf 12148170899) (lf 1810525) (lf 95667712540696) (lf 12148170899))) (node (node (lf 918828892453707914) (lf 139101174472885) (lf 1941613) (lf 126456722931776)) (node (lf 1237135) (lf 58829174317131) (lf 9298276040563618513076) (lf 138554169589866)) (node (lf 11879686315) (lf 1744981) (lf 8658034785) (lf 11879686315)) (node (lf 9002857885867424759956) (lf 4722803383716721393744) (lf 95667980976156) (lf 9002857885867424759956))) (node (node (lf 113811198697607) (lf 12953526449) (lf 9298240007367613317292) (lf 15704342595)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 576527280542384216) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 423386749323591750) (lf 3293509) (lf 96218744414351)) (node (lf 1515577) (lf 893029) (lf 12885426211) (lf 1515577)))) (node (node (node (lf 1335435) (lf 136902151184537) (lf 1908841) (lf 11677769774)) (node (lf 954862087519248530) (lf 1026937276964864194) (lf 132506722107568) (lf 126458199326806)) (node (lf 127005338427527) (lf 53331750412365) (lf 4722929499901061333052) (lf 127005338427527)) (node (lf 132503030849681) (lf 136903762043081) (lf 113259361976336) (lf 132503030849681))) (node (node (lf 110511187370119) (lf 68723839311901) (lf 4501501009324950700106) (lf 128655075131446)) (node (lf 14429905047) (lf 7047094345) (lf 133605898215603) (lf 16108003440)) (node (lf 1400875) (lf 1080978823225868432) (lf 1007727) (lf 1400875)) (node (lf 16308920467) (lf 53332555702301) (lf 13087473688) (lf 16308920467))) (node (node (lf 9731956875) (lf 4362592311) (lf 68727060930605) (lf 136352327729216)) (node (lf 1581213) (lf 15772262603) (lf 2040051) (lf 136355683172466)) (node (lf 12685025453) (lf 14295916693) (lf 8657838145) (lf 12685025453)) (node (lf 279253966913847318) (lf 576514084926324816) (lf 13087506460) (lf 279253966913847318))) (node (node (lf 360314359609671688) (lf 614467) (lf 7584210991) (lf 16241942642)) (node (lf 1417385) (lf 1695823) (lf 16712114409) (lf 1417385)) (node (lf 96768768655502) (lf 423386199232135190) (lf 3318163) (lf 96768768655502)) (node (lf 66524279136281) (lf 1941733) (lf 14362632278) (lf 66524279136281)))) (node (node (node (lf 873787397950750854) (lf 9150418326558640242840) (lf 136905372803303) (lf 131953073193006)) (node (lf 100615582834835) (lf 56630687948871) (lf 64329148424243) (lf 136353804124246)) (node (lf 8486322024707295297670) (lf 62127843434513) (lf 139104664527037) (lf 8486322024707295297670)) (node (lf 132503030800529) (lf 1117012018962530504) (lf 126453501706256) (lf 132503030800529))) (node (node (lf 756688309946753158) (lf 12953559213) (lf 130307900137643) (lf 138550679928886)) (node (lf 48932092846089) (lf 13490512009) (lf 68727597867093) (lf 128658296356966)) (node (lf 11611234443) (lf 14430150867) (lf 909375) (lf 11611234443)) (node (lf 12416622771) (lf 16980353229) (lf 15369175064) (lf 12416622771))) (node (node (lf 11745239183) (lf 1581121) (lf 132507057873069) (lf 14362001475)) (node (lf 12953297049) (lf 129206509461643) (lf 1990887) (lf 12953297049)) (node (lf 1433647) (lf 16443482325) (lf 3178789) (lf 1433647)) (node (lf 12416639155) (lf 106994141370980030466244642) (lf 15369207836) (lf 12416639155))) (node (node (lf 14027202705) (lf 1663171) (lf 7449927759) (lf 16913031292)) (node (lf 1876141) (lf 4058707078566841499662) (lf 16712016057) (lf 1876141)) (node (lf 62126769446959) (lf 14430134423) (lf 3244397) (lf 62126769446959)) (node (lf 101717107974297) (lf 495453140528414758) (lf 15704809578) (lf 101717107974297)))) (node (node (node (lf 13355786375) (lf 12617924778) (lf 136905372803241) (lf 105565330604086)) (node (lf 14429659287) (lf 127007486189767) (lf 549502933931802674) (lf 15704342624)) (node (lf 12416524455) (lf 114912858316945) (lf 139104597409980) (lf 12416524455)) (node (lf 8855301943827363070096) (lf 14765670602) (lf 136349106503696) (lf 8855301943827363070096))) (node (node (lf 13624270987) (lf 16980091061) (lf 1062978719843958954) (lf 117660629778496)) (node (lf 7969822186296669536392) (lf 15638143177) (lf 139104664576181) (lf 138553901154406)) (node (lf 129204361715851) (lf 16309215443) (lf 8658067569) (lf 129204361715851)) (node (lf 12685090997) (lf 6510338135) (lf 133051108442136) (lf 12685090997))) (node (node (lf 13892706443) (lf 576496490592534576) (lf 139104396091565) (lf 1876035)) (node (lf 1368227) (lf 14832738507) (lf 1892535) (lf 1368227)) (node (lf 4058562945234340462606) (lf 52232775720983) (lf 3162431) (lf 4058562945234340462606)) (node (lf 12282388647) (lf 8929278099347788546210) (lf 136349911810076) (lf 12282388647))) (node (node (lf 5570453523) (lf 1646787) (lf 62129856716849) (lf 126457662455886)) (node (lf 56628540203047) (lf 114912858300559) (lf 1121530463204868280) (lf 56628540203047)) (node (lf 62126769446929) (lf 66526963769431) (lf 3219847) (lf 62126769446929)) (node (lf 101717107875993) (lf 128108608643239) (lf 16912769148) (lf 101717107875993))))) (node (node (node (node (lf 1335431) (lf 136901614280857) (lf 15504007335) (lf 113261375242286)) (node (lf 14161436819) (lf 1745101) (lf 132506990739664) (lf 138552290541646)) (node (lf 127004935774343) (lf 114363102445710) (lf 68727732084797) (lf 127004935774343)) (node (lf 132503030849705) (lf 66526963769369) (lf 100065222246416) (lf 132503030849705))) (node (node (lf 13355901063) (lf 1548349) (lf 9150666052578913616040) (lf 12214599734)) (node (lf 14429642899) (lf 8486430125394151096454) (lf 16309313747) (lf 15436914790)) (node (lf 15637815465) (lf 132505178546321) (lf 1056879) (lf 15637815465)) (node (lf 16308936883) (lf 68725987057749) (lf 100065759117336) (lf 16308936883))) (node (node (lf 1171471) (lf 139101174472877) (lf 68727060930667) (lf 128655746220096)) (node (lf 1228942) (lf 58829174300683) (lf 9150688575524852891828) (lf 133057014022256)) (node (lf 12684992683) (lf 14564368595) (lf 8658034753) (lf 12684992683)) (node (lf 1499191) (lf 436900847076180048) (lf 100066027552796) (lf 1499191))) (node (node (lf 13892968591) (lf 106115490054320) (lf 7584211051) (lf 15705071722)) (node (lf 1384611) (lf 15906611405) (lf 576527280542384184) (lf 1384611)) (node (lf 792729753094504590) (lf 3468384250458863616022) (lf 3342661) (lf 792729753094504590)) (node (lf 35737953558553) (lf 958565) (lf 12886237248) (lf 35737953558553)))) (node (node (node (lf 1597579) (lf 136901614182553) (lf 66528037642343) (lf 15369355310)) (node (lf 1237015) (lf 1630279) (lf 1990771) (lf 128657222615126)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 4722929499901061201980) (lf 6715398561535624495238)) (node (lf 132504104607917) (lf 119311441666201) (lf 117657408552976) (lf 132504104607917))) (node (node (lf 92919001391241) (lf 68723570810909) (lf 4501501009324950700074) (lf 131953610063926)) (node (lf 7896026202252887867526) (lf 14027399367) (lf 1099011914909499570) (lf 16242221170)) (node (lf 11745468587) (lf 1728595) (lf 1007711) (lf 11745468587)) (node (lf 8929043885775664726162) (lf 68725987057693) (lf 113259898847256) (lf 8929043885775664726162))) (node (node (lf 113809185431691) (lf 4362592303) (lf 110016382146554406048989228) (lf 138551351017536)) (node (lf 1253521) (lf 13758980235) (lf 2040039) (lf 138554706460786)) (node (lf 15906250925) (lf 14832836821) (lf 3162371) (lf 15906250925)) (node (lf 279253416822489110) (lf 576514084792107088) (lf 113260167282716) (lf 279253416822489110))) (node (node (lf 9731956873) (lf 680003) (lf 7449960551) (lf 16643981379)) (node (lf 1482921) (lf 61028331806791) (lf 16712114393) (lf 1482921)) (node (lf 96218677297294) (lf 14564384979) (lf 3260771) (lf 96218677297294)) (node (lf 66524816023577) (lf 2007269) (lf 1335392) (lf 66524816023577)))) (node (node (node (lf 4764917767) (lf 9150449853405433495704) (lf 132506789404873) (lf 133052584837166)) (node (lf 118207768879251) (lf 56630151012359) (lf 63228563054643) (lf 138552827412566)) (node (lf 1384489) (lf 62128917192777) (lf 139104664395965) (lf 1384489)) (node (lf 132504104607889) (lf 1117012018962530456) (lf 128652524994576) (lf 132504104607889))) (node (node (lf 900812294115631238) (lf 12953559197) (lf 129207851638955) (lf 12885450816)) (node (lf 12416393367) (lf 14564335817) (lf 68727597867061) (lf 131956831289446)) (node (lf 15772000427) (lf 118211795902611) (lf 778303) (lf 15772000427)) (node (lf 12685058227) (lf 14832738461) (lf 126454038577176) (lf 12685058227))) (node (node (lf 13892722831) (lf 4722659250934311747632) (lf 139104127639757) (lf 14362894422)) (node (lf 105563586494608) (lf 15772246155) (lf 1990871) (lf 105563586494608)) (node (lf 4058562945784431853606) (lf 9003002018649834406036) (lf 3260709) (lf 4058562945784431853606)) (node (lf 12416639143) (lf 133606435250403) (lf 128653330300956) (lf 12416639143))) (node (node (lf 7674638247921714299016) (lf 1728707) (lf 7449927727) (lf 117661569302606)) (node (lf 1876149) (lf 4058707078566841466894) (lf 136905641238745) (lf 1876149)) (node (lf 62125695688721) (lf 14430036119) (lf 3285391) (lf 62125695688721)) (node (lf 106115288719529) (lf 495453140528185382) (lf 16107462768) (lf 106115288719529)))) (node (node (node (lf 10134610055) (lf 1540274) (lf 132506789159081) (lf 12214362166)) (node (lf 100615582834823) (lf 113812943986823) (lf 549502383035138098) (lf 16107044960)) (node (lf 11342766217) (lf 132505178595529) (lf 139104597278908) (lf 11342766217)) (node (lf 1466419) (lf 1802450) (lf 138548129792016) (lf 1466419))) (node (node (lf 13624500363) (lf 12684992669) (lf 129758144315562) (lf 12885688384)) (node (lf 14832607389) (lf 15638012041) (lf 139104933028053) (lf 131957099724906)) (node (lf 15771984011) (lf 14430134419) (lf 8658067553) (lf 15771984011)) (node (lf 16443187381) (lf 6510338127) (lf 136349643374616) (lf 16443187381))) (node (node (lf 113811198697611) (lf 106115557171377) (lf 132507057627309) (lf 1876163)) (node (lf 1400995) (lf 15906480331) (lf 1761463) (lf 1400995)) (node (lf 97318524510375) (lf 52232641470535) (lf 3178821) (lf 97318524510375)) (node (lf 12282388631) (lf 1876069) (lf 11677319203) (lf 12282388631))) (node (node (lf 12013707411) (lf 1679555) (lf 132507057856721) (lf 128656685744206)) (node (lf 100617059377319) (lf 114912858267791) (lf 8389615731) (lf 100617059377319)) (node (lf 106114751783085) (lf 53332287348761) (lf 83572547584016) (lf 106114751783085)) (node (lf 136901614297257) (lf 15638257863) (lf 100067235512366) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4e2c881770c15 0x1b560bb817d0c01 0x1b542c281750b11 0x11ac1df82f08dab) (w 0x11ac33e46d78622 0xadc14646d988d2 0xc2415783048db7 0x1adc23686108dbb)) (q (w 0x11a423b86148dbf 0x5cc12e46df8dbe 0x1b8e07e83f88dc3 0x1b9634d840f0d45) (w 0x103c373c3870b6d 0x1a7c1c385ba8dd3 0x1b9c34d46eb8d92 0x5f412e46e78d76))) (q (q (w 0xe3c14646ed83d2 0x1bc620784e48ddf 0x1bce127824d0bfd 0x72237ac4690a71) (w 0xe6a37bc24d03d2 0x9e421c46f985a2 0xb6c36d46fb84ea 0xa3237fc3070dfb)) (q (w 0xd9218ec31d0642 0x4ec0b74701851e 0x1c1607e81568e07 0x55a383c30b0799) (w 0x5d412e4709825a 0x1c3618c83cc8e17 0x1c3e233846f0d6d 0xf3237fc6ff0611)))) (q (q (q (w 0x3242e8471186fa 0x3840d680148e27 0x1c5e05680c68e2b 0x13aa38cc40f07ed) (w 0x1c7629d871b881e 0x1c7e0a3814b0a39 0x10e2390c451090d 0x80c07c472388a2)) (q (w 0x195c2f680148e4b 0x17fc03386228e4f 0x178c02d80148e53 0x1a92395c5ff0c42) (w 0x1504352472d8486 0x17f433a80148e5f 0x18e42f380148e63 0x17bc32d80148e67))) (q (q (w 0x9ec2a985668e6b 0xcfc00a47378ab2 0x1c9610487248e73 0xed439dc2c90741) (w 0xe2e1c586ee8e7b 0x1bbe39a805d0cf1 0x17b433b805d0029 0x1cfe37783bd0cae)) (q (w 0x1d061df83c10d11 0xc041bc473f8e7e 0x19e4033860a8e87 0x1ce639c83a28e8b) (w 0x1d1e31f83bd0c79 0xef433b80670c11 0xb4c02047498e8a 0x146a3a5c6790e6a))))) (q (q (q (q (w 0x523a6c3ed07de 0x1a523a7c6210bc6 0x1d4631e862503d2 0x18ca3a9c3b50519) (w 0x1d56313862506fa 0x189c31f81e90d45 0x1d6603380c68eaf 0x1824119818301f1)) (q (w 0x1d6e0a6868b0bda 0x8e435985fd0e49 0x5fc07c475d846a 0x1acc2fe861b0ebf) (w 0x1d8e033816a8ec3 0x156a3b2c4ff0a1d 0x15462ab81a10aa2 0x155e3b081830c35))) (q (q (w 0x1d8634585ed01f1 0x8723b3c55f04f5 0x14723b4c0df01c2 0x1c943b5c3ed07de) (w 0x17f407c47258ed2 0x82439287698d66 0x11dc20942038406 0x154c2ac476d88da)) (q (w 0x2141cf455381ca 0x1d7e0c1875e8ab3 0x1cca3b7c239043d 0x16c303477180ba) (w 0x4ec0b4477380ba 0x1dde02d80c68eeb 0x18023b8c7710c75 0x1874033877984a2)))) (q (q (q (w 0x934394477b8c76 0x99a3bdc77b049e 0xef41e5477d8316 0x1e0614d83068eff) (w 0x1e0e29f853b0d45 0x1e162a185490d45 0x1e1e31f85450c99 0x1e1c2a685470d45)) (q (w 0x189c2a286328f0f 0x1e2e13982a88f13 0x1e3633184690cd5 0x186a3c7c4ff0a71) (w 0x18ea3c8c5c5045a 0x181400a479388f2 0x11d434647958bc2 0x17ac00a47978cee))) (q (q (w 0x151435d47998ca6 0x4e40b5479b8d36 0x4423cfc05f0f3b 0xae4212411181ba) (w 0x1afa3d0c48b0912 0x5b23d1c46f08d2 0x1b223d2c0ff0306 0x1e163c2869f0a8a)) (q (w 0x1e9e11981a30439 0x1ea615b82bd0919 0x1eae35f84730c29 0x1eac23684670c25) (w 0x18241be86188f57 0x1ebe239869c8f5b 0x1ec618f84170581 0x1ece0a38151087d)))))) (q (q (q (q (q (w 0x1ed614182870659 0x1a843dbc4b309d1 0x14a438e869b09aa 0x1ee604881cc8e3b) (w 0x5b407d81d70c4e 0x75c0e686268f77 0xef40f2853701f6 0x48c0a2819c8f7b)) (q (w 0x3443de816d02de 0xe041ae85b3019e 0xef433c80670d46 0xc1a1aec47b0782) (w 0x79438e47bd8546 0xd761de86a306ba 0x62c10b81d9018d 0x14dc2d987bb0246))) (q (q (w 0x1a941ae869f03ca 0xef41e0867900ce 0x1c76116825886bb 0x3243a387bb8ba6) (w 0x14dc294835d01a2 0xef4352835903ca 0x1efe370874686bb 0x14a406780d10b22)) (q (w 0x84a3e0c1e50a6e 0x67c10f8261037a 0x23c0ec86270396 0x1f0e0f28537018e) (w 0x84e10b80ef0425 0x85e07680f30429 0x182c1ac87c10f85 0x1efa3e0c3bd06ba)))) (q (q (q (w 0x13a41c085b301a2 0x79429b85290966 0x1f0e1de86a306b2 0x1f1629b85290dc1) (w 0x1d1c06887b90b65 0x135434d80fd0f8a 0x14dc31387c30d42 0x1f0e1ac83bd03ca)) (q (w 0x7e42d9838109d1 0x1efc1de81e50a52 0x1f0c26c86a10966 0x182c3e080570b22) (w 0x1a8c33c86a506ba 0x14a41ac83c1077a 0x87a1aec1e50a6e 0x67c3dfc259044e))) (q (q (w 0x14bc294849b0f83 0x136c34d83d30a6e 0x1a2426b86a10966 0xd7434e81e50c7e) (w 0x126a3e1c6a30d4a 0x1a7434d83d30a5e 0x1f1e35186a50966 0x1f1c3e4c19f043d)) (q (w 0x1a8426d87c304c2 0x1f0e1ae868909ae 0x111422384890d3d 0x122417284628f97) (w 0x1f360788129091a 0xa0417284250919 0x84407b87a108c6 0x1f3e26d84df0f9a))))) (q (q (q (q (w 0x8423e8c0c90495 0xb623e9c0ed01e6 0x1f561cf83a305ba 0x2dc10947d780ce) (w 0x87a0ecc0c703b2 0x48c0cc47d98352 0x39c07582108fb7 0x1f3c19683028fbb)) (q (w 0x9cc13a827d04fe 0x19c02b80150fb6 0x137c3ee87d300c6 0x1d24370858e8f9f) (w 0x79429b85290e8e 0x15c3e183bf06ba 0x2ec3a147dd83b2 0x84c053833f0746))) (q (q (w 0x1743ee84df0f9e 0x8b43b240bb83b2 0x12cc2e781d9875e 0x135c10986830192) (w 0x19dc342868709be 0x2ec1df85290c76 0xde205dc7c306ba 0xe8c16483010716)) (q (w 0x12623a1c33f012e 0x14a40ec47cf865e 0x1f761c384e883b3 0x1f7e13a82770745) (w 0xde23f0c0d10429 0xb2418083bb069e 0x29c19f83a3073e 0x1f963db86928fc7)))) (q (q (q (w 0x12cc06887dd0b5d 0x14a433b84d70d06 0x523f3c3bf03ca 0xb4c3f4c0ab014e) (w 0x13a23f5c3a3018e 0x135c36347ed8a52 0xfb423147ef8d22 0x1234244831b0fe3)) (q (w 0x136c26b86b88fe7 0x1a3426a86928feb 0x14a438d47f58fea 0x1e8414084628fef) (w 0x1f343f983eb084a 0x1fe43fb87ee8ff3 0x1fb425987f507e2 0x1f923f7c1e5042e))) (q (q (w 0x9943f784d909be 0x2ec3f381e50a52 0xe1c3f2c35d0f86 0x6f410f47ef8f86) (w 0x1ba427347f7836a 0x9943f287f90dd6 0x135c10b85bd0966 0x1fbc2d884df09b6)) (q (w 0x2ec3f381e50a52 0x2ec068835d0f86 0x1fe438d86ca8dd3 0x85c2e08265070e) (w 0x1a1c0f2852901a2 0x136c35e84df077e 0x1f9606687e28e37 0xd74374871b0d2d))))))) (q (q (q (q (q (q (w 0x52374c0bb0f86 0x1c6e02e80630fca 0x1f9606383750fd5 0x19c434286950e36) (w 0xefc05d86e90bf6 0x72a05dc35d0f86 0x23c130835d8f92 0x79429b8625018e)) (q (w 0x1ba605d84d109a6 0x3ec07e816d0c15 0x14dc3e4c1cd0f87 0x97c0a282208fcf) (w 0x16cc07c80910fce 0x17bc34c86270d36 0x81410586e9077a 0x133c26981e5041a))) (q (q (w 0x14a412e46e98176 0x7940b887eb8a6e 0x1f9c1b183f88fdf 0x1a841e987ef0f86) (w 0xef434e86270d36 0x133c26981e50a66 0x13443748747099a 0x20c0d743638176)) (q (w 0x17b411387f7043e 0x1d1c1b180c704b2 0x79429b85290dd2 0x2ec26884cd09a6) (w 0x1ba60cf822486c7 0x5740e487e7825a 0x5723f7c5370a66 0x8d411087f9825a)))) (q (q (q (w 0x82c07c85370a66 0x163c3e28747040a 0x19dc31280fd00ae 0x794346868b0bda) (w 0x1d2402384cf09a6 0x7223fdc4d10e82 0x51c0a047fd8a6e 0x200610f82250fff)) (q (w 0x3f402e87fd033e 0x17bc313869b0cf2 0x1d240aa87fb077a 0x133c268874106c6) (w 0x2ee0f280bb09a6 0x19e41b1c05d1001 0x1ffa3fdc5ef0782 0x1ffe10f82250076))) (q (q (w 0x15ec2a748038bde 0x201620684e68a9f 0x201e32684d10e8d 0x1bba3f7c0470fdd) (w 0x19e440181ad00c6 0x192a401c4d70e82 0xcfc3ea48098e36 0x1d0402d80610e6a)) (q (w 0x196c3a2860b05da 0x1e6419f87d69017 0x1f5e3b9860700c2 0x12cc3a187dd0b49) (w 0x178430d8619002a 0x19c03186170c1e 0x134426b87df0fae 0x202c1df87490ee6))))) (q (q (q (q (w 0x1fbe29487ef101b 0x1fbc07e85291019 0x12741b081ca8fdf 0x1fea406c5370a5e) (w 0x19c406880f833e 0x1a2435186790966 0x136c26786a10e82 0x1fbc352869b09aa)) (q (w 0x19dc03383629023 0x204e1de83bf0bda 0x18442ca86e10c89 0x198c03380570e36) (w 0x14a426d867d0be6 0x1c4a40ac3bf0a6e 0x16c4068874703b2 0x1a5c1de87ed070e))) (q (q (w 0x205434684cf0d2a 0x1fbc40883bd0fea 0x1fb626786948e27 0x1fd434b868d0966) (w 0x1aec25986bc902b 0x1c4c40a84d109b6 0x1fbc40883bd0fea 0x161c370861c8e27)) (q (w 0x188c39480570e36 0x14a426f86210bc6 0x1fbe1df87130a6e 0x204624d819f1025) (w 0x1a4c34684b307a6 0x134c26c84dd0d2a 0x1fbc34786970c4a 0x1fbe389852f077a)))) (q (q (q (w 0xd7c0f180fb07f1 0x14bc24d8499033e 0x205e052835f8a66 0x19e402e80630e6a) (w 0x1d0434484b307a6 0x137c35186a10d36 0x189c26984d909ba 0x1c4c3f786a50d3a)) (q (w 0x6a41b147138176 0xf4c40b84e086c7 0x1cd4344869d091e 0x1d0433c805d00c6) (w 0x16ca3f7c4e307e2 0x189c40bc0d103da 0x1fbc35084d90eae 0x203c34447ef89c6))) (q (q (w 0x203e3a0874902aa 0x133435083d30936 0x1a7429787ef0d46 0x14bc1b0849e8fdf) (w 0x189c07e8361839e 0x12cc35184d3101e 0x1a2434e853707a6 0x1a8a40cc7410e92)) (q (w 0x206e3ab8627102e 0x1d5a40ec4d9099a 0x205e0e386a3102e 0x207435088190fdd) (w 0x1374267881a8fdf 0x206a3f7c7ef0d36 0x1a943f784df09a2 0x1f5a3f7c7130176)))))) (q (q (q (q (q (w 0x1f8c2d747d78ca6 0x16a23f1c0d1019a 0x1f8c31d86430e86 0x3442d147e38026) (w 0x1f7c3cc87330e36 0x206e06885ae9033 0x1f8c40c877100ba 0x18c40d863a8fc7)) (q (w 0x7a43f783bf0fc6 0xfc4270871303da 0x1f8e24781c709c6 0x17f434b871b0c9d) (w 0x19122fec6870cea 0x17cc331867d0e36 0x3442d8481989b6 0x206440ec7511037))) (q (q (w 0x138c0f481ed0fc6 0x1fbc1de83bf0e26 0x136c34a47e3838e 0x134434648198d76) (w 0x204240cc819099e 0x1f8c40c83d30a5e 0x1c6a408c7ef077a 0x134434285fb0ce2)) (q (w 0x1f8c3f783bf1022 0x1743a180149023 0x17ec33885bf00c6 0x207e34a86b10d0a) (w 0x163c410c17302b5 0x19dc3a4805701fa 0x201c0f3881f09a2 0x14cc3f188191022)))) (q (q (q (w 0xefc38980470a6e 0x191a3f1c7ef077a 0x1c6c408c6c303d2 0x17d4347867f09a2) (w 0x7a42fe48238cce 0x1c6c40345fd8966 0x1a142fd867103ce 0x17f434a85fd103e)) (q (w 0x3e420e87f28bfb 0x1a4440981b7046a 0x56c0b8817704ce 0x11c05d85370a66) (w 0x163c3a485ed0d16 0x13441df867700ae 0x10b2412c7ef077a 0x208440348278586))) (q (q (w 0x15c07e858f104a 0x134440c86770e92 0x14cc3f185fd09c6 0xef441180470a6e) (w 0x17f638987ef077e 0x1f8e26684d10d25 0x1f8c36684d70d29 0x1a0c3368808900f)) (q (w 0x7b440e84d70bf2 0x17f43f1880703d2 0xef41df8713038e 0x136434945fd8fde) (w 0x135c31848098c4a 0x169a404c80909be 0x5430e81ef0e86 0x18cc031805d0e36))))) (q (q (q (q (w 0x188431485e30c46 0x1c9a38dc4df09a2 0x19c031805d06c6 0x1c6c2f686770c4a) (w 0x1fbc1df83bd0bfa 0xabc3c545fd8e26 0xc2418284dd0e27 0xc00582d3015e)) (q (w 0x2a405280148e37 0x14a440a850e8fdf 0x50240ec6970a5e 0x89c1338221028a) (w 0x51413348218bda 0x20960a08823846a 0x14dc112819f039d 0x3f44128625011e))) (q (q (w 0x2ec0aa8821103a 0x3342e88697075e 0x1c6c3f786250d12 0x31c3a0867701a2) (w 0x20763ef85ed0bfa 0x5b401281210225 0x111c348818b0912 0x10ba410c5ed088a)) (q (w 0x4b4349842f87a6 0x1d7c10f8221034e 0x1a2c299852f04c6 0x89c28848298bda) (w 0xfc4410882904ce 0x1f72410c52f0a52 0x205440c882983da 0x189440e86091042)))) (q (q (q (w 0x14a4063871b0fde 0x1d0433b868f0176 0x1f7c2f680d10b62 0x17f406685d1075e) (w 0x144240ac6890d2e 0x12cc287481d888e 0x1c6e38d80c69043 0x3e409087cb0a21)) (q (w 0x5ac13381470466 0x17bc297852902da 0x1a7a288c69d0d32 0x14a4288818b103a) (w 0xe7a288c69d0a5e 0xb243da83bb0686 0x1cd40138309060e 0x31c38d81a5034e))) (q (q (w 0x34c0c5875f043e 0x33434c822704ce 0x1f2e3ef85ef01a2 0x1ed4415c027060d) (w 0x6940d383430e6a 0x8cc10f80c7073e 0x31a416c0d10e36 0x20b43af45598ab2)) (q (w 0x94069816d0316 0x1c6c39a8699018e 0xe942ac85ef01a2 0x1a9405d87cb0a22) (w 0x20541de86790fbe 0x6ba288c5fd0e82 0x1fbc11982250956 0x144441280c7073e)))))))) (q (q (q (q (q (q (q (w 0x17bc068871b0ab2 0x17f43a086790fbe 0x20541de80bb04ce 0x1f2e05480c68ebf) (w 0x1d7c416c2630441 0x34438d8511104a 0x17bc2fe87410cf2 0x1d7e05d8815077a)) (q (w 0x136435188210d41 0xef4297852909a6 0x20c60f681cc905f 0x1a8c34d81ed0f91) (w 0x20c0d784cd09aa 0x2441128233018e 0x99c113882f0c4e 0x20943af83a5105a))) (q (q (w 0x3442d9871b0a22 0xef42f786a50cf2 0x17f405d8537102a 0x79c0e645118e82) (w 0x1d7e063808f0a6e 0x1c4e18487130609 0x26439a87c985a6 0x1d7c2d988158126)) (q (w 0x1f0c3a08679018e 0x1d7e3a3862707e2 0x1faa3dcc1e70f71 0x31c40a85b303ce) (w 0x17f41f8875f02e2 0x1d0433c85110e8e 0x89c12c475f8c4e 0x12cc3e0880c8f87)))) (q (q (q (w 0x133c35086a30eae 0x189c3af869b09aa 0x14443a385370a52 0x1fba3afc6890d4a) (w 0xd7c3e0c09b0e36 0x1a8434d84b307a6 0x134c26c84dd0d46 0x1a7434486790ebe)) (q (w 0x17f405d85ef0d4a 0x96205dc7df0e82 0xd241dd435f8ea2 0xe8c1d082e30ebf) (w 0x24c39382d3060a 0x1fae06380c90132 0x14dc400819f0395 0x3ec0e647ef8bda))) (q (q (w 0x972406c08f0a6e 0x20340b6882f82e2 0x16c438d81e70fde 0x23c3e086250fd6) (w 0xef42f68677018e 0x1f7c28887470176 0x17f429b85290e82 0x37406f816e8177)) (q (w 0x79c0f485be8a23 0x1fbe1e984308fd7 0x37c419c0e10449 0x180241bc7e5106b) (w 0x20da41cc5ff03d2 0x20de3ef80bb0bfa 0xefc31d81d90b9d 0xefc34141d98966))))) (q (q (q (q (w 0xefc311483b8d42 0xefc342483d8c4e 0xefc352483f8d46 0x1d5c3dd48418d0e) (w 0x14dc29481d90c7e 0x20ec268883f09be 0xfc11047bb89ae 0x2fc1db82d91087)) (q (w 0x31c1ba839f0746 0x20a42d747bb8f76 0x20a62598529077e 0x1cd4422c03f0745) (w 0x31c05580a706ea 0x20a43e3819f044a 0x20fc42087bb01a2 0x1f7c41b883b107a))) (q (q (w 0x136c26884df0bfa 0x73205dc0bb09ae 0x7b427445fd81fa 0x1f1e18f828c8f77) (w 0xcd4173830308ca 0x20a61d183a106e2 0x142a41bc0fd02b9 0x79c2d8483b874a)) (q (w 0x18c39c48478e8e 0x211400a473985a2 0x10141ed484586ea 0xb9c17184390606) (w 0x21c10f80bf0776 0xe8c1d083490686 0x1a2c32b867705a2 0x21261de83bf0176)))) (q (q (q (w 0x1a406980cb03b1 0x1ce442086850276 0x1400580a7018e 0x212426883bf0176) (w 0x7663ef80df091e 0x184425c8370c0d 0xec39c80150cfa 0x14dc29980c7008e)) (q (w 0x136c09683bf0176 0x1f7c06f848f1092 0x2ac422484d83b2 0x123c42481d9109a) (w 0x20a20ecc7df01be 0xb44414c4390296 0x18a4311884587b6 0x212406f84df09b6))) (q (q (w 0x2ec24781d90fbe 0x1cfa0ecc0df077e 0xa3418f830500c6 0x10e40a582e708ca) (w 0xe841a08339094e 0x2ec16887df0746 0x1a2c33b8693109b 0x213e1de81d9077e)) (q (w 0x135c34186af1089 0xefc05d87df109e 0x7643fa83f101be 0xf6c22141d9877a) (w 0x1a0c35785f905a2 0x110c25383a2908b 0x211426b867705a2 0x2ec3fa83f10fbe)))))) (q (q (q (q (q (w 0x21160ec83bd077e 0x123c1de85ed1091 0xfa41ed4849908a 0x89c110484f81c6) (w 0x14bc294850d10a3 0x1a14259843b088a 0xb4442083bf09a2 0x212426d884f0886)) (q (w 0x2ec0ec848f0fbe 0x1fe421d41d9908a 0x210616883088ff3 0x135c35184b30d41) (w 0x20a4221484589a2 0x136c26b884f05a2 0x182c3e2863e9053 0x14403080cd0b22))) (q (q (w 0xcd417387350776 0xe8c1d08439067e 0x205c26d84d7109e 0x196c26f862709a2) (w 0x20ea424c1d90176 0x1a94422852f0a52 0x1ba40e4483b83b2 0x18430580fd10a7)) (q (w 0x20ec1cf833f0e6a 0x1a6c29b8445086a 0x189c268881709b6 0x21240ec80bb09be) (w 0x4ec0ae860a9077 0x4b402385370a66 0x213c05d883b0876 0x136c0ec865b09ae)))) (q (q (q (w 0x122c15c832890ab 0x1b9427348578912 0x1540b088570d3e 0x10ec42a80fd0c16) (w 0x205c42482cd1076 0x189c35288450a52 0x1a6c26886a309be 0x20a426d84d7109e)) (q (w 0x76405d865b0d32 0xec01e84429077 0x135c427883b108b 0x76432d80bb09b6) (w 0x212604382249077 0xb8c21c84050605 0x87c05f83bb05ce 0xe8c19d80870742))) (q (q (w 0x18c39f80bb05a2 0x20ec0ec87410cf2 0xeec05f821e90ab 0x2154427843905ce) (w 0xe841a080870676 0x18c168873f0746 0x2ec41d87410cf2 0x19e241dc1d90cb6)) (q (w 0x2143a08343109a 0x1a6432d80c706ea 0xe841a4883b03b2 0x129c1a1484d8746) (w 0x21341ba80850886 0x2ec1d183a10692 0x20ec06381d90cb6 0x1fa43a08678909b))))) (q (q (q (q (w 0x31c42682d705a2 0x76432d85ef1076 0xef433b40bb8176 0x1d0416881d98cf2) (w 0x213607e815a9077 0x1842c6860702ee 0xefc29b853300a2 0x1fac3854855808e)) (q (w 0x1a406980cf0c76 0x216629b85290c0e 0x18ea42dc1e904b9 0xe1c2d780d10dda) (w 0x1542c68319079e 0xcfc1cf83a510b2 0x114434088550f32 0x134429b85290876))) (q (q (w 0x1bb626d83bf0cfa 0x14dc299813b1095 0xefc33e84df107a 0x212e096804709b6) (w 0x1bb242ac1e90f89 0x17ac3f480c71096 0x9d442780bb077e 0x137c41e82d709b6)) (q (w 0x135c16884d1107e 0x67c3b745eb9076 0x212e228843a8ddb 0x182c42cc0fd0391) (w 0x4ac07c485d8a6e 0xacc15a824504c2 0xdec25883790a3a 0x1a7c37284eb09ce)))) (q (q (q (w 0x10d40b0813310ae 0x134441f80bb0a52 0x1ff407d86990bde 0x20f426d869b10ba) (w 0x1b242fc83b09be 0x1b940e584eb0166 0x11440b8869f062a 0x3ec42f843b02d2)) (q (w 0xe7c1d8828d0ffa 0x21740308735067e 0x14a406885b30dda 0xb3442780bb0a6e) (w 0x19e434c84d7107e 0x31c02384db0d36 0xb5c2f787e9102e 0xb4441e84d104ea))) (q (q (w 0x17ac2c8883b09be 0x1a7c18a82f28167 0x1bb6299845105e7 0xabc376848705e5) (w 0xe3c1bc828f0566 0xec41dc828d01ae 0x18439a833f073e 0x2cc31f87c50c16)) (q (w 0xb0c05d85330b22 0x11c33c8699059a 0x17bc3f48817018e 0x20f4268827505ae) (w 0x17ac41d84df05a2 0x14dc29987f88167 0xbcc21a885285e7 0x2cc02a860b01fa))))))) (q (q (q (q (q (q (w 0x1fa40638047102e 0x20f42f585ef0d36 0x137c29b82d705a2 0x9d426b884f09a2) (w 0x5b2059c83b09b6 0x4ec0b542f38052 0x17ae228851a871f 0x1bb63f2805d0e71)) (q (w 0x189239cc519043d 0x10e23e2c4d309a2 0x7a433847f98a32 0x13341ed47fd8c72) (w 0x13741ed483b899e 0x37c221485389b2 0x136c26b86ed109e 0x562376c3a304ee))) (q (q (w 0x14dc299869f0da6 0x21760bb81588da7 0x1b4c1de858f0d22 0xa342028303063e) (w 0x14dc29983e9109e 0xec41d182770e7a 0x1b4e05d80b30742 0x4b436987390871)) (q (w 0x1cfc1a08087044a 0xe8c1d086ed0e92 0x11c031806700ae 0x1b4e17680b30176) (w 0x115c14683b10741 0xabc139843907da 0x1d4a39cc309060a 0x129c1cd873f8762)))) (q (q (q (w 0x20ec429840509c2 0x9cc39c80e307d2 0x1bb41848305055e 0x129e05980bb0da6) (w 0x31a369c0b30745 0xefc32946ed86ea 0x1bb436947398cb6 0x7663a081d88da7)) (q (w 0x87c21180ef035d 0x14400c832b0582 0xcd428c8015051a 0x115c1b8836f067e) (w 0x37c01d83ed08a2 0x110c21c83a30742 0x136c26b86d3109e 0x1ce40ec84df09a2))) (q (q (w 0x2ce05980bb094e 0x20da195c33f0745 0x1cd21b7c5370a66 0xddc0138727077a) (w 0x3cc263871e86e3 0xe2c04b83788847 0x108c0a040978026 0x88411e81ae8717)) (q (w 0xec41c544238ffe 0x146a253c39f0442 0x5aa369c5210386 0x5aa376c14b029e) (w 0x14843a9c147029a 0x46c0b546ed8dda 0x46c012811290bf 0x31a430c16b02de))))) (q (q (q (q (w 0x1114216486386ee 0x178c3f2883c90cb 0x7b42fe45e389be 0x20fc33e85af0c0e) (w 0x134429b83bf0fca 0x21842f1809d011e 0x2ac0538015007e 0x1f9626f84db018e)) (q (w 0x1f9437488170395 0x134429b8015007e 0x31c05580a7011e 0xe8a2f1c8350bc6) (w 0x178c3f2c0c706ea 0x9d418487388bc7 0x206a2f1c8630bc6 0x1ce60e3875103da))) (q (q (w 0x1a2c40dc73f0741 0xc1415782730176 0x20d62f181d90612 0x20d41de86991035) (w 0xc241828273055e 0x20d62f181d90176 0x20fe299852f0fdd 0xb4c2ac8371018d)) (q (w 0x218e41a85e303b2 0x1182433c8310b65 0x200428d831f0dda 0xce425584a1051a) (w 0x9d405980bb073e 0x17bc41a82d30592 0xef443183070d32 0x35a376c5e303b2)))) (q (q (q (w 0x90411c84610646 0xd2c28f851b0e5a 0x31c1cf80990686 0x1cb62ac86990a0a) (w 0x99a434c34b0685 0x1bb4396486b83ee 0x156400a8863060e 0xb4c16482750176)) (q (w 0x17bc2f181d9106a 0x12ba376c0b3077a 0xc1a396c4d507b2 0xdc42308863863e) (w 0x87c11080830296 0xb4c16480b30a32 0xef434c873f03b2 0x1bb406380bb04ea))) (q (q (w 0x35a436c5e3106a 0x264183886f8642 0x86c041874b06e2 0xef434c873f0e82) (w 0x11411c80c704ea 0x20d416982c90482 0x2ec37683b903b2 0x40c205474b8bc6)) (q (w 0xae419080d7102a 0x61403b42fb85f6 0xdc415a809301ae 0x1cb41ee82fb060e) (w 0x11407c874b1002 0x1474120823d0472 0x76416982c90166 0x1cfc1dc83990bde)))))) (q (q (q (q (q (w 0x2ec13a83bd0d32 0x178c41a86ed018e 0x6ec0d742fb90da 0x145c10f84a30106) (w 0x1bb406387c105f6 0x76405d83bd0bde 0xbee41a82750bc6 0x5b4376c48308c1)) (q (w 0x3cc0dd81410a3a 0x201c39c81ca8e5b 0x1cb40d7848f099a 0x541b88025060e) (w 0x87c110819f0106 0xb2405980bb0a6e 0x1894047868b05a6 0x9d42f680c70f82))) (q (q (w 0x178c17d81d9106a 0x35c190873e8e5b 0x12ac04c8307073e 0x20c0d7801506e2) (w 0x31c3e0868b05a6 0x20d413a82fb0bda 0x90c11e85e303b2 0xc8605d872d0472)) (q (w 0xdc604c80930029 0x35c406818502d9 0xc844008371108e 0x8f412182390ec2) (w 0x1f04312872d0482 0x9d405980bb018e 0x17b40ec883505a6 0xe7a17dc5e305f6)))) (q (q (q (w 0x105c24343218f9e 0x178e043881286e3 0x1cb617d80b3073e 0x105c01a811f0815) (w 0xc641e7411f8f62 0xe5c08f8691079f 0x1cb41d283b10e7e 0x18c00a80bb0a52)) (q (w 0x15c2c780b100ba 0xe1c26782fb03b2 0x1a2c26a83dd0d12 0x1a342f686570166) (w 0xa7440d411f9032 0x2ec346811f0602 0x195c17d81d90d16 0x2cc2f183a2823f))) (q (q (w 0x1742f68063002a 0xbec0ec86890cae 0x14cc2978430872f 0x178e11c80d68863) (w 0x2ec09682210486 0x17b617d81d900ae 0x11c1e9836f1011 0x2cc34787410e92)) (q (w 0x2c42f6811f05f6 0xe5c16185ed0862 0x47e059868f0162 0x11c29b853302b1) (w 0x1d24068874702e6 0x76402b858f0e82 0xe5e08f85b105f6 0x884218c22704b5))))) (q (q (q (q (w 0x5cc1cb812d0bdb 0x47c2d880d10e8e 0x1d240ec80570b1e 0xbec29b85290e82) (w 0x8e402b80d6823f 0x884121867d0e86 0x2ec34d86a7077e 0xe5e00984db05f6)) (q (w 0x207c2c988550c85 0x15c06b80b10e86 0xefc00984d105f6 0x21c11c87d5023e) (w 0x2ec40082210486 0x4400581550166 0x205c0e440b18026 0x14dc07e80b10dd2))) (q (q (w 0x2c608f839709a2 0x88412187430bc5 0x2c4314883d00ae 0x137c17d80bb0026) (w 0x137c21140b1823e 0xbec05980bb09ae 0x55405883979066 0x1ad2058c12d023e)) (q (w 0xbec023862d06de 0x108e05984db09be 0xbec058804706dd 0x5dc24686b686df) (w 0x1cfc15e815902e2 0x14dc29986a70b2a 0x178e17d80470176 0x178c1b7883f1011)))) (q (q (q (w 0x15c16180b109b6 0xb64180837905fa 0x2cc009839f05ba 0x29c1d182fb0016) (w 0x47c211811f067e 0xd5429040b18162 0x1ffc07981ae86df 0x137c06f803b0282)) (q (w 0x2cc17d839709ae 0x2c608f80b102aa 0xe5e2af857b0ad5 0xf3c30a8865090d) (w 0x1cfc1c38379057a 0xb0c17e8301074a 0x1d0c1d1839f0b4a 0x16143f4833f07a6))) (q (q (w 0x18443ca86130c1e 0x178430286170c32 0x1dcc031806700ae 0x2c440583bf0fae) (w 0x47c26884db09ae 0x2ec299852f0a52 0x1382058c2fb0166 0xef40aa80b31006)) (q (w 0xd643a481c707e2 0x47e05883c105f6 0x203c35083d306c1 0x14dc07e811f099a) (w 0xf0417d83590e92 0x2cc05883bd0d3a 0x47c1b18626823f 0x174031801502aa))))))))) (q (q (q (q (q (q (q (q (w 0xef432d85ef03b2 0xbec1ac87490166 0x1d1a08fc0b10782 0x129c113823904b2) (w 0x14dc29487fb010e 0x55434c80b30176 0x205c26a83c10e92 0x18c2f78015099e)) (q (w 0xbec0ec805d0cb6 0x1a6c26e862706b2 0x2c605883bd023e 0x16ca059c0910395) (w 0x12cc34340bb8122 0x18c0338794823f 0xbee16883a283b3 0x20021b0c40d09d5))) (q (q (w 0x147a211c22501be 0xacc09544a78472 0x5cc2cc42b5856a 0x5540ba85298c2a) (w 0x14a636a85288a5f 0x14ce28f84b109cd 0x31a2b5c1ed0c99 0xe8a2f0c063004a)) (q (w 0x103c27345e3867a 0x1ba614d83028bdf 0x1cb631d80630ee1 0x121c24581270849) (w 0x1d0e07682188e83 0x1fa216ec2dd073d 0xfda2f3c5e70c72 0x4f40b743f7881a)))) (q (q (q (w 0x1d2616b83a28e8f 0xc223a5c2d10605 0x168c00a477180ce 0x153c2af45a38b5a) (w 0x132a000c27b0002 0x52265c5170386 0x5dc0ad40e781ce 0x8922afc58f0a9f)) (q (w 0x8d411047738356 0x1cde39b80e48f63 0x146a1a8c3510a35 0x3f434647c18972) (w 0xad615a82a88f9f 0x193a1ecc3e907b1 0xe823eac53f0a9a 0x9623ebc3b5059a))) (q (q (w 0x3923f4c5310a4a 0x6c60d884930aa2 0xf6a16ec2dd0745 0x1c721edc4d709b6) (w 0x129426344938a82 0x151c12c45518376 0x118e17384628e3b 0x13923fdc54b0a71)) (q (w 0x8923ffc40d0962 0x200e1d18801886e 0xbd2405c1930911 0x203e235880d8622) (w 0x1bf414682e50879 0x70c10e443d856e 0xe1c27546fd8376 0x5ba40ac40f1027))))) (q (q (q (q (w 0x7bc275481790be 0x115e22b8438903f 0x110a419c057060d 0x2441b5483585ae) (w 0x20fe09f8772907b 0xf32423c3870791 0xe941e448558626 0x219608d811090bf)) (q (w 0xf22436c29506d5 0x11d429c4871875e 0x159e2b3827a90e7 0x169243ac40f07e5) (w 0x17406348778146 0x21ee18583ca90f3 0xc0a43ec29505e1 0xf1243fc3050046))) (q (q (w 0x79427348818616 0x1eee1c087ba9107 0x1eb4442c85f073d 0x22260c98266910f) (w 0xaa6181887f0551 0xf22445c29506c9 0x158c13d488d8f5a 0x223e16582a88ac7)) (q (w 0x9622b2c56504f5 0x150c272489183de 0xe5c13d4893881e 0x225614a86d6872f) (w 0x225e16182d10c0e 0x146a1f9c29507e5 0x7bc43b48998762 0x10e241cc6011072)))) (q (q (q (w 0x8dc10f48778586 0x225e44b83a29137 0x121a44ec7ad0799 0x14f429c489f882a) (w 0x228e0f7871c9143 0x213a452c1e704b9 0x38c1ec484f84f2 0x43e06e810e87b3)) (q (w 0x131a08ac0dd0229 0xfbc26444c787de 0xf7607183dc8993 0x6ba152c2730549) (w 0x37c0a041af81c2 0xd0e13b83428283 0xa9a089c0dd0225 0xfbc26242a784e6))) (q (q (w 0x11861f68460898b 0x109a16cc27505b1 0xfb4232442787d6 0x10961f5842488cb) (w 0x762294c2550a51 0x9dc43441d980ba 0x20ee071883a90d3 0x1542429c0e310a5)) (q (w 0xd54265455187de 0xf6e07183da8997 0x682209c3e30825 0xf9422741a181b2) (w 0xcce1378332889f 0xf5214cc26b0531 0xf8c3b640db81b6 0xf8e1f686ec87ab)))))) (q (q (q (q (q (w 0x1c32376c05b0e8d 0x1d7410147478a92 0x1ce639c86948407 0x21823aec0df1049) (w 0x17438d45118a22 0x1bc62a386f08e37 0xad23b6c7df1051 0xf9c0d842b584e6)) (q (w 0xf9e1de836a8363 0xf32412c54d0791 0x15043c74829877e 0xe2e06f838a90c3) (w 0x20521b1c01106c5 0xdfc41e48158a8a 0xf3e2a483ce907b 0x94a072c55501c9))) (q (q (w 0x158413d42538aba 0x15562bd856884f7 0x9ea129c57b04a5 0x15e42b1427b8afa) (w 0x15862bb856e8abb 0x522b1c56d0ac9 0x3ac00a40dd81ba 0x38e071801481d7)) (q (w 0x5206fc0df0029 0x3a400a40e181c2 0x15962f9801481d3 0x522b4c5f90029) (w 0x170c00a456d8bee 0x15de2fd80148adf 0x522bcc5f50029 0x1c07c40158b06)))) (q (q (q (w 0x3600680f8800f 0x3e2008c01101f1 0x9c406d40f98bd2 0x9e41ec40db87c2) (w 0xf761f483dc87c3 0x214a2bdc2791075 0xd2c2a8457d84f2 0x132e1f784ca8aa3)) (q (w 0x38a1edc27907b5 0x197c07c40e384f2 0xf8e17283e281f3 0x15a22b2c6630ac9) (w 0x19ac2b645698cda 0x15be2e6856e8adb 0x15e22bbc6710aed 0x162c00a45798cce))) (q (q (w 0x160e11c8724802b 0x6c22c5c3bf101d 0x19c1b140d981b2 0xd8e16684388363) (w 0x12322e1c46f0a71 0x1fc40a780ed084a 0x3400380e08b9b 0x17ce00584228bd3)) (q (w 0xda2167c2cf0741 0xb2415445f58122 0x17e623885388bef 0x17ee28f815108c1) (w 0x502115c22b0aa5 0x20bc24545538076 0x4400387948cbf 0xb0c17a4725801a))))) (q (q (q (q (w 0x20be11c8520901f 0x126241dc32f073d 0xa5c17b485387a6 0x1c92024c4750092) (w 0xa5e30782050416 0xf4001878b060d 0x2a40528794914f 0x22ae1a5851e9153)) (q (w 0x110c456c14b08c9 0x11ac29c48af8872 0x22ce16883a09163 0xe7a45ac4b31125) (w 0xcbc1b248b7868e 0x22ee1e9842c9173 0xc2245ec5030a71 0xdc05e48bf808e))) (q (q (w 0x25c05087949183 0x111e223850c9187 0x1cda462c4b30c35 0x1852225c44d0896) (w 0x17ec28d444d9162 0x146a39bc4bf0bf7 0xb4445748c7897e 0x232622a8488915f)) (q (w 0x14822fcc5f90c25 0x70c26348cb8386 0x1c92466c51b0a42 0xc4c1e347258c1e) (w 0x46608c8412919f 0xd42209c14d0a41 0x6443924351869e 0x50c22748d1832a)))) (q (q (q (w 0x15742ba850b0eca 0xacc15784868287 0x122c15c8488889f 0x15d60cb848c8abb) (w 0x121c24488d10651 0x10344668283050e 0x146c25881c309ca 0xb62468c6190a42)) (q (w 0x114446848d385be 0xe9417688d18c36 0x46427448d58f5a 0x46613d857109ca) (w 0xeac23d86030c1a 0x20ec1b2427b8966 0x9ec14887ad0c12 0x185c3d68609074a))) (q (q (w 0x184c26a88d50c32 0x21cc308853908e2 0x114426a88cc84f7 0x9ec1a283a70c36) (w 0x184429c84710c26 0x9ee22683a510e6 0x126c24c807d0665 0x466259811880fb)) (q (w 0x1842148c45306c5 0x9ec199c47509b6 0xccc29c427b8a72 0x46419883648667) (w 0x11d4177830f061a 0x184c4688119878a 0xbb4301860d08e2 0x14e424786150c32))))))) (q (q (q (q (q (q (w 0xbbe13d88b10c12 0x1cfc20b88810e41 0x46430886130c36 0x183c302847508e2) (w 0x182430c86030c1a 0xbbc13d88b10c2a 0x135430841198a72 0x14e408c861708ea)) (q (w 0x1c8420b873e8233 0xccc08c42ef8bd6 0x50c18683ca8233 0xe14301860d0852) (w 0x50e259847b0706 0xf4c224839700f9 0x184428581430c26 0x183430b84b309b6))) (q (q (w 0xe0c1be83850c06 0x4643d6827b09ae 0x230c1bc407d8c32 0x18141cf873f089e) (w 0xe6446641438c1e 0xb3416b8143066a 0x114426d884f0872 0x1eb41bd85f90287)) (q (w 0x186408c83870b4a 0x1eb426b807d0c36 0xe7a03ec44d0232 0xb5c1d04119874a) (w 0x1c9426188cc84f7 0x105c20c81910e7e 0xc3e0dd84c6861b 0xbbc390830d0915)))) (q (q (q (w 0xc4c30a858508a2 0x183c302830b0622 0xe84023880e85df 0xbbc1e6430d818e) (w 0x184c27f861b0f5a 0xbbe03e86170a06 0x68c198c23d043d 0x122c0ca81910e4a)) (q (w 0xc4c30a858508a2 0xe7a199c30b0622 0x17ac46683458696 0xcbc445436388a2) (w 0x18443d683c50232 0xbbc27083330c12 0x13fc30d85030c26 0xf32177c07d0c2e))) (q (q (w 0x9040a043338622 0x8e41104397844a 0x147c252821e8893 0xbbe26a82ee889b) (w 0x184414a88b9110d 0xbbe3d6860905de 0x184c1b183330c29 0x185c27f861b0a06)) (q (w 0x14b418644a580fa 0x15c60db81ae861b 0x203e11285f98442 0x1e5405083110619) (w 0xe1c2d2839f067e 0x9ec1b18615094a 0x13fc281861b0c26 0xbbc03e86190c2e))))) (q (q (q (q (w 0x197a050c2ef09ae 0x65c1bc86011072 0xc4c3908585057a 0x1144227855d0616) (w 0xadc15e8720832f 0x184c0cb83c4861b 0x185c27f861b0a06 0x10e426d884e832f)) (q (w 0x18641d281970732 0x183c050873f08a2 0x184c27f861b0c0a 0xbbc03e86170a06) (w 0xc340a185a5070e 0x140c30982ef0c32 0x185c27f861b0e7e 0x181430780a100fa))) (q (q (w 0x50e18883ca80fb 0x2841d2807d0c2a 0x17ca03ec2ef09ae 0x65e1a180a1810e) (w 0x8d4177c1370441 0x129616c83a086c7 0x20e61cf83430016 0x182a440c1e509d5)) (q (w 0xebc1e5407d80fa 0x21cc2678610910f 0xecc146487380fa 0xb9c45643b3876e) (w 0x1c821dbc4390886 0xc2c18886150836 0x1264284842c915b 0xe7c1d0832f0586)))) (q (q (q (w 0x126622d851a885b 0x1854146834b0bd5 0x183c3028311115a 0x134443e86088a13) (w 0xe7c1d082c30a12 0x1f426786110fae 0xa5445c88968a13 0x225e28c822090fb)) (q (w 0x169406380930685 0xb0c1bf80470746 0xa5444a887d05ee 0x114443b487d8c12) (w 0x21f414a861505e2 0x184429684d10c12 0x22b41d884cf109e 0x186c302860f0e7e))) (q (q (w 0x185c281861309fe 0x140c30d86130a12 0x1f4439852d09fe 0xa32284c60b0c2e) (w 0xe2414648738836 0xe441464389871a 0xb8c36d438d8726 0x48c3924391869e)) (q (w 0x115e16684568727 0x1b6e22c82410a41 0x21de260823d0a3d 0x132243ec4d11071) (w 0x130439248958386 0x22c60a8851e915b 0x87a461c2e30519 0xf2430548d18356)))))) (q (q (q (q (q (w 0x11541c948d586f6 0x14721c9c487091a 0x116c3e048d788ba 0x1f0619c873f051a) (w 0x1f603e84cd0a11 0x1712284c23504cd 0xedc1d048d9819a 0xc0c15882a891b7)) (q (w 0x237e1a386f891bb 0xa32165c2cb0519 0x116428e48e1897e 0xd541a586f891c7) (w 0x17d61bf85f48df3 0xa3239bc7370519 0xf2a463c73f118e 0x140c2e148e58632))) (q (q (w 0x236a474c61311cf 0x70c10f48eb85a2 0xe4c26484fc91db 0x146445783bb0476) (w 0xe841d18087043e 0xa0c159803b0f2a 0xc0c182887f0502 0x110c21c86050552)) (q (w 0xecc1d0439385a2 0x181c43d8392915f 0x15ec26884cf00fa 0x23a430588d50c1e) (w 0xe4e30b84cf0c22 0xda41b280170531 0x110c01d8304802f 0xd441ca429985aa)))) (q (q (q (w 0x237a46ac451061a 0x154429148df869e 0x21fc19587948aa3 0x1d9243fc2d10532) (w 0x91439247658966 0x21ec43f48ef848e 0x183c1ed807d0c0e 0x21fe168843890f7)) (q (w 0x87243dc87b0c15 0x21ec47448f18472 0x223430b84db0c22 0x147a1c9c60b0726) (w 0x7940e4487b91de 0x23d61a083a291e7 0x1f1a47bc2df090d 0xc7c37447c78636))) (q (q (w 0x184c28085c28dd3 0x223e140888e8b87 0x114418683510519 0xa041438394861b) (w 0x1d0416f85cc86a3 0x173620c880a872b 0x223247cc1ad0449 0x182c1c984d7099a)) (q (w 0x223619c839e8727 0x22ca3c7c7ab0f1d 0x181c1c988fb874a 0x22cc3c748fd80fa) (w 0x181c1c9861b074a 0xe7a3c7c61700fa 0xc7c3c048ff8676 0xcd419f828d03b2))))) (q (q (q (q (w 0xe7c30786050f1e 0x181c1d283a10592 0x7623c0c39300fa 0x23c0cf80c70be6) (w 0x18642598369093a 0x1e0430484ff099e 0xe84168839f065e 0x185c03e8607074a)) (q (w 0x10b224ec61b0726 0x184c27f83d308de 0xe4c1d283a105a2 0x1eb2216c07d0c0e) (w 0x184424e85f3899e 0x186c30b8781085a 0x764183442d8c16 0x10b626a842c893b))) (q (q (w 0x10b430888fd0b85 0x13343d6442d8c36 0x1d9c2aa80168b87 0xa1c22d88cc802f) (w 0x1d9e1d2883a8aab 0xea400b47818726 0xa342e282ab075a 0x16940ec833b0192)) (q (w 0x183c30285f5073e 0x181c1d286030c1a 0x43e08d810e802f 0xb2426e80170bfd) (w 0xe4c30583070606 0x182403e860707e2 0x1824380878109b6 0x182c383878109b6)))) (q (q (q (w 0x5e30584db0be6 0x5c30888fd11d1 0xa1c23040178c2e 0x17ce26b80168557) (w 0x1272380c7470b09 0xe841698795053e 0xe7c19c8341051a 0x181c39e860f0c0a)) (q (w 0xe94305870700fa 0x170c21680170726 0x5e30580170be6 0x107427b88ef0a39) (w 0x21ea03ec72108a2 0x147a1c9c41d09ee 0x64c39288ef0982 0xe4c243848d08ba))) (q (q (w 0x23bc173851c8727 0xaf420e84f7051a 0x10b61a7860f0c0a 0x148428f845b11c1) (w 0x181420d841d11de 0x130427e449d8c1e 0x11740c982970e4a 0x22b22e1c487091a)) (q (w 0x23bc245851d031e 0x120414b82668be7 0x107447785f308ba 0x202c47745c38b86) (w 0xd5414645f38a42 0x127447782e30a3a 0x181415c847f083a 0x130428e42e38c1e)))))))) (q (q (q (q (q (q (q (w 0x202c0c788ef0e4a 0x13bc28d449d8912 0x144c14b84fc8e0f 0x1e0625e851e852f) (w 0x23ba3c7c4bd0a39 0xb8c28f84fd0416 0x15d4467858490f7 0x18542a6860106f6)) (q (w 0xe4c1d2842d0a92 0x151430c854d0c02 0x14fc30d85490c2a 0x22b645b828c8aeb) (w 0xe44171849d08b6 0x185430d8575056e 0x152429f86010c32 0x183c302854d0a8a))) (q (q (w 0xd0a2bac607002e 0x15d430548cf810e 0x238629f860a8aeb 0x133c30b88bb0c21) (w 0x1114474c2c3099a 0x10b415884870606 0x1f41c986130e7e 0x15342a486010c2a)) (q (w 0x149c292860f0c0a 0x5c470860b0c36 0x23a41cd407d8aea 0xa342228613068e) (w 0x186c18d88c7061a 0x182c2a4853f0c2a 0x181403e82b70722 0x5c29385250c1e)))) (q (q (q (w 0x1514305407d8aea 0x5c03e83938c32 0x18542e1861a80fb 0x152429f86010c32) (w 0x182c216c54d0a8a 0x186a2bac07d002e 0x21f22e1c01711c2 0x12fc2f9845b08a2)) (q (w 0x17ce171887b0972 0x17cc24e845d052d 0x1524300861505c6 0x1f400b860b0a9a) (w 0x5c1c985c30aea 0xa3425f887a852f 0x186c18d831f0e7e 0x14fc21686010c2a))) (q (q (w 0x183c302854d0a92 0x1f414b83930c16 0x13dc2434017802e 0x147203ec45b0a36) (w 0xc644434297829e 0xe4e1d7850e85c7 0x1d92216c3d107e9 0xb84021449d8a56)) (q (w 0x15d647285848087 0x15d22e1c52b0791 0x185400b852b01a6 0xebc46c45758c16) (w 0x15d6305861b0aea 0x17ce012808501b9 0x188a43dc85f0741 0x88243ec62d08e2))))) (q (q (q (q (w 0xebc41248d98272 0x23a60f7863291c3 0x1d1a477c13b0449 0xef41e648fd870e) (w 0x4fc112490186fe 0x169c1bf86249207 0x2072482c093014e 0x5d412d481d8a02)) (q (w 0x24260db8224920f 0x343a7490b8442 0x161a486c6290022 0x58c087490f8626) (w 0x62c0b4410f8042 0x2436003890c9223 0x5aa489c2430a41 0x4ec1104915831a))) (q (q (w 0x2466242816c922f 0x31a48dc18102d5 0x100448c491d8126 0x247e02f83089233) (w 0x248640b811302dd 0x5ba491c1b70a3d 0xd3c45b49258052 0x24a60c6816c924f)) (q (w 0xbe2495c067060d 0x12bc270492d8586 0xc4c41443d987b2 0x24c60d3821c925f) (w 0x2432499c18d0f51 0x6b410f490d8c52 0x133c26d8754926b 0xdfc3e28632926f)))) (q (q (q (w 0x1640b647c5870e 0x5340a785209273 0x9c1bb80ae9277 0x24f6090811286ef) (w 0x122a49fc10302d1 0x1544874941829a 0xb02394c5ff0e52 0xe8c16c830105fa)) (q (w 0x243e1cf873f076a 0x1cf414ec29d0519 0x12841a584c69287 0x251e39f839e928b) (w 0x6ba4a4c31f0605 0x10341fa494b8376 0x20c00f80e0929b 0x3b40c087a0929f))) (q (q (w 0x254e16d832892a3 0x9624aac0a7018d 0x6dc125495783ce 0x8924adc14d12b3) (w 0x1cd24aec16f03b6 0x20c070495f8156 0xe841a488c292c3 0x258e15788c38746)) (q (w 0x5ba4b2c139101d 0x1dc24b3c0df01ba 0x35a4b4c27304ea 0x8cc0d7496b8316) (w 0x168a4b6c221044a 0x9724b7c5b1014e 0x258c18249718ea2 0xb4422149638612)))))) (q (q (q (q (q (w 0x55c3f381ce92e7 0x25d60ba88a48fcf 0x25de0d781bb0a39 0xfd24bcc18f0a11) (w 0x56a4bdc0fd07a6 0x145c44a497d8096 0x25fe0a88464912b 0x5624c0c1250179)) (q (w 0xd0c1d1498382ea 0x261e04280c6930b 0x1c9a4c4c3b90741 0x87a4c5c0a9014a) (w 0xd241d04397872e 0x2ba4c6c3a30686 0xd0a4c7c0030016 0x3f434d49918692))) (q (q (w 0xa7e14f88629327 0x218e1468339128d 0xa0c1d888ab128d 0x12cc3ee48ab8fbe) (w 0x20c604888308fbb 0x96a3dec0630f79 0xacc3c5499582e6 0x266620d8486932f)) (q (w 0x266e21d82df0885 0x18724cec3110b19 0xcca3bcc6f30ef2 0x264c313499f8a92) (w 0x268622a843a9327 0x1a0435b829505f1 0x10ec4bf82209347 0x624325497f9336)))) (q (q (q (w 0x1c2b449a58b36 0x1a4d3c6af001a 0x5a24d4c18302fe 0x3400380df01ba) (w 0x38411249ab81f2 0x14dc29583ca935b 0x26ae00889aa935f 0x131a4d8c12f0441)) (q (w 0x14844d9c51d06aa 0x26de29584e6936b 0x1c4dcc0110e65 0x26ee321812f0272) (w 0x26e24dec52b0bdd 0x26e63218007001a 0x19224dfc0610e65 0x192c25989bd0f42))) (q (q (w 0x1934322864309b2 0x26f64dc8151029a 0x26f224ec3af0939 0x3440de81e503fa) (w 0x123417287f0937b 0x1f4c3e849c18912 0x3440de8505137a 0x18404c80c68fa3)) (q (w 0x26f40898168937b 0x1de44dc8147029a 0x6f43e88201041e 0x26ec11047d181a2) (w 0x12d400049c38ef2 0x139c16282c70526 0x103c40682f70092 0xc4c29b85350a56))))) (q (q (q (q (w 0x44e086488003 0x37c2c480790c7e 0x11c03080550ef6 0x7940b4816d0272) (w 0x179432086370c72 0x3b43bc84290a0a 0x83c32681290246 0x6068864501a2)) (q (w 0x44e181b5043d 0x26fa000c0d10fa2 0x18406f404980b6 0x6040b4816d0262) (w 0x4c60ea821e80f3 0x44a000c7d10002 0x3440eb8779137a 0x18f2000c001023a))) (q (q (w 0x1fdc10841d786fa 0xb1604383a28527 0x1dea163c3130795 0xebc16380c709ba) (w 0x2dc2e485890c7e 0x14dc29580c9019e 0x18fa000c00101a2 0x89c298852b0726)) (q (w 0x12cc110823f0b92 0x80432684d90c96 0x26e40008647026e 0x3443bc81fd03ea) (w 0xb1c1d7863e896b 0x14ac06485c90c7e 0x1624033863b0a6e 0x12d606884b500aa)))) (q (q (q (w 0x179632282950c79 0x4cc320c7530441 0x344103820f1372 0x12d625a80c68fa3) (w 0xa4a406c40f0859 0x124381811d0fa2 0x12d404d80930ef2 0x606880010c8e)) (q (w 0x5a2149c1bd0439 0x26e425ac123023a 0x4ec11081bd0482 0x1f4606880010c9e) (w 0x90422c89b30db5 0x90410e81ab0db7 0x8040fe89b9026e 0x193c3e8877903ea))) (q (q (w 0x131a3e8c0d10002 0x148428e835509b2 0x432782410402 0x3440fa81fd1372) (w 0x26cc0a582209367 0x26e4000864f0482 0x26ce06881f503fa 0x26ea4dfc3130e21)) (q (w 0x270e0b7816d0246 0x26ec4e2c2410441 0x271e4e1811d1372 0x90425c829702d5) (w 0x4744dc82111376 0x6b402482119386 0x2e404449c3836a 0x84402480930682))))))) (q (q (q (q (q (w 0x1de44e1821f037a 0x3444d980010c9e 0xcfc388863c8423 0x18fc10d80890626) (w 0x16240b4864d0172 0x48c107811d0126 0x26e402480550ef6 0x14ac0de8241138e)) (q (w 0x1de4000864f0a6e 0xb6205cc0d11366 0x270e1d182dd00ce 0x6d40d78087138e) (w 0x2e4110821f0272 0x193c4d987790422 0x63e880d10002 0x52c05cc36f098d))) (q (q (w 0x22c428d42118e3e 0xe941e786ac86df 0x1a641be874d0912 0xfac1f686b10b26) (w 0x58400887610496 0x137c3ec8225025e 0x51c11243cf818e 0x33c1e787250fb2)) (q (w 0x93c06881d50192 0x7f410081f50002 0x164e22e8950879f 0x1f4609984590875) (w 0x1902458c061018d 0x26fc39a4641825e 0x15dc00a84df0e4e 0x16c02a81d90f32)))) (q (q (q (w 0x14dc29580c700c2 0xf3c1008001049e 0x14dc295889c92a3 0x181c305831309be) (w 0x804067858503b2 0x2544000824f079e 0x4a420541d9818e 0xa541ee890d0c56)) (q (w 0x189409d812f02ca 0x23d4043833f044a 0xbd414782c30746 0x188429b853505ee) (w 0x1ca439587f7008e 0x34406380610ef6 0x9340ec86f3049e 0x9340ec86270002))) (q (q (w 0xa4a000c0b70002 0x2e426241d9836a 0xc4c18c86808173 0x1d1c4ce83cc8403) (w 0x1d1a149c5370a56 0xe1c2d043cf8a6e 0x14ac42a44c58bba 0x205430a46f38a6e)) (q (w 0x18642d286110c16 0x2276228848890ab 0x254631588150c5d 0x5a4030811d0225) (w 0xb7416c499d82d6 0x26fe04389b38746 0x25524e3c0ab1161 0x271c06f833f1386))))) (q (w 0x272609d81390fbe 0x84e26f84d10425 0x1caa4d7c313135d 0x5540308049049a) (w 0x272413082208e57 0x1c924e5c0010426 0x4e6c9b9049e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12416393279),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,95663820357678),(33,914325292021031050),(36,864787345521631296),(60,8892204438074592379026),(62,76473745654662473696542925),(75,68916704763853643288092819),(80,128657021845651),(88,95),(89,3210012722792375926809),(92,9150688575525389566132),(93,684599925757370391),(108,4538425991329451671570),(109,194621209395299),(110,873790146729820294),(111,873792345753075846),(112,873796743799586950),(113,124804368777350),(114,14315123789751604543522),(115,873791246241448070),(116,873793445264703622),(117,873797843311214726),(124,107214464712872),(135,100067437764751),(136,1035923583082487942),(137,1035927981128999046),(138,1035927981531652230),(140,1720413),(143,9298086821201158496334),(152,12617982135),(160,1053937981860438154),(161,4722875442960161013839),(203,8929278091650200658094),(208,1378164161628233746),(215,1089971177462849682),(216,1053956124540297359),(235,7896071221203106996288),(236,12416622762),(256,1080977166776803345),(257,869296444452053116),(264,76473708765660331235451051),(265,118210386403480),(267,1116994424628682904),(277,1012672734756945604285477224482),(297,1751935443647512622),(317,15772385419),(328,132506923581645),(329,7600707138843593867327),(331,1139544858761240749),(332,1058470171206344843),(334,69823878752919380542677186),(335,1085481323139809415),(338,963883583378350214),(339,1035941177416278150),(340,69521130771167260737863874),(341,1080994218402029740),(346,569517102945257209550647640198),(354,13557457043),(355,4722803383716721319953),(357,71032804572534009650282690),(359,14765629579),(364,1053955576194228362),(366,1720525),(369,38690238422646651493785617),(375,15772123309),(377,896313094615187591),(381,15772303567),(390,76473450479740094625972418),(391,1117027414004367539),(398,8412670175645416308881),(400,990858996016373858),(405,14430060691),(408,16980025522),(409,4722875442960160981071),(417,1089988771796639890),(418,16443474133),(424,136354006221005),(430,846710818564661270),(431,5030567478077582940749641472786492),(432,1049409090042396728),(433,15772164269),(439,139104597278893),(440,1085497268072218825),(443,896316391606640786),(452,9187505488733838868674),(453,5132063721132004355723840632217738),(454,9187505488733100589209),(455,129204428857486),(456,1026942225639678146),(457,38690238463189493702164509),(458,5111781311226121239412233716981960),(459,1139539360531988618),(473,1026942224498704541),(475,9298240006267967611082),(487,508960090112909329),(490,13282155690358707970088),(492,5030641767175432444328564204421298),(493,15302680791),(494,133056612294850),(496,15705358563),(497,1067481768574460076),(499,436897548205604886),(505,4058752127208774099023),(507,1049399193229639718),(521,1139540462862213293),(529,128654807253130),(530,1117020816129196200),(531,1117024664621220008),(534,1022377595532795942),(535,36876480744838482845556778),(536,851250702679785520),(542,581900735574752482063663251626),(547,38690238463189494776291388),(548,16980123818),(549,20771479616325677961960456857401491490),(550,1139544311153189052),(551,132506990485703),(555,139103993348301),(560,1080994218401956012),(561,9298226494919463903404),(562,1135039063399170220),(585,562985691710423069),(588,1139544862318362829),(590,37783396492990287110963229),(594,1053963272909848714),(595,139104597278913),(602,101716571013289),(610,9150287705671201398812),(611,1117027414004367540),(612,1135041812513849524),(613,136355885326525),(644,106115221553325),(648,8486322025257252348046),(660,1080959577744744497),(663,1080943079768596527),(665,76472675504764834313732152),(679,34156212967058508257304590),(680,76473708738656327737770163),(681,1053937981860438159),(682,9335169527061703000269),(683,9298028306845622304814),(684,14765154446),(686,132506990485680),(687,4340792216068984735397028978540558),(688,3285347),(689,14942313105852063088706),(690,1035908187906162790),(691,15052993570294320398402),(692,1089951383434608754),(693,9150449786876590481433),(694,1080944184179867760),(695,702641815480746012),(696,1089975025887764626),(698,9298239983174732726318),(699,1116972981198831736),(700,1053922586415644778),(701,16711975139),(702,15302680759),(705,1139516821013364889),(709,508960089509019662),(713,76473708761179824573505709),(721,684627416971264024),(737,436900847076180031),(742,1085497268072095913),(752,13892903047),(753,16309215434),(754,8486466149785069477952),(755,968379483135492160),(756,68915929865480813025755282),(757,1139544862318485724),(758,765682309759746096),(759,4722911482203815600184),(761,950366185211486346),(762,3579091736498885025817),(763,69521130771167260939190466),(764,1089971177395667090),(765,9335151511563212128460),(766,3800308533151081553942),(800,11745468558),(815,72846488431803294284234808),(873,139104060407989),(874,864786795631353905),(875,508960089509019718),(876,126457662546031),(877,9335169527061300019373),(878,113813011112078),(879,131956831797359),(880,4722659250934043238417),(881,4058747620858488348719),(882,1117019159009239136),(883,1117019161626460249),(884,1085485721589465289),(885,1117024659184681049),(886,129204361674891),(887,657604169670852686),(888,4464634545523806371905),(889,436897547668676625),(890,4722915984153504366654),(891,544971292731129894),(892,134705946730703),(893,15839617219),(894,16443154602),(895,68916778559838786648817806),(896,52593586324489687966351406),(897,129204361674894),(898,33249260347934903160397866),(899,1139547610761887961),(900,6309281903255759478822),(901,4722875425365827190831),(902,4722875442960160981009),(903,131956831281259),(904,4722911471757179936848),(905,8486466158039661658246),(906,1094481374092542086),(907,14429905038),(908,4464621033075656671270),(909,117661636952203),(910,544971293200973880),(911,139104596893867),(912,1139543212648366288),(913,1139543212648317130),(914,810743601982406702),(915,963850593868234838),(916,6715258910908740976686),(917,7084369475653715746879),(918,864771402401169472),(919,138547122929729),(920,1134987379708313724),(921,864771402066083904),(922,80273610948704),(923,5132066196407620016681475903127746),(924,1117010361103884343),(925,14765646029),(926,16980238541),(927,1139536064882999490),(928,74962293209726508034818248),(929,9150449853405299318936),(930,78621524475950),(931,508960090515767313),(932,15772303499),(933,129206576603334),(934,16980418780),(935,819735405792378934),(936,9150548936445525671993),(937,103915594293390),(938,1117010367546597430),(939,1116998272918749241),(940,13892968598),(941,7896075762191498395694),(942,8633945522390900760714),(943,1135028616293875868),(944,963869287847886934),(945,113811266068650),(946,4722929499351238279228),(947,761939),(948,1135006073687965820),(949,16980418748),(950,1135036314016211151),(951,16980123826),(952,113813011087535),(953,16308953258),(954,129204428857510),(955,11745280139),(956,105565331505215),(957,864791193610469439),(958,1085473625686343855),(959,576514084792098896),(960,1139544311153000629),(961,16644055165),(962,16644964481),(963,16644571265),(964,136351656714294),(965,1035945575462789254),(966,131956831969391),(967,1139544312226742453),(968,9297942725251046023214),(969,927847083804196911),(970,783706608773414958),(971,1035945575864721494),(972,927821796849270862),(973,136354877939814),(974,96768768458891),(975,113811266068619),(976,74962293209726508034556072),(977,131957099716711),(978,869295345141883022),(979,106115154485418),(980,132505715417264),(981,131957100232815),(982,9150548926544216793134),(983,128650310320175),(984,12953428138),(985,129206173802669),(986,131955691233424),(987,4722929499351238246456),(988,3210026236889792823321),(989,4722911482202070376473),(990,127007553347719),(991,801711106778710072),(992,626472924476876542456607867074),(993,851250702679785528),(994,819708464468508697),(995,8892357580805304344770),(996,8486466158035635101830),(997,12282085511),(998,76171219020309195453202601),(999,8486466091509342396455),(1000,1139539913509036205),(1001,1116998273120780461),(1002,138551351058529),(1003,16980467917),(1004,12617965715),(1005,7084382987553988771984),(1006,38690238458685344318947353),(1007,195),(1008,9150454357005060964520),(1009,16711041110),(1010,14430060686),(1011,33247747683391813227692054),(1012,67624327675960),(1013,1116976274834137143),(1014,127007955288150),(1015,36876480744837932821069866),(1016,1135037413930401964),(1017,76171219020335036056862892),(1018,7651246166),(1019,1515701),(1020,9335110971469111836861),(1021,4501514521222471753790),(1022,1116999922856960055),(1023,1103510010401333336),(1024,129207851638962),(1025,129207851696306),(1026,1049409090042626104),(1027,8053997654),(1028,7651115062),(1029,1085497268139204777),(1030,8375366807148838051878),(1031,133053122166930),(1032,9150639008432972570679),(1033,4722911475605671706649),(1034,4464621029226963206169),(1035,96218677321870),(1036,8053899350),(1037,1139536063607931074),(1038,4722929494952654897212),(1039,4722911475605067800601),(1040,38690238463192243689455676),(1041,106115221528747),(1042,436900847076180033),(1043,7489927593561005318242),(1044,576514084523606095),(1045,936862532081139847),(1046,12953460906),(1047,139104060408001),(1048,4464503913093844484121),(1049,114363102445713),(1050,129207784259723),(1051,33249260347934903093248014),(1052,73148646153821141134328012),(1053,1802323),(1054,3579091736498079719449),(1055,133606434857099),(1056,129206509420686),(1057,13624639627),(1058,129207784038539),(1059,4722911471757179977753),(1060,14161363091),(1061,1139543212648317098),(1062,33249260347934903160397838),(1063,16242229475),(1064,1392701),(1065,4501528034771005661266),(1066,74962256289185971424395310),(1067,8892393606303452627088),(1068,3800308533151081578543),(1069,4722911454162846146608),(1070,34156212967058508525740046),(1071,995365892903387224),(1072,4612203992863983804478),(1073,9335147001364501561538),(1074,1035925232752582790),(1075,45943645689801399129653270),(1076,1103514963975757970),(1077,869298094457880745),(1078,3800452665933491200022),(1079,7711671378447263039640),(1080,4722929486155689426973),(1081,75264524651118265860980930),(1082,4464621033075656900678),(1083,139104932823221),(1084,13892763787),(1085,909797499983347800),(1086,1053955574717079606),(1087,129758144512207),(1088,833236307928744024),(1089,833236307928842344),(1090,945826297002311768),(1091,4722929486155689361437),(1092,1085473625686343849),(1093,3800452665933491224655),(1094,16309256405),(1095,71032878368518053767520450),(1096,4722911454162846187545),(1097,544999334170386520),(1098,1103514964445528253),(1099,139104127525034),(1100,139104597410005),(1101,12953469085),(1102,1139543212648366256),(1103,1121528814205984976),(1104,4612235519711716819006),(1105,544971293200973849),(1106,4722659250933976137753),(1107,69521130771167260804972683),(1108,824254399454986286),(1109,139103523479740),(1110,8412706208840280506562),(1111,1026931779138240669),(1112,11745280135),(1113,15772385487),(1114,4612231017211802476632),(1115,14765727957),(1116,950311204327972934),(1117,36876480744838482845556810),(1118,4722884457307113766974),(1119,113813011087375),(1120,4381495706021261461097490666356870),(1121,1026935627563204802),(1122,9297942706013082640430),(1123,76473745632148872733720770),(1124,1085496718383251629),(1125,1139545411738632373),(1126,9335169527061367455956),(1127,1089988771796639923),(1128,16308994231),(1129,1067481768373346442),(1130,9335169526511544508630),(1131,1139544862318100653),(1132,12617900171),(1133,1135039063265132746),(1134,69521241478653850850771138),(1135,129207180632271),(1136,4612122919274195460125),(1137,1139544861915447469),(1138,4722875442960161013777),(1139,4722884455657577889854),(1140,9150404751430072582169),(1141,1135039063265132751),(1142,16443154610),(1143,15772041391),(1144,139101174382762),(1145,833200019615399974),(1146,16309108883),(1147,1085495067505434827),(1148,16308846739),(1149,15772278877),(1150,4464621025928226742289),(1151,14765695123),(1152,576514084456497177),(1153,15772041355),(1154,6715294967194624663606),(1155,4722875425365827223599),(1156,12685058218),(1157,1482922),(1158,819754099772031030),(1159,42041582025018313941535885780818411656),(1160,1085473624813813926),(1161,139104060407965),(1162,1085463728873414798),(1163,15772123311),(1164,8892380109248801398926),(1165,1085463729074946190),(1166,10268860558),(1167,932356186829086859),(1168,8486322025257252274310),(1169,1139544860908757171),(1170,896312544523829383),(1171,1777877),(1172,1085463728604979342),(1173,114363102445743),(1174,7489873541567437389838),(1175,576514084523597841),(1176,133603280724138),(1177,1085486820698218641),(1178,16308994195),(1179,127005807550518),(1180,932341891634348177),(1181,139102986313901),(1182,1049465169229701254),(1183,1040428282691272873),(1184,1085497266528559277),(1185,76473081513324626279194818),(1186,136355885244596),(1187,1139536064144801986),(1188,1085481323207401670),(1189,1103514961828012178),(1190,1049399193229869094),(1191,873796744135172234),(1192,594280738806770204844386336793),(1193,941365585442832528),(1194,14429610126),(1195,4722659250934311739417),(1196,9298023808193931870364),(1197,9298023808193931911324),(1198,824254950485975182),(1199,968356942811578464),(1200,873796744135131270),(1201,1026934528051527822),(1202,1089971177127035019),(1203,7158124910807975280774),(1204,13893132463),(1205,8892127876879786115216),(1206,1089977224910946450),(1207,5608490317826732245016),(1208,5030567478077582940749641472786480),(1209,129207784562858),(1210,38689795484596856280178713),(1211,76473487377709849090875538),(1212,132504104665261),(1213,34760676079559146520109103),(1214,33248374904215516744040465),(1215,1135039063265132714),(1216,65288783458239153595138196),(1217,34156212980577554080808974),(1218,1089988771796566162),(1219,14161174670),(1220,16980197533),(1221,963870935705796694),(1222,133055269912722),(1223,963870386017198219),(1224,1089992620221554834),(1225,1035927976296177703),(1226,4722659250934311673873),(1227,1049465171377447046),(1228,1121528814205796553),(1229,129207784546474),(1230,8486335539904828006570),(1231,508960090515767375),(1232,1085496717980573866),(1233,4868347819558284452947349239054350),(1234,8929021365024385925136),(1235,8929034874177625145458),(1236,8412584591307564245127),(1237,8412526042313250930856),(1238,873791795997261958),(1239,436899746691932177),(1240,12617900205),(1241,128656954998922),(1242,9335169527061367193780),(1243,544999333566079032),(1244,864790096045736000),(1245,7084360468456138932288),(1246,11745304711),(1247,1053955574516048010),(1248,9298244509318241452204),(1249,1053957773270835338),(1250,16979959978),(1251,14429839495),(1252,14429839531),(1253,118209916559423),(1254,7084360467906450227263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576631,get4 s2576631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a109c0010425 0x1a406349cf835e 0x273a4e9c96113a3 0x275e19e89d58fee) (w 0xe8c110803f01bd 0x1c5c4eb49d98fbe 0x8844ec80df0076 0x1f7430b49d78fbe)) (q (w 0x14ac2d2861b0c32 0x189a3eec00103ca 0x275a4ecc60b04a2 0x18ca4ebc21304c2) (w 0x215412885a712a2 0x136c0a08129113a 0x6a410b89d9042a 0x7943fb8221043e))) (q (q (w 0x211a4a8c00b0002 0x18cc31a8847875e 0x14ac12885a70b8e 0x27643ee80010a6e) (w 0x275c4a889350fb2 0x99406684d11396 0x1a0a132c21304c2 0x12cc2cd411f823e)) (q (w 0x14ac27447dd8b3e 0x137c26b89d492a3 0x84c1308265000a 0x9960d782248427) (w 0x272e31782510c29 0x275e31282510c11 0xbda4edc4b90a39 0x14dc2e149dd8096)))) (q (q (q (w 0x16944efc37f0b87 0x275c4ec800104a2 0x21c43449e18426 0xe7c28f821f089a) (w 0xe941d7861b089b 0x33412885c513c2 0x2786109877913b2 0xe941d7844d0c69)) (q (w 0x14ac06685c70792 0x27644f085a706fe 0x84c4eb85370ef2 0x9442c3444d8002) (w 0xb9c23049e18b0a 0x147c28e813b13c7 0x279e11e821c93cb 0x5b24f4c0851365))) (q (q (w 0xe942e149eb823a 0x26e4126890c8b87 0x27be09d844293db 0xf624f8c0250e05) (w 0x2441f343d989aa 0x27d61bf83e693e7 0x278e28e89e30a3d 0x14ac42349f7837e)) (q (w 0x4ec4e048478a6e 0x4340b649f982d2 0x7c012816c93f7 0x27fe39f852093fb) (w 0xca2500c1331341 0x48c2444a03850e 0x281e1218220940b 0x17aa504c23904cd))))) (q (q (q (q (w 0x1222465c4511196 0x8f428e4a0b882a 0x82c5044a0d8982 0x28462a68258941f) (w 0x1472509c1931411 0x11fc28d4a1588a2 0x22962a688a4942f 0xa3250cc4c10a35)) (q (w 0x105c1464a1b864e 0xb441824a1d88a6 0x1a942a286d0943f 0x1cbc31f47838f06) (w 0x1eb4305472f8faa 0x18641c086088f5b 0x17fc2d284d309be 0x18cc1c085a68fab))) (q (q (w 0xae615c84269443 0x109e2d183810aed 0x288e1be83810b65 0x288c2df837f0d45) (w 0x1a241c385b0944b 0x28a65128695144f 0x28ae2d7837f0ced 0x16e2516c4df0e4d)) (q (w 0x1a82517c69d06fe 0x5a2518c5bd06fe 0x75c3264a338076 0x5b20ebc4d309be) (w 0x4840b64a339466 0x29c4b34a35824e 0x28e620e89c0946f 0x6a406381650449)))) (q (q (q (w 0x16c3ce4a3b814a 0x28f614a83e68f3b 0x28fe06e89690f31 0x87c110813912c1) (w 0x1894126863c9483 0x291601c80449487 0x291e04980990e9d 0x15ea1eec27907b9)) (q (w 0xfa42be457b87d2 0xf6e1f483da8afb 0x17ca1f1c14f07c5 0xd5444a45f384ee) (w 0x10e01c8042912b 0x262a231c3ed08c5 0x137449b498b815a 0x288e5118a26926f))) (q (q (w 0x2262513c09b148d 0x29448248998976 0x17a600885e8920b 0x1d92523c31f1331) (w 0x14f440e47658a76 0x164e07a85929493 0x15d2395c72b0ef1 0xefc4cf45758162)) (q (w 0x50e2a48142933f 0x287236dc0f30db5 0xef441e4a1d87da 0x1ede29d87b6907b) (w 0x230a3e0c2770f81 0x9344ba48c38fbe 0x260e127898292eb 0x22aa4a1c2731285)))))) (q (q (q (q (q (w 0x3b451c48ab8516 0x292e29d85389473 0x143a2fbc2810bed 0xf9422545418a82) (w 0x112e2a2889087cb 0x2232448c53f0725 0x93c0ac4a4d8762 0x20762a4881c949f)) (q (w 0xf32528c4671141 0x9344524a538a8a 0x2956127870a914b 0x17d22f4c0f90bd1) (w 0xefc0a145f5877a 0xefe00589648287 0x292a4b2c54b12e9 0x14fc443497589fe))) (q (q (w 0x292e2808a50910f 0x1182528c54b14a9 0xc4c4ee4a558296 0x213a4eec3bd052a) (w 0x142252bc4070952 0x128c1874a59842e 0x15061168540861f 0x258a43ac46910e9)) (q (w 0x85c1334a5b85a2 0xa4201893c94bb 0x14dc29588708053 0x1a1c189859e8807) (w 0x160418985ce94bf 0x298e0f9826694c3 0xa043f84a659356 0x270e4e180c694cf)))) (q (q (q (w 0x29a61f583ed0911 0x29ae34382950d79 0x29b607784dd0221 0xe4a212ca670849) (w 0x16221c9c5310a56 0xfc3894a678de6 0x34c380860a94df 0x29ce188882894e3)) (q (w 0x37a440c88103c5 0x1bcc2ce4a75814a 0x21b629b886c94ef 0xa7a12fc25f0a39) (w 0x2a44b34a7980c6 0xc5433c4a7b814a 0x1944154a7d8b22 0x10ec4cd846494ff))) (q (q (w 0x1ae420786cc9503 0x2a1600889669507 0x60c07c89a9001a 0x442bb4a8782fe) (w 0x2a263588007001a 0x2a2e00182d50e25 0x1a5a546c2d312c5 0x23da547c6930966)) (q (w 0xe1c4a848f785b6 0x2a4616d839492a3 0x112549c52b1025 0x16403b42eb85d6) (w 0x8d411989aa952b 0x2a660e8821c952f 0x87a54dc0ff03c5 0x11444174a9d8466))))) (q (q (q (q (w 0x21ae0c9886a953f 0x1714305849d0c35 0x2a8622e8520893b 0x2a8e22e80b911ad) (w 0x224a436c38110d9 0x12cc3594aa58f5a 0x269a359c6b10d5e 0x442bb87310966)) (q (w 0x1ace3598007001a 0x1c006801101c5 0x68c2f44aa787d2 0x2aae1a584c89553) (w 0x2ab62cd83150d05 0x2abe36584b30d8d 0xbce03282f30611 0x82c558c18304cd))) (q (q (w 0x237413983029567 0xb16162821e91bb 0x239255ac3af0285 0x110a29bc5370a56) (w 0xdfc20142d585aa 0x2ade51483c891cb 0x27da55cc52b06c1 0xaac26349f781e6)) (q (w 0x892155c9e3136a 0x21143814abb8352 0xaac0a789b4957b 0x2a040a7843a957f) (w 0x109621289c09583 0xaaa3dbc3810f6d 0x60c49f4ac38346 0x1d2c13982a8958b)))) (q (q (q (w 0x4ec5624ac785a2 0x178e01f85e2958b 0x1502564c12d10a1 0x2ac4b74acb8966) (w 0x2a42d1496f86b2 0x442d14acd814a 0x16d400385b5001a 0x340038578959f)) (q (w 0x37a568c6ab0022 0x1e62569c011000e 0x19ec008800d000e 0x2b5e080816895ab) (w 0x2b6633e80fd0c45 0x2b6e23b84730d69 0x504005803f1309 0x1a824c2c34f0442))) (q (q (w 0x2c429285030792 0x13444c2851e95bb 0x114424084fd099a 0x99c0c7877d0a3a) (w 0x1c06f821c930b 0x17a407c8011001a 0x22244c283ef0982 0x222611c8267031e)) (q (w 0x1c07c80df11e1 0x261600685e90022 0x82c10283ed08ba 0x97c2444adf9112) (w 0x222427a84f115be 0x222611c851c84bf 0xf2a56fc04b0d05 0x1c39a4ae18a8a))))))) (q (q (q (q (q (q (w 0x2b8e34c800d0022 0x1592572c04b05e9 0x1a9c0068011000e 0x269e00889a68d4f) (w 0x1bda248c49107e9 0x3f44184ae7833e 0x1cbc260878695d3 0x14bc36a864895d7)) (q (w 0x11e4239867e95db 0x245602a891495df 0x2bc614a847505ed 0x5b23a1c0f30e85) (w 0x2a3c27341018202 0x8ae114822a95e7 0x88257ac1510441 0x17c0b54af7827e))) (q (q (w 0x29241d785d095f3 0xc12524c227046e 0x2a3c24d4afb85a6 0x12bc21b83a28937) (w 0x13341af4afd8682 0x1a543a8871c95ff 0x282c0a589c09603 0x61c0c087609607)) (q (w 0x2c1e2668750960b 0x1a22584c11b0225 0x294a171c0b105c6 0x1a2405886951452) (w 0xb8e29e82e29617 0x1df2586c2af0919 0x2272587c1b7036a 0xaec2464b118832)))) (q (q (q (w 0x157439f42bb857e 0x2c4e010893c857f 0x201258ac46f0d19 0x12e428f48058ea2) (w 0x17be2a185ee962f 0x18f258cc4770a71 0xb9c1464b1b9602 0x1a3258ec48b0f52)) (q (w 0x1f1a58fc47709aa 0x3f437b4b21897e 0xe3445285b09647 0x2c96228848a914b) (w 0x21ca58ec34f1639 0x117e245848d08be 0x117c439c3251435 0x6fc0de851c88bf))) (q (q (w 0x286e14888c6837f 0xdc2593c0950e4d 0xc944634371864e 0x2ca626089e2864b) (w 0x293a413c82711b9 0x1e8c35a48dd8096 0x7a412c470f8e1e 0x1b0423886828f47)) (q (w 0x256e4ad82209657 0xdf434283130efd 0x8fc486477f8792 0x4bc4e04b2d8476) (w 0x2cc60b9885a965f 0x87c11281470495 0x2cd6032816c9667 0x28e24fdc06513f5))))) (q (q (q (q (w 0x17c40b4b378276 0x140427f86c09673 0x2cf614a86e29677 0x4ec11089590449) (w 0x2d06032816e967f 0x16725a1c065102d 0x1dfe3bf83c906fa 0x2d1623884670d01)) (q (w 0x2d1e2ee8a610e21 0xebc3688a5f0e21 0x1662388c77f168e 0x806100858d0622) (w 0x19f22c6c4ff0ad1 0x14da3bfc47908ee 0x140434e4537875e 0x2d262808634968f))) (q (q (w 0x1fa25a5c53d0d3d 0x6542464b4d83ce 0x169a5a7c323083a 0x16a2474c7eb11d2) (w 0x16e22b5c7eb0ad6 0x26823f5c5af08e2 0x93c2d249a1826e 0x345694b518b52)) (q (w 0x83c05e4ad381f2 0x9d41654b53805e 0x8f457142cb8872 0x11dc4264b558482) (w 0x6440ca85e8909b 0x1c2e0f4870a96af 0x8825acc04702b9 0x2d6e0d7800b0282)))) (q (q (q (w 0x2d7633f85030d05 0xf324d3c6af134d 0x5cc46e4b5f8402 0x2a861208aa091bb) (w 0x2d8623c846d0d01 0x2d8e2ce81e90b0d 0x2d9612d825902e6 0x234a5b3c41f0919)) (q (w 0x2da601f88d3886a 0x16225b5c5030d8d 0x1aaa5b6c63b0096 0x93c3054b6f8a06) (w 0x93c3994b718c7e 0x13fc34947958f2a 0x1a242a6863c96e7 0x2dde0968a4e96eb))) (q (q (w 0x345bccaa90661 0x2df60dd85e896f7 0x1afa385c5470e15 0x87a5bfc6cb0a02) (w 0x4b45ac4b81834e 0x2e0e11d876096b3 0x2e1631181e90d09 0x243648681e91511)) (q (w 0x3400380110add 0x2e26127825a970f 0x3400380110ad9 0x2e362818b189717) (w 0x17a25c7c14515a5 0x8e43b582ab0326 0x1a4c281868e9723 0x2e561238aa29727)))))) (q (q (q (q (q (w 0x1b0a5cbc5030d89 0x2e6636286bf04be 0x2e6e1238245154d 0xf3452f887114c1) (w 0x152429f86ca973b 0x3bc079819a973f 0x2e2e3568b8a9743 0x1a125d1c2950d6d)) (q (w 0x15fa5d2c5af070e 0x2e94189859d070e 0x23c25d3c3c90796 0x23c63b58aa915a6) (w 0x2ea62e083870da1 0x1a1a2eec3af0bb9 0x1a5a5d5c5cf075e 0x1b425d6c5c106fe))) (q (q (w 0xc4437545dd8bba 0x1bae1e483cb174a 0x2e525d7c37f0b6d 0x2e5c3674b9581e6) (w 0x22ac4674b3b9676 0x233e1dc839f043e 0x2e5e34183130b35 0x2ec636589750d8d)) (q (w 0x2ece34189750d0d 0x2ed626f84d30d29 0x1a1254ec1a31539 0x2ec43644bb39766) (w 0x2ee659d8538976f 0x2ece5d98311176d 0x14e25ddc13f0885 0x7dc5094bbd95b6)))) (q (q (q (w 0xa5e14b89e29427 0x116405c824711c5 0x10644e040b9848e 0x238e0768193048f) (w 0x111a0cdc14f0335 0x26443a444478966 0x2efe59d899184f6 0x269c5e0c4ff0ed1)) (q (w 0x17562ea8b869787 0xe8a5c3c23304cd 0xb443afc3a10ebe 0x236e16688da978b) (w 0x25e45e3caa9043d 0x29825e4c2390ed6 0xf34530ca5f075e 0x16ec1bf86909797))) (q (q (w 0x160418c85d8979b 0x28be517868e979f 0x2f3e1e68871179d 0x2f3c2cf870d0d95) (w 0x16841bf85d08e1b 0x15dc1d787648b43 0x15be2b487310ade 0x166a386c0cd0e19)) (q (w 0x54c1754adf95be 0xbae0aa8aec82a7 0x2b324b7c09d12dd 0x3443bc4acd8136) (w 0xf061e08af095db 0x2e524fbc1bd13ed 0x3cc05c4af184be 0x17de13f85f68173))))) (q (q (q (q (w 0x87a13fc27f111d 0x11e44ee488f8106 0x1b8612786e093bb 0x2efa59ec4751679) (w 0x29a43d04b958016 0x2a8e0798aa28f43 0x2132598c24f1661 0x11e446e484d84a2)) (q (w 0x1c2e128870a91bb 0x13a2457c7df115d 0x11e40ac4bbf8a8a 0x95e1278256979f) (w 0x117a5e8c24d10b5 0x9440ae445f81ea 0x233e12188ce97a7 0x1c42450c4711141))) (q (q (w 0x11bc3f743bd877a 0x2cc62a38b308e23 0x2c722a3c54717a1 0x64422f4b1d94d2) (w 0x117e28088a08323 0x1c42450c29111b5 0xc245ce47118a06 0x2b4c15a856f007e)) (q (w 0x89c131823314d2 0x7840ef8225043e 0x28a406980cd09ba 0x31406884d909a6) (w 0x7864bc80a50152 0x78413081d3043d 0xe841688bca83a7 0x33406983c9074a)))) (q (q (q (w 0x78606884d31452 0x263215ac3130781 0x1fc442b48db807a 0x18c4d98343050e) (w 0x98c0d488db01c2 0x7842a98221044a 0x55426c80c70fbe 0x74e4bc81d301a6)) (q (w 0x10ec10e83ed0bd1 0xa0c50141e18f4e 0x74c13081308f4f 0x34c386413189be) (w 0x4c426980d11452 0x74e0548a748263 0xd0c1a482870949 0x5142a9470d9366))) (q (q (w 0x4c626f81308fe3 0x542bb88fd0ad9 0x18c5af4a038b46 0x64c0ef80c71406) (w 0x6a45c88aa9027e 0x112410f81450346 0x34c09882390ed6 0x4c450480d11452)) (q (w 0x52c5694a0389a6 0x7ec4da822114eb 0x1dac50181f703e6 0x2afa098c1310472) (w 0x2e845314a039742 0x13640984b5f848a 0x2e760a281408263 0x236a098c4df0261)))))))) (q (q (q (q (q (q (q (w 0xcbc4d98bcb8016 0xfc4c64bd186ca 0x2940ef8735044a 0x18c39a4bd58152) (w 0x2f420d8c71b0362 0x31c0d88679052a 0x137434d868917aa 0x77c48187348363)) (q (w 0xe8a5e8c0a9014a 0x19e414a88b9125a 0x31c4508047178a 0x289406681b117a2) (w 0x1a6c2be868901a2 0x137434d847709ba 0x28220d8c4d90262 0x284c57148b983ee))) (q (q (w 0x24b611c8aa3153a 0xd0c509c4350745 0x78c0d488ab0442 0x280c0cd811b17a2) (w 0x26d427581e51412 0x34451286a30472 0x1b940698b5f0d12 0x55449684dd0d3e)) (q (w 0xf020d8c1b10262 0x13640d8492d8096 0x167c28085968363 0x52c5c888b89407) (w 0x1dac224821f14ea 0x6c245cc239136a 0x75410e41b189a6 0x6dc53681e2953b)))) (q (q (q (w 0x8d41198a8894db 0x8d411989a696bf 0x2f1618a83c09723 0x2a925e8c1511501) (w 0x185430c86110966 0x3bc0c185570c2e 0x86c06281e2954b 0x1e9607f87a502d2)) (q (w 0x137455282670aea 0x1dd2552c1f70362 0x6a40704bd581fe 0x1acc4a88ace97af) (w 0x2f660e980c6959f 0x8843ef813902c2 0x2f6e0d8857504ce 0x14e4110812f159d))) (q (q (w 0x7cc0f2870f1676 0x1b944db41f983f2 0x1a8434f84b312ea 0x79438781f90d4a) (w 0x7e44d88a8883f3 0x15d45528bdb03e6 0x7820fcc4dd0362 0x11d434041e18276)) (q (w 0x7e236cc6d90d6e 0x7e60d88575122e 0x1acc3b483930a71 0x8cc11a8ae30baa) (w 0x3343878b3b044e 0x8d409d8a808dcb 0x15d426e884f0dca 0x7e60fc8aa50362))))) (q (q (q (q (w 0x1b9611982350e49 0x12cc07281f112a1 0x185c30685df0c16 0x5a2072c22f0462) (w 0x29a44d5814b1532 0x1df40c581f30f42 0x94c07241f190d6 0x17142598891002e)) (q (w 0x185c30d860b0b4a 0x14c412a81c703e2 0x3340f880170c32 0x3960d881f901a2) (w 0x3920f8cb150d1d 0x127400b40e589ba 0x1e9454b422f8c2e 0x8c6131826114d2))) (q (q (w 0x6c4118822f0c31 0x39411b822703f2 0x7e621287a081cb 0x1a5a118c2bb006d) (w 0x392129c6a506fa 0x13fc36540e589b2 0x109627f86d08577 0x137c072449d8d9a)) (q (w 0x131626285d281cb 0x19f22e9cbbd002d 0x29c430a45df88e2 0x6c626f81b10f5a) (w 0x2a8c47881f31791 0x6c426c823910d6 0x298c45c41b181ca 0x2de455f41f38472)))) (q (q (q (w 0x1dac0f9817f0306 0x7ce07281b10472 0x2e40f0818317a9 0x6c442781f30472) (w 0x164c53240b981ca 0x2e20f0c86b0316 0x1dac0d881e109b2 0x2b8a05cc0e50472)) (q (w 0x3963b08a8906fa 0x1b24348837d0d3d 0x2e626e80b88363 0x2b4a0f0c8470b49) (w 0x3fc51941f3825e 0x1e9606f8a808c1b 0x14e245cc0cb12b5 0x7bc52848f1972a))) (q (q (w 0x256e399856d0b46 0x26de39981ef0b45 0x93c32487470b11 0x18040f7885494c7) (w 0x172242acb5114c6 0x8ba532c64f10e2 0x32c532824f0f22 0x2e542c6422f90aa)) (q (w 0x22d4325458d8a72 0x21444247918c9e 0x299616983a0910b 0x1e4632287910c91) (w 0xf32117c0b9045d 0x14e459d88eb1766 0x213c51486df045e 0x26341698292845f)))))) (q (q (q (q (q (w 0x29c63a380148527 0x2efa149ca290526 0x192455785bb03de 0xa4e51480b90526) (w 0x8940ed88b902cd 0x29ec02a80c70272 0xa4c02a87df018e 0x78a149c22f0172)) (q (w 0x22e60d480a51476 0x2efc3ee8747155d 0x2940f280c700aa 0x8bc51482931172) (w 0x1f7609d897e8527 0x213c4788a3b8e1e 0x2a642c687309533 0x2ee22c6c84f1476))) (q (q (w 0x213c51d82250276 0x8bc149858d0352 0x1592117c4df09b2 0x1852149c56d08d2) (w 0x16142e2861b0a6e 0x14de06780c914c6 0x159439884b30de1 0x22e43bb87330ad2)) (q (w 0x163629b80010136 0x1bc645c87770ad9 0x163451dc0010136 0x14de05c822f0a6e) (w 0x137c0eb824f0f59 0x192412786148b1b 0x22e43bb8a2c9533 0x14dc1be858d0136)))) (q (q (q (w 0x8be11780b90002 0x15a42b288b50e61 0x6a4218821e8a6f 0x137c36f88f10a6e) (w 0x5c05c879102ea 0x8bc36f8bb1045e 0x1e4611785388a6f 0x1b6445ac13b12e5)) (q (w 0x2cea478c84f0e1e 0x213c47887910fba 0x13fc12945378a6e 0x1e460e384df1012) (w 0x14e423484df0d19 0x6c23c8c37d0f22 0x14dc3c888f189be 0x2092117c4d9045e))) (q (q (w 0x1c6c31d4537874a 0x23c0528a3d12b6 0x1c6e26f863d0c8a 0x31c02b83330c75) (w 0x2e430088550e36 0x1c6c0678a628e37 0x2e42c680b90c02 0x2e440f8b508e37)) (q (w 0x1c6c1278611081e 0x1e4406787008f23 0x2e42c6871b049e 0x8841208b7a8e03) (w 0x89419889ba8e37 0x1ddc02d895c8f23 0x25a44b3481f8272 0x26dc40a8564904b))))) (q (q (q (q (w 0x15406b45a38b46 0x87c063824310ab 0x168c0d480a512b7 0x33c53845a3903e) (w 0x404d88b90eee 0x1ddc39345a38b46 0x28a4000809b1172 0x168c40fc4df06fa)) (q (w 0x26de09c82248b47 0x8bc05c85a30e01 0x35c0c281668b47 0x89438d824303b6) (w 0x3c09c805b1482 0x59e35680a50ada 0x1ddc2b681a912b5 0x93c30a8a3b02ce))) (q (q (w 0x8bc05c85a30c92 0x168e01f887a82cf 0x10fa380c6f50c89 0x9ec16b843f912e) (w 0x1c0428186470b46 0xe1c39984d90c96 0x1fe41d045a38b52 0x18ec1cb821f05a2)) (q (w 0x168c00581a90666 0x16a41c384d9109e 0x16240eb87468667 0x4d45bd45a3819e) (w 0x168c19947018e36 0xcce0b3822f0172 0x87c09f81351585 0x5c0ba84310442)))) (q (q (q (w 0x8bc0b3833309b2 0x87c0d480de8b47 0x1f7c218871b8442 0x5c19981750b46) (w 0x2dbc357433382ce 0x28e0518b268b47 0x263416b8b8d0d7d 0x1afa44bc6c70016)) (q (w 0x137c44b495b8a06 0x1adc0b3801709b2 0x14bc5c448978666 0x89c22585bb019e) (w 0x225c2b680130e36 0x2e43248167002e 0x20ec24f43338666 0x140c1e98ae1074a))) (q (q (w 0x2af431d86470622 0x26e432580ff1672 0x6ac427819f0c8a 0x1b6224fc139044a) (w 0x1c0216ac70f05aa 0x2af421d80ff07da 0x5c4519452f8272 0x4e4110822704b6)) (q (w 0x14bc2d1870101fe 0x213c24f82d50a72 0x89411e82410356 0xb5605c81390442) (w 0x8ba24fc13d1069 0xb56199816705aa 0x96400881e51535 0x28c19882270482))))))) (q (q (q (q (q (q (w 0x16c434581a90e36 0x14e2051c7270cae 0x4ec55d483582ce 0xf3423e825c912f) (w 0x1c3c44b829288fb 0xa4e16a8333106a 0x38441ac0df0449 0x192a516c7df1377)) (q (w 0x220251dc6470a06 0x3fc1be81a9110a 0x13645c985a315a6 0x1c6c11283310482) (w 0x220600981a9112e 0x136435c4885881e 0x221444b86b50a06 0x8bc1498a2d09be))) (q (q (w 0x14e2149c2d50666 0xee41cf42d588fa 0x2216121871a88fb 0x1c3c36c82d110f5) (w 0xa4c47881670a72 0x1b1c297895a82cf 0x4e411281ab109e 0x1afc26c8b6a8a5f)) (q (w 0x59c297856d112e 0x59e1498333045e 0x1934364824f0de9 0x59c35d86190172) (w 0x28a451e8684845f 0x2634047809b05a6 0x2c26f87770d2a 0x1aec09c82250356)))) (q (q (q (w 0x29da0d5c22f02ce 0x31c514868500aa 0x22e405280010eb2 0x6ac2bb853909be) (w 0x59c36486bb08d2 0xdcc1ce41ab845e 0xa4e02d8716845f 0x1b0a199c2af054d)) (q (w 0x1b344c6850305ae 0x18621cec00b09b2 0x1364366452f920e 0x14bc44b86c30a06) (w 0x14c4338871b044e 0x19340d5839d0aee 0x137c0b386c90172 0x6ae14a868282cf))) (q (q (w 0x7e21cec7f714d9 0x9d4070452f82be 0x225c09d82250886 0x1594237857892b7) (w 0xdf41c380a294c7 0x29b604a81e28147 0x16220d5c1ab0d71 0x1c824eec63b13ba)) (q (w 0xe9418585eb0ffe 0x18323ffc3c914a6 0x3fc0b4460d830e 0x2c4c64a71830e) (w 0x1c6c54dc03f14ef 0x1c6a552c7df0442 0xe941904aaf91b2 0x191c1e983c90643))))) (q (q (q (q (w 0x2aee05c864b0c8a 0x2af61688069130d 0x32c13d83a10e66 0x143c2e483a5073e) (w 0x2b0e55282270726 0x2b3e44b899112b5 0x2b3c3008ac31631 0x2aec26f864b0966)) (q (w 0x192c2598645109e 0x2e432781d70172 0x12cc190850e9577 0x184c30d861107a6) (w 0x1dda309c24f0c2e 0x263401e803f12ba 0x31453d495d8016 0xa041448a909587))) (q (q (w 0x2b0c3ac83a105b2 0x22e2548c7df12ba 0x2fc2b780d70002 0x2b0c06380551522) (w 0x2a94113861312ba 0x2aec3ef81670172 0x184e53583648adf 0x4bc0f180ff0a5d)) (q (w 0x21438e822503ca 0xe7c29c8a630352 0x2abc11381671576 0x174c4ae885f0fbe) (w 0x2af43ca452f8ade 0x9ec1cf83a10196 0x143c1c983a50b8a 0x186c55284b3044e)))) (q (q (q (w 0x26421c9c24f0c2e 0x2c642b2456f8016 0x484432848890bf 0x21421a81e30222) (w 0x7941d2839f0742 0x894259871d0a1e 0x2c6435c41118352 0x44600b885f0222)) (q (w 0xe8419782d10c25 0x1a5c1e483a5073e 0x2a94113856f0222 0x2e42978acf0726) (w 0x137c55d884f02ce 0x2e42c685d28223 0xf4c19043938222 0x1a4c547868f0eca))) (q (q (w 0x89c26f82530d1a 0xdf43ef8393155e 0x207c2c642538222 0xdf458c868c8643) (w 0xc841c9c01709be 0x256a088c0b90222 0x94c0888321893e 0x23c51e4111909e)) (q (w 0xb4c063863b04a7 0x1914005898d11b6 0x6a4399449f8c7a 0x137c24f450f872e) (w 0x1c4592449f8a1e 0xb44063806900e6 0x212c21c813f03a6 0x94c303450f88a2)))))) (q (q (q (q (q (w 0x263446d82d3018e 0x94e12786090016 0x14be1cb81a90f29 0x184429784df04a5) (w 0x213c287849f049e 0x3841cb42538fbe 0x44412985d2893f 0x59c3ff80b902ce)) (q (w 0x16341c942538222 0xafa129c0b904a6 0x1f1c5b342bf8a32 0xcec16c828d0727) (w 0xafc1cf83a10aaa 0x26e40c3860d0e66 0x26ea297c7df0c86 0x15406b80011172))) (q (q (w 0x1f7c4ae8ac3018e 0x1f1c0c38b668b1b 0x298c19d8011051a 0x15543a682d90a72) (w 0x257429b839f0742 0x2b3c29782430b1a 0x2abc11e884f09be 0x44412985930fbe)) (q (w 0x257405181670172 0x137c567852f0b1a 0x164c5578243047a 0x2e43ef811104a6) (w 0xe52051c84f02ce 0x1f1a088c28b0506 0x6ec4914253866a 0x17ac4658944872b)))) (q (q (q (w 0x16362f2863a8a5f 0x28a2e9c5df0d69 0x48c0f140a389b2 0x3c4146855d10ca) (w 0xe740a384351786 0x6a4042833b044a 0xe8413d871b145a 0x2cec14887df073e)) (q (w 0x30412545df909e 0x8940a38089073a 0x25455b40898352 0x1c6c26f8a2d0112) (w 0xe9459d87df0e92 0x2e40b380a30bbe 0x29ac27f81aa8113 0x2561b2828f1292))) (q (q (w 0x252060cb730d2d 0x22bc26f80c106fa 0xd2421c83bb07da 0x177c044832f0732) (w 0x59c0518b3b0522 0x28c59d8321109e 0x6a45164089909e 0x140c2de4095872e)) (q (w 0x137c5c941ab8b72 0x143c51d853706fa 0x213c3ef80b9073e 0x143e05181670112) (w 0x177e35c85030d69 0x1c5c197888b1725 0x1c5c5c9461196ba 0xb4c2ef861106fa))))) (q (q (q (q (w 0xe842878095007a 0x59c29780a30112 0x263204ac50f0112 0x2541cc80a109be) (w 0x2541cc87230a1e 0x22442781670a1e 0x143e3068700812b 0x1f1c20681870919)) (q (w 0xb64440833b0022 0xe842aa850f145a 0xdf411e8537073e 0x168c51d8b93155e) (w 0x164c05187df0172 0x59c04a808909be 0x213c04a84df159e 0x1f1c181408989b2))) (q (q (w 0x193c1d785c8812b 0x11bc23a867e8147 0x11f4327450f8ba6 0x14de16187ee8a5f) (w 0x164e16888c30e95 0x31a2e9c1ef0dc1 0x48c0f9461180c6 0x2092309c16d02de)) (q (w 0x6a41cb472380ce 0x9cc13a83028fff 0x20961e98874903f 0x293a42fc2df0741) (w 0xfb4243486582e2 0x77c112488187d6 0xa9a457c0c71117 0xcfc1cf49238566)))) (q (q (q (w 0x25261698a76928b 0x2c8a4aec18f15a5 0x27241124991833e 0x18bc59186b69377) (w 0x1e9607487a4945b 0x251a527c98f018d 0x9045694a91868e 0x212c20f821f0662)) (q (w 0x185a55bc2850e42 0x272411048c5918a 0x1e9607187a49577 0x123416081250069) (w 0x2af657e88f88583 0x1852561c961018d 0x23a412e4a2d945a 0x2bf60f386e0959f))) (q (q (w 0x184258ac1391241 0x2c429c4b238156 0x2c9e2b5861c8a73 0x2d9e2a1853b0d95) (w 0x2dae5a2846b0d7d 0x14f629d853d0d91 0x25821e4c0b10791 0x2c41634b6f8156)) (q (w 0x297c572859e858f 0x191a572c0b10d0e 0x19125b9c63b08e2 0x19fa5bcc63b08ea) (w 0x1b425a2cb4516d6 0x2c41e54b6796ce 0x2dee02580148797 0x1a72375c0b10dd5))))))))) (q (q (q (q (q (q (q (q (w 0x15725c6c67908e2 0x15343244b9588a2 0x15143424bb18a92 0x15145444bb38cf2) (w 0x64c0c78bb995c6 0x241e1278906977b 0x161a29ec53d16cd 0x17a22cac59501fa)) (q (w 0x91a5b3c1a7025e 0x2d9c10f424781da 0x1c542114b678442 0x2f260c381009787) (w 0x2f5633c853f0d0d 0x95a5edc12d179d 0x4e406f425791d2 0x2146428825897bb))) (q (q (w 0x2f7e35b80fd0c5d 0x2d2e5cf8b4b0d49 0x25f62c482eb12f9 0x8e44f1829714b1) (w 0x25760c9895c94b3 0x31a5cfc239122d 0x1074243485590aa 0x47e08f868497c3)) (q (w 0x2f8e34284710d85 0x2f9634384710d89 0xf321b2c0b106c9 0x2c43a343cd8162) (w 0xf1e05883c68e8f 0xdaa1e2c0b10789 0x2c41b6436b8162 0xda6058836886db)))) (q (q (q (w 0xbd21b3c0b106cd 0x2c417b42f58162 0xbc605882f085ef 0x218217cc0b105f1) (w 0x2c44ba48618162 0x221e058888692eb 0x268a00bc0b1002d 0x2c447049a38162)) (q (w 0x292e0588a4a91c3 0x294a473c0b111cd 0x2c447e4a538162 0x22f605888bc91fb) (w 0x2b8222fc0b108bd 0x2c45d34ae18162 0x1fee05887fa974f 0x1bd2098c0b10261))) (q (q (w 0x2c45db46f58162 0x2c660588b18976f 0x2e2438c0b110e1 0x2c404440b98162) (w 0x59e05881668113 0x21ea16ac0b105a9 0x7c0b740b18162 0x21ee0d481db01c2)) (q (w 0x14fc363825f0d9d 0x2441b54be78a92 0x1ee607e87b897d3 0xbd25f5c29505f1) (w 0x840894bed8586 0xa545f44bef82d6 0x2fce02383c097e3 0x2fd610582051355))))) (q (q (q (q (w 0x2c4e0b48b1302d5 0x1124102812f0ec1 0x2fde34b8a09141e 0x1124102876b03e5) (w 0x7ce5048239141e 0x1a82507c3a50795 0x294430b4bf98286 0x2ff618583ca97f7)) (q (w 0x25025ffc30b0799 0xebc2a0494188ba 0x1a0c56f8bce8a83 0x300e23685389803) (w 0xf12602c4790a71 0x15a21e2c54506fa 0xf12603c0990126 0x11ac29c43c58616))) (q (q (w 0x1fea605c6831813 0x136c15347fb849e 0xc443504c0d86f2 0x30461168906981f) (w 0x1d2a609c46d0ff5 0x1b3260ac2b70562 0x279a5f3c54517ce 0x279e35789a71552)) (q (w 0x15ba60bcbc50c91 0x2940548733107e 0x299c396456f815a 0x1934044800500a2) (w 0x137406381d709a6 0xf220ebc56f0a56 0x1d1c324456f86fe 0xbde18a82f694cf)))) (q (q (q (w 0x2d0260cc0890c99 0x7760d480e103ba 0x18fa0eac1d50449 0xe942d4852b0ade) (w 0x15be0498085073e 0xe641d9829f1365 0x8ec10f81b90186 0x18e43218007033a)) (q (w 0x61c53341b98086 0x1cac32089fd0372 0x16243bc83bf0e66 0xefc399809901ae) (w 0xd0a0dcc63f0ef2 0x24ac4d982d9050e 0x2c44fe81b900ea 0xd64295863f06fe))) (q (q (w 0x1ccc04c85a9004e 0x6e62b78779077e 0x29fc18589010c7d 0x2642d487790a56) (w 0xdb2533c56f0e66 0x23c1ac84d50b1a 0x299c4d9832f0372 0x190440b800c94cf)) (q (w 0x8940d38c1b8272 0x190c0dc8a670272 0x6e62b7872b0ef2 0x3742b881a70019) (w 0x23bc3208817004a 0x6e409d8703122e 0x18e432187790e56 0x299e26c81b98ade)))))) (q (q (q (q (q (w 0x2a4399835914ed 0x299e53381b90ade 0x1ccc533803f1115 0x6e60dc856f0152) (w 0x8940d488db01c1 0x18fa2b7caa5028e 0x31c031870d03ae 0xd6400280030372)) (q (w 0x134c60c863e83af 0x136426e852b03ae 0x8ec05e885483af 0x8c44dc84f309ea) (w 0x2f143248a391382 0x1624030877b008e 0x16c4d9808100aa 0x75c39587790eb2))) (q (q (w 0x1222118c1b9018e 0x10741d0883905be 0x8c43c88c17057e 0x26cc19d834109c2) (w 0x87c477812f02c2 0x11c31c8643044a 0x16243ac805b0e56 0xd64322877900aa)) (q (w 0x6e406381d70ef6 0x54428c89588463 0x4ec48b843b017e 0x21c427839f1366) (w 0x16c3958231035a 0x75c3bc8759018e 0x26bc31f42318372 0x21c1cf84f3874a)))) (q (q (q (w 0x16243bd872b11de 0x31c0eb877900aa 0x13cc3bd47918372 0x6e406380550b12) (w 0x1922279c1d70ef2 0x2334245864f088e 0xe8441c82df05b6 0x89c267864d09e6)) (q (w 0x89410f864b02c2 0x26cc043833b0682 0x1d6411887910c8e 0x75c3bc872b00b6) (w 0xd64298852b018e 0xc2c52941b98372 0x8c61e4863e83af 0x111e0dc84df0c79))) (q (q (w 0x13ce21d845512fd 0x18e45b784d7077d 0x6e431e80ad0ef2 0xe7c1d289ae8f23) (w 0x1dec02a80870b12 0x31c3bc863f0e56 0x1de2223c4470f22 0x18f422384df1376)) (q (w 0xc9c19241b98372 0x111e4c38342864b 0x31a0adc15b002d 0x1c542472b93fa) (w 0xe40a94791801a 0x2b8a01cc30500ee 0x18fa0a9c9b90a9a 0x26be5d8869f0a96))))) (q (q (q (q (w 0x3dc07880f502a5 0x196c2a6863894cf 0x14741208152950b 0x1e1a5d8c72f141a) (w 0x10745d84c1789a2 0x154c0018a6e983b 0x15343224a6f8282 0x81c5694c1f8d36)) (q (w 0x227c13f4c21841e 0x9fe52387c7051a 0x227e34e854d0c8d 0x12325f7cbef02d1) (w 0x54a611c41d0246 0x30963978941037a 0x1484369894102a5 0xcec2b84c278e5e))) (q (q (w 0xbf40b689470846 0x54c08e89490742 0x11fc24184fd037a 0x147c60b84cd09a6) (w 0xa1c14188c706de 0x12fc2f58a67150a 0x11fe39789af0f0e 0x30a620e8c2309f9)) (q (w 0x11fc614887702a5 0x26bc3c384bf06de 0x81c27e447f8e5e 0x308c4c04c2b95d6) (w 0x26062468c2b02a6 0x26041608301088d 0xd0c0408005010a 0x117420d87c7073e)))) (q (q (q (w 0xe84164828d148e 0x11fc5338c17099a 0x26bc3978787150a 0x1a842a6864a8583) (w 0x13f43fb815288ff 0x106c22e85131852 0xb0439f8a47063e 0x1e1c4d78a67150a)) (q (w 0x22ec60f42c18e5e 0x149c292847f099e 0x1d2c44f82c3088a 0xadc24387870562) (w 0x133416082bd135e 0x308c61242bd8f0e 0xaf404a48bb8f0e 0xa0c14282b1135e))) (q (q (w 0xa32158c2c104fa 0xac41608a671522 0xaf616482750e5e 0x1cbc1588a851035) (w 0x209a158ca67057a 0x1d3429385250712 0xf4c22d8445150a 0x114444f84cd08fe)) (q (w 0x1cbc61384cf183e 0x1e1c15889af169e 0xe400e8306857b 0x229c19d80eb00a6) (w 0x134414682a906ae 0xaf427e841b0902 0x22ec12481c1099e 0x116c0a98aeb0a3e))))))) (q (q (q (q (q (q (w 0x2a145a78c2708ba 0x1d341588787135e 0xc8c4d7401d8e5e 0x29bc11040398562) (w 0x1c8428c818d00a7 0x291c0c884cf091a 0x1cbc39f83b10836 0x299c3c380390562)) (q (w 0xe400e89af150a 0x19e200ec78709a2 0xe600e863b0a9a 0x1f639f807d1159) (w 0x2ec20c8c93301ad 0x11443908be109ee 0x7064d787870e5e 0x1e1c24384f71839))) (q (q (w 0x154c0634249935e 0x6441b5808f0442 0x2dd414a89af06f6 0x133439788cf0072) (w 0x2a6c0a041918f0e 0x20e428c81908553 0xe3422e801d099a 0x1cbc4d7845b0712)) (q (w 0xa0c5338787150a 0x307c0e0824900fa 0x299c4d787870e5e 0x1f63c384cf150a) (w 0x12c5b6854d0b21 0x1c1a0c8c039003a 0x299c54283910906 0x1f43c389af0e5e)))) (q (q (q (w 0x26bc45b88728383 0x299c542807d0722 0xcbc25888528493 0xa441cd851b113e) (w 0xca417289530a4a 0x26bc00e84cd08fe 0x307c42787870e5e 0xca426682e51416)) (q (w 0x1e1c00e81c10492 0x299c5428391135e 0x54a03ec07d056e 0x1cbc0c081871432) (w 0xf620e0c9af0f0e 0x1872124c4af0afa 0x2c9a158c5a90122 0xa5417842bd91d2))) (q (q (w 0x6460c883c08583 0x1cbc57581bf09f9 0x64460f435780fa 0x5c26884cf16ea) (w 0x26bc29581870323 0xfc09b89b28713 0xe6e1d182410442 0x996005803f04c9)) (q (w 0x2e5418583270711 0x134c13289b30e42 0xd5c1d1839b02a6 0x1cfc20d84cd003a) (w 0x1e1c5428a67073e 0xf6639789af065e 0xed400e884305b1 0x14641d184f78e5e))))) (q (q (q (q (w 0xcbc1cf83d908a2 0x54a1ecc9af0e5e 0xc2c19383890736 0x11443908b9506ae) (w 0xe7c39f841b003a 0x1e1c4d78a8514ce 0x134c13241538e5e 0xd5c3c384cd064f)) (q (w 0x2a14533873f0836 0xe7c1da815305b2 0x7439789af0f0e 0x146427b43578746) (w 0xe7c1d1815306ae 0x13441a141538e5e 0x2c3c384cd0506 0x1cbc228845b05b2))) (q (q (w 0x6f41934357803a 0xa3425f88ab09fa 0x299c00e82d906ae 0x1334228845b150a) (w 0x1f6397878700fa 0x1cbc5428a671035 0xd0c28c82c4864f 0x114400e84d11072)) (q (w 0xc9c1418787099a 0x7603e872f08b6 0x11fc1e983f316e9 0xa343e08c1f066a) (w 0x74206841b082a 0x149c22d8451113e 0x2a145338787135e 0x227a00ec1530e5e)))) (q (q (q (w 0xa4423f84b110a6 0x1f044278c1f0932 0x106c20a88c70e7e 0x2a1453387870a4a) (w 0x7040c8407d8e5e 0x121c244830b10e6 0x2a1453389af0a56 0x1e1c397851b097e)) (q (w 0x26bc1ec815300fa 0x5841124191803a 0xd0c2238197010e 0x12242bd84d10872) (w 0x13340c883990762 0x1cbc0a9801d00fa 0x763c383d9135e 0x26aa03ec6fb0ccd))) (q (q (w 0x114450d415393d6 0x70650b84fc8323 0x14e400ec01d0071 0x15642898c288073) (w 0x15e2193c8810022 0xd5e2b4856511ce 0x1c14684bf1851 0xd5a1c4c881053e)) (q (w 0xc9c1c489670f2a 0x133400e830505a6 0xc9e22884d10bee 0x1d3c00a81731099) (w 0x8821abc5650e66 0xd5c0088c290a2a 0x18c02b801714de 0x11c3bd806700ba)))))) (q (q (q (q (q (w 0x13442698881064e 0x23fa193c451099e 0x13f21c4c28d0e7e 0x3ac1c4841b0fee) (w 0x133c26885f71102 0x2bea193c3270982 0x9c063439b80ba 0xe6c1938063060e)) (q (w 0xe6e52388c6864f 0x17dc1cd845d064d 0x207c44084cf09a2 0xf4e1f78b20864f) (w 0x743a68a0f0d31 0x107450284fc87b3 0xc2c00e83ca87e7 0x11fc32d873e88ff))) (q (q (w 0x11fe18583d9063e 0xd5a27bc46f0d39 0x3c0098275117e 0x263a1abc00904e6) (w 0x27fa05bc879016e 0x18122fbc4510df6 0x147c1e9896906ae 0x892302c32309a6)) (q (w 0xc6c1c487078ae2 0x1334302830b07b2 0x11740aa84d114de 0x134c1ab83d30a36) (w 0x1cbe23f8323063e 0xf4c0e084d1016d 0x5a05bc4d3001e 0x120c0a9477b8ef2)))) (q (q (q (w 0x6f4278851b08ba 0x25a403383d30382 0x1bec1e985ea82a7 0x54c3bd872f08a2) (w 0x134c1ec847f0c0a 0xd5c1e9447f8616 0xe2407343d38646 0x1bec00287068df7)) (q (w 0x1b8400a46fb89a6 0x7400880071372 0x11740a084cd0df6 0x146c1ab81e5037a) (w 0x1dec1e985eb0382 0xe9430280b702a6 0xc2c26983d908fe 0xc9c18d831f0646))) (q (q (w 0x280430340b7899e 0x2d720a9c50f0efe 0xc6e33d86530322 0x188c31d824d0a71) (w 0xc9e00e80b709a6 0x6440df841b09f9 0x19ec32983f315aa 0x61c44e419188a2)) (q (w 0x6442608ad5083a 0x1dfc303857b02a6 0x133c05b83270a1e 0x181c56c815682a7) (w 0x4b45ca81710276 0x934266884b0636 0x15ec296863b0c46 0x54c26780b709a6))))) (q (q (q (q (w 0x6442668b5c8323 0xe8205bc0b702a6 0x93c29c41538a32 0xc9e26c8b068637) (w 0x1d821abc54d141d 0x5a449f83fd1192 0x95a1e9c13b160a 0x8dc1104257844e)) (q (w 0xfce602867687b3 0x2e0a1fec3a50791 0x1064246447f847e 0x1bee00e83c88c0b) (w 0x293a383c0c90b61 0xf2a397c1410aa6 0x4bc3d847878632 0x8e01182a48f83))) (q (q (w 0xa9611982350ec1 0x14e240dc34101bd 0x290c29c481f8a02 0x210e4b285b0904f) (w 0x2643938a0f14c9 0xc640258677018e 0x210c48e80cf0b1e 0x152402386090c4a)) (q (w 0x163c0bb87e69087 0x11b4063808f01a6 0x3f44eb88430c7a 0x1a2402386090c4a) (w 0x18f40ba884c82ef 0x5dc06986090c4a 0x153e236854e8fcf 0x3f40bb87e70abd)))) (q (q (q (w 0x182423689d70c4a 0x157e27f853882ef 0x16c426788fd0d29 0x1a3406980d10b1e) (w 0x1a523f3c68902ee 0x18f430484cf0e16 0x5dc34686250fce 0x17440f3870682ef)) (q (w 0xc1c164829c8e0f 0x1a2214ec31d060a 0x6ba0a1c3a50286 0x8441104305810e) (w 0xc7640a86888423 0x139a3f3c9d70a71 0x9740bd817901b2 0x1ec2668695081e))) (q (q (w 0x214206cc68d0d26 0x3640e641798276 0x1a3423485390392 0x189434984d5064e) (w 0x36631e8a43003a 0x8820bdc57b0875 0x5ac08d8761047a 0x1a22421c13b0e06)) (q (w 0xb0c42180470b16 0x5ec22c857b0886 0x11ac29c8b930276 0x123c521801d02ee) (w 0x15ec4b944598ea2 0x14e2421c1770276 0x1a3c5c9885188ce 0x1164421867690a7)))))))) (q (q (q (q (q (q (q (w 0x290c24788530ea2 0x11a440c4459803a 0x7422c80c10a72 0x18940f4848f1486) (w 0x2d0222cc0d90c7a 0x5e44294843821a 0x18f406c848f08b2 0x3660bb801d1486)) (q (w 0x5e6347850310a1 0x254222cc5490d11 0x12c426086950e72 0x1a2406885b113c6) (w 0x227e1d7878690a3 0x5fc3b088510d2e 0x55423d81830eb6 0x34c2c780cd0ba2))) (q (q (w 0x116444f48518d12 0x229e2588950913f 0x1a5c5fb869514b2 0x11ec13381e5113e) (w 0x3442d880cd0ba2 0x214434480d30b1e 0x2146312817708b2 0x227e11c8a490d2d)) (q (w 0x11640bc868910a2 0x2d9a0bcc68f01b2 0xc7222cc68b1566 0x1a5406885b10e72) (w 0x1354346862508b2 0x3640bc81770d26 0x1a2406c868f113e 0x201c234880c82f3)))) (q (q (q (w 0x13545cf868d1502 0x1f0409d847b091e 0xc7606c817702f2 0xa945408ac5109d) (w 0x245c3e0813b0472 0x11ec06c8179063a 0x1d6c11040d982ee 0x5dc0aa813b02d2)) (q (w 0x2e3a0bcc0d901f6 0x278c0f98ab30982 0xb8c1e686971452 0x4bc0bc847b0d16) (w 0x3342e880d10442 0x1524069858f0632 0x2b4a171c1770d12 0x278c0dd82ab1566))) (q (q (w 0x227c344431d825e 0x5e617181790d1e 0x14ca171c0f31651 0x163c49c86770286) (w 0x974113817102fa 0x18f406c80fb04b2 0x119c29c85010d2e 0x214c26a868d081e)) (q (w 0x5e400e8a430852 0x14e4281880702ee 0x5e400e8a4308ce 0x742148853160e) (w 0x17b20a1c1791486 0x5e431e8a43003a 0x3ec09d816902e2 0x5dc0a1868f01b2))))) (q (q (q (q (w 0x123417f840a81b3 0x1064081814382da 0x14720bbc761160a 0x212a0bcc23d0dfa) (w 0x151c312417d8276 0x6fe0df89b485ff 0x1a4c34681f1085d 0x1c3222ccb930d1e)) (q (w 0x6fc22d82d9058a 0x4e40be84e304ce 0x14ce0c582390442 0x14cc2f6c7f702ed) (w 0x8e40c5826715e2 0x4b40df844508b2 0x6fe11c82670442 0x5f417f863d0316))) (q (q (w 0xbfe27180d90d22 0x129a22cc5450d11 0x5f40df453387fa 0x5c427180d90d22) (w 0x1f4c2f641bf85fe 0x7122f6c0d90d22 0x8f40d284c30116 0x12243e3845d02ee)) (q (w 0x4342008727091a 0x22e3cf868b0cae 0x8f43e9c1a5043d 0x4bc03281770e4e) (w 0x17b4045816902da 0x36434884e30f3e 0x22e0df82ff02e2 0x5b420582af0045)))) (q (q (q (w 0x8e20c81030c0a 0x22c33b84710a71 0x1a440be8b930d1e 0x6fc521845901b2) (w 0x5de0f885388117 0x11640df8a430116 0x364348817d1726 0x290c00e81768117)) (q (w 0x133c06c869104be 0x5f45c9808b0d2a 0x2062045c0d90d22 0x25c431e41bf87e2) (w 0x5c40c58a4305ff 0x8840db88ee8bdb 0x17b240cc13b101b 0x364348853b09c6))) (q (q (w 0x24fc40c87608bdb 0x1a44500813b0bda 0x2bd44e045ed81b2 0x151c31e48198912) (w 0x1a4431281710316 0xa94402485181b2 0x2144110893f1032 0x14ec27180d90d22)) (q (w 0x220c3be48058d2e 0x17b44024853854a 0x10040b648058d2e 0x36434889c100ce) (w 0x214c4134883825e 0x1034441867708e2 0x4bc42882471382 0x2a3c2f6868f100a)))))) (q (q (q (q (q (w 0x36434881bf0a76 0x6fe04580c10d2e 0x14ec09d81f1104d 0x138c27045ed8d2e) (w 0x22943444805837e 0x76437e848109fa 0x1a2c32b899b0876 0x5dc09d8b0502e2)) (q (w 0xbd20ecc6950d22 0xbf416186770f2e 0x123402384430616 0x2fbc589816b1472) (w 0x1e5e06c86910dfb 0x7643cb813b02ed 0x189400e8a430c7a 0x6fc04580c101b2))) (q (q (w 0x99a0bbc8050d2a 0x4bc51c8bf5054a 0x1bf40c5868b0276 0x201434a81770316) (w 0x6fc04580d90d22 0x213c40683d28117 0xf7409d80d90d22 0x96c31e408b8116)) (q (w 0x17341138171003a 0x27143b082211622 0x213c04589d702f2 0x36434883dd08a2) (w 0x21cc0cc8b9482ef 0x13043a8865f13fe 0x275c34586570ec2 0x14841aa863d003a)))) (q (q (q (w 0x36434884510a3a 0x114426789b482f3 0x10c41ee884f01de 0x6fe0b8863d003a) (w 0x5e63b0823d02f1 0x275c0bc81bf1621 0x213c06c86910116 0x5de1ee8177026e)) (q (w 0x22244da81bb0661 0x5dc12f81bf8472 0x36434883dd08a2 0x1a441fd848682ef) (w 0x1a520ecc84f01b2 0x874267819f0936 0x213c1e886930866 0xf4e0bb80c107ba))) (q (q (w 0x28a41fdc1ed177d 0xebc2e880d50b62 0x1a241e584e30d12 0xc2c34b8a8f0a76) (w 0x18941e981d90fda 0x143206ac177109e 0x111434a8a8f0a76 0x89c15285cd099e)) (q (w 0x213c06c869101aa 0x3560bb80c10d2e 0x163a0ecc1e90e39 0x32451143d39662) (w 0x18940f48689177e 0x5dc54780d50c7a 0x1a5c34485410ba2 0x2a3c06a863d0182))))) (q (q (q (q (w 0x1c1a06ac69502ee 0x5de12d825d045a 0x35642784cf01a9 0x22c30489d707e5) (w 0x10c61d283a087e7 0x1a22219c08b0fcd 0xb441f9449b97fa 0x182421984730d1e)) (q (w 0x10c424d43f38116 0xc9458043f387e6 0x18f411388dd0b1e 0x1a2c32b8a9f0a42) (w 0x1a44228860913ae 0x163a218c12d01b2 0xec44398689058e 0xb4433b8431074a))) (q (q (w 0x30442584510872 0x1a2c32b83f31726 0x35404580d90d22 0x1cfc0dd8ab687e7) (w 0x1d840bc86d31112 0x2c943908137024e 0x195c060884b08a2 0x22c06c86910d16)) (q (w 0x275c0bcc53901aa 0x182433b847907e6 0x2e4c29c44318116 0x19dc23c89d70862) (w 0x852218c08b0c12 0x28242c181290fee 0x126e578825f091a 0x10ce34985030865)))) (q (q (q (w 0x43e205810f060d 0x43c15187d30e4d 0x10cc0bc868e8a1b 0x10ce1f9808b13ae) (w 0x1d8415282990a19 0x121c0a780d50326 0x53e06c8691091a 0x18f404589d712e1)) (q (w 0x1a34347814f099e 0x5c4219847708e6 0x182406c8691091a 0x53e21883f30116) (w 0x2e4c14cc4730a71 0x182422884338d1e 0x18f43a8865f15e6 0x10341f9808b13ae))) (q (q (w 0x1a440a784150d2a 0x1034579450d81b2 0x99c0f284150d2a 0x1a440a78419054a) (w 0x364348849b01b2 0x130c444449b87e6 0x126c240887e8987 0x354218814f0a1a)) (q (w 0x1a3a29dc0d90d22 0x130c060853b0532 0x126c0c784810ec2 0x22c30489d70a1a) (w 0x364348814f0832 0x120416584328183 0x18244eb868b0936 0x105c21880d50116))))))) (q (q (q (q (q (w 0x30406c8691029e 0x2e4c239882681ab 0x1d4432f8a1d0d1e 0x105406080d50c7a) (w 0x275c06c86910cae 0x53c1f9808b0c12 0x1a4c4bd868e8183 0x1a3423b817908ee)) (q (w 0xfcc0a7840d0182 0x22c30489d70c4a 0x30629f86888117 0x1a5c12f84590d29) (w 0x7406c86910182 0xc2c585408b8116 0x4a4104825f091a 0x1d8411c819304ce))) (q (q (w 0x1e8206ac0d90d22 0x3b422e818f09aa 0x364348825f0116 0x5e60d38330829f) (w 0x356045814f01aa 0x4020a7c0ef16cd 0x88409c872700c2 0x24d40a78761160a)) (q (w 0x364348808b0d16 0x7457f808a829f 0x35431e8a430413 0xf4a0a7c14f044e) (w 0x1a2c32b865f10e6 0x5c4439848c8597 0x107c598825d0b1e 0xb2c22d83d3851a)))) (q (q (q (w 0x12e425d86950ea2 0x1a4434586250cae 0x290c00e808b01b2 0x53c30480d50c7a) (w 0x1a2c32b83d287e7 0x182428e851f05ce 0x72430287ce85cf 0xf2c2a3830b02e2)) (q (w 0xd243448249033e 0xe9432b84e305ce 0x182428e84510a3e 0x1f0c247880703d2) (w 0x35400e8a430c7a 0x189406c86910116 0x22c3b083f3160e 0x22c0bc814f01aa))) (q (q (w 0x1a543a882ca829f 0x26c44ed84bb0c12 0x53c120845d11ae 0x22c06c86910c4a) (w 0x35431e8a43003a 0x30420e835e81ab 0x36434880d50d2e 0x15842ad414f8c7a)) (q (w 0xfd403d81a101b6 0x1ee07e81c9039a 0x1a5a06dc5010531 0x11fc2e8863d0926) (w 0x354045814f064e 0x107439c414f844e 0x5e631280d90d22 0x11dc27384b700f5))))) (q (q (q (q (w 0x22c247862502f2 0x103406a86970182 0x1064346841d0d2a 0xa9406d80d90d22) (w 0x35434b80c1029e 0x1a3c0f8881e81b7 0xa9420c8b130276 0x35434b80c10eb6)) (q (w 0x36c00b80d90d22 0x18f4113820881b7 0x1ce454940db81b6 0x10742d886890d2a) (w 0x36c52182a501a2 0x103406c86910c4a 0x4ec26a81f881b7 0x8840948bf5029f))) (q (q (w 0x275c0c5877d1362 0x364348868b1486 0x5e606d80d50116 0x1a3a0d0c0db043d) (w 0x1d8429c850105de 0x22c58f81a1034e 0x36c06a86970182 0x53c11041a182f2)) (q (w 0x22c0d080171362 0x36c06c869101aa 0x1df42f6414f82f2 0x1a5406d80d50442) (w 0x4a406c86910832 0x30458c41f1829e 0x18240bc80d50d2e 0x1a4420c868d03e2)))) (q (q (q (w 0x1ea0f8c14f01b2 0x245c3048b1b0452 0x7c429685010d1e 0x1a34133863d0ea2) (w 0x18940a784190252 0x35434b808b091e 0x36c20680d90d22 0x1334045407b82f2)) (q (w 0x1c1203dc07b01b7 0x49c0d0414f88ee 0x62c17f41a180f6 0x5c406d81a1002e) (w 0x1a5c060817900f6 0x1ee06c869101aa 0x18f426685470d29 0x36434886250316))) (q (q (w 0x1fd206dc1710116 0x69c10e812d029e 0x64c0c782a50ec2 0x1a44045848f0c4a) (w 0x18244eb817101b2 0x4b40a7417981b6 0x5e40bb863c8343 0x18940b880db13ae)) (q (w 0x36e06a86970182 0x1a5c12880c102ed 0x22320bbc62501aa 0xc2c439868906ae) (w 0x163c3458657091a 0x364348817702e6 0x5de06d807b0116 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12416393279),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,11677450286),(14,1572993),(17,596756922740528242234702028969),(20,128106460790951),(28,105561304449086),(33,111611974123661),(36,864787345521631296),(41,70730646913613845442707628),(60,8892204438074592379026),(61,128107467423830),(62,15839289450),(68,74961887142613322904313953),(69,133055269748822),(74,72846193301955953345216706),(75,68916704763853643288092819),(80,128657021845651),(81,9298023790046486437952),(88,111059265134680),(89,3210012722792375926809),(91,9335174030109896605774),(92,136352395354240),(93,684599925757370391),(96,117656402239574),(106,139102583701590),(108,117659958911062),(109,117659959435350),(110,873790146729820294),(111,873792345753075846),(112,873796743799586950),(113,124804368777350),(114,9150548929847785488473),(115,873791246241448070),(116,873793445264703622),(117,873797843311214726),(124,107214464712872),(128,792729753027199111),(135,574474002033364376239985836209),(136,623996742093032377856932053195),(137,1035927981128999046),(138,1035927981531652230),(140,1720413),(143,9298276038911934242894),(152,869295341987176495),(160,1053937981860438154),(161,596757225156504630374375481510),(167,3800308532600855978026),(169,139104127369405),(173,6419962367698016714766),(179,74962256289190918019350625),(187,963870381587308591),(189,136905037275306),(190,1139543212648317103),(200,76473745654670719966511182),(203,8929278091650200658094),(205,8855504605810728960144),(208,6309250378058837655599),(213,1089999762885664792),(215,1089971177462849682),(216,1117024663345430617),(220,12885426239),(223,1139547061408858305),(224,626472924513770026206316077240),(233,873798944500670602),(234,12416639146),(235,114907086069848),(236,544971293200973879),(238,62569069326014808942002314),(240,430849077464688698886375981085),(249,1139547607875846319),(252,623996742093032377854448730280),(256,1080977169931051089),(257,869296444452053116),(264,9335169527058145902765),(265,14429921343),(267,1116994424628682904),(277,123617277192009961460531234),(279,990910129079115927),(280,864761503374049344),(291,9298244509318174343337),(292,614092012926716688527108096178),(297,72846193315468951720419522),(299,614075387945824867925214232623),(303,139104932995265),(306,1089982722469167243),(317,15772385419),(319,5050916749743495842771508758438082),(328,132506923581645),(329,118209782341771),(331,9335151511563211866289),(332,576527829693874223),(334,69823878752919379871146126),(335,1085481323139809415),(339,1035941177416278150),(340,8929278091647650201771),(341,626472622208523650349258932396),(344,7084369463005371957271),(346,3800466176182080118798),(348,1117024664621293736),(349,1135039055748030576),(350,1116998272919207993),(351,76473450448211047400054960),(352,4058747614811845681226),(354,13557530771),(355,576514084792033297),(359,14765629579),(362,316949526463956654769092149304),(364,1053955576194228362),(366,1720525),(369,9335174029561348718773),(373,1080969473349263407),(375,15772123309),(376,495439944778072134),(377,932356185352691847),(378,495439944778072078),(379,4169459600052776476686),(380,495439394686681102),(381,15772303567),(386,1089987120515678387),(390,76473450479740094625972418),(391,136355885252787),(397,576527829895225391),(398,42041744304103997614840076980222025899),(400,1058470169528361094),(402,626472924403067048163498541201),(403,1094492370080809017),(405,14430060691),(408,16980025522),(409,1035942827086372998),(417,1089988771796639890),(418,16443474133),(424,136354006221005),(430,846710818564661270),(432,1049409090042396728),(433,15772164269),(434,48384350765126),(435,396364601467912214),(436,48384350765078),(437,48384350666774),(438,47834259308566),(439,139104597278893),(440,1085497268072161425),(443,896316391606640786),(452,9335079434175682986131),(453,5132063721132004355723840632217738),(454,9187505488733100589209),(455,129204428857486),(456,1026942225639678146),(457,596756015529623169253990858921),(458,139102986346675),(459,1139539360531988618),(461,626472924403067048163364405442),(462,6973693518111499796614),(473,1026942224498704541),(475,9298240006267967611082),(478,623996740801408964641623384151),(479,133053122207883),(480,463918595744325646),(482,941318849084227671),(483,53332488683600),(484,70375254491224),(485,70375254491216),(486,70375254458448),(487,508960090112909329),(490,13282155690358707970088),(492,12953403549),(493,1859799),(494,16242262243),(496,15705358563),(497,130307833077937),(498,2535581007851665260734022372622370),(499,436897548205604886),(507,1049399193229639718),(509,4464634536726706446361),(510,121504625598552),(513,563003285641355293),(521,1139540462862213293),(529,128654807253130),(530,1135043453794582643),(531,74959009283906837427200087),(534,1022377595532795942),(535,36876480744838482845556778),(542,581900735574752482063663251626),(543,1139539913173713066),(547,1089988771796639886),(548,16980123818),(549,4464548950739855573017),(550,846778446986461247),(551,132506990485703),(555,139103993348301),(559,563012083009577022),(560,1080994218401956012),(561,1135037413930541228),(562,1135039063399170220),(574,16980263069),(584,37178786009237532424593446),(585,562985691710423069),(588,1139544862318362829),(590,1135043461780562040),(591,76473192040645786390839430),(594,1053963272909848714),(595,139104597278913),(602,101716571013289),(610,1116978479696125980),(611,1117027414004367540),(612,1135041812513849524),(613,136355885326525),(633,1135036313881649322),(635,128650310377568),(644,106115221553325),(647,128658297176175),(648,8486322025257252348046),(660,1080959577744744497),(663,945861485401178176),(665,9335151485717574328408),(667,61357486868970853215559722),(668,70376932360254),(670,138555110064257),(675,66524816007216),(679,4169243409676329164814),(680,76473708738656327737770163),(681,1053937981860438159),(682,9335169527061703000269),(683,9298028306845622304814),(684,14765154446),(686,132506990485680),(687,576529479498580030),(689,14942313105852063088706),(690,1035908187906162790),(691,15052993570294320398402),(692,1089951383434608754),(693,1116998270905163831),(694,1080944184179867760),(695,73147908166947557392638086),(696,1089975025887764626),(698,1135039060446134318),(699,1116972981198831736),(700,1053922586415644778),(701,2040035),(702,1859767),(709,508960089509019662),(710,8486466157489234174016),(713,1058471270650806470),(714,8486322008206566809616),(720,7895909108658951888924),(721,133056612311163),(737,121502545150015),(745,4722911454161839267857),(746,810742502202245148),(750,9298275991627162722397),(751,1089999768120156262),(752,13892903047),(753,133605092581515),(754,8486466149785069477952),(755,968379483135492160),(756,1026919683100868776),(757,1139544862318485724),(759,544999334170386488),(761,116009685147786),(762,436896998114123801),(763,9335137998015148130492),(764,1089971177395667090),(765,9335151511563212128460),(766,3800308533151081553942),(770,1085494517749383337),(774,1085468127255666827),(776,13892763783),(777,8412548562510410989710),(800,11745468558),(851,1035926881885814886),(857,76171477310752275358351477),(874,864786795631353905),(875,508960089509019718),(876,131956832059503),(877,1139547061408850093),(878,113813011112078),(879,131956831797359),(880,576496490189807633),(881,4058747620858488348719),(882,869298643609649198),(883,1117019161626460249),(884,1085485721589465289),(885,74962256181087484129321052),(886,129204361674891),(887,657604169670852686),(888,72542338402951824741023856),(889,436897547668676625),(890,576527830096863294),(891,544971292731129894),(892,134705946730703),(893,105559626580056),(895,68916778559838786648817806),(896,1139536062332600459),(897,129204361674894),(900,6309281903255759478822),(901,544997681681326127),(902,8929278091649797472394),(903,131957100691567),(904,517972787932512298),(905,8486466158039661658246),(906,1094481374092542086),(907,14429905038),(908,4464621033075656671270),(909,873801694084939910),(911,139104596893867),(912,1139543212648366288),(913,932341339932147846),(914,810743601982406702),(916,6715258910908740976686),(917,96768768458887),(918,864771402401169472),(919,70730056473670155645575320),(920,1134987379708313724),(921,864771402066083904),(922,80273610948704),(923,5132066196407620016681475903127746),(925,14765646029),(926,16980238541),(927,1139536064882999490),(928,74962293209726508034818248),(929,1116998273120706712),(930,78621524475950),(931,62128917250065),(932,15772303499),(933,129206576603334),(934,16980418780),(935,819735405792378934),(937,103915594293390),(938,1117010367546597430),(939,1116998272918749241),(940,13892968598),(942,8633945522390900760714),(943,138552156962972),(944,963869287847886934),(945,113811266068650),(946,563016481593065532),(947,761939),(948,1135006073687965820),(949,16980418748),(950,1135036314016211151),(951,16980123826),(952,113813011087535),(953,16308953258),(954,129204428857510),(955,11745280139),(956,105565331505215),(957,105565331505198),(958,1085473625686343855),(959,126457662529583),(960,1139544311153000629),(961,16913465473),(962,16644964481),(963,576522881220706321),(964,136351656714294),(965,1035945575462789254),(966,131956831969391),(967,1139544312226742453),(968,68915929865478614002499726),(969,927847083804196911),(970,7084333430913241235519),(972,927821796849270862),(973,136354877939814),(974,11812593803),(975,113811266068619),(976,9150670557827942449320),(977,4722911454162846187575),(978,76171182131329593450250374),(979,117112015798416),(980,132505715417264),(981,131957100232815),(982,1117010367009726510),(983,128650310320175),(984,12953428138),(985,129206173802669),(986,131955691233424),(987,4612231017210057261081),(988,31133049881313591041581081),(989,4722911482202070376473),(990,127007553347719),(991,801711106778710072),(992,12953444525),(993,851250702679785528),(994,819708464468508697),(995,8892357580805304344770),(996,8486466158035635101830),(997,12282085511),(998,76171219020309195453202601),(1000,1139539913509036205),(1002,783709904019308590),(1003,16980467917),(1004,12617965715),(1005,7084382987553988771984),(1006,1135039063265132719),(1007,195),(1008,9150454357005060964520),(1009,16711041110),(1010,14430060686),(1012,67624327675960),(1013,1053955572703813656),(1015,36876480744837932821069866),(1016,1053939631262097551),(1017,76171219020335036056862892),(1018,7651246166),(1019,1515701),(1020,9335110971469111836861),(1021,549501284328677423),(1022,1116999922856960055),(1023,9335106444226829901962),(1024,129207851638962),(1025,129207851696306),(1027,8053997654),(1028,7651115062),(1029,1085497268139204777),(1031,133053122166930),(1032,9150639008432972570679),(1033,4722911475605671706649),(1034,4464621029226963206169),(1035,96218677321870),(1036,9298244509318241452202),(1037,8966067986008321900678),(1038,4612194984015663169596),(1040,38690238463192243689455676),(1041,106115221528747),(1042,4464630041924447559750),(1044,576514084523606095),(1045,936862532081139847),(1046,12953460906),(1047,139104060408001),(1048,4464503913093844484121),(1049,114363102445713),(1050,873796194043773062),(1051,33249260347934903093248014),(1052,73148646153821141134328012),(1053,1802323),(1054,436896997308817433),(1055,133606434857099),(1056,129206509420686),(1057,1040445325121503367),(1058,129207784038539),(1059,4612231007312841777177),(1060,14161363091),(1061,1139543212648317098),(1062,463901001410535438),(1063,16242229475),(1066,864787346192793750),(1067,8892393606303452627088),(1068,3800308533151081578543),(1069,4722911454162846146608),(1070,34156212967058508525740046),(1071,15906603213),(1072,563013182722416702),(1073,9335147001364501561538),(1074,6530642833789474390030),(1075,45943645689801399129653270),(1076,1103514963975757970),(1077,1085473625686335657),(1078,36573806464478319221088278),(1079,7711671378447263039640),(1080,576529478290440221),(1081,8892357580805304238225),(1082,544997684231815238),(1083,139104932823221),(1084,13892763787),(1085,58639654565881044645634186),(1086,1053955574717079606),(1088,16175112400),(1090,9334926300240594157702),(1091,68725986951197),(1092,139104597409985),(1093,12282314903),(1095,12617703571),(1096,4612235521360111566877),(1097,544999334170386520),(1098,134706416558269),(1099,129204898619539),(1100,139104530301141),(1101,12953469085),(1102,1139543212648366256),(1104,138554237534413),(1105,544971293200973849),(1107,9039449585003134386201),(1108,824254399454986286),(1109,16980287676),(1111,12282314894),(1112,11745280135),(1113,15772385487),(1114,129207784562863),(1116,101167352111251),(1118,576523981604872254),(1120,4381495706021261461097490666356870),(1121,125358352974024),(1122,9298248979925070422062),(1123,76473745632148872733720770),(1124,1085496718383251629),(1125,1139543212648267957),(1126,9335169527061367455956),(1127,139104463011997),(1128,16308994231),(1129,1067466375008968842),(1130,9335169526511544508630),(1132,12617900171),(1133,1089988767366897803),(1135,129207180632271),(1136,563003285641371677),(1137,9298244509318174482601),(1138,4612122915424226746393),(1139,576523981403512894),(1141,1135039063265132751),(1142,16443154610),(1143,15772041391),(1144,1117024661265055833),(1145,833200019615399974),(1146,16309108883),(1147,132506722083019),(1148,16308846739),(1149,15772278877),(1150,544997683828563985),(1152,576514084456497177),(1153,15772041355),(1154,680124364347875382),(1155,576522879072960559),(1156,12685058218),(1157,1482922),(1158,74960116241692341310070841),(1159,42041582025018313941535885780818411656),(1160,1085473624813813926),(1161,139104060407965),(1162,132502896590993),(1163,15772123311),(1164,8892380109248801398926),(1165,1085463729074946190),(1166,10268860558),(1167,932356186829086859),(1168,8486322025257252274310),(1169,1049465170840576134),(1170,896312544523829383),(1171,1777877),(1172,1085463728604979342),(1173,114363102445743),(1174,3800421136337515962385),(1175,576514084523597841),(1176,133603280724138),(1178,16308994195),(1179,15502876726),(1181,139102986313901),(1182,1049465169229701254),(1183,1040428282691272873),(1184,1139543210836074669),(1185,9335092958169510043847),(1186,14765711507),(1187,1139536064144801986),(1188,133055269953675),(1189,1103514961828012178),(1190,1049399193229869094),(1191,873796744135172234),(1192,4464634536725028732953),(1194,14429610126),(1195,4722659250934311739417),(1196,9298023808193931870364),(1197,8670987628776334114950),(1198,8892357570357997478059),(1199,968356942811578464),(1200,873796744135131270),(1201,1026934528051527822),(1202,508942495712141337),(1203,7158124910807975280774),(1204,13893132463),(1205,8892127876879786115216),(1206,1089977224910946450),(1207,118207634554904),(1209,129207784562858),(1210,563016481593212990),(1211,76473487377709849090875538),(1212,132504104665261),(1214,4868253717376874633415327058616358),(1215,1135039063265132714),(1217,4169459592354651783182),(1218,9335079428127026675880),(1219,14161174670),(1220,16980197533),(1221,100615448510550),(1222,133055269912722),(1223,963870386017198219),(1224,6604479370572142665775),(1225,1035927976296177703),(1226,4722659250934311673873),(1227,1049465171377447046),(1228,1121528814205796553),(1229,129207784546474),(1230,8486335539904828006570),(1231,62128917250127),(1232,132506923581613),(1233,594280739692173395134704599054),(1234,8929021365024385925136),(1235,1089970077414260850),(1236,8412584591307564245127),(1237,8412526042313250930856),(1238,873791795997261958),(1240,12617900205),(1241,128656954998922),(1242,9335169527061367193780),(1243,11946811531),(1244,864790096045736000),(1245,14429864111),(1246,11745304711),(1247,1053955574516048010),(1248,9298244509318241452204),(1249,1053957773270892682),(1250,16979959978),(1251,14429839495),(1252,14429839531),(1253,1080963977804906559),(1254,7084360467906450227263),(1255,1089974476131958930),(1256,7600842267176534622342),(1257,62266837853094002279137414),(1258,1089974476333301906),(1259,963870387493060671),(1260,100067235856447),(1262,510089329938044392780948045871),(1263,436899747228803097),(1264,819750799357239312),(1265,9335151511563211866284),(1266,76473561182700541968744619),(1267,76473487139010271941820530),(1268,1053955572636999818),(1270,7084369478404239851583),(1271,129207784521903),(1272,1058442129834098823),(1273,3579064714900315496473),(1274,436896997308571670),(1275,1139542662825058485),(1276,76171219011297048329027750),(1277,1040445325188653191),(1278,96768768532615),(1279,9335115476166841483452),(1280,1085496717980590253),(1281,1135035758622498832),(1283,16979935389),(1284,139101174431920),(1285,1121528814205984944),(1286,139104932954293),(1288,436884902144081976),(1289,130307900194987),(1290,1139544862318485692),(1295,129206576603278),(1296,9150404799260976144438),(1298,136349643120727),(1299,84122774093878),(1300,136353804386393),(1301,7896134288640320413774),(1302,594280738807008908822534692914),(1303,1053959970750283865),(1304,1089954680358510679),(1305,96768768655499),(1306,128104850071694),(1307,64986920929199874894807174),(1308,9298280541963685331113),(1309,1089999765570019392),(1310,3800466176732373311510),(1311,6457112607209724887118),(1312,873801693548175494),(1314,918845935957803149),(1315,1121528814205788361),(1317,68727060914238),(1318,16980533461),(1319,963870386017124491),(1320,62126769504303),(1321,66526963761232),(1322,1080994218401956011),(1323,15235178663),(1325,1058471270650757262),(1326,74960522106096258035064984),(1327,9298086833846011830353),(1328,76169927396920719559073873),(1329,8634112134683976319087),(1330,14765645963),(1332,16175112368),(1333,9298194954321929101383),(1334,6789226075724599992467),(1336,1085468127255675049),(1337,576522881220673615),(1338,1067478468093370536),(1339,133055269912715),(1340,132505044328583),(1341,7158160955548516860042),(1342,927820695659610193),(1343,936862533691826311),(1344,9298240006267967209642),(1345,9150675058121249792105),(1347,8412584591307564245134),(1348,1116991675178483832),(1349,8671005660219421343883),(1350,1026934527514230923),(1354,62871780364736984255660168),(1355,8412584596255299461288),(1356,1080969475363045439),(1358,103366509650090),(1360,139104395952301),(1361,9335169527061702738093),(1362,1089988770185797766),(1363,124806650757288),(1364,1026921332368310440),(1365,1135041812513841332),(1366,8929151952371149840465),(1367,873801694085243014),(1368,869298094524981417),(1369,1121502422705234089),(1370,563012082338488349),(1372,1049405239536902200),(1373,14429946031),(1374,1099011915513217171),(1375,626472622208523650349258932401),(1376,9298240006267967250602),(1377,873796743531151494),(1378,1058472918978519209),(1379,8671005660219488985288),(1380,499755),(1381,37783433413509929845137437),(1382,100615448510488),(1383,74960116115567355575648304),(1384,1053941280395296874),(1385,1026919682631098536),(1386,927840490828922958),(1387,792729753094529159),(1388,8486430115490425069607),(1389,128658296397871),(1390,1089938736970170456),(1391,8929151952371149299727),(1392,66526963794000),(1393,98967590600800),(1394,623984044792762612013450477615),(1395,806210858115325990),(1396,36573806464468972835561497),(1398,100067236323391),(1399,128656685785135),(1400,1139543762806513837),(1403,15772123275),(1404,932341891634380939),(1406,4722659247085148381201),(1409,623997044324487282614945054891),(1412,1035927981732978822),(1414,1085495067035623600),(1415,1085473625216540847),(1416,9335137998015349260457),(1417,8597218666330316988586),(1418,8486322025255373201542),(1419,1139547611231649980),(1422,8892326058356624605360),(1425,14430101639),(1426,1139543212648169648),(1429,1089999766509469807),(1430,851280396406726710),(1431,76171219020335033976479915),(1432,544971292731105297),(1433,1135012671294685340),(1434,932341891634348167),(1435,76171514199734624328179881),(1436,932341341543014539),(1437,138554707361915),(1438,3800470679781707800623),(1439,9298217464626907807900),(1440,932341341542989959),(1441,932341341543014535),(1442,131957100494959),(1443,128651250065504),(1444,1135007169910759478),(1445,16913399937),(1446,553978492321456153),(1448,864786796167815192),(1449,75263602025642968384438417),(1450,139100905865312),(1451,8892357563211104788625),(1452,6309430548432681295910),(1453,599233708111367034672929685676),(1454,1089999766509543502),(1455,1116998823144915064),(1456,131955220668463),(1457,9150404794861318774800),(1458,614073270923579871696358178863),(1459,1094500066394497192),(1460,130305953980587),(1461,1080992567254704207),(1462,7600923328665922953231),(1463,968380584526274698),(1464,105564793995327),(1465,1053955575388168256),(1467,6309281904905026920462),(1468,1035941176878686272),(1469,44131105699797614385815567),(1470,1103507265045233832),(1471,1135039063197180016),(1472,16308994229),(1474,9150512902143969075257),(1475,106115221594288),(1476,576496490458251311),(1477,1080962878159519856),(1478,128656685785184),(1479,1026919682966642856),(1480,1089977225380692082),(1481,1089999767046414422),(1482,1139543212648112304),(1483,8929151952371149709393),(1484,8633945489401927565418),(1485,1139535513248047272),(1486,1053939631262097546),(1487,139103993077935),(1488,1080963428250927248),(1489,8855473044873370263623),(1490,9150512885652569923662),(1491,74961001559291693955293276),(1492,9298275989428407902297),(1493,9298086840441269624910),(1494,9298122867041077305433),(1495,8486186877131357364311),(1497,136353267327054),(1498,12281905238),(1499,76171477310785256680177726),(1500,1116991675178483841),(1501,129207784521867),(1502,9150670534185087017089),(1503,544999333096521784),(1504,9297969755651815989363),(1505,8966171568799952748678),(1506,4169428079254035374094),(1507,1026924081415815336),(1508,1085463728806281351),(1509,133055269429387),(1510,8855401009271242760281),(1511,2914864813214439653390),(1512,76171182140359338062487722),(1513,4058531420036948869134),(1514,138552290582606),(1515,873798945037435014),(1516,873798944500596874),(1517,6309142291667310993422),(1518,873794546454118534),(1519,8855473083357954695207),(1521,1117021364273741935),(1522,1135035762783256687),(1523,1089977221353717857),(1524,396364600662482969),(1525,4058747614811778531342),(1526,914291202865094670),(1527,8486322025807343861928),(1528,3800425643785434095641),(1529,644071377401937999),(1530,75264044855604722401665196),(1532,1089933789570498639),(1533,8929007820690332065848),(1534,114907555831900),(1535,114907555831896),(1536,599225244007009944127626666026),(1537,576527830096527407),(1539,1089955232597753970),(1540,576527830096666686),(1541,73147612721771263569043518),(1542,65289927305010855409795206),(1543,1089933789570408527),(1544,4722929494949835956253),(1545,67077793128495),(1546,129207180583113),(1548,614087779804550414239657631808),(1549,1026919682832187531),(1552,9187505471138766872729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a0bcc8f30a11 0x7242e881e5046e 0x3f418583cb075e 0x1a2424680c104a2) (w 0x1a5c0cf81770c7a 0x1ec06c869101aa 0x1efa0bbc62501b6 0x30406485b103ce)) (q (w 0x189412880d50d2e 0x174419384928393 0x1a5c045863d0392 0x726312825101aa) (w 0xf2c1d7889b0ba1 0x3040e4848d0616 0x36434880d50d2e 0x5dc34480db00f6))) (q (q (w 0x30424787f48183 0x2cbc40c40c18116 0x1c54254884482ef 0x5a40b5802111de) (w 0x35403d81770276 0x36434886570116 0x1ee060860901b6 0x22e11f823b1355)) (q (w 0x6ba060c44d04cd 0xf2206ac33f067a 0xe9431384cf0f12 0x944b040d9926e) (w 0x215a06dc70311de 0x1e2429941c9886a 0x189c1bf84cd0946 0x8e410f8b6f00f6)))) (q (q (q (w 0x7c651385a70c42 0x3cc3978b0f052d 0x36c2288ba08413 0x252c504851d0412) (w 0x7c45b789d5035e 0x87c04184490c42 0x1f944c741f18472 0x31422481f1007e)) (q (w 0x21c2062c0d101a6 0x31431a81f18a7e 0x189c3e280cd0b8e 0x18d2062c0d10b4e) (w 0x14fc3c4862f04be 0x1f141e487470413 0x29c1df874e8453 0x1442152c4d70156))) (q (q (w 0xb2e09c83bf09aa 0x924173c4cb073d 0x14da193c4cd05ff 0x4b4315871308de) (w 0xc9c3188503044a 0x29044b0874f010a 0xb2c06d862d054a 0xc9e310875900ce)) (q (w 0x21419380d9073d 0x19c3ac82cb0e9e 0x121451a819c81b3 0x13541ee840a864f) (w 0x18c428187ee86af 0x2d9a1afc62b08de 0x18a40c380d7165a 0x18bc40a862687a7))))) (q (q (q (q (w 0x133431982bd07a6 0xc9c1ab862b06be 0x188406d80c50c5a 0xc2416185a70eb2) (w 0x514096806700ea 0x9c4fe8a7f1682 0xc3ac85e10132 0x121451a82b8864f)) (q (w 0x5ba1afc4cf0816 0xf4e03389210812 0x265a06cc32701b1 0xfc3f2432787fe) (w 0xfd652b816887e7 0x8221ffc3411365 0x111a104c01d0a92 0x11c1d183a10692))) (q (q (w 0x123c17883c10586 0xc4c14a847506b2 0x18ac2d380cf0b0e 0x36431189370f8a) (w 0x114446643498c4e 0x36449786228813 0xd261a486270412 0xefc06d89e90e19)) (q (w 0x161c02a8431818e 0x123c06c86210692 0x184218434986b2 0x1ec05580c68863) (w 0x2512219c0610692 0x31c39483cb074a 0x10cc1df82a50e9e 0x554247834900f6)))) (q (q (q (w 0xfda152c6270412 0x6340b6848d01f6 0xc4c18885870c5e 0x189c0aa830b0e52) (w 0x1354315829508ea 0x202406c86230c62 0x8241e640d9854a 0x135c26687550c4e)) (q (w 0x36606c82a50c62 0x1bc2104cba104cd 0x42407f8b8b037a 0x137c2b780c6854b) (w 0x19ac15281470ee6 0x19ac55742a58212 0x14f2152c2a50212 0x5ba0fdc01d03f6))) (q (q (w 0x5345c5434991b6 0xfde0de8169096a 0x7ee00e823903f5 0x6f40fb82351715) (w 0x6f4269821883ef 0x22434f41f783ee 0x1b2426e80c700c2 0x14ac00081f703fe)) (q (w 0x866030816e83ef 0x78c0d4821b0ada 0x7de3bb82a503ee 0x15b2219ca9d03c5) (w 0x11663bb81a91162 0x2e20fbc1f7043e 0xfdc219445b89a6 0xfde152845903c6)))))) (q (q (q (q (q (w 0x136436381fb1179 0x1afc15281e303ee 0x13741fb813b0e1e 0x27dc15541fb88b2) (w 0x4bc38781fb176e 0x78c26983f70276 0x13640fb845909ba 0x26dc2b641f7854a)) (q (w 0x7ee0fb80a50152 0x76c0b7805b10f5 0x76e0fb866b03f6 0x7dc335813903a5) (w 0x1c2c36641db83b6 0x17e20fbc6310c96 0x87a0fdc903027e 0x133425184a105ce))) (q (q (w 0x54428c8462854b 0xb645a180e085cf 0xfdc01e881687ef 0x10ce27a826687ef) (w 0x1166076845d0f41 0x24fa150c2a10815 0xe045f44463830e 0x646186819088ff)) (q (w 0xf2213fc45304fd 0x133c366445386fa 0x1cfc37c85ea8927 0x26ca24dc31f0f8e) (w 0x269a250c00b0142 0x267a25bc18f0326 0xb405e44bb86fa 0x2c940938720805b)))) (q (q (q (w 0x21404080bc8987 0xe3410784d10686 0xce14182810066 0x289a265c2951079) (w 0x4c44a5450d83d2 0x46c38145119112 0x18c208dc13b02d6 0xdec27e453395ce)) (q (w 0x11445d081ae8a6f 0x87a098c5110262 0x149412e453b8486 0xe4458e453d8a62) (w 0x156e0c085e88a83 0x15860d18a7102d2 0x298c237845100f9 0x14e22b7c5650f1a))) (q (q (w 0xdfc2bf45838dbe 0xf243b383688b1f 0x170427f85bc8b63 0xb861708a448b9b) (w 0x1de03b81490281 0x14e40a4c24f0371 0x2f3434f45d1803a 0x192c3fd86168bdb)) (q (w 0x5d432745f98d8e 0x29f434f46258d96 0x8b42c046578402 0x19ae09d843a8cbf) (w 0x1b4e5d9825f17a9 0x1bc608e87f715a5 0x261c06883770eb1 0x6e43b881c70746))))) (q (q (q (q (w 0x5da1bbc067049a 0x29043da8a97146a 0x24ac16d839f0776 0x5de4b4806701b6) (w 0x19c4b482d312cd 0x1bf61dd839e8df3 0x87c5b38447063a 0xb6c0c581830f6a)) (q (w 0x29fc4fe80db02de 0x1be400180ab0bc2 0x334069806712d2 0x1e7c4fe8a3e85b7) (w 0xcb2382c06702da 0xb6c53f82850512 0x1c140c582630df2 0x40c3c542db81a6))) (q (q (w 0xa0c1458a9702ee 0x5b4164839f0776 0x21444782630472 0xb6c002800b014e) (w 0x6e406680d300ce 0xddc03380c7049a 0xb265d583ca82ef 0x5fc1318ad505c6)) (q (w 0x7cc0dc42db8306 0x14ac16d82c9049a 0x19e40698201019a 0x25fa164c24d0372) (w 0x4ec48b82390af6 0xb2612681b90592 0x1f0456a8233122d 0x2e941e642db958a)))) (q (q (q (w 0x34c29582010592 0x9340dc80d10cf2 0x8e443886868403 0x234c05842c98a56) (w 0xb241108ab90912 0x14ac3428ba503da 0x16bc33c80cd0b9e 0x6e40c5879d01a2)) (q (w 0x2fd2164c201049a 0x28e454b877d1362 0x62c33d82c904be 0xb26100824d0372) (w 0x1e9c17280870df9 0x1234244879911de 0x5ac58982390042 0x4ec16d891702d2))) (q (q (w 0x8040c5879d0592 0x71c0bb80d3019a 0x18620bbc24d0372 0x1b94246841d108e) (w 0x2bb42d2852b17fa 0x9340dc81c704a2 0x3342e280c1075e 0x6e412881c70c16)) (q (w 0x21c42e240c1849a 0x9340dc860b019a 0x2542100c52b04a2 0x134430c81ed118a) (w 0x71c57685a509ae 0x80430d42c984a2 0xb2403d837f04a2 0x71c3058aed0b4a))))))) (q (q (q (q (q (q (w 0x7b44a8420184a2 0x97c50a86190962 0x2bb42d282010472 0x9340dc81c70c16) (w 0x23ec3c3420184a2 0x161429582010c2a 0x9340dc860b01a6 0x69c392420184a2)) (q (w 0x63c1318193043e 0x171457681e08593 0x6e40e3860b019a 0x786128861b049a) (w 0x98c0c784d100a5 0x186c0608201099e 0x9440f086190aea 0x944303824d0372))) (q (q (w 0x275c268861880a7 0x2bb42d2837f070e 0x1d1c30a40c18c16 0x2afa16dc25f03c3) (w 0xcb611c822112ba 0xcb410f83fd0729 0x1614307852b05b6 0x99c060860b01a6)) (q (w 0x78216dc2390426 0x84c13382db0592 0x8e430580d30b0a 0x229c14b41e18182) (w 0x2822164c2390592 0x16940f682c9089a 0x6e411c860b15da 0xb260e38251049a)))) (q (q (q (w 0xb2430c85c3162d 0x80406082390c16 0x9440e3824d0372 0xaa422688228183) (w 0x8e40f080c10442 0x5dc303820100a6 0x71c12682510372 0x306295845a80a7)) (q (w 0x31c38b80a91549 0x786247894882ef 0x8062ff88a9015a 0x17fc10084d90c2d) (w 0x186426e80888403 0x31c0318b7109a6 0x3042ff852b0402 0x80602985ff0c0e))) (q (q (w 0x522164c0d10291 0x2e7411040c18182 0xcb6130844c85b7 0x272c12f84030c69) (w 0x1f140a485c7079e 0x161c16485a70c4e 0xdde0a480cd01a6 0x34c2c388fb0451)) (q (w 0x52431382c90b4e 0x14c10080c10c46 0x89c41086348453 0x88422481190c62) (w 0x8a43ae80a11786 0xcb431085310a56 0x5241bb86330016 0x8a602982010182))))) (q (q (q (q (w 0x8a43a780c510f1 0x80406086230292 0x314063422980a6 0x524311822900c6) (w 0x30610080c100a6 0x14e060805301b1 0x29ec05484dd0f91 0x1d64056806712d2)) (q (w 0x1d12062c0c100a6 0x137426986850112 0x55429580c700c2 0x80602980c1018a) (w 0x2943cc81391115 0x30402982010152 0x6ec10f4053818a 0x278c0b68a870183))) (q (q (w 0x31611c87c10276 0x80613982750611 0x116a114c4b9052d 0x116a164c4d30f0a) (w 0x1dac5e3432d8f06 0xcb411c8af110d6 0xb2626c84d30592 0x17ea196c03f0161)) (q (w 0xdde59d873d068a 0x23b21e7c065053d 0xd14201c4c7061e 0xd141aa8402868b) (w 0x100e0c389a6868b 0x225428989b10aba 0x20e2226c66d0e7e 0xbb422683a111ee)))) (q (q (q (w 0x13b425f84c1016e 0xd14268825f09de 0x54a1a2cb3b0b46 0x47425a8a3311a6) (w 0xe7c41c83470382 0x126428d851f09a2 0x54e20e8187091a 0xbb43e38927016d)) (q (w 0x61c20e848d02a6 0x19b443b836f134e 0x117420141c184be 0x2ff420d8999091a) (w 0x168c39f83a50a4a 0x113659d86a10cda 0x81c14a883d0355 0x2dc27e87e30bbe))) (q (q (w 0x1304350825f099e 0x1cfc20d84d30c62 0x81e3368b3b0b46 0x1b04103837b15b9) (w 0x702103c44d074a 0xd1459d82070b46 0x5b417e83a08383 0x61c30280230206)) (q (w 0x1136032870c840f 0x15a416c80651791 0x138224cc3bf0742 0xf7424c8945040e) (w 0xb64033816c840f 0xe84103860d01fe 0x269c0c381c10aaa 0x2cec1a2851f0482)))))) (q (q (q (q (q (w 0x8f41a2851e840f 0xafa103cb3b040e 0x19b411e82410806 0xb6416289ce868b) (w 0x107c09c848d0f8e 0xed44d38221030e 0x2a8c1d8866d0e7e 0x7042d18207068a)) (q (w 0x272421844039676 0x4e4162856905e6 0x168c10383450442 0x382218c66d1676) (w 0xb6410f81a5079e 0xed411081390862 0x81c1a2866d0e7e 0xd162018b3b0b46))) (q (q (w 0x5c40c5885b1475 0x14c42928631068a 0x20221a2c1c10d9a 0x1a841a281c708a6) (w 0x7043668207074a 0xc38641c18a4a 0xd344a34207800a 0x107c1468927017a)) (q (w 0x7f4015809f0256 0x14941b0402b8cda 0x12345ff86a0868b 0xac0d581ef068a) (w 0xaa44f382070e7a 0x2e426f84591476 0x2cec2d1852509ba 0x279a015c4e30382)))) (q (q (q (w 0x137c22c81050552 0x2cec27184dd0056 0xdf4350402b8382 0x1b340e3802b1012) (w 0x224350402b89a6 0x134c366802b09ba 0xe540d7402b8a4a 0x41601f83970173)) (q (w 0xe7c1d080a1101e 0xe840508104840f 0x7040158221073e 0x1e8c51d41059676) (w 0x149408282270472 0xac31885311676 0x154c1f941058d9a 0x2a8c11082a90282))) (q (q (w 0x168c59d8105057e 0xaa2082c1c10cda 0x13442ae822108ba 0x19b4103873f057e) (w 0x168c0e0802b020a 0x1cf41c6402b9676 0x97c2d18b5d016e 0x2f406b41059676)) (q (w 0x7544458195024a 0xaa4467892713ce 0x137c22d8197069a 0x1494103839f1276) (w 0x4960e0802b1676 0x65c0018a791365 0x149426e84df0112 0xb6401f880e840f))))) (q (q (q (q (w 0x250c08743458942 0x105c1d18345063e 0x43e1ee84e1032e 0x88404b82571475) (w 0xe645ce85690892 0x29e4374829b05a6 0x5c1da810f0a4a 0x1a8436682070a62)) (q (w 0x168c092873f0762 0xac0b88b3b0cda 0x1fc43f242578382 0x95c2508345101e) (w 0xac3668207021e 0x168c39f83b50382 0x49435083b10cda 0xb9c16d42079676))) (q (q (w 0xe8c1a2839b1292 0x81c26984d1032e 0xac09283b50762 0x70433685a31676) (w 0x29544e284608057 0x18c26f870c824b 0x1400180a9018e 0x50407981ae8383)) (q (w 0x81e0028003072e 0x9423e80c510dd 0x111c3868c0714fe 0x81c03089c9018e) (w 0x2cec14181c1101e 0x14001802b0b46 0x21a43e18522818b 0x142988525128e)))) (q (q (q (w 0x1cfc4178a3b03d2 0x19b459d85a3018a 0xac39b81250d9a 0x2cec2d180c50e7e) (w 0xe7a0e0c6310cda 0x140e082870686 0x2cec2d180c50e7e 0x81c40741c18cda)) (q (w 0x95e59d8207800a 0x70400289c9101d 0xc38684df04ae 0x2cec39e81c1800a) (w 0xa341bb81c084af 0x2cec062873f04ae 0x316015866d0b46 0x31429284dd02cd))) (q (q (w 0x70626986a10056 0x147412bc241134d 0x88216dc4ed0842 0x14c427e88950342) (w 0xe342de41a182ea 0x29440f281e70342 0x251c2ef812505b6 0x133c0d2873d073e)) (q (w 0x168c1cb84a10142 0x55401586c70cda 0x15a459d81c10c62 0xb3c39b41a1818a) (w 0x4d411142db8e7e 0x99453b42238482 0x7042308a0d09a2 0xac0d082db0502)))))))) (q (q (q (q (q (q (q (w 0xb6e59d85a30cda 0xb6c07981af0445 0x70459d81a10016 0x1b1c12a81c103ee) (w 0x13c410841a18056 0x2e740d285090e3e 0x11240aa85690282 0x6843258239043e)) (q (w 0x1a820e0c0c51676 0xe844f185130a22 0x704005803f026a 0x192c11c8449043e) (w 0xac59d85250342 0x1b1c1d28bf88343 0xb3c1fb83a08383 0x89459c8b5d0382))) (q (q (w 0x2c1df81390e02 0xac33685a31676 0x70629881a1002e 0x133c2ef8c0f0581) (w 0xac363852d16ba 0x25145c983a10586 0x21c198833b098e 0x2cec0e08569073e)) (q (w 0x17d40d541f7818a 0x1cf414680330d42 0x131c269863103ee 0xcec197866d0b46) (w 0xcc44d389451726 0xe7c043821f0482 0x2cec06281c10ad2 0x17ec42f851a83ef)))) (q (q (q (w 0x7de0158b3b03ee 0x1e1c51880cf0b35 0x1b1c360852515ba 0x2e4c35083a50056) (w 0x2a0c409422383ee 0x201c40481ab0ad6 0x26cc14d80970fc6 0x88c1ac833f09b6)) (q (w 0x7dc1da873f0d42 0x19b42d18b3b0a4a 0x7042b4802b0d8e 0xc7410f4097818a) (w 0x25c062c2390892 0x2cec29881a1002e 0x1ffa015c02b0b46 0x228c0d540978016))) (q (q (w 0x89c298809f0343 0x1b0c59d82391476 0x6ae015850309a6 0x137c0d586110e19) (w 0x2b4404b866701ce 0x8f401585030482 0x236c45741ab9676 0x90426f82a90356)) (q (w 0x251a04bcb3b012e 0x29b20d5c283066a 0x77438641c18352 0x39c04f81e30436) (w 0x27e07f81fd0382 0x70404f81390691 0x25c07f866703fa 0xac281824115a2))))) (q (q (q (q (w 0x68426f8b3b047a 0x8e451d82270a62 0x140c26986c31676 0x89c5a640978056) (w 0x18b459d82391476 0x27e0158503012e 0xe840508265093d 0x1b0a0d0c207073e)) (q (w 0x28ec113853103b2 0x25c3168b3b0472 0x2a520e0c02b0a06 0x6140178949008a) (w 0xc2c2cb867f0e76 0xf343a38a73074a 0x2b4429286bf0792 0x1344121823d0482))) (q (q (w 0xac281809f0b72 0x54a017c1c11676 0xafc24482ed0a2a 0xbc20e8187020a) (w 0x90456886670b46 0x140c04f85b9047a 0xbe59d81c10056 0x203a022c8950341)) (q (w 0x134417682a90942 0x70404b8667020a 0x16e40178b3b0482 0x4160158503013e) (w 0x5c08289070d7d 0x89c2988525005e 0x140c59d82391476 0xac281869d0056)))) (q (q (q (w 0x41629287a2805f 0xde20a9c41d0919 0x26407341c18732 0x177a0eec0c7123a) (w 0x2e4c5ae84cf0782 0x2e4c189837d0d86 0x26cc2cb833f0d3a 0x19c02a857916ba)) (q (w 0xefc0ee804700c2 0x8f41208ad10cce 0x27c2dc80971676 0x776017802b0a06) (w 0x25c31682270209 0x140c11c8a3b0a62 0x682082cb3b0056 0x8f404b81dd0e7e))) (q (q (w 0x168c01585030cce 0x11427e41a19676 0x1b0c10781a10842 0x77404b8667020a) (w 0x27c2dc802f06f6 0x140c11e824115a2 0x1f2a017cb3b0056 0xbc10f404580c2)) (q (w 0x137c2268bc8812f 0x29d40a581410556 0xc0d485a30442 0x2cec01781a3136a) (w 0x2a9204fc4d3012e 0xbc04f810589be 0x1c3455d8206813f 0xc59d809f005e)))))) (q (q (q (q (q (w 0x4944bb41a1800a 0x18c14f81dd843e 0xbc04f80050342 0x199c2d1873f076a) (w 0x68601585031676 0x15e40fbc88f018d 0xac281802f1292 0x1bfc0e042078342)) (q (w 0x1cfc455829b0dba 0xb4c4478578841f 0xbc103820f0dba 0x199c59d85a30e7e) (w 0x81e0d0802b0a06 0x2542cb854f0d7d 0x168c29882d3009e 0x2cec01788ab0cce))) (q (q (w 0x18b407e8207008e 0x13e0158503013e 0x13c268838b0441 0x14c400b84db0bbe) (w 0x1cfc14d802f1156 0x140c3338b3b0b46 0x13e10380670056 0x52c2ae89830d7d)) (q (w 0x8840968b9d0282 0x168c39f802f0a5a 0x5c0238b3b0cce 0x81c027894900ce) (w 0x13e298802b0a06 0xefc10f89bf0af1 0x68402784a1012b 0xac281802f013e)))) (q (q (q (w 0x136c4c885de840f 0x15e41da834514ee 0x5c10380971676 0xbc0d0804f012a) (w 0x140c04f862d0a62 0x134436140978056 0xd1453b8097041f 0x13c04a82070af2)) (q (w 0x140c59d83b50342 0x13e04f802f0056 0xe7c10f80870171 0x27c0178b3b009e) (w 0x87c182839e809f 0x2cec25380c1012b 0x13c323809f005e 0x177a04bc02b0a06))) (q (q (w 0x43c00b84db029e 0x7740b88b0f04be 0x1fdc09681a51412 0xbc2988449043e) (w 0x13c323809f0c5a 0x199c2d1873f076a 0x140c59d80970762 0x25741c940b98056)) (q (w 0x5e2087c12514ea 0x5c0a08b9d01fa 0x291c26780c50bbe 0xb1416c810f136a) (w 0x87c0cf81af0016 0x1cfc1da862d0a62 0x2cec04b83b10cce 0x2e42d1809f0442))))) (q (q (q (q (w 0x140c0278647005e 0xbe26c802b8056 0x2efa027c3ed14e9 0x1404568409786fa) (w 0x27e0aa85570306 0x2e62bc85010e61 0x72062c2ed16d5 0x97c05b410f97ce)) (q (w 0x496369801c816f 0x241a0bcc3b50aa9 0x9440a741a18a96 0x776004856e829f) (w 0x14a103c46b05ed 0x11a438c42238de6 0x2262a2808884cb 0x27a214dc54b1821))) (q (q (w 0x2c1ff429f8016 0xb3e53485408583 0x1d020d5c28b0355 0x1b644d142db9102) (w 0xbde3b589fe85cf 0x14a19aca3d00a5 0x115c450434590da 0xd8623b88368693)) (q (w 0x1e421bbc01d1831 0x97c0c840f981f2 0xce07880328323 0x8a127c24f16c9) (w 0x2c0fd4023830e 0xb562a682d483f7 0x8421c5c1b912f9 0x4ec18e42118482)))) (q (q (q (w 0x95400e825a863b 0x77600781dc84ab 0x1bd2044c4e30111 0x9441b043938a86) (w 0xce13e803286c3 0xe21cdc05b1835 0x11e41c540398372 0xed609d84f28717)) (q (w 0x18b2108c0f30421 0x2eb44cf43cf9692 0xfde15284ae87e7 0x108a1ffc0650201) (w 0x89401589c90bc6 0x17044ab864e8807 0x4e44de80b8882f 0x10c6266802a883f))) (q (q (w 0x191a223cb470d49 0x15ac20b850104b2 0xaa20bc5310a4a 0x100c3ef821f05fe) (w 0x140436842ff8862 0xcb4211444d8d86 0x11341be82250a4a 0xbc201807b0862)) (q (w 0x27c395432d888e 0x2e420b80610466 0xd041968139083e 0x89c0a3843105fe) (w 0xac1e7821f044a 0x28a41b4409f805e 0xcbc17fc3590173 0xd6401582a50492))))))) (q (q (q (q (q (q (w 0x13340638009011e 0xbc1ac80af0056 0x145c1cf432d818e 0xcb400980850492) (w 0xac2668359018e 0x26ca124c09f043e 0x19c03087df1036 0x89409c802b0492)) (q (w 0x894120872e8493 0x27c0178249043e 0xdf4058424986b2 0x1334127864d0c7e) (w 0x5c1cb803f019e 0xbc01585310a4a 0x87c11c82270492 0x270a04fc225013e))) (q (q (w 0x26f406f80930682 0x1f7c112809f0272 0x2a9a04fc2490056 0x1ea124c241047a) (w 0xac017809f09ae 0x9161228780813f 0xcb611c876b1309 0x1682201c04b0b31)) (q (w 0x105e1e68bad110e 0x107e1e68a610791 0x5aa22bc3950bd1 0x7a4364445b9582) (w 0x14e2230c62f0c92 0x267c3644499813e 0x2ac2257c6850d46 0x156a25fc0ed0406)))) (q (q (q (w 0x11d435d44e3830e 0x6b455e44ef8d0a 0xaf404785fc835b 0x6e438b80c70c3a) (w 0xb4c117891e89e7 0x18f459189550e66 0xe9406485a906fe 0xf3444383cb0b92)) (q (w 0x8be3ac8067003a 0x140e4de891d0e65 0x6e400b830b045d 0x19c53f80c6845f) (w 0xe6448980d68a13 0x193c3b8807507c6 0x1d64117802713fa 0x1ccc284863f02aa))) (q (q (w 0x14ba1f1c067130e 0x1d431f80d7045e 0x1d642818a7f13fa 0x16c2117c06702aa) (w 0x23c00e863f06fe 0x255431e85030b52 0x8bc39980670eb2 0x9c42083e2845f)) (q (w 0x261c39987590a06 0x18e4546822f00ce 0xe3a117c0670c86 0x57c1af43e380ce) (w 0x101c21d435f886e 0xf8c241835f02de 0xd7e033892b0ee2 0x18ea1f1cba30d01))))) (q (q (q (q (w 0x54a241c6490622 0xf0435b4153830e 0x195c1e645038d02 0x144601585388a13) (w 0x1812289c2951049 0x11c456845158326 0x148e15e8a508a2f 0x14be01581a7013d)) (q (w 0x142a13fc28704fd 0x5e418642878a7e 0x237c60a828c8a17 0x2c9426181988a83) (w 0xd842158b3c8a87 0x10ae14a847305f2 0x152e21484d50055 0xb1a2a6c03d0741))) (q (q (w 0x1342c4872d003a 0x2c2a683a50c7e 0x1cb41a082fa8a9b 0xb1c2c4454f8c76) (w 0x154e31f83a5003a 0xd0438a880307ed 0x14402685558e66 0xbe22a9c6390aa6)) (q (w 0x153c02384d50bca 0x13545bc42f98586 0xbe62a782ed05f2 0x4b426c83610c39) (w 0x12400b80470886 0xd0426a86450372 0x187217cc2f90746 0x5c32284d9167a)))) (q (q (q (w 0x1439681b900c2 0x18f417c83d107ae 0xf42a983a085f3 0x18e417c85550a9e) (w 0xc2c1e042f989ae 0x153e38a88ee8887 0xfe607e847707f1 0x136c32284770071)) (q (w 0x124624884e48aa7 0x139602385e7018d 0x1344326801d0921 0x136c32280fd08ee) (w 0x135c32584df0c3a 0x5c42728bce8923 0x212c44e812d027e 0x1244206840f0c92))) (q (q (w 0x6e401584ff0c9e 0x1914268864d07b6 0x18ec26b864b09b6 0x31c04e84f2881f) (w 0x124626d864509a2 0xde41d2837b0461 0xcac19f839f0602 0x124402e872d0bce)) (q (w 0x18fa118c2ed003a 0x103c06785a9070e 0x1344326838b0aa6 0x187426d864501fa) (w 0x702180c63b09be 0x179c1468409089e 0x114421c813f0356 0x18e4321830d1096)))))) (q (q (q (q (q (w 0xf6c14884d709a2 0xac27f864f0602 0x8c426b864b0aa6 0x7061198b808357) (w 0x294a118c2331261 0x2a4308430186fa 0xb4426c898c861b 0x11cc26c85108717)) (q (w 0x741768053002e 0x8bc164838b0c8e 0x2e7403b438b8592 0x2aa40fa81e280ef) (w 0x7c41541f5971e 0x2f4077808c8813 0x124626f8948881f 0x22435284ff0d41))) (q (q (w 0x10e428c849d09ba 0xe8438d84d30afa 0xc3416884910fbe 0xbea21cc4d90056) (w 0x14fc5cc4491810a 0x2c52272c01d0a8a 0x10ea02fc00300be 0x4e448444f397a2)) (q (w 0x1a6a2a9ca410736 0x1840704555975e 0x23bc44b86ed0e06 0x156e26985768aaf) (w 0x213a2b5c263152d 0x62c543845b0462 0x1a8a22dc13b071e 0x15be31385b31062)))) (q (q (q (w 0x1a822d1c1670d45 0x1494069859b058e 0xebc06685da8b87 0x1a0a2e1c6cf0b86) (w 0xac35785c30eda 0xac22881be8b87 0x6fe35084d10b86 0x88210cc10d0431)) (q (w 0x213c09d8ac51722 0x1d6460545c38fba 0x253c06d45c9803a 0x245c0db839b0b92) (w 0x177e33686af11de 0x19c015829f0b91 0x172602d80610ad2 0x137c35c83c10d25))) (q (q (w 0x1724126863109ba 0x19c02a8683155a 0x18c21e0c64b008e 0x5de325824d02ee) (w 0x18c40e983c1018d 0x17e412688ef136e 0x14d4298866d0c96 0x1b022e4c22508f6)) (q (w 0x1a8447783af103a 0x18c42ed82510aea 0x1b3c2e482c91136 0x172610f822708f6) (w 0x74c0f183c10c25 0x18c4477813901fe 0x192c0a4824d0c2e 0x1724198823915a6))))) (q (q (q (q (w 0x1abc10f8225028e 0x1840bb43c18cda 0x93430b8631155e 0x1726336864b0292) (w 0x18c418e82510c2d 0x1abc10d85c90592 0x15a218ec3c108f6 0x16f22e4c06100b6)) (q (w 0x23c04d86cd068a 0x1ae42e480c709a6 0x137c0d4869309ba 0x52412686170c62) (w 0xc7422485e38c96 0x178c1e0431d8782 0x203c4e4870c8bc7 0x170c1df89b3010e))) (q (q (w 0xb2431882510c2e 0xbb41e0831d0bc6 0x1a4a18ec47b00a6 0x1b3c1d789bb13be) (w 0x1a842de85db0ede 0x94406880cd0c2e 0x269a1e0c2c90c62 0x51c3fb81610f9a)) (q (w 0x1c3411288b9130e 0xbb410f89b71366 0x93431884df00a6 0x23bc18e86c70c96) (w 0x178e1e081490c2e 0x78c09484430919 0x31c0c380ff008e 0xe6c12081d3134e)))) (q (q (q (w 0x178c198821f044a 0x19b435784dd0d72 0x18c426f869300a6 0xc74363864b049a) (w 0x3fe1e081490c2e 0x138c0bb821b02d5 0xb240d481a30b92 0xc7436380ff0d5e)) (q (w 0x1ae4048833482ef 0x2fd401186931452 0x1df41ee89a70426 0x1abc10d813b025e) (w 0x16f407f8b0f0316 0x14c17686a101a2 0x5dc318824d0c96 0xb1a07fc31d0d8e))) (q (q (w 0x3fc22486cf075e 0x34c35085db0b36 0x18c4126864b019a 0x3fe029852b02ee) (w 0x9440a482c90c61 0x44207fc0ff0c2e 0xb4417e8a39048e 0x2e441dd80d300d2)) (q (w 0xe7c1d182dd07b2 0x1425b84490442 0x6bc04180c70016 0x882088c2c9060a) (w 0x14e2088c1110466 0xbec015417781fe 0xd8405987f48347 0x275404180c7008e))))))))) (q (q (q (q (q (q (q (q (w 0x18c430b80ff03ca 0x16f4096819f0592 0x74e088821b01a2 0x1fd43678a2503e1) (w 0x1b0435c8131099e 0x43c30b847308ee 0x176c06880d30d42 0x99c25b81a5019a)) (q (w 0x78e088821b03a6 0xb441d782c70d05 0x6fc098898d0d9e 0x6940f181770056) (w 0x166c0e98267096e 0x43c06680d30bb6 0x185c088821b0d42 0x166c56f885c8223))) (q (q (w 0x444363846d01fe 0x4b44b641318c2e 0x7ec4e98131000a 0x19b406982c90056) (w 0x21c03185688263 0x7ec09881a314b6 0xb2433686af0056 0x1a8408785388263)) (q (w 0x444363846d0262 0x201a088c61701fe 0x1a842de8a31070e 0xebc3b786ce8263) (w 0x34435081310792 0x44444d85db0222 0x44408786a08223 0x4c614c86c08223)))) (q (q (q (w 0x44432581ef17f5 0xac02b8a1e83a7 0xe94459813083c7 0x3fc19181e30792) (w 0xe1c088801d0c2e 0x5da0f1c1d30d8e 0x2854367431d803a 0x112c25882270a0e)) (q (w 0x11e418e802b177e 0x74c36381e30d06 0x185c07f81ef070e 0x74e088864b0b7a) (w 0x201c31887b90d71 0x185c07f84d3099e 0x74c36681110c96 0x44418e41d38b7a))) (q (q (w 0x192c0f7849283c7 0x185c23b86b90222 0x192c2de801d0dc2 0x185c0e9859b0222) (w 0x10e457e8630863b 0x74341831d03c6 0x192c0e9859b0b7a 0x1b20f1c6170222)) (q (w 0x5cc49786e1016a 0x7430b804b0626 0x78c2cd81110c96 0x1b635085bd03a6) (w 0x150a05acbed0745 0x74e2288b250826 0x78e2a189411545 0x192c00e80ff04b5))))) (q (q (q (q (w 0x33c036431d8222 0xc745648c00866b 0xcd42cd817301fe 0xc7630b81110c96) (w 0x299417e8c07018d 0x741e583a50742 0x1b4088830b0d42 0x3242ed42fd863a)) (q (w 0x1b4088864b045a 0xcd44ca859a80db 0x192c00e861701fe 0x1b6036822d8222) (w 0x1c8439f841b03c5 0xdf440441d383a6 0x166c35086cd1662 0xc7630b81110c96))) (q (q (w 0x147c26984c10129 0x1d1c1e583a5063a 0x1abc0e986c70632 0xbf4350801d0cda) (w 0x1b4367822d044e 0x1b608883350b36 0x74036802b0261 0x1b607f86170222)) (q (w 0x1b204ac10f02ed 0x2da42904111922e 0x19b44b088ee8263 0x1844f8417780da) (w 0x166a0bbc06d02ee 0x267c49786c71252 0x74e087806d0d06 0x28c40e98bff0811)))) (q (q (q (w 0x18405580250d26 0x74e603810f00da 0x8b60b6892912d5 0xdac185828f1255) (w 0x43c047806d079a 0x15a405386931462 0x15a414f8c0703a6 0x154a0bbc17703a6)) (q (w 0xc036866d0d5e 0x96c325417782ee 0x40c0c3814283a7 0x5dc35041438832) (w 0xbf62038a0082ef 0xc660b8818b03a5 0x17aa12bc23d04ad 0x3fc18c431d857e))) (q (q (w 0x2e542fb431980da 0x24fc0db89a6866b 0xdae036813b11de 0x1e8a1e0c4151605) (w 0x42c044422b8456 0xa418343d98212 0xc9c246402982da 0xc7c46143278e96)) (q (w 0x1abc0df82f3064e 0x6fe01582d100da 0xbce0368b9f0b85 0x2d20dfc02b037e) (w 0x484182848d0616 0x1dd41198047044a 0x245c1c7813b152e 0xb24036802b0d5e)))))) (q (q (q (q (q (w 0xbcc04a81bf0d06 0xbea090c0950056 0x6fe0158439060a 0x23bc07d83d90a65) (w 0x1b4015813b02d2 0x2541ac87e30d9a 0x2e5a090c1210c96 0x1a0c04380b500aa)) (q (w 0x840db81bf0ad2 0x2f2c0238169044a 0x48448b838f0276 0x48603680950056) (w 0x3fc035825b1349 0x4840b8810f00da 0x8cc0ce406b844e 0x74a0dbc14d01de))) (q (q (w 0x11ec0db89a70306 0x5c4087806d01fe 0x484035814d044e 0x1ac18c86c680d7) (w 0x8840908227021e 0x254015806d0276 0x25611d891680d7 0x2540888257167d)) (q (w 0x62c0c38181134e 0x1d64341409580da 0x1ac04a86c708d6 0x2caa04ac06d02ee) (w 0x1b40bb80950eb2 0x5dc3ac409580d6 0xa4246410f80da 0x2a5c04588548053)))) (q (q (q (w 0x5dc48b813b127e 0x1a0c59584750d72 0x1ac03686af021e 0xbf40b4410f812a) (w 0x1b1c35c836b0223 0x177c23a89170276 0x1d6406886831656 0x5dc087852d01fe)) (q (w 0x1ae036806b012a 0x1b609981810221 0x1a8204ac087043d 0x1204589406b80d6) (w 0x43e266806a81ff 0x16ea088c4d700d5 0x15142a485bf04be 0x4ce29f85c10243))) (q (q (w 0xaac0a184db0045 0x50e1ee8211042a 0x5de03087150edd 0x6de11c876b0de1) (w 0x4e40db817702d9 0x8e413387c10442 0x12d411885e882ef 0x28f432d41d3843a)) (q (w 0x135433180670ca6 0x2440e981b702da 0x141410185ad084e 0x2411c82670ed6) (w 0x1ec3108013001e 0x260bb84cd0592 0x2416480d1042d 0x2611c8267099a))))) (q (q (q (q (w 0xcb411884bd13c9 0x240c5818302fe 0x9d44f740098472 0x245c4f1400f84f2) (w 0x3020bbc18b0472 0x60c19681770472 0x80c3fb81428183 0x7cc110813b0a0a)) (q (w 0x2406082670592 0x3040f984e10472 0x2712004c0090592 0x16ca004c009025e) (w 0x243c06340c18266 0x4c44780d3006a 0x4d407689d5000a 0x83427d84f90ed6))) (q (q (w 0x51413380f3136a 0x20bc1aa81970472 0x271409b871f0296 0x297201ac0090592) (w 0xb2438f81450972 0xd406882210472 0x8140e240358472 0x8841828a128267)) (q (w 0x8e44f188890592 0x34c0cd414584be 0x51407781b51412 0x51612f88890ede) (w 0x5040a5c2fb13a5 0xc1400280130016 0x884069821f1296 0x8e416481450982)))) (q (q (q (w 0x51626680350012 0x1a6c2c8892d0cf1 0x1dba0bbc6570c16 0x264c2b7417f834e) (w 0xb441698140832f 0xd411c82210162 0x5c0cb87851452 0xb2403d81450012)) (q (w 0x38404382fa8337 0x1f7c43c86110282 0x18ba0dbc21f0442 0x14220e2c5bb0122) (w 0x5c0cb80d30336 0x1e1451482c900f6 0x272a0cbc009028a 0x65c02989d9133e))) (q (q (w 0x51451480090592 0x34c11189e0832f 0x74e164819b93b2 0x51451481210799) (w 0xc4c0db85ae83e7 0x2401a857f03e6 0x7ce0698239011e 0xd418981b70c45)) (q (w 0xf3400482c90472 0x7cc04887890b0e 0x23c03d81451452 0x189a0f9c2c901a6) (w 0xb2403d81f30176 0x264c43386268177 0x28a40e980170d46 0x2ec00482c9028a))))))) (q (q (q (q (q (q (w 0x129c1d283c68177 0x87c24684a30616 0xcb40c982670252 0x8e416484e102fe) (w 0x5145148197006a 0xb4415440bb8176 0x8e426a82210162 0x1ec51080350012)) (q (w 0xb2431985450176 0x6ec4f14197828a 0x188a0f9c21f0556 0xb2431382c9032e) (w 0x80e162898c832f 0x28843138789125d 0x65c164814500f6 0x65e06982c90b0e))) (q (q (w 0x2222106c3fd08ad 0x80c0dd82a9086a 0x8e40bf821f0442 0xd5a0bfc0350012) (w 0xd744ec83e7051e 0x2c4413381e5023a 0x5fc19681930832 0xd4004823900f6)) (q (w 0x28a405d81970592 0x2ffc28a411d828a 0x83410f417f8242 0x16cc090817f0ed6) (w 0x1ec514811d0122 0xb240a280350472 0x147208ec1970176 0x80c4558435061e)))) (q (q (q (w 0x8e40f98449043e 0x135408e8145006a 0x139201ac0d10176 0x12c28140bb8a92) (w 0x1da208ec2ed0b32 0xd2090cae30a7e 0x5fe3c2814589a2 0x1af20cbc01d1696)) (q (w 0x1aa0ddc69b0a7e 0x8cc09041f389aa 0x4b422487828407 0x1ec4090420d803a) (w 0x274a10ac01d1216 0x4c005841d0fe6 0x1ec44078215000a 0x97c0698155025a))) (q (q (w 0x741648197041a 0x87642c81ba842b 0x83610684cd0429 0x80e00e82350405) (w 0x836096820d0449 0x20b2060c0c10039 0x836106801d025a 0x18d205dc0bb0d39)) (q (w 0x7416486270a7e 0x24406880c0842b 0x8d610a801d0463 0x133c0dd814f0429) (w 0x55a12bc1710f06 0x96e0b8852b0a4e 0x96c07e84db0f35 0x83412b825f0f12))))) (q (q (q (q (w 0x1e2212dc01d0592 0x1ec00e82c90462 0x95c12f82c904b6 0x73a118c01d041a) (w 0xd412b425b8a56 0x1e6c26d801d041a 0x1e24118825b01fa 0x834164825704be)) (q (w 0x2df2118c01d033e 0x8c45a5425787de 0x252c0058b9c84f3 0x7416482970442) (w 0x8c40aa87850452 0x8445ad422984f2 0x6d60da801d0592 0x14ac06880b30181))) (q (q (w 0xb2403d81e50f12 0x97c0da84d7003a 0x74133819f02aa 0x2ce00e817f0452) (w 0x79410a852b0439 0x67c00e822904ce 0x2cc3c184cf0166 0x7411c8b4a8167)) (q (w 0x6d611c801c82ff 0x80c108c1931471 0x2cc0bf81b50f06 0x8443c140b3803a) (w 0x6d6101817f803a 0x5c4267814f0375 0x6d43c1820504ce 0x83610a820d003a)))) (q (q (q (w 0x1074090818f0865 0x8340da801d0f06 0x122402782208423 0x8440bf8121031e) (w 0x5fe00e81b5041a 0x19c20a7c171029d 0x5fa0dac65b0a8a 0x2cc10f801d0472)) (q (w 0x5fe24784e08167 0x83600e84d70069 0xbda108c42f0f35 0x125c087421d8aba) (w 0x1e140a2801c8453 0x2ce0598b4b0166 0xd2118cb870039 0xa5e00e827989b6))) (q (q (w 0xaa632d853f0ce9 0xaae00e818f1191 0x70c44a8aab073d 0x4820e1c01d04be) (w 0xbce00e820b040a 0x99c0c98257043d 0x2cc27682ab05e6 0x70a0c9c01d04be)) (q (w 0x4ca0c9c193099a 0x8d41a9825b033e 0xadc10180f7051a 0x3f440584870242) (w 0x13f410a84cf0376 0x15ec1a482c900f6 0xaa40c982f309a2 0x4ce059801d04be)))))) (q (q (q (q (q (w 0x3045f885410249 0xd2409983ed071a 0xdec268857b00f6 0xaa405982c909fa) (w 0x64c17984cf0376 0x30600e825f042a 0x5c4240870902f5 0x30420e81210462)) (q (w 0xbcc26781bb01fa 0x854059852b0a4e 0x10b2060c01d04be 0x6ec07e89a10a4e) (w 0x11541558a0b081a 0x97c10a80c1031e 0x1a02060c0b3003a 0x5145a5411d823a))) (q (q (w 0x1e0a060c01d0182 0xcd2090c0c1052e 0xb243c4876b029e 0x4b4090879b003a) (w 0x3043c187851096 0x1e0c00e82390166 0x253440541258182 0x1e0c22885271736)) (q (w 0x1e6c07e87850166 0x7416480c10f12 0x4ce090812507a2 0x4cc19a878f1779) (w 0x48409283e9109e 0x3043c2878308a2 0x872059c01d0166 0x5c3c2818b036a)))) (q (q (q (w 0x30600e852b0166 0x11745dc8b0f043d 0x2cc00b801d0182 0x842090c7850a56) (w 0x834096806b0286 0x48407784bf096a 0xcd405d80c1088a 0x1e140c5877d14d2)) (q (w 0x5c16485270a4a 0x141400e852b0166 0x306268807a8177 0x7405d825f032d) (w 0x1e0c05dc01d0472 0x5c0c58b4a8243 0x2ec00e852b0166 0x4ce2678120824b))) (q (q (w 0x132419487a909f9 0x28e43d382e50a9e 0x2674246848901de 0x16c0998b1317de) (w 0x8415480d30ec6 0x4940cb816902d6 0x14ac05980170592 0x49609080bb003a)) (q (w 0x49405d8b370405 0x2cc00b801d0316 0x2ee0cb81210a56 0x81402784f50911) (w 0x62c05d877d1566 0x2cc00b801d032e 0x7609281210a56 0x19c40b404f8a72))))) (q (q (q (q (w 0x2ee4b087588167 0x19c4002800b044a 0x2be403280e88243 0x884544814d0ea6) (w 0x48405986711216 0x242c358839a8167 0x26a456b8b5e81d3 0xaf43f441218d62)) (q (w 0x19341268539137a 0x1c54090801d0c66 0x242c110822701d2 0x13bc3388773044a) (w 0x1142b840e98166 0x486110800501d2 0x7405984ef0a71 0x4ce28c839e824b))) (q (q (w 0x494015849d0876 0x15dc04380e9109e 0x2e9a074c2210242 0x8e406886a30bba) (w 0x9340dc80d3046e 0x6a4319822101d2 0x7409080b30aee 0x3a4485839a81d3)) (q (w 0x2a22074c2250d62 0x48648582210482 0x1a142318c090d91 0x7409d80e90166) (w 0x2a240a683f4824b 0x4ec48582250442 0x93426e86328287 0x50c56281250c9a)))) (q (q (q (w 0x4ec07483d7093a 0x50e02a80c6824b 0x242c08d86411511 0x4941da41458276) (w 0x4ec48581211512 0x155c18280b48243 0x11c48582250ce2 0x11ac08184d5028a)) (q (w 0x167423186c9062a 0x484074893f030a 0x2ce09d80b30d0a 0x1a5401a85dd13bd) (w 0x1a8c2df89b3067e 0x14c17680cd01a2 0x744fc85a28243 0x4944428854824b))) (q (q (w 0x1f640de8ad30252 0x1d0c074816102ca 0x22e4052800109ba 0x484326824d0c66) (w 0x1ac4030805b0aee 0x1442090c0b30ce2 0x49600e8be3126a 0x484092821b0931)) (q (w 0x15dc059806717c6 0x49600e805b00c2 0x4940a2c8491365 0x1842bb80b300ce) (w 0x1c5401540b380b6 0x4960058005013e 0x1aa0a7cbcb0e19 0x292c324416b91f2)))))))) (q (q (q (q (q (q (w 0xf920bdc64f0c8e 0x23bc00b418583d6 0x16e428085c0831f 0x1a1c280867e8327) (w 0x6d65bd8798832f 0x6ee2ca804b15b1 0x157a0dec4030d01 0x47c5df41c3803a)) (q (w 0x7ae19e806a823f 0x1aa101c4d900d5 0x123c26341a7834e 0x83624784c8840b) (w 0xf72108c71500d5 0x12b40354215891e 0x8c6254806a843b 0x6ba11ac01d04b9))) (q (q (w 0x741e641af891e 0x96e00e83c884af 0x13a212ec4b900d5 0x742754297803a) (w 0xaae00e84e68553 0xd0a15bc33900d5 0xd0403542e5891e 0xbde255806a85e7)) (q (w 0x96217ec01d0795 0x123c4344259803a 0xc7e247884e8633 0x20a2193c83f00d5) (w 0x743dd4339803a 0xd0644c806a867b 0x1aa1a1c48f1071 0x2934035435391ea)))) (q (q (q (w 0xdae431806a86bb 0xefa1e3c48f12d9 0x123c44a43bf891e 0xf2e00e88e68793) (w 0x27521e6c93500d5 0x123c36d43d1891e 0xf6600e88bc87af 0x1aca1eec48f1545)) (q (w 0x7437043e5891e 0xef600e83bc87cf 0x1baa1fac01d174d 0x745c443fd803a) (w 0x104e2478af08807 0x59a20ac48f1795 0x740584167803a 0x5e624781788163))) (q (q (w 0xb1a082c48f0209 0x7456742c7803a 0x109e468806a8833 0x1aa216cb6700d5) (w 0x1dcc035442f9786 0x110e247870c8867 0x93a222c48f1295 0x74480424f803a)) (q (w 0xa96152806a88ab 0x7ea160c2c100d5 0x123c01941fb891e 0x114e00e84528067) (w 0x105a22bc01d0b61 0x123c4074417803a 0xae247802a88c7 0x107a240c48f0b99))))) (q (q (q (q (w 0xfdc035441f803a 0x124e247898c87ef 0x1aa122c24500d5 0x70403541ad835a) (w 0x125e00e85d28383 0x300a17cc2f900d5 0x742c14499803a 0x78e24781e2893b)) (q (w 0x1aa18dc01d0635 0x7414c406b8a9e 0xc1624783048533 0x24ba0d1c48f0345) (w 0x123c28544a3803a 0x7600e822a894f 0x53a0dfc48f037d 0x123c08f414f891e))) (q (q (w 0x56e36a815a823f 0x13a115cb630b11 0x7f442a448f96c2 0x6a429d821f16aa) (w 0x16c39a80a50592 0x9340dc41fd80c2 0x12a6287804e849b 0x1aa255c24d009d)) (q (w 0x2a9c1cd8ac5063e 0x242c00787c107d2 0x1e9c1dd44ad8276 0x37449e848d128a) (w 0x24441cd876309b6 0x1f741f6818b122a 0x242c256866b1336 0x4ec00780cd0892)))) (q (q (q (w 0x1f321cdc2c9138e 0x2f7411044b581da 0x17c51b43cd879a 0x271c4b480670eb2) (w 0xf1c1df8144896f 0x12dc1cd82c91392 0xe6e26d81110592 0x13a1e3cb45009d)) (q (w 0x1e641cd824d08e2 0x26ca25bc9c70e46 0x118c03541eb83d6 0x15e425cc13b001e) (w 0x12de0e389c7096e 0x256225ec39b0955 0xc7c36c8a011096 0x12f44a280bf09b6))) (q (q (w 0x89411087590736 0x83a25fc4b7014e 0x12fc323825903d2 0xe6c1268221044e) (w 0xa9c4918b0c841f 0x136c28744bf86f2 0x12dc0538759097a 0x83e088820f0276)) (q (w 0x12a225ec1e704b1 0x12dc053875909b6 0xe6c126820f0852 0x10a626f874e841f) (w 0x83e10784df01b1 0x4c092889701b1 0x10a610789c70852 0x19ac28c8151167d)))))) (q (q (q (q (q (w 0x251426d80bf063e 0x4c092806b122e 0x546107839b138e 0x1c8c25c802b03d5) (w 0x83c21481c702a2 0x16c1654151938e 0x5460a882930eee 0xc02d813d1241)) (q (w 0x7ae18582fc827b 0x83e29a8473002d 0x13a149c3a504b5 0x4b423142cb8f56) (w 0x134028874e8853 0x12de23a804e8953 0x3cc5c7814d0441 0x11742ae80f501da))) (q (q (w 0xb6a25cc0f50e7e 0x19c413e81f3078a 0x12e432d811100f6 0x9f622e81c7074a) (w 0x14840a681f308b1 0x9f6087845d04fa 0x133c03e81dd07b1 0x104c255407d8026)) (q (w 0x268401541dd84fa 0x133c13e831f03ba 0x1dec23c80b683bb 0x157424381810722) (w 0x1f439f841b03ba 0x93422e80f5038e 0x1f6550827d0826 0x9f403e824107b9)))) (q (q (q (w 0x77620682a880fb 0x257a13ec39b0069 0x2fb42494391814e 0x11e4023820309be) (w 0x162418a80490c02 0x118a18ac72d00a2 0x19121e2c1b917b6 0x191c03d842b0a96)) (q (w 0x11c1e282f90222 0x124300847b05d6 0xbe630e872d00a2 0x180417c81b90931) (w 0x1cca024c3150092 0x18fa024c0490a9a 0xc2c12b41b98b16 0xc56259833c85f3))) (q (q (w 0x3ae07587fd0e9d 0xf165c6837d17c5 0x16421ecca2b0cf1 0x79c1f343dd8b1e) (w 0xd426e877a83cf 0x106e3ef80dc881b 0x10ae110816503ed 0x26e422cc90d04b1)) (q (w 0x106c2158227047a 0x40c086824d077e 0x106e26e80d9099e 0x6760ce82491095) (w 0x1922099c1330cd5 0xb0c12a863b0372 0x21c0ce81870746 0x93411088ef044e))))) (q (q (w 0x19c023813b02e2 0x1c0c10c89ad00aa 0xefc3ba813b001e 0x67620d84dd01b2) (w 0x61c0dcc51715a9 0x9341e34249968a 0x29a401189aa878f 0x5141988161078e)) (w 0x19c4d9814f010e 0xac01a84dd077e 0x3c7842a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12416393279),(3,1026919682631073927),(4,139102583791791),(6,1026919682631073931),(7,15772180655),(8,1026919682631073939),(10,657604719695413264),(11,11677450286),(14,8295815049477050233388489333080098),(17,72846304045474638944657577),(20,72845455409661261185933454),(21,15704481907),(22,65289410679054060817121415),(23,15704973435),(25,9187428918740993122419),(26,16980295873),(28,105561304449088),(33,111611974123661),(34,12282355847),(36,864771402401456192),(39,8188182590),(41,639039),(47,1035941725963935883),(53,8670843509187728687218),(54,1085496718316134573),(59,579418808948415062281202778248),(60,8892204438074592379026),(61,14362787926),(62,139104395567159),(68,1035928528602734689),(69,8412566574709897232541),(74,14161510547),(75,544999333096513592),(79,15704932475),(80,128657021845651),(81,9298023790046486437952),(88,13556785240),(89,136351187067000),(90,945816400256688142),(91,1139547611097399374),(92,9150548914448917741590),(93,7637825843261500113030),(96,16711598166),(98,131957099716687),(106,968389930576674995),(108,12215246902),(109,8670843509188601168010),(110,873790146729820294),(111,873792345753075846),(112,873796743799586950),(113,124804368777350),(114,9150548929847785488473),(115,873791246241448070),(116,1117019163170521208),(117,614076294640320193186793308217),(124,8412526041763293757582),(127,72846525437937515333279914),(128,792729753027199111),(130,103366375030899),(135,2039922),(136,1761394),(137,1035927981128999046),(138,1035927981531652230),(140,1720413),(141,129204361699470),(142,594280739692317511422292131887),(143,5111781300643850835637586866323512),(144,1116988924452864063),(146,128655880773755),(152,9335043406478376927403),(153,9335110971468373532847),(158,1058472368484507787),(160,1053937981860438154),(161,11745280145),(162,1053955573912068234),(164,12885418031),(165,581895294227801437834042228870),(167,8634040110075824169075),(168,1761455),(169,1121528812326477993),(173,475421568671910522393907740686),(179,9150666050926625734753),(181,11409711218),(187,72544035606988847290515543),(188,1139547061341495411),(189,9298240005715928809534),(190,1139543212648317103),(191,1117019165787865203),(194,170161290326087660115566784926380273860642),(199,129204562149422),(200,626472924403062544563535626318),(201,1135035759159369752),(203,1135035762783248462),(205,869294795318296639),(206,76473229100777017573736563),(208,62126769537071),(209,115462613459059),(211,12148170866),(213,118210385412143),(214,134156190376050),(215,819754100241612915),(216,1117024663345430617),(218,62265066808017147323080719),(219,932348488637055126),(220,8634004066986899079279),(221,69520835506133846053937167),(222,8855364976076176875535),(223,932344090925686899),(224,12953493618),(225,68727195156542),(226,8855256894083166822423),(228,596758130928433056269953491088),(233,106114549743679),(234,12416639146),(235,114907086069848),(236,544971293200973879),(237,131953677688944),(238,128101225529400),(240,117661636845683),(241,5132063720829809704225343093735539),(243,292764215503167505),(245,14026547292),(248,68725987016733),(249,1892466),(250,4624842529188273273957189837594774),(251,12617670798),(252,623996742093032377854448730280),(253,129204831215731),(254,9334885767845155823712),(256,13893132430),(257,1499250),(258,1117027411990839411),(259,508950193299922958),(260,72542670466868099532832912),(262,1135041810500321395),(263,11677851755),(264,873796743262683250),(265,14429921343),(266,15705333875),(267,1116994424628682904),(268,127005338452103),(270,124808731189362),(273,53332220043281),(276,136895842115635),(277,9150449851753615007760),(278,8892118864732729049230),(279,113812339810368),(280,15235178610),(282,35738289111088),(290,1139531664957284466),(291,9298244509318174343337),(292,70729761316759426506784879),(294,12885418039),(295,9150404794861318799407),(297,72846193315468951720419522),(298,35738289143856),(299,6510280784),(300,35738289143864),(301,6510313560),(302,139104933027954),(303,139104932995265),(306,544997684231585830),(316,16980435137),(317,15772385419),(318,16980123823),(319,616566986015747811327707029698),(323,4612235521360850067548),(328,132506923581645),(329,14831853656),(331,66528238829624),(332,67077390450735),(333,563012080190742557),(334,69823878752919379871146126),(335,128656686112915),(336,8560329705973458714759),(338,2007154),(339,1035941177416278150),(340,66527433523256),(341,66528238960696),(344,7084369463005371957271),(346,3800466176182080118798),(347,14295916658),(348,1117024664621293736),(349,1135039055748030576),(350,1116998272919207993),(351,76473450448211047400054960),(352,128656686080114),(354,13557530771),(355,53332488609809),(356,1581239),(357,1080992565107310654),(359,1085489020795371696),(362,36876406899304394916347960),(364,1053955576194228362),(365,9150670557827942711496),(366,1720525),(368,111611974221965),(369,9335174029561348718773),(370,963886882650996851),(371,72544035606954758604668942),(373,1080969473349263407),(375,15772123309),(376,495439944778072134),(377,14161174642),(378,495439944778072078),(379,14161436786),(380,14026547288),(381,15772303567),(382,6510313552),(383,1116976276310736918),(384,66526963753040),(386,950359589014364275),(390,13893034119),(391,136355885252787),(394,4612231017210057252889),(396,1103499570611110003),(397,67077591801903),(398,626471413245788026276396114096),(399,15436898419),(400,1058470169528361094),(402,626472924403067048163498541201),(403,129204898324594),(405,14430060691),(406,1139516820677820584),(408,16980025522),(409,1035942827086372998),(410,9335137998015148032176),(412,53332220182607),(414,544999332425162777),(416,139104060350578),(417,70730277978735121238950003),(418,4464575984432314523670),(420,15772434637),(424,136354006221005),(425,13557194866),(427,1053969871657287846),(430,16980287602),(431,8892389116447922110639),(432,463901001343385614),(433,15772164269),(434,48384350765126),(435,396364601467912214),(436,48384350765078),(437,9335079434175682986098),(438,47834259308566),(439,139104597278893),(440,1085497268072161425),(443,74961887183172657987985472),(452,9335079434175682986131),(453,963884131992879168),(454,9187505488733100589209),(455,129204428857486),(456,118207634554976),(457,549505682576826430),(458,139102986346675),(459,1139539360531988618),(461,14429986991),(462,6973693518111499796614),(473,1026942224498704541),(474,1135036313881665709),(475,9298240006267967611082),(478,76171477148609492753850455),(479,100067303317619),(480,76171514199766513923522731),(482,9150639016129889771607),(483,5132029055485620252660192280207415),(484,134705007009907),(485,63229100089406),(486,873801693548036210),(487,1135035761172635702),(488,846778446986231923),(489,7637848362908904669318),(490,13282155690358707970088),(491,1139547060938580083),(492,963883580156223566),(493,1859799),(494,684626314170916880),(496,15705358563),(497,8855473096552094556231),(498,76171477031524700146016371),(499,35737886384145),(505,76170222526800506359914575),(506,9150512885655724105820),(507,124258908258418),(508,463924642386993199),(509,4464634536726706446361),(510,9150666037730405523548),(511,932341891634372743),(513,35738154827823),(516,114363102060679),(518,1139537713680465966),(519,4381525416582241217224683948228744),(521,1139543209829310579),(522,117657341878387),(523,9298122869241979609168),(524,9150404799259365326896),(525,76473081351174696379670643),(527,9298086840444423774296),(529,128654807253130),(530,1135043453794582643),(531,12617965682),(532,100065356963883),(533,103365838430355),(534,1026924080878911602),(535,8633950020490553770098),(536,16712024187),(537,12282314866),(540,13893034107),(542,581900735574752482063663251626),(543,1139539913173713066),(545,8634040110075824128115),(546,1103481976277581939),(547,138554169581664),(548,16980123818),(549,4464548950739855573017),(550,1135043461243691128),(551,132506990485703),(553,66526963794007),(554,53332153073689),(555,53332220239894),(556,614073272251943660012100370492),(557,76170997641389553069973646),(559,563012083009577022),(560,9150666030035837517881),(561,100066967830643),(562,1135039063399170220),(574,16980263069),(575,544983388365709337),(576,1134990677236408344),(577,8855365002463449587776),(583,1080977168454369327),(584,129206509035667),(585,117661301358707),(587,544971292194054161),(588,67077793103919),(589,76473450479740094089126082),(590,1080990366084055102),(591,76473192040645786390839430),(592,128656686301331),(593,53332220174353),(594,1053963272909848714),(595,626472622171607640907114365043),(596,819735406262214710),(598,1058470719955263622),(599,1117024662808625240),(602,9298244509315087335593),(603,67077122154558),(605,544997683829071951),(606,292768064666525721),(607,4888630232188051152108594956255366),(609,1139543212648169641),(610,1116978479696125980),(613,3800466176182080430105),(625,8892357563211104788655),(633,9298240006267967348906),(635,128650310377568),(646,5645383805973278761017),(647,128658297176175),(649,36574249303445074409611343),(657,74960485185570015948578863),(660,1080959577744744497),(663,15704957051),(667,1121530463204606041),(669,16980000925),(670,67624327643184),(675,66524816007216),(680,76473708738656327737770163),(682,1035911484024758359),(684,14765154446),(685,824239005419749496),(688,72846193171336169176514726),(689,14942313105852063088706),(690,1035908187906162790),(691,15052993570294320398402),(693,1026926830597562536),(694,1080944184179867760),(698,1135039060446134318),(699,1116972981198831736),(701,2040035),(702,1859767),(710,8486466157489234174016),(713,1058471270650806470),(720,7895909108658951888924),(744,105561304449071),(746,810742502202245148),(752,13892903047),(755,968379483135492160),(756,1026919683100868776),(758,1080981568514555993),(759,544999334170386488),(761,116009685147786),(762,436896998114123801),(765,9335151511563212128460),(776,13892763783),(786,9298239982621621100591),(800,11745468558),(811,131955220938833),(815,5756032738067560767504),(821,129758144512175),(851,1035926881885814886),(875,508960089509019718),(876,131956832059503),(879,131956831797359),(881,4058747620858488348719),(883,1117019161626460249),(887,657604169670852686),(888,1026922431410167975),(891,544971292731129894),(893,105559626580056),(897,129204361674894),(901,544997681681326127),(903,131957100691567),(904,517972787932512298),(905,8486466158039661658246),(909,873801694084939910),(912,1139543212648366288),(913,932341339932147846),(920,1134987379708313724),(922,80273610948704),(926,16980238541),(927,1139536064882999490),(931,62128917250065),(932,15772303499),(933,129206576603334),(934,16980418780),(935,819735405792378934),(937,103915594293390),(938,1117010367546597430),(939,1116998272918749241),(940,13892968598),(943,138552156962972),(944,963869287847886934),(945,113811266068650),(946,563016481593065532),(948,1135006073687965820),(951,16980123826),(955,11745280139),(956,105565331505215),(957,105565331505198),(958,1085473625686343855),(959,126457662529583),(969,927847083804196911),(970,7084333430913241235519),(974,11812593803),(978,76171182131329593450250374),(979,117112015798416),(981,131957100232815),(982,1117010367009726510),(983,128650310320175),(985,129206173802669),(986,131955691233424),(987,4612231017210057261081),(990,127007553347719),(992,12953444525),(994,819708464468508697),(995,8892357580805304344770),(1000,1139539913509036205),(1002,783709904019308590),(1003,16980467917),(1004,12617965715),(1005,7084382987553988771984),(1006,1135039063265132719),(1007,195),(1008,9150454357005060964520),(1010,14430060686),(1013,1053955572703813656),(1019,1515701),(1020,9335110971469111836861),(1024,129207851638962),(1032,9150639008432972570679),(1035,96218677321870),(1048,4464503913093844484121),(1049,114363102445713),(1050,873796194043773062),(1053,1802323),(1054,436896997308817433),(1057,1040445325121503367),(1061,1139543212648317098),(1062,463901001410535438),(1067,8892393606303452627088),(1072,563013182722416702),(1074,6530642833789474390030),(1081,8892357580805304238225),(1082,544997684231815238),(1084,13892763787),(1086,1053955574717079606),(1088,16175112400),(1091,68725986951197),(1092,139104597409985),(1093,12282314903),(1095,12617703571),(1096,4612235521360111566877),(1097,544999334170386520),(1102,1139543212648366256),(1105,544971293200973849),(1108,824254399454986286),(1113,15772385487),(1114,129207784562863),(1116,101167352111251),(1120,4381495706021261461097490666356870),(1123,76473745632148872733720770),(1125,1139543212648267957),(1130,9335169526511544508630),(1132,12617900171),(1136,563003285641371677),(1137,9298244509318174482601),(1138,4612122915424226746393),(1141,1135039063265132751),(1143,15772041391),(1144,1117024661265055833),(1149,15772278877),(1150,544997683828563985),(1153,15772041355),(1154,680124364347875382),(1157,1482922),(1158,74960116241692341310070841),(1163,15772123311),(1164,8892380109248801398926),(1165,1085463729074946190),(1166,10268860558),(1168,8486322025257252274310),(1169,1049465170840576134),(1170,896312544523829383),(1173,114363102445743),(1174,3800421136337515962385),(1182,1049465169229701254),(1185,9335092958169510043847),(1186,14765711507),(1187,1139536064144801986),(1194,14429610126),(1196,9298023808193931870364),(1197,8670987628776334114950),(1198,8892357570357997478059),(1200,873796744135131270),(1201,1026934528051527822),(1202,508942495712141337),(1204,13893132463),(1207,118207634554904),(1209,129207784562858),(1210,563016481593212990),(1212,132504104665261),(1219,14161174670),(1220,16980197533),(1221,100615448510550),(1223,963870386017198219),(1225,1035927976296177703),(1231,62128917250127),(1232,132506923581613),(1237,8412526042313250930856),(1240,12617900205),(1241,128656954998922),(1244,864790096045736000),(1246,11745304711),(1247,1053955574516048010),(1248,9298244509318241452204),(1250,16979959978),(1253,1080963977804906559),(1254,7084360467906450227263),(1256,7600842267176534622342),(1257,62266837853094002279137414),(1260,100067235856447),(1262,510089329938044392780948045871),(1264,819750799357239312),(1270,7084369478404239851583),(1271,129207784521903),(1273,3579064714900315496473),(1274,436896997308571670),(1276,76171219011297048329027750),(1277,1040445325188653191),(1278,96768768532615),(1281,1135035758622498832),(1283,16979935389),(1286,139104932954293),(1288,436884902144081976),(1298,136349643120727),(1300,136353804386393),(1301,7896134288640320413774),(1302,594280738807008908822534692914),(1303,1053959970750283865),(1306,128104850071694),(1308,9298280541963685331113),(1310,3800466176732373311510),(1312,873801693548175494),(1317,68727060914238),(1319,963870386017124491),(1320,62126769504303),(1321,66526963761232),(1325,1058471270650757262),(1327,9298086833846011830353),(1332,16175112368),(1333,9298194954321929101383),(1340,132505044328583),(1341,7158160955548516860042),(1343,936862533691826311),(1344,9298240006267967209642),(1348,1116991675178483832),(1349,8671005660219421343883),(1350,1026934527514230923),(1355,8412584596255299461288),(1356,1080969475363045439),(1370,563012082338488349),(1377,873796743531151494),(1378,1058472918978519209),(1379,8671005660219488985288),(1380,499755),(1381,37783433413509929845137437),(1382,100615448510488),(1384,1053941280395296874),(1385,1026919682631098536),(1387,792729753094529159),(1388,8486430115490425069607),(1389,128658296397871),(1392,66526963794000),(1393,98967590600800),(1394,623984044792762612013450477615),(1396,36573806464468972835561497),(1398,100067236323391),(1399,128656685785135),(1403,15772123275),(1412,1035927981732978822),(1425,14430101639),(1426,1139543212648169648),(1432,544971292731105297),(1433,1135012671294685340),(1434,932341891634348167),(1438,3800470679781707800623),(1439,9298217464626907807900),(1442,131957100494959),(1446,553978492321456153),(1448,864786796167815192),(1449,75263602025642968384438417),(1451,8892357563211104788625),(1452,6309430548432681295910),(1456,131955220668463),(1460,130305953980587),(1462,7600923328665922953231),(1463,968380584526274698),(1464,105564793995327),(1465,1053955575388168256),(1467,6309281904905026920462),(1471,1135039063197180016),(1474,9150512902143969075257),(1477,1080962878159519856),(1478,128656685785184),(1479,1026919682966642856),(1482,1139543212648112304),(1488,1080963428250927248),(1492,9298275989428407902297),(1494,9298122867041077305433),(1498,12281905238),(1501,129207784521867),(1503,544999333096521784),(1504,9297969755651815989363),(1506,4169428079254035374094),(1508,1085463728806281351),(1511,2914864813214439653390),(1513,4058531420036948869134),(1515,873798945037435014),(1516,873798944500596874),(1518,873794546454118534),(1519,8855473083357954695207),(1521,1117021364273741935),(1522,1135035762783256687),(1525,4058747614811778531342),(1529,644071377401937999),(1530,75264044855604722401665196),(1542,65289927305010855409795206),(1545,67077793128495),(1552,9187505471138766872729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f412485470071 0x67401584dd01b2 0xe620d816d02e2 0xe422ec1f70885) (w 0x3640ce83c7077e 0x13a01cc03509ba 0xac126803917c6 0x137426780d9033a)) (q (w 0xa7406b4039806a 0x80448e85590762 0x121409382b8853b 0x49e3de82a30816) (w 0x31c52082430539 0x8045ee84cf0d62 0x5c42a3822e8403 0xe4093820102da))) (q (q (w 0x8541e3816f02da 0x133c06c841b033a 0xe601a840d09ba 0xaf41138259045d) (w 0x14c033891d03ee 0x434093419d85da 0x8540ce872313f6 0x49e26e83bf099e)) (q (w 0xf4c203835f0fb9 0x19c09d87030432 0x13a093c12709ba 0x3444c7419d88ce) (w 0xae214ec7770403 0x62c09d8357099e 0x210c151810d0306 0x2b8a151c9fb0f7a)))) (q (q (q (w 0xf943b485d51122 0x8cc131816d0206 0x33426781f7044e 0x19c06380db0056) (w 0xa74151872312d2 0x1e9206dc4dd024e 0x3c381842b0432 0xb2414e84430276)) (q (w 0x7dc0574127800a 0x98c0688127018e 0xb2401c80db0316 0x34414f80ae824f) (w 0xb240b6810d018e 0xe4093838f01b6 0x91c3fb89aa824f 0x62c534877d122e))) (q (q (w 0x2a5c56288e28547 0xa8e0c58a690546 0x105c35283150b65 0x344164807b0cae) (w 0xb2426780b301b2 0xa8c06d823700aa 0xae601c8127046f 0x14a18ac4ad0429)) (q (w 0x26fc1e84357933e 0x8840b08267043e 0xa8c15c83150fba 0xb2414e812700c2) (w 0x26ca093c03901b6 0x53c0d282a3860a 0x5a409d84dd043e 0xae602d803901b6))))) (q (q (q (q (w 0xae615c81610441 0x92c18280bf073d 0xe426e890b044a 0x18fa18ac2b9024e) (w 0x1d94123808b0146 0x89c321864f02f6 0x364059824d03b2 0x4ec0b084dd099e)) (q (w 0xe415c8227062a 0x22c59f417b824e 0x1da2045c7dd14d2 0x242c5c58ad11496) (w 0x934110808b1382 0x40c06c84070802 0x5ec0b181650216 0x3aa045c1270072))) (q (q (w 0x26ca075c2bd123a 0xe3c085c0c70be6 0x3620b1c16d0f3a 0x2cfc0154165849a) (w 0x95459f8b7282f7 0x58c0b8817b009e 0x36c0b282270476 0x3e445185b482c7)) (q (w 0x13a0bdc9b91512 0x40c015816d0492 0x92c064817b0236 0x59406d822702c6) (w 0xac0b2804e82c7 0x10ac10c80dc82f7 0x4ec007870315ee 0x3ec0e6874e81bb)))) (q (q (q (w 0x31c075808f0856 0x3ae46c810d02ca 0xaf207dc0dd02f5 0x2dcc06382350a1a) (w 0x4e40b880fb17c6 0x594075816f02da 0x8c0dc40eb81ba 0x25d45444023968a)) (q (w 0x9c07340fb8ed2 0x4e413980c7111e 0x40c51a88170816 0x854075802301f6) (w 0x22c06d816301ba 0x8e01c812702ca 0x7c206dc4dd099e 0x182c2e280dd86fe))) (q (q (w 0x1dec57680cd0b4a 0x5c304861b09ba 0x13a01cc03901b6 0x39412d40db9782) (w 0x96c0f2853681d7 0xe9411383eb04b2 0xfb41f7851d0e9a 0x3c419689b90d32)) (q (w 0x116207dc0f501ee 0xfb41f7851d044e 0x3dc078832d1372 0x3aa081c0fb01ea) (w 0xe9407d810309be 0x3dc07886990e9a 0x36c08740eb81ea 0x3d407880f701d6)))))) (q (q (q (q (q (w 0x1aac335801681f7 0xfb41f4846f08ee 0x3dc07880f50d4e 0x3ee26780fb0207) (w 0x3c407b80eb01b5 0x6cc0c2410d81ea 0xe0c2f78765050e 0x2f041f288930786)) (q (w 0x3ac3b4865d0be2 0x1ac407b80f501e2 0xc2c44086ad062e 0x140402741638d32) (w 0x58c0888ac70d56 0x3ac3b482850d4e 0x3ec07b80f501e2 0x220435683110cf6))) (q (q (w 0x7ca0b1c6990616 0x3c4075816301b6 0xb2431480f701ea 0x5ee180876081b7) (w 0x3d407880f709b6 0x61607d86b10d32 0x4340bdc11102f5 0x3d4078869901b6)) (q (w 0x36e07d86b101ee 0x3ec358817b0d31 0x5ee07a80f701e2 0x243400e84110555) (w 0xe142b384df0c52 0x95c1d383ab0d16 0x5ec1f28ae10602 0x17c41ef81850d4e)))) (q (q (q (w 0x3ac3b486990cba 0x36c4dc80fb0d62 0x7607a80f701e2 0x7cc10181630c51) (w 0x19ea00ec01d021a 0x119c23586ab11d6 0x294a06dc3e90d5a 0x3c407a80f701ca)) (q (w 0xfac06d84870616 0x36e34c86b107da 0x36a072c1030039 0x3ec00e80e509b6) (w 0xa74252401d81d6 0x183c1dd866b02a2 0xcb43148251019a 0x3c41f480f70592))) (q (q (w 0xfb4145828901ea 0x36e00e805305da 0x134c35880450111 0x36c4f689cd09ba) (w 0x3c407b8699003a 0x11bc027401d81ea 0x39616c875e81b7 0x174075c9611069)) (q (w 0x7e0428277003e 0x1a6a078c1e10405 0x14a412a40f589ee 0x50407981ae81ef) (w 0x102207dc4630846 0x2cca081c01d0f8e 0x14c027410d835e 0x262a0b1c43905da))))) (q (q (q (q (w 0x2a32078c0ad01e2 0xd9a0bdc01d04ee 0x32c0214185944a 0x7bc2ad404385c2) (w 0x23c14783668367 0x2b34078837f065e 0x561f380148373 0x1c8c00b81b91066)) (q (w 0xe2c0d982ed00a6 0x2140548acd015a 0x3c4566837f05f2 0xc8c1ee82568367) (w 0x133c0c241b98616 0x7861698308830b 0x5ee0d9805d02f5 0xcbc04781850e25))) (q (q (w 0x26c17686ef01e2 0x21405680a902f6 0x5ec169873481e3 0xa3c07880a9010a) (w 0x5ec377873503c2 0x3c604282ed0152 0x5ee197808f05fd 0xb441a380b70bf5)) (q (w 0xbb4172873d0732 0x40c1a380b6830b 0x61205bc27705da 0xb442fd41858632) (w 0x61412e851b05be 0x2141cc86a5016e 0xbb4029819c816f 0x1a6c2148710833b)))) (q (q (q (w 0x1a7c08182b7099e 0xb44223869d033a 0x3c4161808504ee 0x2bc0bd80b70a0a) (w 0x2de078808506b2 0x2dc03d82d30721 0x2e403d40b781e2 0x2e6078832f011e)) (q (w 0x20cc00b803d0029 0xbb4029892b060e 0x9dc055837304a6 0x30a00ac01d010a) (w 0x2b4c021822d0476 0x5c0b780791792 0x10241a681b907ce 0xe6401280630206))) (q (q (w 0x14c00a807b015e 0x3c4042827705da 0x3ea00ac01d016e 0x13f415b8485166a) (w 0x40c20483470696 0x9dc057898f004a 0xaf41ba80f1010a 0x56078801503ca)) (q (w 0xf600a82d30bcd 0x187401e85f500f5 0x3c419780150b52 0x5a00ac2d1016e) (w 0x25bc391874f12ca 0xbb4029856d0bce 0xb4c05580f1010a 0x32c20b403d802a))))))) (q (q (q (q (q (q (w 0x43c17281850f6a 0x2dc18380b90616 0x3c4057802700c6 0x5600a803d010a) (w 0x944c7822d01f5 0x21407880af00c6 0x943da8306804b 0x2bc0138063056e)) (q (w 0x2e2012c08501e2 0x34c01282e5021e 0x5404282d1019a 0x2dbc3918422802b) (w 0x2ac042827705a6 0x3aa00ac2d1002a 0x21404c82d304ee 0x9dc4b14015802a))) (q (q (w 0x5600f801d002a 0x1dfc0ab81bb02b1 0x9600e828c803f 0x10f201ec01d0e7d) (w 0x740084043803a 0x3600e800c8023 0x231a003c01d000d 0x741d94079803a)) (q (w 0x2de00e838c815f 0x17a205cc01d12c5 0x741b540c3803a 0x3c600e894681d7) (w 0x2a5a07dc01d1285 0x745694157803a 0x61600e82be82f7 0x10b20cec01d0b25)))) (q (q (q (w 0x745ab41b3803a 0x6ee00e895c8373 0x30820f0c01d0649 0x7443941f1803a) (w 0x3e600e80f8842b 0xe2210cc01d17e9 0x745c7423b803a 0x92600e849a848f)) (q (w 0x15820c8c01d0321 0x743784253803a 0x9ce00e84e284bb 0x296a13fc01d04fd) (w 0x742b54285803a 0xa2600e845a850f 0xc720fac01d03e9 0x74253428b803a))) (q (q (w 0x7600e8334851b 0x97c51c83c10225 0x111c02741138592 0x1a7c23382ed00a6) (w 0x246449e429d8d3a 0x1d8c09789c10bc2 0xa740c5822d0052 0x334164806704fa)) (q (w 0x1e74085429d81a2 0x98c0af82208217 0x6ca085c29d0216 0x60c131813908ba) (w 0xe6c085816d02de 0x2f1434d410b853a 0x514179812f024e 0x1a7c1cd807b1366))))) (q (q (q (q (w 0x34c2c882c902aa 0x1cd4023829d0cf2 0x516085805b00c2 0x87c0bf8a3902ad) (w 0x1f041798087024e 0x5140c5839b1366 0x42c02d80610e6a 0x9f414e82c902aa)) (q (w 0x42e25a81f880b7 0x19bc093c37d0cb1 0x136c32a8365099e 0x720a2c26f04d6) (w 0x8d40ec8171044e 0x49c1b2415f83d2 0x19bc137826b024f 0x5b60888655021e))) (q (q (w 0x13fc16884b70ca1 0x19844f7817d0ce6 0x5be0a2816d063e 0x9ac0b783f90c05) (w 0x5be0a2866104e2 0x5f6138826b07f1 0x16aa0d9c6e30c05 0x34432a86590996)) (q (w 0x94412686030736 0x514330816f00a6 0x16ac47285ca82df 0x33432c86550ce6) (w 0x7e60a8827d01a2 0xac33981110011 0x19840fc84b70a02 0x260b78665028a)))) (q (q (q (w 0x9cc3ce82f71365 0x36c04f802b0a5e 0x19841768009049a 0x260b78665028a) (w 0x1f40328101000d 0x14bc339821104e6 0x9a4280809f0056 0x71c02f816f0cca)) (q (w 0x13c0a280090ca2 0x19840b7866508de 0x6cc0048053028a 0x19840b7866508de) (w 0x26138826b028a 0x36e33088750cdd 0x7a40048a510cd1 0x5f433041018cde))) (q (q (w 0x180c31b8101099e 0x134413c80da8203 0x19a4138826b006a 0x70c0b640db8012) (w 0x24334846d04a2 0x40430180db0ce6 0x13c45a802a81b7 0x24334846901b6)) (q (w 0x5b418f82ed00a6 0x1b5c32c40db8cc2 0x24334826d04d6 0x260a280db0ca2) (w 0x9ac26f81270ca9 0x19bc004861f04de 0x26004861f09a6 0xc8206dc1090641)))))) (q (q (q (q (q (w 0x4061f8831f008a 0x29c27f80ab0e61 0x134413284248213 0x1af41bd8379051e) (w 0x49e26d82bb09fe 0x5162318b59018d 0x3f4093833f0a5a 0xac18f87dd002e)) (q (w 0x18d426d86bd0a62 0x512084c10909fe 0x1af4296853101fa 0x49e27f863509b6) (w 0x516015813b08c5 0x51400b80ab024d 0x49e27f85310e62 0x242c0b6c1b913a5))) (q (q (w 0x113c2468b69044a 0xde41538923055e 0xdec33a8155014e 0x68c00284db09fe) (w 0x5a0b7c33f0746 0x424093816f02a2 0x137c01581fb0a62 0x123419983788213)) (q (w 0x1f7407f8273059e 0xcfc26d831f0876 0x242c0418005128a 0x13fc33a88ef028a) (w 0x3fe01582d109be 0x136c0b682cf097d 0x20c1828005128a 0x19d4112890b08c6)))) (q (q (q (w 0xb4416b84ff09be 0x13ca041c0ff0056 0x884015808307b6 0xcac26f84628107) (w 0x136c35e40838106 0x11c5e940ff81fa 0x4b429680ab018e 0x37c298813b002e)) (q (w 0xac09f86750656 0x13fc26f86350106 0x14602880c6824f 0x3fc09341458156) (w 0xac298813b002e 0x13fc26f86350106 0x297c038848a81ff 0x267c17a82bb0616))) (q (q (w 0x2da416181090a5a 0x3fc16886870106 0x1a9427f80c70056 0x29c39840ff89fe) (w 0x11c07f41098156 0x20c09f8109018e 0x31a041c4ff0056 0x89c20140ff808e)) (q (w 0x49e06f84628213 0x3fc05680a70fbe 0x5be1ca81ae82db 0x3fe07f80ab02d9) (w 0xb5c09f843f04f5 0x20c01580ff02db 0x5f6187888881ff 0x46c320890b01f1))))) (q (q (q (q (w 0x5f43b7411b8276 0x18bc5ef8bd282fb 0x5f40d5853d02ea 0x14b426f84db09a2) (w 0x6ce1c3825a82fb 0x1b2432485470c5d 0x1406589d08373 0xc6a0e1c0a50016)) (q (w 0x12720e3c1550dbe 0x76c54c41f982aa 0x84411241db8592 0x3c09d828715ae) (w 0x13f2132c79d122e 0x1e9c2bd8043041a 0x54c132800f0276 0x14c1768a39083a))) (q (q (w 0x3bc069827d0316 0xb2401c817e801f 0x10e076815102aa 0x10c13283bd00b5) (w 0x62c02982ed001e 0x1ec06680d304fa 0x12d2007c2c902a2 0x62c0078261122e)) (q (w 0x8c0f9400f84fa 0x5440aa82170216 0x1f0410c4043922e 0x3c143877d0086) (w 0xb240c580d104fa 0x169412885a6801f 0xdfc0e9404395da 0x3c02189d900f6)))) (q (q (q (w 0x3c0cd410b8592 0x944319419b8592 0x1f14128861883a7 0x42c0cd838709a2) (w 0xb24007804313b2 0x18d444385c6801f 0x195c066857504a2 0x34c007805305da)) (q (w 0x7da085c2c913b2 0x3540d780b5008e 0x14d408582390ede 0x14c17680d30cae) (w 0x82205ac2c9001e 0x84c06980b50466 0xfea05ac151001e 0x2d401a40d58966))) (q (q (w 0xd5c55a85a08217 0x17b4111419b80a6 0x66c1f941f78b32 0x3c029805b03ee) (w 0x33406880d30216 0x8dc18f419b816a 0x1f7448b83630236 0x2d4085800f0336)) (q (w 0x27641bf87468217 0x42c4e5804313c2 0xb24069807b001e 0x42e0f980b5816a) (w 0x9f406680d1082d 0x3c02982ed0cae 0x12b20cdc15101a6 0x9f43ee828900c2)))))))) (q (q (q (q (q (q (q (w 0x7dc0cd805a83ef 0x1862085c00f0216 0x2d408788fd03a6 0x2784021800f1396) (w 0xb2408589d901a6 0x10e044860a801f 0x134c30c84dd0006 0x182a05ac00f0292)) (q (w 0x22a402885850446 0x9343ea80b50f2a 0x2dc205ac00f0292 0x33c2c287ad0446) (w 0x52426984df016a 0x53c06340b5801e 0x1862085c05305da 0x2d400284d30086))) (q (q (w 0x10e26e800f0292 0x15f4101895b0215 0x18445c877709be 0x26ca05ac0c70086) (w 0x4e4221410b84ee 0x14c17688ef1116 0x80c02188b909be 0x1a22021c0b503be)) (q (w 0x1141f88bb50112 0x10c10981490c12 0x84c26e868d001e 0x42c06f40b58086) (w 0x14a085c05305da 0x7f44fc419b840e 0x144c2cb41d38086 0xa540e981db0336)))) (q (q (q (w 0x15402380b500a6 0x22c26981210112 0x4a402282130292 0x10c00787f70022) (w 0x134c09080890d36 0x5240b0808b0216 0x11400780430426 0x80c09d8139025e)) (q (w 0x4863fb80428217 0x15940ff83450aed 0x31c04780a5159a 0x42c01c812102f6) (w 0x11409781390406 0x3c02182130292 0x2c4305410b816a 0x340ff86190702))) (q (q (w 0x1fdc4548135007e 0x2d4405a8149018e 0x42c00780430002 0x14c4cf860a801b) (w 0x186a090c00f0292 0x4840ed889d0f6e 0x7fc09181290c32 0x2d440f28137139a)) (q (w 0x52410180430002 0x53a090c0b5001e 0xbb40a081470fb2 0xec10180430426) (w 0x36029810b001a 0x27341c081ff0c31 0x2d400681370242 0x524021800116a2))))) (q (q (q (q (w 0x10c3fb810b001e 0x972000c04303aa 0x744112821f028e 0x1de2000c0430002) (w 0x6000800f02ca 0x3e287800d809e 0xf72021c5550d19 0x14e20b841f0626)) (q (w 0x1a7c1ac85ed0161 0x2d600081ca8163 0x2552085c23f05dd 0x123c00b4121808e) (w 0x84440083f68247 0xbcc1d18013000a 0x7cc1f041298016 0x14108812907ee))) (q (q (w 0x4a600582f30026 0xb2a09ac4db0db1 0x2c05d41498002 0x6fc0a48013000a) (w 0x21c0d2812905f6 0x28b409989168177 0xc7c4d9800d0576 0x1b24094800b09b6)) (q (w 0x2da4444413389a2 0x4841b041498892 0x1f745408017025a 0x4cc32483630292) (w 0x4d426d86b7063e 0x18bc1d1819f0252 0x2c05d89b30352 0x52a090c001010e)))) (q (q (q (w 0x14005801301a6 0x4ec0914133810e 0x4043800b1366 0x10ec562831e826b) (w 0x2e2c23281350266 0xb740d2812906c6 0x4ce043800b1366 0x176456584cf0d91)) (q (w 0xc7c32486cb074a 0x4d4085808a826b 0x55408d87dd063e 0x26cc1cf81290246) (w 0x21c05d81210266 0x17b2045c0010016 0x4c37d814b019e 0x26cc1cf83a5000a))) (q (q (w 0x42e34f80870016 0x76421d857b0d91 0x245c09d82270a32 0x22c01a86490216) (w 0x26cc0d4862f073e 0x484043800b0176 0x2dc5a9408b8002 0x2d340ec85bb0d92)) (q (w 0x8844e282271716 0x2de00082bb0c5e 0x2dc10d8b690a39 0xaec32483a305ba) (w 0xd434f82c70b32 0x1a04090808b0576 0x6a40d283a50176 0x1fc4b08087073e)))))) (q (q (q (q (q (w 0x4a40058013000a 0x7c441e85ba80ff 0x45420181710256 0x133c210862f07c6) (w 0x4348801709a6 0x18bc26e80888117 0x22c36480b783b2 0x4dc1138b8b0062)) (q (w 0x14112821f0662 0xb1c2cc864901e2 0xe7c1d282bb0d3e 0x1a04009812511de) (w 0xc600081290346 0x8940968b6902f9 0x137c07f84d108c2 0xe8c0a483b10062))) (q (q (w 0x4a415d81a3073e 0x4c09288ef002e 0x2da018c00100fe 0xcc058408b8002) (w 0x89c1cc808b0d92 0x22cc5b4851a8117 0x4a4002808b0742 0xcec012833f0d22)) (q (w 0x2e2c34f87d70026 0x89410f8331026e 0xcfc01a864900fe 0xaec00981250062) (w 0x11e40c740318252 0xf2a045c001018a 0x4bc01c40b78002 0x1fc0948155044a)))) (q (q (q (w 0xc2c17e869e818b 0xedc2bd81b08243 0xc0c14780fb06ca 0xe9403384230242) (w 0x2e4197833b010e 0x2c00983a30742 0x1d6405040b98d22 0xf2452040a1810a)) (q (w 0x4c00280c50eb2 0xb44050839f0252 0x2ec21140138172 0x2c05c82d10026) (w 0x2e61e586b68027 0x89c07b80850eb1 0x2ee0008087043e 0x2ec32480d10161))) (q (q (w 0xcfc34880a105a2 0x21402b80c68143 0x4c05c40a18142 0x4a405082fb0d7e) (w 0x136c05c40138002 0x28417d86bf0252 0x42a009c0010026 0xe7c1aa820d006a)) (q (w 0x1fc04380130252 0x134418740a1834a 0x26ca058c94506aa 0x1fc05880a1122e) (w 0x87c0058013010e 0x1a04045804e8143 0x12f2058c0010026 0xf241cf40b98002))))) (q (q (q (q (w 0x4a405880310177 0xb0c17340b18142 0x261c1d084cf008e 0xf2419f86910026) (w 0x2c419d8031040a 0x28409482bb047a 0x4c340808b009e 0x2ec03f40138002)) (q (w 0x4a40508013010e 0xc622a85ba8027 0x762027c00115d1 0x40ac407f8002) (w 0x286000815c8117 0x952058c0010469 0x40e640bb8002 0x3de0008258818b))) (q (q (w 0x218207dc001039d 0x44ba410b8002 0x2600485628243 0x5a091c0010895) (w 0x450840178002 0x4ce00088308253 0x117a09ac001179d 0x41c941498002)) (q (w 0x53e00082d48297 0x12620acc0010831 0x414c415d8002 0x56e000815a82c3) (w 0x57a00fc001003d 0x40fc415f8002 0x5c5ef80c48003 0x67c05a40c58c5e)))) (q (q (q (w 0x416082842682cb 0x8a0bec7d10769 0x541d1402382a2 0x320c7c2d310f2) (w 0xac006419b95b6 0x6fe0ee848c8353 0x24434b8bad1479 0x1020e5c6970b82)) (q (w 0x1d7c174873117ba 0x247433a83a1137a 0x11d414a82f10586 0x72c49680170192) (w 0xc4c5f986970626 0x134c36840418d2e 0x18d418986970602 0x125405a40418082))) (q (q (w 0x320e5c1e9052e 0x10d416d41cd8efe 0x1a140f685ae839f 0x11c43b185ce83a3) (w 0x1f7c06f41d3841e 0x76627f800c83ab 0x320edc47517d5 0x2d1400641df8106)) (q (w 0x29c19b8c0c83cb 0x6360c6801683d3 0xe1c36184d1145d 0x27a0fbc0d10b72) (w 0x1d1c2cb41f982ca 0x6260c581890d7e 0x1f040ab821904cd 0x6a4387825f1472))))))) (q (q (q (q (q (q (w 0x7dc08784cf0312 0x1afc0eb848c82af 0x1b0c0c486b50296 0x7b40ee81f702ae) (w 0x18b406885b90d86 0x136c0fb81570592 0x3442fa85b88297 0x1a3c41d82c90c5a)) (q (w 0x52e0fb82930296 0x7b434780910169 0xb2431680d10b72 0x1b0c088809f033e) (w 0x52e0a5802b02ae 0x10c400684cf15b5 0x175a0abc14b002e 0x136c56d4189819a))) (q (q (w 0x52c00680170317 0xb2431680910d1e 0x4420ebc0d10b72 0x24434781d70056) (w 0x3442dc82c90c5a 0x7760f681f883af 0x242b983d50019 0x2415682568013)) (q (w 0xdbc56881170552 0x7b40a580170962 0x1b0c0eb81dd070e 0x18b406885b902ae) (w 0xeb41d486a90592 0xebc36283a5048a 0xe1c0f68bbf0312 0x3442dc81570d86)))) (q (q (q (w 0xe1c12d82c90c5a 0x3442dc81570d86 0x55c0d986c28013 0x1dba08bc0d10b72) (w 0x1b1401a894502de 0x2408b83a5075e 0x6fa004c2c90312 0x95c18580b102e2)) (q (w 0x24323814f0d7e 0x60400b41178056 0x4be09780168297 0x5a0a7c2950085) (w 0x8a407d41578c82 0x25a07dc0fd167a 0x340f781230a0e 0x48e528862e812f))) (q (q (w 0xda208dc11b002d 0xd40c9416f8396 0x40608080168303 0x5a0c4c91b002d) (w 0x27bc00b415382a6 0x1a7405b869a8367 0x15dc09c80e8816f 0x2ee11380ba81d3)) (q (w 0x3c20dfc47f0b51 0x2e54012828b0696 0x232a012c179003a 0xf445940f1807a) (w 0x2d604780b482f3 0x167a0e5c02b03c9 0x2e5407540418082 0xacc16d41d78fae))))) (q (q (q (q (w 0x114a0f2c4510e42 0x141c03f41ed91f6 0x784592407f977e 0x16c00b41f788a2) (w 0x7b60f6802a80b7 0x2482004c0090d39 0xa20fcc309124a 0x1d2a014c32300b2)) (q (w 0x9240bc8451089e 0x2c16b849280b3 0x7460e8811e82f3 0x7a0fec0fb06d9) (w 0x19c11641ff82e2 0x14c1ec4205802e 0x2440ee4053883e 0x131425185ce83bb))) (q (q (w 0xebc1fa42078b02 0x81e20f82071752 0x452090c1210d49 0x4ec00b411582aa) (w 0x19603280168277 0x1a2030c061002d 0x5a400b406982aa 0x61e0c3801682d3)) (q (w 0x6620a0c1550281 0x4e400b419982aa 0x8260aa86de8273 0x5a0c1c183002d) (w 0x19c00b405580aa 0x8360aa87aa80cf 0x5a107c1550fb5 0x205c00b42138ea6)))) (q (q (q (w 0x8664908016842f 0xe5a111c3bf002d 0x25a400b422982aa 0x8d65208016845b) (w 0x5a11bc759002d 0x27f400b423f94f6 0x92653f8016848b 0x2e82126c9b1002d)) (q (w 0x55424f425182aa 0x9660aa839c84ab 0x108a12ec777002d 0x554217425f82aa) (w 0x3e607c801684c3 0x5a132c917002d 0x5f400b426991de 0x36606c801682fb))) (q (q (w 0x1282135c66b002d 0x11400b426d82aa 0x94e1298016808b 0x5a137c9bd002d) (w 0x8bc00b427187fe 0x1b60368016845f 0x5a0f1c15503c5 0x17c00b406b80d6)) (q (w 0x1de0aa807680bf 0x5da139c7dd002d 0x2cc00b417782aa 0x50e0a180168167) (w 0x56a0dbc155036d 0x2f7400b415b82aa 0xa1e1e6801684fb 0x5a09ec13d002d)))))) (q (q (q (q (q (w 0x54400b42898e46 0x8e011801682a3 0x70a06dc0db002d 0x55406241c382aa) (w 0x3a60748016818b 0x5a014c029002d 0x174545401783f2 0x18ac23b80d880bb)) (q (w 0x79418341558592 0x6fa0f2c32300ae 0x63401441bf8b1a 0x192425d863a8053) (w 0x6e20c6c64d0c7e 0xb4424941b985d6 0xa2e191883283f3 0x19fc35a8bc50b2d))) (q (q (w 0x5be048816e851f 0x8da149c17102b1 0x8b4033818f047e 0x33c034891c845b) (w 0x188c3aa899e847f 0xa660448734852f 0x16bc2bf82b50b6d 0x18fc0518452853b)) (q (w 0x10435e40a38c9a 0x6cc03280e28083 0x17c168801706a6 0x6cc18f82030276) (w 0x2da42a8401785a2 0x262429d83b908fa 0x88c151405f8486 0x4c20d9c90b044a)))) (q (q (q (w 0x4c612189890772 0x3e60ab821701f1 0x9f410882f307ed 0x7040bd818304e2) (w 0x18ba09cc139025e 0x3dc31f4157852e 0x1a1a0c1c05b0eae 0xd0a020c6a50082)) (q (w 0x61424483a105be 0xcc40088187083a 0x61610f810f09a2 0x10cc129831f01b5) (w 0x3a06dc13b04d2 0x15da007c0db005e 0x19407c40db8532 0x5ac485822501c2))) (q (q (w 0x44120824c80cb 0x3e60a8817e81c3 0x4f403580610235 0x9141378292827b) (w 0x5411783f70422 0x63c03282370272 0x19607c813d07c2 0xdf4514826f01d1)) (q (w 0x75411240e982a2 0x31c12e82f700c2 0x115c1d2808f073e 0x1ec16080e904b6) (w 0x19407c813d02a2 0xa1c13785b281d3 0x1ec0c1822708fe 0x189c07c813d02a2))))) (q (q (q (q (w 0x1a6c33c82950d46 0x54403d806501d2 0x404193806a80cb 0x1b6434d800d005e) (w 0x114116800f02ce 0x2c24089400f80ca 0x1c3c014820501ae 0x2fc092891d001a)) (q (w 0x3c10c82350512 0xe7c0338017031e 0x922014c237002a 0xe7c1d2802903d6) (w 0x54a014c237002a 0x2fc1dd8a810f4e 0x9ac1cf80c30a32 0xd2402a830502fa))) (q (q (w 0x9a4132890b063e 0x3c09d813d0236 0xbd4388867c805f 0xa3c01e83a10586) (w 0x38432b80130066 0x143c007823d030a 0x87c14f81430676 0xce4c38047010e)) (q (w 0x2f401b828101c9 0x2ccc20f80ef06f6 0x34406481f10066 0x11c06c85f5053a) (w 0x21c04089870286 0x9f44d9829f065e 0x6cc111812d025e 0xbc0a8807b001e)))) (q (q (q (w 0xce007810f0052 0xdb422b814f1455 0x4c4503403780f6 0xcbc0478036807b) (w 0x18413789b3018e 0xa401780330006 0x2e42d9402982a2 0x8d404982270067)) (q (w 0x11f422340458e6a 0x92403a80d7001a 0x8bc022826f048a 0x8dc07a805b002a) (w 0x43a00bc18f002e 0x5c017800f016e 0x3c26980290c4e 0x5e4858010801f))) (q (q (w 0x1932014c1a70661 0xc0403d402f837e 0x2e341e288e0808b 0x3a02acb7317ca) (w 0x8c0f9405b899e 0x882011c00f025e 0x5a2030c0670426 0x9cc110814d080e)) (q (w 0x8c0a88039138a 0xe403081cb001e 0x7cc007802302a2 0x8e00784cf001e) (w 0x16c07687e112f1 0xe2032c02301e6 0x175a033c15100da 0x1fac02a80c903a6))))))))) (q (q (q (q (q (q (q (w 0x21f45f284b3067a 0x271403d80670352 0x52c0c480b300c2 0x1940a88039025e) (w 0x544007803900b6 0x137400781f30046 0x2c0a0400f801e 0x104c0dd81af003a)) (q (w 0x76224876f0472 0x4b40bf88650355 0xc7c007884b004a 0x2e540b881348047) (w 0x11440c88079025a 0x6a201cc00f1096 0x17c503405595de 0x17e11e82e280b7))) (q (q (w 0x3c0c78bd704bd 0xb241bb863e80c3 0x19e26980c080cb 0xc00281af0451) (w 0x33c0268a4e80d7 0x1b60078255009b 0x3c035800f04da 0x1a4561406b86b2)) (q (w 0xac44fa4075801e 0xd6431f858d0b52 0x5d405d888e80f3 0x2ddc1124093801e) (w 0x5d408482208167 0x1084278812a816f 0x86c5b4817b0a3a 0xc141d180b7026e)))) (q (q (q (w 0x2cc0d281750166 0x31c023806f00e2 0x8ec03c81750126 0x4540938013019e) (w 0x7ec2678067001e 0x2e4317406f8fae 0x87c11381a10b76 0x1e45b48a0d035e)) (q (w 0x1406784630926 0x19c1ac800f00de 0x17c035406f899e 0x35a02fc06f00ce) (w 0x1a4093853b123a 0x7a033c00f00ea 0x14035c463025a 0x6a400781fb00ce))) (q (q (w 0x3c02f82eb099e 0x3cc0a0405f89a6 0x19e12f8463035e 0x3c0348955024d) (w 0x2eb44f9406f83f6 0x12043528a6b0c6a 0x304c049c07b09fe 0x33c268807b00f2)) (q (w 0x24c00640798026 0x1e409380cf028a 0x133c02f800f03f6 0x2c03a40798352) (w 0x7c0968463044a 0x3c03c82eb099e 0x14175806a803f 0x3c2678079003e))))) (q (q (q (q (w 0x124324401f89ba 0xce40678bac80d7 0x1a1c35280410622 0x3427f82bb0106) (w 0x49a00fc05f003e 0x2ca02fc01f031e 0x21e0438079808e 0x6da049c8eb0055)) (q (w 0x4dc16888b30ff2 0x2de01589730922 0xac42d4837f08ad 0x11c0ad40b98c7e) (w 0x3f405c80cf123a 0x2ee60986450c3a 0x1ec05d80b70125 0x3c02f801309a2))) (q (q (w 0x17e267831f003e 0x184400a81a30001 0x7c00784cf00be 0x133c104401f89a6) (w 0x189a00fc00f003e 0x1a7c351863f0e16 0x31c1d2809d07fa 0xfc01d84930742)) (q (w 0x7c007812708c6 0x33c29181aa80bf 0x24e007826d00de 0x56204ec01f0319) (w 0x2c11f40bb82ea 0x7c05d809c817b 0x27600780bd0026 0x4c04e809300f5)))) (q (q (q (w 0x11202fc01f00be 0x193402480c70156 0x14324863f0906 0x31c023808a808b) (w 0x1140ba80bb0132 0x118c096801f001e 0x6e2022c05f000a 0x7c02f800f028a)) (q (w 0x71422b4049808a 0xbac0de81348127 0x1ec0d88093019e 0x114340869f0092) (w 0x140078463025a 0x3a022c01f00be 0x7b400640498356 0x1934024807b008a))) (q (q (w 0xa12024c63f003e 0x3c01581a3010e 0x49c00981750ba2 0x114024800f031e) (w 0x540d185d08093 0x3c02280490c22 0x7c26e8064808b 0x2f5c0594049808a)) (q (w 0x3c04180ff02da 0x11c5ec405f8056 0x5e45eb80b3044a 0x17e015800f00be) (w 0x1894009816d0ad9 0x13fc015805f02ea 0x124022800d001e 0x684564808a8093)))))) (q (q (q (q (q (w 0x196063804700bf 0x1ac02882eb0152 0x1ae00280a9018e 0x1ac34f88f104ad) (w 0x2a430880510cae 0x11400f800f0092 0x11626e80da803f 0x184418580990061)) (q (w 0x136c06f807b0f7a 0x1a7c26e846303f6 0x2d840098209041a 0x4e007801f08da) (w 0xfc01d87e50925 0x1ea00fc463024e 0x130c12340318172 0x114442581e1141a))) (q (q (w 0x7f4482403b83ee 0x115c1ad83d90086 0x12603d808f006e 0x122c20e8b69002d) (w 0x1cc038875f091a 0x15ec4d0803b0196 0x1a4063800f04da 0x5e005800f018e)) (q (w 0x12411380330c4d 0xd240188017111e 0x2f413684cf0af6 0x3c009801f09a2) (w 0xce0fd81268063 0xeec141834f03d1 0x9b459289450522 0x1cc03884db063e)))) (q (q (q (w 0x31c00580690196 0x89c04a400b814e 0xe9415880f7073e 0x1ec15e825b08ae) (w 0xc4009800b1452 0xee007801f017a 0x18fc313816f0b65 0x1ec514803b0d46)) (q (w 0xc400f80bd0016 0x169a005c013001e 0xf64021837f01f6 0x7e03d803708ae) (w 0x23c02881ff10ad 0x133c096800f003e 0x124c21a857b0522 0x14231801309a2))) (q (q (w 0xe4086401f8016 0x31c0cc804701de 0x33c04c80c910ae 0x124c1488435003e) (w 0x142318137001e 0x4c2bd84d10016 0x11c26d8022803f 0x8e05581df018e)) (q (w 0x6541b880f1000d 0xca408382a0800f 0x1c0f18199090a 0x4c007802502fe) (w 0x10d421b82cd026e 0x1e00284630926 0x33c0478a2908ad 0x2b92018c07b00a2))))) (q (q (q (q (w 0xb0c018803783b2 0x8c00380050926 0x7c009800b001e 0x14001800f00ce) (w 0x2cc4351401f8016 0x3c0a284d10b22 0x7f2011c6270c7e 0x76c02380c7011e)) (q (w 0x3c267869b052a 0x1a8c00381208063 0x1ec24982c30062 0x7c31386790046) (w 0x14033800b000a 0x1e007800b0006 0x1cc261400b89be 0x31c06b817b1666))) (q (q (w 0x2f41128259028e 0x2f5c38d80a50386 0x7e269800f008a 0x7d410787a7081d) (w 0x78c06b857d0876 0x114414683d7004a 0x4c269800f007a 0x6401080370047)) (q (w 0x14424980c70586 0x5e400f80050152 0x1c009800f0016 0x7c26f81788017) (w 0x42c352401f8026 0x31c00c80210046 0x7c00280a900a2 0x2e003800b0c7e)))) (q (q (q (w 0x6604484570d29 0x16cc07b81ef0d45 0xc26f8442803f 0x6626e80188043) (w 0x28a400c801f0c7d 0x89c047809b09a6 0x110c20a8105018e 0x9b4010826d09be)) (q (w 0x1e0058007001e 0xd4407787f71181 0xeec125828104fe 0x1ecc05f80d700b2) (w 0x15c19f833b0102 0x124416888b3058a 0xcc005c28505f6 0x7e00980070033))) (q (q (w 0x1c00f80630509 0x137402e401f8352 0x134c05680a5008a 0x1c0b1801e8043) (w 0x7e113824e800f 0x188c5c2815f023d 0xdf426e84cf0d0a 0x1a143c984db0cee)) (q (w 0x1dfc0098aef099e 0x3c00384790cf2 0x8c00c80128047 0x1c007818b0033) (w 0x1b0c1be8116804b 0x1ebc31684cf1022 0x9403d801915b6 0x1e007800708e6))))))) (q (q (q (q (q (q (w 0x134c43c800b0089 0x1c01180130042 0x1e011800700c2 0x2c8c18681f900cd) (w 0x3c0038003000a 0x34c03740078046 0x2b94352400b8592 0x4c3b284ae8027)) (q (w 0x89c08c83a30586 0x1d4034821f130e 0x9e40fd8b6101a6 0xcc05e800b1452) (w 0x1c267800f0592 0xb740e483a28033 0x87c112898704c6 0x64069807500d2))) (q (q (w 0x3c164803303f6 0x14c0bb4019800e 0x1ec01a80cd01a6 0x8600780070592) (w 0xd5420e820b09f9 0xe7c00883bb069e 0x5c44780850466 0x5fc06683630522)) (q (w 0x6401a831f0042 0x3c01980bd0016 0x3a005c0070592 0x6ba005c00b00aa) (w 0x1dbc1e8826704a2 0x2d840ef82c90472 0x2c0078005028a 0x11144444011800e)))) (q (q (q (w 0x5e16484510ede 0x5c10389930141 0x136c008877f09a2 0x19c063812d008e) (w 0x2ac0a280cd08c6 0x1c164800f01a2 0xe00580050006 0x4629684ff0025)) (q (w 0x19e431181d10d09 0xb0c008800d08f2 0xd42678a290926 0x12c05040118592) (w 0x14c33c85911326 0x118c09680110efe 0x1ec01a8005019a 0x34c06882c90006))) (q (q (w 0xe003800f0016 0x69405b801d0001 0xb2413c876f063e 0x1b9c06a85b68003) (w 0x55434d86bd0d76 0x426d81df08ee 0xb24007803309a2 0xc591800701a2)) (q (w 0x160b080088003 0x4004c00f0056 0x101418f4001800e 0x1d7c1408349033a) (w 0xc000803505a2 0x21e2000c007019a 0x22001c2c90402 0x167a000c0070002))))) (q (q (q (q (w 0x1e1f380f70cbe 0x193c32381490c91 0x408840098c76 0x4600081f28017) (w 0x4e1758b6d1099 0xba00bc001021d 0x4005807b03e6 0x410180170c3a)) (q (w 0x7600082028033 0x860078079018d 0x1a7a011c17500bd 0x1ec5148a510126) (w 0x3c00b82bd0016 0xa4c0eb40258032 0x9400b80190002 0x89c0b2821e8057))) (q (q (w 0x16fa017c0910252 0xbe01785c100fe 0x16cc351804f0d35 0x640178031801e) (w 0x44514807b057a 0xbe01580170016 0x189c31980970c69 0x64015802f0b4e)) (q (w 0x2c008877f00f6 0x1dfc006800f002e 0x64a015c00f0022 0xbe006844d03ba) (w 0x88406b804d0281 0x16c03e80f7044e 0xaf4005802b001e 0xbc00c8025002e)))) (q (q (q (w 0x3c577801700f6 0x1da017c00b0056 0x1b410a80c70036 0x88406b84a9009a) (w 0x16c1ae80f7044e 0x189c31980970c6a 0x4136802f0b4e 0x1ec15e80250032)) (q (w 0xac0078aef002e 0x71406240198016 0x29442dd401b82ba 0x6600e8018804b) (w 0xa141a9806301c5 0x40c782d111d6 0x63c3088254803b 0x25945bf402b801e))) (q (q (w 0x1ea017c3cf0326 0x19342d481110266 0x4432280fd002e 0x3c00082030c3a) (w 0x1adc02786c88067 0x4401982bd14a2 0x2c03d800f002e 0x3c01280010406)) (q (w 0x41018017057a 0x79c2ce40258066 0x57c2df403782be 0x5c00781e5006e) (w 0x9400c80330022 0x79424b8586804b 0x169c3198a510c5e 0x5c15e800f004a)))))) (q (q (q (q (q (w 0x400c82030022 0x2c8c13040258066 0xde000800f031e 0x4940cf80b50055) (w 0xdc03d801b013e 0x4400b82bd001e 0x9400080190406 0xd7408182608037)) (q (w 0x3c092818f0056 0x9400080190057 0x9456d800d0036 0x3a00dc011001e) (w 0x6c01982bd0246 0x6e0008203002e 0x6c00680010055 0x44007802515b6))) (q (q (w 0x37c4b9400d8032 0xa141a9806301c6 0x17400dc00105a2 0x64012c0110016) (w 0x29e405780d68057 0x9c017839f0516 0x63c1088611002a 0x64101800f013e)) (q (w 0xac00680330002 0x34015819a801b 0xef2006c00f0022 0xd400680cd01a6) (w 0x2c00682c900f6 0x1ec0088031002e 0x5c005800d0592 0x54001801a802b)))) (q (q (q (w 0x1132001c00b001a 0xd403d818103ba 0x5c00181110592 0x1200ac00d0002) (w 0x54007800d0006 0x1ec06e86348007 0x169c313800b006a 0xb2406680030b8e)) (q (w 0xb5c5dd4003801a 0x360258022800b 0x280a00ac0990c21 0x17a00cc52d001a) (w 0x2c200dc1750a5a 0x5d400d804b0456 0x63c00a82608037 0x560018001001e))) (q (q (w 0x1912011c0cf0005 0x2ca009c61d0026 0x2f400081b50422 0x1102013c00f0006) (w 0x9ec09f821d0a32 0x240c57b874905ae 0x9c04c80648057 0xc000800f0056)) (q (w 0x3c00982eb0412 0xa017c0110046 0xbc08e40318192 0x8c32b800b00f6) (w 0xbe0128011001e 0x6c3428ad90ded 0x1ec0bb811d02ae 0x71c04f8111033e))))) (q (q (q (q (w 0x4400086570026 0x3c00b802f0046 0x160200dc02f002a 0xc06485cf001a) (w 0x10408e800f0536 0x195c009800b00f6 0x8c008801b0412 0x3600d801d001e)) (q (w 0x71c0cb801916fd 0x3401180150012 0x26008800f0036 0x83c07380990059) (w 0x6b4046814d0332 0x75c01480eb0a3a 0x1f5c01582a50682 0xc40018001001e))) (q (q (w 0x43c00588d508a2 0x8ac003400d8002 0x1d2410e8004800f 0x1e9c0e740059206) (w 0x25641dd82210506 0x268414883a3073e 0x84087823105ee 0x1c0b980270132)) (q (w 0x3c3bf80030146 0x34005807b021e 0x2400280230022 0x1600180c90002) (w 0x1e31f89dd0c89 0xe8c01f801f0441 0x1c00082f71366 0x8c00b800b00f6)))) (q (w 0x1404f800f0022 0x140e6800e800b 0x5401280058022 0x60008203000a) (w 0x600080d10005 0x9d4000400384ee 0x400183a28003 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576631 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1430,(R u123 Z2629 123),Z4019⟩,⟨(R u65 Z441 65),(R u98 Z1735 98),Z2898,Z4110⟩,⟨Z949,Z1997,(R u63 Z3126 63),Z949⟩,⟨Z1212,Z2233,Z3896,Z1212⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),Z2693,Z4037⟩,⟨Z547,Z1782,(R u123 Z2941 123),(R Z4138 u112 112)⟩,⟨(R u82 Z1000 82),Z2044,(R (R Z3227 u125 125) u128 128),(R u82 Z1000 82)⟩,⟨(R Z1260 u29 29),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3918,(R Z1260 u29 29)⟩⟩,⟨⟨(R Z244 u77 77),(R u93 Z1535 93),(R Z2751 u125 125),Z4071⟩,⟨Z716,Z1850,Z3004,Z4159⟩,⟨Z1072,(R u109 Z2109 109),(R u63 Z3268 63),Z1072⟩,⟨(R u82 Z1331 82),(R u63 Z2399 63),Z3939,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u80 Z1644 80),Z2802,Z4091⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),(R u123 Z3068 123),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1158,Z2183,Z3633,Z1158⟩,⟨(R u123 Z1387 123),(R u34 (R u18 Z2551 18) 34),Z3982,(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1437,(R u123 Z2640 123),Z4023⟩,⟨(R Z455 u77 77),(R u98 Z1740 98),(R (R Z2907 u119 119) u128 128),(R Z4115 u112 112)⟩,⟨Z960,(R (R Z2010 u111 111) u119 119),Z3194,Z960⟩,⟨Z1216,Z2252,Z3903,Z1216⟩⟩,⟨⟨(R u65 Z130 65),Z1513,Z2700,Z4043⟩,⟨(R u79 Z555 79),Z1796,(R u123 Z2953 123),Z4143⟩,⟨(R u82 Z1011 82),(R Z2059 u112 112),(R u63 Z3235 63),(R u82 Z1011 82)⟩,⟨(R u93 Z1273 93),Z2342,Z3925,(R u93 Z1273 93)⟩⟩,⟨⟨Z307,Z1545,Z2761,Z4075⟩,⟨(R u80 (R u79 Z804 79) 80),(R u109 Z1880 109),Z3016,Z4163⟩,⟨(R u82 Z1108 82),(R u98 Z2148 98),(R u63 Z3272 63),(R u82 Z1108 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2458 u16 16) u176 176),Z3946,(R (R Z1363 u59 59) u155 155)⟩⟩,⟨⟨Z349,Z1659,(R u63 Z2811 63),Z4095⟩,⟨(R u82 Z902 82),(R u98 Z1949 98),(R (R Z3094 u59 59) u188 188),(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2193 u59 59) u171 171),Z3642,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1401,(R u98 (R u82 Z2577 82) 98),Z3992,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1442,Z2656,Z4028⟩,⟨Z522,Z1751,Z2917,Z4120⟩,⟨Z966,Z2019,(R Z3201 u190 190),Z966⟩,⟨Z1224,Z2265,(R Z3909 u112 112),Z1224⟩⟩,⟨⟨Z186,Z1520,(R Z2726 u181 181),Z4047⟩,⟨Z565,(R u98 Z1827 98),Z2965,Z4150⟩,⟨Z1052,Z2067,(R u63 Z3240 63),Z1052⟩,⟨(R u18 Z1297 18),(R u109 Z2361 109),Z3929,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1571 63),Z2781,Z4079⟩,⟨(R u80 (R u79 Z809 79) 80),(R u109 Z1892 109),(R u127 (R u123 Z3050 123) 127),Z4167⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3324,(R u82 Z1120 82)⟩,⟨Z1369,Z2488,Z3950,Z1369⟩⟩,⟨⟨(R u80 Z387 80),(R u34 (R u1 Z1669 1) 34),(R u63 Z2820 63),Z4100⟩,⟨(R u82 Z909 82),(R Z1979 u167 167),(R u123 Z3101 123),(R u82 Z909 82)⟩,⟨Z1182,(R u123 Z2210 123),Z3794,Z1182⟩,⟨Z1414,Z2594,Z4002,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1446,Z2680,Z4032⟩,⟨(R u79 Z543 79),Z1769,(R (R Z2933 u59 59) u185 185),(R Z4134 u112 112)⟩,⟨(R u18 Z985 18),Z2031,Z3223,(R u18 Z985 18)⟩,⟨Z1229,(R u109 Z2307 109),Z3914,Z1229⟩⟩,⟨⟨(R u65 Z227 65),(R u93 Z1530 93),(R (R Z2747 u119 119) u125 125),Z4066⟩,⟨(R u80 Z603 80),(R u98 Z1837 98),Z2992,Z4155⟩,⟨(R u93 Z1063 93),(R u109 Z2096 109),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u93 Z1063 93)⟩,⟨(R u82 Z1322 82),(R u109 Z2365 109),Z3935,(R u82 Z1322 82)⟩⟩,⟨⟨Z336,(R (R Z1629 u16 16) u160 160),Z2788,(R Z4085 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1901,(R u127 (R u123 Z3057 123) 127),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1153 u151 151),Z2170,Z3496,(R Z1153 u151 151)⟩,⟨(R u123 Z1377 123),Z2537,Z3957,(R u123 Z1377 123)⟩⟩,⟨⟨Z406,(R u98 (R u65 Z1695 65) 98),(R u63 Z2826 63),(R Z4105 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1984 u167 167),Z3112,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1197,(R Z2218 u111 111),Z3854,Z1197⟩,⟨Z1426,(R (R Z2620 u59 59) u179 179),Z4012,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1432,Z2630,Z4020⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),Z2901,Z4111⟩,⟨Z950,(R (R Z2005 u111 111) u119 119),(R u63 Z3135 63),Z950⟩,⟨Z1213,Z2235,Z3899,Z1213⟩⟩,⟨⟨(R u65 Z127 65),(R (R u93 (R Z1498 u77 77) 93) u125 125),Z2695,Z4038⟩,⟨Z548,Z1791,(R u123 Z2942 123),(R Z4139 u112 112)⟩,⟨(R u82 Z1007 82),Z2047,(R Z3228 u125 125),(R u82 Z1007 82)⟩,⟨(R u93 Z1262 93),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3921,(R u93 Z1262 93)⟩⟩,⟨⟨(R Z296 u66 66),(R u93 Z1536 93),(R (R Z2752 u119 119) u125 125),Z4072⟩,⟨(R Z722 u77 77),Z1852,Z3010,Z4160⟩,⟨(R u18 Z1094 18),Z2114,(R u63 Z3269 63),(R u18 Z1094 18)⟩,⟨(R u82 Z1332 82),Z2446,Z3942,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z344 79),(R u80 Z1646 80),Z2804,Z4092⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),Z3071,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1161,Z2188,Z3635,Z1161⟩,⟨(R Z1388 u95 95),(R u34 (R u18 Z2557 18) 34),Z3984,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1438,(R Z2643 u119 119),(R Z4025 u112 112)⟩,⟨Z495,(R u98 Z1742 98),(R (R Z2909 u119 119) u128 128),Z4117⟩,⟨Z961,Z2011,(R Z3198 u190 190),Z961⟩,⟨Z1217,Z2253,Z3905,Z1217⟩⟩,⟨⟨Z175,Z1515,Z2719,Z4044⟩,⟨(R u79 Z556 79),Z1799,(R u123 Z2954 123),Z4144⟩,⟨Z1021,(R Z2061 u112 112),(R u63 Z3236 63),Z1021⟩,⟨(R u93 Z1274 93),Z2343,Z3926,(R u93 Z1274 93)⟩⟩,⟨⟨Z310,Z1552,Z2767,Z4076⟩,⟨(R u80 (R u79 Z805 79) 80),Z1881,Z3017,Z4164⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),(R u63 Z3273 63),(R u82 Z1109 82)⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2459 u16 16) u176 176),Z3947,(R (R Z1364 u59 59) u155 155)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1663 1) 34),(R u63 Z2814 63),Z4096⟩,⟨(R u82 Z903 82),(R u98 Z1950 98),(R (R Z3096 u59 59) u188 188),(R u82 Z903 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2195 u59 59) u171 171),Z3697,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1403,(R u98 (R u82 Z2583 82) 98),Z3994,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1443,Z2670,Z4029⟩,⟨(R u79 Z539 79),Z1752,Z2919,Z4121⟩,⟨Z967,Z2020,Z3220,Z967⟩,⟨Z1226,Z2269,Z3911,Z1226⟩⟩,⟨⟨Z187,(R u93 Z1527 93),Z2733,Z4048⟩,⟨Z574,(R u98 Z1828 98),Z2966,Z4152⟩,⟨Z1053,(R Z2086 u45 45),(R u63 Z3244 63),Z1053⟩,⟨(R u18 Z1299 18),(R u109 Z2362 109),(R Z3931 u112 112),(R u18 Z1299 18)⟩⟩,⟨⟨Z333,(R (R Z1574 u15 15) u29 29),Z2782,Z4080⟩,⟨(R u80 (R u79 Z811 79) 80),(R u109 Z1893 109),(R u127 (R u123 Z3051 123) 127),(R u80 (R u79 Z811 79) 80)⟩,⟨(R u82 Z1121 82),(R u98 Z2158 98),Z3328,(R u82 Z1121 82)⟩,⟨Z1370,Z2499,(R Z3952 u112 112),Z1370⟩⟩,⟨⟨(R u80 Z388 80),(R u98 (R u65 Z1689 65) 98),(R u63 Z2821 63),Z4101⟩,⟨(R u82 Z910 82),(R Z1981 u167 167),(R u123 Z3105 123),(R u82 Z910 82)⟩,⟨Z1190,Z2211,Z3799,Z1190⟩,⟨Z1421,(R (R Z2615 u59 59) u179 179),Z4006,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u93 Z1478 93),Z2690,Z4033⟩,⟨(R u79 Z544 79),Z1777,(R (R Z2934 u59 59) u185 185),(R Z4135 u112 112)⟩,⟨(R u82 Z997 82),Z2040,(R (R Z3224 u125 125) u128 128),(R u82 Z997 82)⟩,⟨Z1231,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3915,Z1231⟩⟩,⟨⟨(R u65 Z232 65),(R u93 Z1532 93),(R (R Z2748 u119 119) u125 125),Z4067⟩,⟨(R u80 Z610 80),(R u98 Z1838 98),Z2997,Z4156⟩,⟨(R u93 Z1064 93),(R u109 Z2097 109),(R u63 Z3265 63),(R u93 Z1064 93)⟩,⟨(R u82 Z1323 82),(R Z2381 u112 112),Z3936,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1630 u16 16) u160 160),Z2793,(R Z4086 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R u127 (R u123 Z3061 123) 127),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1154 u151 151),Z2172,Z3559,(R Z1154 u151 151)⟩,⟨Z1381,Z2538,Z3958,Z1381⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R Z1729 u2 2) 34),Z2859,Z4107⟩,⟨Z917,Z1985,Z3113,Z917⟩,⟨Z1200,Z2223,Z3866,Z1200⟩,⟨Z1427,(R u123 Z2622 123),Z4014,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1433,(R u123 Z2634 123),Z4021⟩,⟨(R u65 Z447 65),(R u98 Z1737 98),Z2904,Z4112⟩,⟨Z951,(R (R Z2008 u111 111) u119 119),Z3177,Z951⟩,⟨Z1214,Z2240,Z3900,Z1214⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z2697,Z4039⟩,⟨(R u79 Z550 79),Z1794,Z2948,(R Z4140 u112 112)⟩,⟨(R u82 Z1008 82),Z2053,(R u63 Z3232 63),(R u82 Z1008 82)⟩,⟨(R u93 Z1267 93),Z2329,Z3922,(R u93 Z1267 93)⟩⟩,⟨⟨(R Z298 u66 66),Z1539,Z2753,Z4073⟩,⟨(R u80 (R u79 Z755 79) 80),Z1855,Z3013,Z4161⟩,⟨(R u82 Z1103 82),Z2117,(R u63 Z3270 63),(R u82 Z1103 82)⟩,⟨Z1337,(R Z2456 u176 176),Z3943,Z1337⟩⟩,⟨⟨Z345,(R u80 Z1649 80),Z2805,Z4093⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R (R Z3092 u59 59) u188 188),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,(R (R Z2191 u59 59) u171 171),Z3639,Z1167⟩,⟨Z1394,(R u34 (R u18 Z2560 18) 34),Z3987,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1439,Z2647,Z4026⟩,⟨(R Z510 u66 66),(R u98 (R Z1745 u66 66) 98),(R (R Z2910 u119 119) u128 128),Z4118⟩,⟨Z962,Z2013,(R Z3199 u190 190),Z962⟩,⟨Z1218,Z2257,Z3906,Z1218⟩⟩,⟨⟨Z176,Z1516,(R Z2721 u181 181),Z4045⟩,⟨(R u79 Z557 79),(R u34 Z1811 34),Z2958,Z4146⟩,⟨Z1023,(R Z2063 u112 112),(R u63 Z3238 63),Z1023⟩,⟨(R u93 Z1280 93),Z2344,Z3927,(R u93 Z1280 93)⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1560 63),Z2768,Z4077⟩,⟨(R u80 (R u79 Z806 79) 80),(R u109 Z1886 109),(R u127 (R u123 Z3045 123) 127),Z4165⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),(R u63 Z3274 63),(R u82 Z1113 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2460 u16 16) u176 176),Z3948,(R (R Z1366 u59 59) u155 155)⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R u34 (R u1 Z1666 1) 34),(R u63 Z2815 63),Z4098⟩,⟨(R u82 Z906 82),Z1958,(R u123 Z3099 123),(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2196 u59 59) u171 171),Z3756,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1404,(R u98 (R u82 Z2586 82) 98),Z3996,Z1404⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1444,Z2678,Z4030⟩,⟨Z541,Z1763,Z2922,Z4122⟩,⟨Z969,Z2021,Z3221,Z969⟩,⟨Z1227,(R Z2270 u112 112),Z3912,Z1227⟩⟩,⟨⟨(R Z188 u66 66),(R u93 Z1528 93),Z2736,Z4049⟩,⟨Z585,(R u98 Z1829 98),Z2977,Z4153⟩,⟨(R u93 Z1057 93),(R u109 Z2091 109),(R u63 Z3245 63),(R u93 Z1057 93)⟩,⟨(R u82 Z1316 82),(R u109 Z2363 109),Z3933,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1606,Z2783,Z4081⟩,⟨(R u80 Z815 80),Z1894,(R u127 (R u123 Z3055 123) 127),(R u80 Z815 80)⟩,⟨Z1129,(R u98 Z2160 98),Z3488,Z1129⟩,⟨(R u123 Z1371 123),Z2513,Z3954,(R u123 Z1371 123)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 (R u65 Z1692 65) 98),(R u63 Z2823 63),Z4102⟩,⟨(R u82 Z912 82),(R Z1982 u167 167),(R u123 Z3106 123),(R u82 Z912 82)⟩,⟨Z1191,(R u123 Z2212 123),Z3813,Z1191⟩,⟨Z1423,(R (R Z2616 u59 59) u179 179),Z4008,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R u93 Z1495 93) u95 95) u125 125),Z2691,Z4035⟩,⟨(R u79 Z545 79),Z1778,(R (R Z2935 u59 59) u185 185),(R Z4136 u112 112)⟩,⟨(R u82 Z998 82),Z2041,(R (R Z3225 u125 125) u128 128),(R u82 Z998 82)⟩,⟨Z1234,(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3916,Z1234⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1533 93),(R Z2749 u119 119),Z4068⟩,⟨Z615,(R u98 Z1839 98),Z2998,Z4157⟩,⟨Z1065,(R u109 Z2102 109),(R u63 Z3266 63),Z1065⟩,⟨(R u82 Z1325 82),(R u63 Z2388 63),Z3937,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1631 u16 16) u160 160),Z2794,Z4088⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),(R u127 (R u123 Z3062 123) 127),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1155 u151 151),Z2177,Z3606,(R Z1155 u151 151)⟩,⟨(R u123 Z1382 123),Z2539,Z3959,(R u123 Z1382 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1730 98),Z2869,Z4108⟩,⟨Z935,Z1988,(R Z3123 u128 128),Z935⟩,⟨Z1202,Z2229,Z3868,Z1202⟩,⟨Z1428,Z2624,Z4016,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1436,(R u123 Z2635 123),Z4022⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),Z4113⟩,⟨Z953,(R (R Z2009 u111 111) u119 119),Z3184,Z953⟩,⟨Z1215,Z2242,Z3901,Z1215⟩⟩,⟨⟨(R u65 Z129 65),Z1500,Z2699,(R Z4041 u112 112)⟩,⟨(R u79 Z551 79),Z1795,(R u123 Z2952 123),Z4142⟩,⟨(R u82 Z1009 82),Z2056,(R u63 Z3234 63),(R u82 Z1009 82)⟩,⟨(R u93 Z1268 93),Z2341,Z3923,(R u93 Z1268 93)⟩⟩,⟨⟨Z300,Z1541,Z2755,Z4074⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z1868,Z3015,Z4162⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),(R u63 Z3271 63),(R u82 Z1107 82)⟩,⟨Z1341,(R (R Z2457 u16 16) u176 176),Z3944,Z1341⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1654 u95 95) u128 128),(R u63 Z2808 63),Z4094⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),(R (R Z3093 u59 59) u188 188),(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),(R Z2192 u171 171),Z3641,(R Z1176 u95 95)⟩,⟨Z1400,(R u34 (R u18 Z2561 18) 34),Z3988,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1440,Z2652,Z4027⟩,⟨Z512,Z1746,Z2912,Z4119⟩,⟨Z964,Z2016,(R Z3200 u190 190),Z964⟩,⟨Z1223,Z2258,Z3907,Z1223⟩⟩,⟨⟨Z184,Z1519,(R Z2722 u181 181),Z4046⟩,⟨Z562,(R u98 Z1826 98),(R Z2963 u125 125),Z4148⟩,⟨(R u93 Z1051 93),Z2064,(R u63 Z3239 63),(R u93 Z1051 93)⟩,⟨Z1285,Z2345,Z3928,Z1285⟩⟩,⟨⟨Z330,(R u63 Z1562 63),Z2776,Z4078⟩,⟨(R u80 (R u79 Z808 79) 80),(R u109 Z1887 109),(R u127 (R u123 Z3049 123) 127),Z4166⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3317,(R u82 Z1115 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R (R Z2461 u16 16) u176 176),Z3949,(R (R Z1367 u59 59) u155 155)⟩⟩,⟨⟨(R u80 Z384 80),(R u34 (R u1 Z1668 1) 34),(R u63 Z2817 63),Z4099⟩,⟨(R u82 Z907 82),Z1964,(R u123 Z3100 123),(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z2199 123),Z3771,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1413,(R u98 (R u82 Z2587 82) 98),(R Z4000 u112 112),Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1445,Z2679,Z4031⟩,⟨Z542,Z1765,Z2932,Z4123⟩,⟨Z970,Z2028,Z3222,Z970⟩,⟨Z1228,(R Z2272 u112 112),Z3913,Z1228⟩⟩,⟨⟨(R Z190 u66 66),(R u93 Z1529 93),Z2745,Z4065⟩,⟨(R u80 Z597 80),(R u98 Z1836 98),Z2978,Z4154⟩,⟨(R u93 Z1058 93),Z2094,(R u63 Z3246 63),(R u93 Z1058 93)⟩,⟨(R u82 Z1319 82),(R u109 Z2364 109),Z3934,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1628 u160 160),Z2787,Z4082⟩,⟨(R (R u80 Z829 80) u112 112),(R u109 Z1898 109),(R u127 (R u123 Z3056 123) 127),(R (R u80 Z829 80) u112 112)⟩,⟨(R Z1151 u151 151),Z2166,Z3493,(R Z1151 u151 151)⟩,⟨(R u123 Z1376 123),Z2525,Z3956,(R u123 Z1376 123)⟩⟩,⟨⟨Z402,(R u98 (R u65 Z1694 65) 98),(R u63 Z2824 63),Z4103⟩,⟨(R u82 Z914 82),(R Z1983 u167 167),Z3111,(R u82 Z914 82)⟩,⟨Z1192,(R u123 Z2216 123),Z3823,Z1192⟩,⟨Z1425,(R (R Z2619 u59 59) u179 179),Z4010,Z1425⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),Z2692,Z4036⟩,⟨Z546,Z1779,(R (R Z2938 u59 59) u185 185),(R Z4137 u112 112)⟩,⟨(R u82 Z999 82),Z2043,(R (R Z3226 u125 125) u128 128),(R u82 Z999 82)⟩,⟨Z1235,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3917,Z1235⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1534 93),(R (R Z2750 u119 119) u125 125),(R Z4070 u112 112)⟩,⟨(R u80 Z713 80),(R u98 Z1841 98),Z3003,Z4158⟩,⟨(R u93 Z1069 93),(R u109 Z2103 109),(R u63 Z3267 63),(R u93 Z1069 93)⟩,⟨(R u82 Z1329 82),(R u63 Z2390 63),Z3938,(R u82 Z1329 82)⟩⟩,⟨⟨Z342,Z1643,Z2795,Z4090⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R u127 (R u123 Z3063 123) 127),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1156,Z2181,Z3632,Z1156⟩,⟨(R u123 Z1383 123),Z2541,Z3981,(R u123 Z1383 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1731 98),Z2897,Z4109⟩,⟨Z948,Z1991,(R u63 Z3125 63),Z948⟩,⟨Z1210,Z2230,Z3895,Z1210⟩,⟨Z1429,(R u123 Z2628 123),Z4017,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
