import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2578003 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100066027552796) (lf 90119) (lf 90119)) (lf 10994466657705893576714) (lf 15906480269) (lf 16443662547)) (node (node (lf 927828394321723526) (lf 11677491246) (lf 927828394321723526) (lf 927828394321723526)) (lf 100617462112403) (lf 7852433429) (lf 3227907)) (node (node (lf 118208171532435) (lf 13825253454) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297241) (lf 14832853195) (lf 3227973)) (node (lf 1302673) (lf 47834058006599) (lf 66528037642313) (lf 3375481))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 62127843434569) (lf 112434528969722038816768052)) (node (node (lf 5570453523) (lf 113261912113206) (lf 5570453523) (lf 5570453523)) (lf 93091568025198314593337364) (lf 12617996333166656897046) (lf 3522841)) (node (node (lf 12416393353) (lf 14362312790) (lf 12416393353) (lf 12416393353)) (lf 1548349) (lf 6376087639) (lf 3359063)) (node (lf 1417379) (lf 127007486173319) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 1812045835) (lf 10604216350) (lf 1812045835) (lf 1812045835)) (lf 11879702699) (lf 16174948553) (lf 136905641238713)) (node (node (lf 99516071190675) (lf 1523813) (lf 99516071190675) (lf 99516071190675)) (lf 30239992635415) (lf 66526426882121) (lf 3162407)) (node (node (lf 102814874558603) (lf 16242221170) (lf 102814874558603) (lf 102814874558603)) (lf 4228309023) (lf 8929260084949279064226) (lf 3359079)) (node (lf 56628003266567) (lf 15638143177) (lf 68727060930605) (lf 119856431841296))) (node (node (node (lf 11745239179) (lf 14631067738) (lf 11745239179) (lf 11745239179)) (lf 132503030849709) (lf 133604958691475) (lf 14020102025498824900668)) (node (node (lf 30238650327059) (lf 1597541) (lf 30238650327059) (lf 30238650327059)) (lf 3825655861) (lf 136903762026649) (lf 3359031)) (node (node (lf 12684861589) (lf 16107143280) (lf 12684861589) (lf 12684861589)) (lf 1728707) (lf 1612345848116297766) (lf 3309933)) (node (lf 1384489) (lf 1679437) (lf 132507057856721) (lf 13087473688)))) (node (node (node (node (lf 9518817198302440800262) (lf 113260167282716) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 12322848423588720623686) (lf 16309313715)) (node (node (lf 1225023082331250696) (lf 119858445107246) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 133603213631667) (lf 14295916693) (lf 3326211)) (node (node (lf 118209782210711) (lf 131955220676686) (lf 118209782210711) (lf 118209782210711)) (lf 1116994424628740264) (lf 68725718605909) (lf 3211591)) (node (lf 1253521) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3473785))) (node (node (node (lf 1237127) (lf 10603749406) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 62127843385361) (lf 1117027414004498644)) (node (node (lf 14161191059) (lf 15369420854) (lf 14161191059) (lf 14161191059)) (lf 16443154611) (lf 119311441748167) (lf 3359007)) (node (node (lf 17044376608787) (lf 14630600794) (lf 17044376608787) (lf 17044376608787)) (lf 8389107741) (lf 6376054815) (lf 3490135)) (node (lf 1876137) (lf 8486466154191170060422) (lf 58830516477995) (lf 3539327))) (node (node (node (lf 1155211) (lf 12215148598) (lf 1155211) (lf 1155211)) (lf 1450033) (lf 8855378520966094717072) (lf 136905574121656)) (node (node (lf 954862087250813074) (lf 16107651184) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437260579116744491030) (lf 66526426767385) (lf 3244331)) (node (node (lf 120407194820755) (lf 1876092) (lf 120407194820755) (lf 120407194820755)) (lf 4094107697) (lf 860261) (lf 3506535)) (node (lf 100617059377319) (lf 58829979639883) (lf 131957302001868) (lf 131951059927056))) (node (node (node (lf 13892722823) (lf 868387) (lf 13892722823) (lf 13892722823)) (lf 132503030833297) (lf 8929206034056162730178) (lf 1056831)) (node (node (lf 47832447049751) (lf 868419) (lf 47832447049751) (lf 47832447049751)) (lf 8120639543) (lf 9150562459341049888920) (lf 3522871)) (node (lf 1288081172555055126) (lf 11953940565911115726914) (lf 128108608413863) (lf 3408241)) (node (lf 7046897705) (lf 5167996941) (lf 132506990739632) (lf 10201374744)))) (node (node (node (node (lf 1597575) (lf 15369207836) (lf 1597575) (lf 1597575)) (lf 837765199679471754) (lf 114912858300615) (lf 2007157)) (node (node (lf 1712273) (lf 11677810734) (lf 1712273) (lf 1712273)) (lf 8929061900174174208146) (lf 16443482325) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 119861129461846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107379) (lf 68725718556701) (lf 3440975)) (node (lf 417827) (lf 98531217821732469624815622) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 13355901063) (lf 119857371365406) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 14027448521) (lf 66528306077785)) (node (node (lf 12013756563) (lf 133053121708086) (lf 12013756563) (lf 12013756563)) (lf 12685058197) (lf 118761685926086) (lf 3490079)) (node (node (lf 50029725442059) (lf 14630748250) (lf 50029725442059) (lf 50029725442059)) (lf 103916332548268) (lf 1810641) (lf 3440987)) (node (lf 1026919682631073954) (lf 7047028807) (lf 1630361895557480490) (lf 10939924496))) (node (node (node (lf 13624369291) (lf 1597475) (lf 13624369291) (lf 13624369291)) (lf 7583703087) (lf 63228026216531) (lf 1990843)) (node (node (lf 17044108140563) (lf 13825065027) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 14564384969) (lf 3457327)) (node (node (lf 120409073868947) (lf 136354877866086) (lf 120409073868947) (lf 120409073868947)) (lf 1441222253529727024) (lf 1908965) (lf 3309929)) (node (lf 100617059360903) (lf 99740291233316286277107722) (lf 62129722695761) (lf 85772107743256))) (node (node (node (lf 11745353867) (lf 16241279011) (lf 11745353867) (lf 11745353867)) (lf 1080961229026295952) (lf 8929206034056095482002) (lf 8658067569)) (node (node (lf 100615582834835) (lf 16241279043) (lf 100615582834835) (lf 100615582834835)) (lf 8120639541) (lf 51133398212635) (lf 3408193)) (node (lf 10671579287) (lf 1679561) (lf 127558852591782) (lf 3539313)) (node (lf 11342766217) (lf 14027432139) (lf 1990771) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 133051376877596) (lf 1335443) (lf 1335443)) (lf 3020251149) (lf 114363102478534) (lf 68727329415253)) (node (node (lf 3422740499) (lf 11677958190) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 52232775721031) (lf 3490065)) (node (node (lf 10330573028832560988180) (lf 14362165334) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12550824107) (lf 14832853149) (lf 3211601)) (node (lf 1466531) (lf 127008023060679) (lf 132506789159081) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 10604068894) (lf 40133852274697) (lf 40133852274697)) (lf 1360121175547961386) (lf 132505178595473) (lf 13872528070710125199416)) (node (node (lf 15944596496403) (lf 1597626) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 118211594469526) (lf 3227941)) (node (node (lf 10404368996933625331722) (lf 1876074) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 516151) (lf 63229100089443) (lf 3318163)) (node (lf 30239321546759) (lf 14564270279) (lf 62129722712109) (lf 9664225296))) (node (node (node (lf 774704907479523466) (lf 13825761358) (lf 774704907479523466) (lf 774704907479523466)) (lf 3288670225) (lf 120410953392339) (lf 68727329366077)) (node (node (lf 47830836387863) (lf 14630469699) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 119311441666201) (lf 3195187)) (node (node (lf 33537051025421) (lf 16643981418) (lf 33537051025421) (lf 33537051025421)) (lf 680003) (lf 57731273482311) (lf 3441003)) (node (lf 6715398561535624495238) (lf 120410416439435) (lf 13577380161132188991568) (lf 95667712540696))) (node (node (node (lf 13892837511) (lf 1015843) (lf 13892837511) (lf 13892837511)) (lf 63225610002451) (lf 7852433491) (lf 1056881)) (node (node (lf 100615582834823) (lf 1015875) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974297) (lf 12765570287405265141786) (lf 3522881)) (node (lf 10671595673) (lf 1876173) (lf 62129454243913) (lf 3473779)) (node (lf 15637881001) (lf 14832771277) (lf 1666395641519816754) (lf 86871887822876))))) (node (node (node (node (node (lf 548871) (lf 12483526684) (lf 548871) (lf 548871)) (lf 10994736873683535806474) (lf 8707854109071898132620) (lf 16443662515)) (node (node (lf 927837190414745734) (lf 13087653934) (lf 927837190414745734) (lf 927837190414745734)) (lf 133602945179827) (lf 14564368595) (lf 3260675)) (node (node (lf 118209782145171) (lf 15369617486) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280857) (lf 14698569931) (lf 3260741)) (node (lf 10537345169) (lf 56630151028807) (lf 66528037642281) (lf 3408249))) (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (lf 7315234829) (lf 44535523123217) (lf 136905641320661)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 12617969311018801217558) (lf 3244315)) (node (node (lf 14564139161) (lf 14630559834) (lf 14564139161) (lf 14564139161)) (lf 4094074909) (lf 6376087631) (lf 3408215)) (node (lf 1482915) (lf 127008023044231) (lf 9150666052578913616040) (lf 3441023))) (node (node (node (lf 2885902347) (lf 11677319203) (lf 2885902347) (lf 2885902347)) (lf 11879702695) (lf 14027399313) (lf 136905641107641)) (node (node (lf 117108257235091) (lf 1876154) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579666835947558) (lf 48934106505241) (lf 3211559)) (node (node (lf 120407060603019) (lf 16643981413) (lf 120407060603019) (lf 120407060603019)) (lf 4228243487) (lf 1089996469384528034) (lf 3408231)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 15369109520))) (node (node (node (lf 13892722827) (lf 1335397) (lf 13892722827) (lf 13892722827)) (lf 97318524493969) (lf 133605361377491) (lf 14020102025498824769596)) (node (node (lf 47830836371475) (lf 1876163) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136309) (lf 16711885001) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 136355683172466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1859779) (lf 1612345848116068390) (lf 3342701)) (node (lf 3825541159) (lf 5436448843) (lf 132507057856689) (lf 113259898847256)))) (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (lf 837765199746654370) (lf 1504253957957607498) (lf 16309182643)) (node (node (lf 14026940557) (lf 11677769774) (lf 14026940557) (lf 14026940557)) (lf 133602945163411) (lf 14832836821) (lf 3350935)) (node (node (lf 118209782145159) (lf 133054732320846) (lf 118209782145159) (lf 118209782145159)) (lf 1116994424628740248) (lf 51133398294557) (lf 3244363)) (node (lf 86871888822416) (lf 56630151012359) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 1368199) (lf 13087522846) (lf 1368199) (lf 1368199)) (lf 11879686285) (lf 12396716465226540220488) (lf 1103514964915290292)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 12685090997) (lf 119311441748119) (lf 3408159)) (node (node (lf 17044376608779) (lf 131956025983066) (lf 17044376608779) (lf 17044376608779)) (lf 11658900734476825231388) (lf 6375989279) (lf 3539287)) (node (lf 1482925) (lf 1646665) (lf 1630362445917470794) (lf 83572547584016))) (node (node (node (lf 1269899) (lf 1523747) (lf 1269899) (lf 1269899)) (lf 3288719405) (lf 1728595) (lf 136905573990584)) (node (node (lf 954862087519248530) (lf 16241868914) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107957927) (lf 14564384981) (lf 3309867)) (node (node (lf 102815008776331) (lf 15435907174) (lf 102815008776331) (lf 102815008776331)) (lf 1441222253663977528) (lf 893029) (lf 3539303)) (node (lf 127005338443943) (lf 50033081278475) (lf 131957302001836) (lf 133050571571216))) (node (node (node (lf 11745353873) (lf 1335402) (lf 11745353873) (lf 11745353873)) (lf 132503030800529) (lf 8043744303020015894674) (lf 778303)) (node (node (lf 47832446984199) (lf 1597546) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136297) (lf 1794139) (lf 3277117)) (node (lf 10551960982613777399830) (lf 1646787) (lf 127558852821190) (lf 3441009)) (node (lf 7046766601) (lf 7315529805) (lf 132506990543024) (lf 15369175064)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 14027448523) (lf 68727597867123)) (node (node (lf 11879456909) (lf 131953073193006) (lf 11879456909) (lf 11879456909)) (lf 1482805) (lf 1761367) (lf 3547567)) (node (node (lf 1253401) (lf 14362124374) (lf 1253401) (lf 1253401)) (lf 12685107371) (lf 68725718491165) (lf 3457359)) (node (lf 811043) (lf 118211393167559) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 13356032135) (lf 10604027934) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 132505178595529) (lf 66528305946681)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 16443220149) (lf 972895731106496662) (lf 3522847)) (node (node (lf 50029859659795) (lf 15435874405) (lf 50029859659795) (lf 50029859659795)) (lf 103916332548252) (lf 1777873) (lf 3473755)) (node (lf 1368103) (lf 7047094345) (lf 1941613) (lf 95667175669776))) (node (node (node (lf 15944059559947) (lf 1335363) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688721) (lf 50033618214931) (lf 1794235)) (node (node (lf 47830433718291) (lf 13826023502) (lf 47830433718291) (lf 47830433718291)) (lf 828762948696850582) (lf 16711885015) (lf 3506479)) (node (node (lf 120409073868939) (lf 15436054630) (lf 120409073868939) (lf 120409073868939)) (lf 1597507) (lf 1941733) (lf 3342697)) (node (lf 127005875364007) (lf 120410416455883) (lf 62129722695729) (lf 86871619387416))) (node (node (node (lf 13892837515) (lf 16241680498) (lf 13892837515) (lf 13892837515)) (lf 1080961228892078224) (lf 1744981) (lf 1056893)) (node (node (lf 118207768879251) (lf 16241942642) (lf 118207768879251) (lf 118207768879251)) (lf 3825541145) (lf 12765570287955625001034) (lf 3440961)) (node (lf 1302683) (lf 1745097) (lf 127008761233574) (lf 3359091)) (node (lf 15637749927) (lf 14832738507) (lf 64329148555347) (lf 133051108442136)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 1712209) (lf 68727329415221)) (node (node (lf 5570224147) (lf 12483739702) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 48934106488855) (lf 3522833)) (node (node (lf 10330573028832560988168) (lf 131955757547606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12550824091) (lf 14832803997) (lf 3162451)) (node (lf 1859747) (lf 118210990497927) (lf 136904835670185) (lf 3539325))) (node (node (node (lf 756688309946753158) (lf 131951999451166) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360121175547961382) (lf 16174948557) (lf 13872528070710125068344)) (node (node (lf 29139004497941) (lf 13825949774) (lf 29139004497941) (lf 29139004497941)) (lf 31339772796967) (lf 1777753) (lf 3260709)) (node (node (lf 102815008792731) (lf 16107044965) (lf 102815008792731) (lf 102815008792731)) (lf 516143) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 56628540153895) (lf 15638012103) (lf 68726792478797) (lf 13087408144))) (node (node (node (lf 918820095555379338) (lf 14362001443) (lf 918820095555379338) (lf 918820095555379338)) (lf 7583703081) (lf 133605092925651) (lf 68727329235005)) (node (node (lf 30238247673863) (lf 14631329882) (lf 30238247673863) (lf 30238247673863)) (lf 101167352037526) (lf 136903762043033) (lf 3277107)) (node (node (lf 51129237020685) (lf 1015914) (lf 51129237020685) (lf 51129237020685)) (lf 811075) (lf 57731273482279) (lf 3457387)) (node (lf 8486285992611741450374) (lf 981897982156300482) (lf 13577380161132188991536) (lf 100065759117336))) (node (node (node (lf 13892968583) (lf 1335420) (lf 13892968583) (lf 13892968583)) (lf 11289650596080848748562) (lf 5704933397) (lf 3162371)) (node (node (lf 118207768879239) (lf 1597564) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 121510733439179) (lf 3547567)) (node (lf 10671595665) (lf 1876181) (lf 62129454243881) (lf 3506547)) (node (lf 1400875) (lf 15906513101) (lf 1666395641519685682) (lf 10469269532))))) (node (node (node (node (node (lf 548875) (lf 10469531676) (lf 548875) (lf 548875)) (lf 102816082665643) (lf 1695823) (lf 134706483585203)) (node (node (lf 1187857) (lf 113261375242286) (lf 1187857) (lf 1187857)) (lf 102816485367955) (lf 14832804051) (lf 3285391)) (node (node (lf 100615985488007) (lf 126457662455886) (lf 100615985488007) (lf 100615985488007)) (lf 136901614182553) (lf 990912328639266970) (lf 3293509)) (node (lf 1286297) (lf 43435608825863) (lf 108807456308923179341512744) (lf 3424633))) (node (node (node (lf 1122439) (lf 100066161770526) (lf 1122439) (lf 1122439)) (lf 11879686315) (lf 62127843434513) (lf 136905641320629)) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (lf 12685058227) (lf 12617996333166656798742) (lf 3375389)) (node (node (lf 7969822186296669536392) (lf 15369715802) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107765) (lf 6376087583) (lf 3424599)) (node (lf 1417385) (lf 7896134315035445444742) (lf 59930565173323) (lf 3473791))) (node (node (node (lf 5033385995) (lf 11678277678) (lf 5033385995) (lf 5033385995)) (lf 11745452199) (lf 132505178546321) (lf 136904835801273)) (node (node (lf 99516339626131) (lf 15436562534) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579666835947542) (lf 66526426882073) (lf 3326247)) (node (node (lf 120409073885339) (lf 16644874360) (lf 120409073885339) (lf 120409073885339)) (lf 4228358201) (lf 1876069) (lf 3424615)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 110016824881924623227781164) (lf 126453501706256))) (node (node (node (lf 10671497351) (lf 15435874339) (lf 10671497351) (lf 10671497351)) (lf 132503030849705) (lf 120410953375891) (lf 14020102025498287898684)) (node (node (lf 30238650327047) (lf 15435874371) (lf 30238650327047) (lf 30238650327047)) (lf 3825655849) (lf 14564270233) (lf 3473719)) (node (node (lf 1302559) (lf 16241361010) (lf 1302559) (lf 1302559)) (lf 598083) (lf 1612345298024710182) (lf 3285391)) (node (lf 7046766631) (lf 6241755211) (lf 132506789224625) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (lf 783720904639398026) (lf 1504253957957607494) (lf 133605898215603)) (node (node (lf 1187977) (lf 15369355310) (lf 1187977) (lf 1187977)) (lf 6863008549520194945170) (lf 16443449557) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 136353267253326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1116994424628641944) (lf 68725718605901) (lf 3359055)) (node (lf 319523) (lf 56630687883271) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 1630343) (lf 113260301500446) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 14027448525) (lf 1117027413064843444)) (node (node (lf 12013723795) (lf 12214681654) (lf 12013723795) (lf 12013723795)) (lf 12416622741) (lf 119311441649815) (lf 3440927)) (node (node (lf 50029859676187) (lf 133055537627226) (lf 50029859676187) (lf 50029859676187)) (lf 103916399665309) (lf 14832836817) (lf 3359067)) (node (lf 1876141) (lf 5436416071) (lf 1630362445917470762) (lf 85771570872336))) (node (node (node (lf 1400971) (lf 1523875) (lf 1400971) (lf 1400971)) (lf 3288719401) (lf 50033618231379) (lf 136904768684216)) (node (node (lf 954862087519273109) (lf 16644522104) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107957911) (lf 136903762043093) (lf 3326251)) (node (node (lf 120407194820747) (lf 131956831289446) (lf 120407194820747) (lf 120407194820747)) (lf 1441222253663977520) (lf 958565) (lf 3178857)) (node (lf 100616656707719) (lf 58829174300683) (lf 130307430383788) (lf 136349106503696))) (node (node (node (lf 13892837521) (lf 16107044899) (lf 13892837521) (lf 13892837521)) (lf 797232803100295312) (lf 8929188018558074372242) (lf 210015311609918)) (node (node (lf 84023517546404981246148614) (lf 16107044931) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136281) (lf 51133398278219) (lf 3350935)) (node (lf 1288081174635470874) (lf 1679555) (lf 127558852821158) (lf 3457393)) (node (lf 11879653543) (lf 7315628109) (lf 132506722107568) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 10469851164) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 14027448519) (lf 66528306159701)) (node (node (lf 1204243) (lf 133052584837166) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 52232775721043) (lf 3383707)) (node (node (lf 48932092846103) (lf 15369683030) (lf 48932092846103) (lf 48932092846103)) (lf 12685107355) (lf 14832853205) (lf 3490127)) (node (lf 1368227) (lf 127007486189767) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 13745036271623) (lf 15369224222) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349415) (lf 16174948559) (lf 66527500640313)) (node (node (lf 14161436819) (lf 12214829110) (lf 14161436819) (lf 14161436819)) (lf 16443154581) (lf 118761685926038) (lf 3178789)) (node (node (lf 50029859659787) (lf 15436914790) (lf 50029859659787) (lf 50029859659787)) (lf 103916332482716) (lf 14765719760) (lf 3490139)) (node (lf 30239724216359) (lf 7047159881) (lf 68727060930667) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 1597603) (lf 24740957921293) (lf 24740957921293)) (lf 3288702993) (lf 63228026183699) (lf 16242131130)) (node (node (lf 17044108140551) (lf 14362001475) (lf 17044108140551) (lf 17044108140551)) (lf 101167352135846) (lf 14564384921) (lf 3522863)) (node (node (lf 8043492070650799079562) (lf 16107044970) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 581699) (lf 2007269) (lf 3359083)) (node (lf 127005338427527) (lf 113813212455051) (lf 62129722499121) (lf 10200834072))) (node (node (node (lf 13892968587) (lf 16643981347) (lf 13892968587) (lf 13892968587)) (lf 1466419) (lf 5973385299) (lf 8658034801)) (node (node (lf 100615985504407) (lf 16643981379) (lf 100615985504407) (lf 100615985504407)) (lf 8120639529) (lf 12765570287955625000986) (lf 3473729)) (node (lf 1302679) (lf 1876169) (lf 1908841) (lf 3391859)) (node (lf 12416589993) (lf 15906480331) (lf 64329148424243) (lf 136349643374616)))) (node (node (node (node (lf 873787397950750854) (lf 10469998620) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094042157) (lf 62127843434573) (lf 68727597867093)) (node (node (lf 3422773267) (lf 12214362166) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 52232641470535) (lf 3211543)) (node (node (lf 12416393367) (lf 133055269191766) (lf 12416393367) (lf 12416393367)) (lf 12550758555) (lf 14832738461) (lf 3277139)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 9150666052579048063144) (lf 3359103))) (node (node (node (lf 900812294115631238) (lf 133051511095326) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360121175480811558) (lf 14027432081) (lf 13872528070709319761976)) (node (node (lf 46731190542357) (lf 14362820694) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796951) (lf 66526426882133) (lf 3309861)) (node (node (lf 102814874558611) (lf 16108003440) (lf 102814874558611) (lf 102814874558611)) (lf 516127) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 30239724199943) (lf 14564335817) (lf 68726792478765) (lf 113259361976336))) (node (node (node (lf 918828891648401546) (lf 14362632278) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703057) (lf 118211795902611) (lf 68726792364093)) (node (node (lf 47830433718279) (lf 827459) (lf 47830433718279) (lf 47830433718279)) (lf 100617260679318) (lf 16711885013) (lf 3309875)) (node (node (lf 10478164998020038606868) (lf 133057014022256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1630403) (lf 57731273252903) (lf 3178861)) (node (lf 8486322021408760414342) (lf 927853687049044106) (lf 13577380161132188794928) (lf 12483493912))) (node (node (node (lf 13892968607) (lf 100067235512366) (lf 13892968607) (lf 13892968607)) (lf 11289920812058490978322) (lf 6241853525) (lf 3187075)) (node (node (lf 118209782161559) (lf 117661569302606) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 14832853203) (lf 3178821)) (node (lf 1302685) (lf 1026937276964864194) (lf 66527500755017) (lf 3342709)) (node (lf 58827026571307) (lf 14027432077) (lf 1666395090623021106) (lf 10940022812))))) (node (node (node (node (node (lf 548883) (lf 13087506460) (lf 548883) (lf 548883)) (lf 102815948431499) (lf 52232104534087) (lf 16309313747)) (node (node (lf 1225023082331250700) (lf 117659421818926) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 102816619585683) (lf 16443416787) (lf 3293443)) (node (node (lf 118208171532423) (lf 13825294414) (lf 118208171532423) (lf 118208171532423)) (lf 833265998702641304) (lf 1810525) (lf 3342661)) (node (lf 1286289) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3449251))) (node (node (node (lf 11208302727) (lf 12483543070) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 62127843418129) (lf 136905641074869)) (node (node (lf 12013707411) (lf 12214640694) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 12617996332616565440534) (lf 3522845)) (node (node (lf 1269787) (lf 126458467762266) (lf 1269787) (lf 1269787)) (lf 8389107757) (lf 6376054863) (lf 3473751)) (node (lf 1482921) (lf 8486430125394151096454) (lf 59930564976683) (lf 3506559))) (node (node (node (lf 5033517067) (lf 12214255651) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 16174948497) (lf 136905574121688)) (node (node (lf 117110136348821) (lf 1523818) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835849238) (lf 66526426865689) (lf 3162411)) (node (node (lf 102815008776339) (lf 1015909) (lf 102815008776339) (lf 102815008776339)) (lf 4228325425) (lf 827491) (lf 3457383)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 132507057627309) (lf 9664544784))) (node (node (node (lf 11745239175) (lf 15436374118) (lf 11745239175) (lf 11745239175)) (lf 132503030849681) (lf 133605092909203) (lf 1056863)) (node (node (lf 47830836371463) (lf 15436636262) (lf 47830836371463) (lf 47830836371463)) (lf 3825655833) (lf 16711884953) (lf 3506487)) (node (node (lf 1288063580369010710) (lf 16644014200) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 696397) (lf 128108608643271) (lf 3375473)) (node (lf 7046832169) (lf 7315497035) (lf 132506990739664) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 10469810204) (lf 1335431) (lf 1335431)) (lf 837764100167843978) (lf 1504253957890457670) (lf 1099011914909499570)) (node (node (lf 1450129) (lf 126455514972206) (lf 1450129) (lf 1450129)) (lf 8929043885775664726162) (lf 14564368533) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 13825441870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116994424494424216) (lf 68725718605853) (lf 3408207)) (node (lf 352291) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 132505178595533) (lf 2039929)) (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 16443187381) (lf 118211661586583) (lf 3473695)) (node (node (lf 50029725442067) (lf 136354072559706) (lf 50029725442067) (lf 50029725442067)) (lf 103916399599773) (lf 1810649) (lf 3391835)) (node (lf 1876149) (lf 5973286983) (lf 1630362445917274154) (lf 86871082516496))) (node (node (node (lf 1663115) (lf 548899) (lf 1663115) (lf 1663115)) (lf 3288719377) (lf 63228026200147) (lf 1990875)) (node (node (lf 1237015) (lf 1523836) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 119311441764505) (lf 3359023)) (node (node (lf 120409073901723) (lf 133056342933606) (lf 120409073901723) (lf 120409073901723)) (lf 1441222253663944752) (lf 1876195) (lf 3211625)) (node (lf 127005875314855) (lf 58829979607051) (lf 1974385) (lf 9664692240))) (node (node (node (lf 13892968593) (lf 16107462768) (lf 13892968593) (lf 13892968593)) (lf 1080961229026328720) (lf 8929206032956583854226) (lf 8658067577)) (node (node (lf 87421443301523) (lf 16107724912) (lf 87421443301523) (lf 87421443301523)) (lf 3825639449) (lf 51133398278171) (lf 3375425)) (node (lf 1288081174635470870) (lf 1745091) (lf 1044962122311188646) (lf 3482023)) (node (lf 12416524455) (lf 7315496973) (lf 1085497268139327664) (lf 10201415704)))) (node (node (node (node (lf 1597579) (lf 131951865233436) (lf 1597579) (lf 1597579)) (lf 4094009387) (lf 13893198023) (lf 66528306159669)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 48934106587159) (lf 3457297)) (node (node (lf 48932092846089) (lf 126458199326806) (lf 48932092846089) (lf 48932092846089)) (lf 102816351084699) (lf 14832853197) (lf 3539279)) (node (lf 1400995) (lf 113812943986823) (lf 136905372803241) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 126454441230366) (lf 22541666230281) (lf 22541666230281)) (lf 11142112670088899674150) (lf 14027448465) (lf 13872528070710125199448)) (node (node (lf 7748434236364146507923) (lf 1523779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857885867424759956) (lf 118761685827734) (lf 3195173)) (node (node (lf 10404098780955983101962) (lf 868453) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 103915929829532) (lf 1859683) (lf 3539291)) (node (lf 56628003282983) (lf 14027399367) (lf 62129722712141) (lf 12483428368))) (node (node (node (lf 112710479093899) (lf 13825064995) (lf 112710479093899) (lf 112710479093899)) (lf 7583703085) (lf 102157552558725185994768402) (lf 68727329366109)) (node (node (lf 30238650343447) (lf 14362894422) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135830) (lf 136903762043081) (lf 3162419)) (node (node (lf 1286173) (lf 16241279082) (lf 1286173) (lf 1286173)) (lf 614467) (lf 1892455) (lf 3391851)) (node (lf 127005875298439) (lf 120410282221707) (lf 62129454063665) (lf 10939990040))) (node (node (node (lf 11745353863) (lf 16644333688) (lf 11745353863) (lf 11745353863)) (lf 63225610018867) (lf 6241820755) (lf 1056889)) (node (node (lf 118208171548823) (lf 16644595832) (lf 118208171548823) (lf 118208171548823)) (lf 8120639513) (lf 12765570287955624935450) (lf 3506497)) (node (lf 10671579287) (lf 1745101) (lf 66528037642343) (lf 3424627)) (node (lf 15637815465) (lf 13758980237) (lf 1666395641519816786) (lf 10201563160)))) (node (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 4094009357) (lf 44535523155985) (lf 68727597867061)) (node (node (lf 5570256915) (lf 13087719478) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 12617996333166656897094) (lf 3424537)) (node (node (lf 14563877013) (lf 136353804124246) (lf 14563877013) (lf 14563877013)) (lf 846779546229620890) (lf 995415378645057692) (lf 3293523)) (node (lf 1384611) (lf 118211393151111) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 1138699) (lf 136350046027806) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 132505178579089) (lf 136905641238745)) (node (node (lf 86321931657363) (lf 14631256154) (lf 86321931657363) (lf 86321931657363)) (lf 31339772698647) (lf 48934106603545) (lf 3326245)) (node (node (lf 120407060603027) (lf 16241279077) (lf 120407060603027) (lf 120407060603027)) (lf 4228309039) (lf 1035953273856082082) (lf 3342691)) (node (lf 56628540203047) (lf 15638077641) (lf 68727060930637) (lf 117657408552976))) (node (node (node (lf 10671497355) (lf 14630469667) (lf 10671497355) (lf 10671497355)) (lf 97318524526737) (lf 120410819158163) (lf 14020102025498824900700)) (node (node (lf 47832447000599) (lf 1876035) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 14564368537) (lf 3391797)) (node (node (lf 10478164998020038606860) (lf 136355548954736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1663171) (lf 1612345848116297798) (lf 3244397)) (node (lf 8486322024707295297670) (lf 981896882577490058) (lf 13577380161131920359472) (lf 10201096216))) (node (node (node (lf 783713206245867654) (lf 12483674158) (lf 783713206245867654) (lf 783713206245867654)) (lf 102816619602099) (lf 7852499029) (lf 3195139)) (node (node (lf 100615985488019) (lf 119860592590926) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297257) (lf 121510733439131) (lf 3195205)) (node (lf 1302681) (lf 1630279) (lf 66527500754985) (lf 3252619)) (node (lf 58827026554891) (lf 15906611405) (lf 16443662563) (lf 95667980976156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eca4b4c4630961 0x157a4b5c25d04a2 0xdf24b6c35506b6 0x25ac2ef496f877a) (w 0x25ce3cf874092e3 0x1e7c35449758dde 0x1bba4bcc6ef12ef 0x1a3c3c4497b8f3e)) (q (w 0x1be24bec7470c72 0x1a4437b46f98d26 0x1e1237bc6b1069e 0x2606379897f8f0e) (w 0x1daa4c1c34f0c72 0x177c4c2c7850f0e 0x9741a749878c72 0x18ec349878a9313))) (q (q (w 0x13641be498b8d66 0x26363cf86ce89b3 0x263e19d833910f9 0x19b24c8c5770c6d) (w 0x18ea4c9c6950f3a 0x1e7c3ce499585ee 0x26664b98780932f 0x266e2bb89910abe)) (q (w 0x67438287390d79 0x1a3c3a3499d86d2 0x1e244d0c565133f 0x265e4cb87808f13) (w 0x18e24d1c9910cda 0x25ec36749a58f02 0x5e60bc882e8d9f 0xb5a4bec97d0ac1)))) (q (q (q (w 0x7cc2d149a785be 0x26ae1f8896e9353 0x1e744d6c79f0ecd 0x26c634986b2935f) (w 0x8da34cc73b0d31 0x9441a749b3837e 0x26de3d3866c936b 0x1acc33686930f51)) (q (w 0x1b443b786ae8d67 0x26ee19c889a9373 0x21fa4b8c57712e1 0x18d42ef49bd8676) (w 0x24441ce89268c6b 0x1b5e3c686d6937f 0x16824e0c2e90585 0x10624e1c3bb0ad2))) (q (q (w 0xabc31649c587aa 0x17b41fd85e88c5b 0x17644d68740938f 0x18f44c285da8e83) (w 0x272633785b50aee 0xedc1d3842f06f9 0x24ac13085e89397 0xa324e6c5b30b6a)) (q (w 0x162c2f4428d8546 0x27460e9856c939f 0x23f24e9c4db0c99 0x217400e49d580fa) (w 0x1f445049d791ae 0x1c400e49d990fa 0x21f444f884913b7 0x23ec4ed889893bb))))) (q (q (q (q (w 0x1a543c849db90f6 0x27863b7871293bf 0x1cec38a49e38f4a 0x1b8e34686e28e2b) (w 0x27963c987950de1 0x148441849e7869a 0x4fc0a1801c93d3 0x50e3cf872c827f)) (q (w 0x22e4426813f117d 0x236c430801c827f 0x51409e814110c3 0x50c3c8413f827e) (w 0x24c42908920828b 0x21ec47d801c93d7 0x22e4426801c93db 0x27be218837c909b))) (q (q (w 0x27ba4f8c39d0831 0x1e8c33649ef8a2e 0x133e26784d88f47 0x1366444807d11fd) (w 0x27ce29185271221 0x27d6430807311fd 0x8ec4fbc68f0da1 0x10b41be49f98dea)) (q (w 0x20b429488fc93f7 0x14ac293882e93fb 0x148445249fd93fa 0x148449249ff9146) (w 0x1e7c3704a01922a 0x28164c0863a9407 0xb1c503ca030ddd 0x262e4c581669413)))) (q (q (q (w 0x1c92373c6910dcd 0x282e35687258f0e 0x1e7c3904a0d894a 0x1aa2508c781141f) (w 0x1b8c35646a9935a 0x285605581109427 0x212644f88490039 0x1b4450bc76f0f49)) (q (w 0x286611d86d18cda 0x8ec349c6930da9 0x286e39287108dab 0x228c50ec2e9123d) (w 0x28860e982dc943f 0x1ac2511c7950f25 0x136c32546918d22 0x1c864bd87208d63))) (q (q (w 0x1aec13e86850db5 0x245442e81b084fb 0x217637e83688d0b 0x21ee4a4887b0361) (w 0x1a2e0ce868b0d7d 0x12d235fc3391049 0x1c44424a2588ca 0x66416e4a2780e6)) (q (w 0x51c4304a29832a 0x12e2515c14f0296 0x2762516c35d06c2 0x1c32517c33b0672) (w 0x1e543974a318f3e 0x210251ac7231467 0x162c4b04a378cde 0x26c40b34a3992a6)))))) (q (q (q (q (q (w 0x28f64f086ae9477 0x28fe48d858b122d 0x290641e84511061 0x492521c99f0e4d) (w 0xb7c3254a4581e6 0x1064027807e948f 0x292e1ae83a89493 0x293641a85291229)) (q (w 0x1c42506ca0d02dd 0x14ac4114a4f8f0e 0x27a44174a51910a 0x14a4292891093d3) (w 0x74c2b849e993d2 0x20ac29488d694a7 0x253c228892694ab 0xd344bd879c94af))) (q (q (w 0x25ee194879d8cda 0x296641580750039 0x290632986511481 0x296e3ff83291131) (w 0x297640a832912b5 0x297e19e833b1045 0x29861ae83630ae5 0x9842f58227048d)) (q (w 0x14944974a63886a 0x15dc2b14a65907e 0x20fc295890c94cf 0x20fc294891e94d3) (w 0xcf437b816e94d7 0x2114441801c8def 0x28b4514801c908b 0x234c42c801c9453)))) (q (q (q (w 0x29b629c883890b3 0xa9c0654a6f907a 0x272e4e585ec8197 0x76a538c45d0969) (w 0xefc2d041db832a 0xa42539c5eb0bd2 0x1e9a301c2a90c06 0x1acc0b747a78e76)) (q (w 0x15442aa864894eb 0x29e614382d694ef 0xf042f64a7b81e2 0x1a3c3b64a7d877a) (w 0x1d563cf875494ff 0x69c1854a818f02 0x93c1a7430b861a 0x93c4fc834e861b))) (q (q (w 0x1dda4fcc66b0cce 0x1e7c3b947778f0e 0x2a0e2d985e88f3f 0x17b42f483fb0b99) (w 0x9b2542c1a903f2 0x27941a54a8783ea 0x27e2545c6631513 0x27943314a8d837e)) (q (w 0x2a463aa8790951f 0x1dca549c79f0ecd 0x1e0431e49df93be 0x198c3468796952b) (w 0x154c2e6468d8f0a 0x197c51187828f0b 0x1bbc1a54a978c72 0x2a6e3c6867a9533))))) (q (q (q (q (w 0x2a760ce80090d6a 0x18ea54fc1fd03fe 0x184c41f4aa18c2a 0x2a963ca87749547) (w 0x17e4553c79f0f01 0x2aae12485ea9553 0x1dd63ba87950e85 0x2562556c5fd0aca)) (q (w 0x2a8c4204aaf85d2 0x8e4367834c9547 0x19f433d80088d9f 0x19f651187688cf7) (w 0x2a62558c6130bf5 0x1b8616386e10d2a 0x2a6617382e90fe9 0xdf2559c2e910f9))) (q (q (w 0x6fc2b24ab58866 0x66c2a78540956f 0x1b9634786e48a83 0x18f255cc2e9069d) (w 0x26b43864abb8aee 0x1db434786f48e1b 0x12ca3b6c34f0d1f 0x12ce00d84cf01e6)) (q (w 0x1d1a267c76f0eb5 0x1e543ab46e58dca 0x26b60d9856e8eaf 0x1c6a55ec5b30bcd) (w 0x2afe37e871b8f1a 0x27ba560c613121d 0x10d429a49ef8a2a 0x1e403e88449587)))) (q (q (q (w 0x2b1e0a4884c958b 0x262633586671311 0x2b26449824f0f91 0x2b22565c4c50c79) (w 0x2b22566c23304a2 0x199c55d4ac992d6 0x2b3e2da86649577 0x2dc156848f0199)) (q (w 0xe4c265837c95a3 0x12da569c4b9096a 0x177256ac4d10726 0x1e1c3a24ad78b6a) (w 0x76c0f782d695b3 0x2b7628b837c95b7 0x2b7e01780330971 0x1062570c48b06f9))) (q (q (w 0x6ac1394ae38726 0x17ac0fb85a095cb 0x13441be4ae78bce 0xe7c25c4ae98996) (w 0x2bb6271837c95d7 0xb72577caa70c75 0x6941874af184ea 0x2bd657484b695e7)) (q (w 0x14e434a87730bed 0x2bde242837c8ee7 0x191c32682af0c55 0x2bee28a8adc95f3) (w 0x1e2a57ec4fd0969 0x131431d46d58daa 0x6941374aff8c26 0x1b94163426f84e2))))))) (q (q (q (q (q (q (w 0x184432342718ac6 0x15d432646e58aea 0x167a581c2df1603 0x2c16323864b03f2) (w 0x16ba583c1f70c99 0x10c44fd4b09899e 0x2c2e32988b893f7 0x2aea586c4350831)) (q (w 0x1b5633581bf0daa 0x29842b581f303b1 0x23dc17686d511ce 0x12ec269889f0fc2) (w 0x28b4258810901ee 0x21141b1835d10aa 0x94c00880170036 0x1f44228b0d11de))) (q (q (w 0x148446b806d0f76 0x5c00d835d11b6 0x14844eb46d58022 0x2b6c16e4b0f90c2) (w 0x1f843eb801c9623 0xd7c1b086d48faf 0x240c29189248dab 0x1a543c886649627)) (q (w 0x2454d86fc8d2b 0xe401a86fd86d2 0x46408d80bd0172 0x2434291892e806b) (w 0x67e0cf801c817b 0x2a6e430852310b1 0x2be258ac44106f9 0x228258bc6470aaa)))) (q (q (q (w 0x1f9a58cc8a50a46 0xb7258dc7e30a46 0x148447e4b1d8512 0x275a58fc9f311fe) (w 0x234a590c8590a4e 0x2462591c8d70a4e 0x1ef2592c9070a4e 0x221a593c7bf0a4e)) (q (w 0x2422594c8850a4e 0x22fa595c91b0a4e 0x1b52596c8bd0a42 0x148449346d59616) (w 0x14844444b0b922e 0x14843f34b2f910e 0xb9c3ec4b318fca 0x143c3324b3390fa))) (q (q (w 0x24aa59ac6670b6a 0x14fa59bc91b0a42 0xee41d2453f8a9e 0x166c26b86469673) (w 0x191c0fc864a9677 0xb14503834e967b 0x9f613e819c940f 0x12041f782231339)) (q (w 0x198c33282f105ea 0x1e441a5815d02be 0x5aa111c6ef0d4a 0xb5a1f7c52901b2) (w 0x1e5435546a58502 0x19b44cb863a967f 0x1e825a0c613132f 0x19b42798b439466))))) (q (q (q (q (w 0xf1c1e586fc968b 0xca40968222968f 0x134c25a42238cee 0xb14509816e9693) (w 0x19cc194834a9427 0x19dc502834a9697 0x14d40c38448940b 0x17325a6c37706e6)) (q (w 0x1a5439645cd87fe 0x16aa396c4f30d2b 0x162c2f64b4f8b6a 0x1cbe59f872e96a3) (w 0x1136229844d0df9 0x114e27284df06f9 0x18f412485750bd9 0x2cfe17b834f09cb))) (q (q (w 0x2c52576c4dd15d9 0x4b427b4b158876 0x8b42e64b538792 0x1cca5aac5ed0bce) (w 0x16c4279875b0ede 0x2d5e1ce84b88eb7 0x1dea5acc02b1491 0x2d6e39a85f70e76)) (q (w 0x1b9e16286e70e51 0x2d762508a0b02dd 0x2d7e0e7858f0ad9 0x1ca25b0c1ed03b5) (w 0x19b23d3c66d0f4e 0x1e543d04b638f42 0x2d9633687a18f26 0x1c1c1b44b678cbe)))) (q (q (q (w 0x19b450b87468e0f 0x1d063a0855e8e8f 0x1992394c73b0e51 0x297a3d0c66d0f42) (w 0x26142ec4a1782fe 0x1bec3744b699322 0x19b416287a90dd3 0x2db60c4807e96d7)) (q (w 0x2dbe25880310969 0x10625b8c41b0831 0x2dd621a8b73805a 0x143c3ca87930cc9) (w 0x2dbc1d384b08f27 0x2de6036882296ef 0xdfc5bdc4bb0961 0x10645b983a896fb))) (q (q (w 0x2dfe2698b048753 0x5aa5c0c4d30a69 0xfec29a4b8381d2 0x26bc3364b8587fe) (w 0x2e1e0c487d8935f 0xb5a5c4c5770abd 0x7bc3264b8b815e 0x15b25c6c5930ada)) (q (w 0x2e462c98b8f839e 0x197a380c70106d1 0xe925c9c5d90cfa 0x2e562b5856d0066) (w 0x15ca5cbc3a10ae5 0x191a4d4c56b1352 0x5f452d4b998b16 0x2e760f9859e9737)))))) (q (q (q (q (q (w 0x2e7e21281870f65 0x1f62382c70506d1 0x5fc2744ba185ee 0x2e9617b834a9747) (w 0x157c2b281e50b11 0x2ea62698b76974f 0x192a55fcabf06d1 0x1cec39a44e189c2)) (q (w 0x223c4d188928e6b 0x131450b87d88e77 0x2eb62658b769757 0x263a5d7c8831652) (w 0x224a5d8ca5f0212 0x1d125d9c88f1712 0x2d0c27a4745949e 0xe1c2044a4f8cda))) (q (q (w 0x2ed61ce84b09687 0x15825dbc58b0bcd 0x278c3364bb98366 0xbdc50249e38812) (w 0x2ef61bf840c9777 0x33c3b784b70e26 0x1c4e3368a750f4a 0x25c620d843712e1)) (q (w 0x32a2a0c3630a81 0x66c29f40cb814e 0xa460cc82908a7f 0x77a0ecc19503b1) (w 0x155431441df832a 0x11ae1b0846a8c53 0x150a315c5550c55 0xd741d245438336)))) (q (q (q (w 0xa3e0cc828e874b 0x82a237c36108dd 0x65c107420b832e 0x8360cb820c841f) (w 0x11b2234c36108d1 0xd84238446d86c2 0x7760ca81dc88e3 0xe9a4e1c5511385)) (q (w 0x155431643a786ba 0x8460cb82108c5b 0xf721efc35f07bd 0xd7c1ed43dd86be) (w 0x26ae1af89aa87b7 0x167a2cec5510b39 0x15442d1459f8aa2 0x17262a985c88b47))) (q (q (w 0x16822e5c5530b95 0x66414645a18aa2 0x180e0cc8602851b 0x2ce2562c0731589) (w 0x19d44c84b3986ba 0x16162a485849323 0xf421c8c3550721 0x63c10143d186ae)) (q (w 0x161e2a485868407 0x18822c4c5490b11 0x64413d46218a9a 0x7160c681c484f7) (w 0x170a2e2c54b0b89 0xd6422b45c38a96 0x8060c7820088af 0xe3a0e3c18d038d))))) (q (q (q (q (w 0x64c29e438f86aa 0x14ee0c9853a8a7b 0x27024cdc6751335 0xd045c149c18672) (w 0x2d3628d8b4c9707 0x2b4a52cc82114b1 0x63c54f4ad3945a 0x284e1a08a12953f)) (q (w 0x11325a3c357168d 0xd744e5444d86b2 0x25ee339897a9397 0x22111c33d0445) (w 0x1a2400446878d0e 0x19fe33f80088d13 0x22340c6810011 0x1ad40ce40098d06))) (q (q (w 0x1ad635b819c8d07 0x67235bc6b90339 0x1af40ce46b98d76 0xa8636f82a0833b) (w 0xda235dc6ff06d1 0x1ea433643698e06 0x19b63d2866c8d7b 0x1a7a150c7950541)) (q (w 0x1dbc34b469f8f0e 0x1a6e37d869a8d2f 0x1a9a350c6fb0d41 0x1e3439e46a78df6) (w 0x1b063c686c08dbf 0x1b62363c78d0d8d 0x1e3c33f46d98f1e 0x1ad63c786b48cff)))) (q (q (q (w 0x1a0235dc78f0d75 0x1dfc35b46818efe 0x1bee3bf87008d6f 0x1ae2004c7650011) (w 0x1d941b446b98eca 0x1bfe39c871e86d3 0x1c12343c7390d0d 0x1bb436247018e72)) (q (w 0x1b3637686cc8d8b 0x72344c6ed0d11 0x68c00e4195832a 0x66e0cd801c8347) (w 0x720cbc1970039 0x68400e41998332 0x1bb6429801c8343 0x72381c8630039))) (q (q (w 0x219c00e47059042 0x1ce6439801c8e3f 0x7239ec86f0039 0x21dc00e47658ffa) (w 0x1dfe435801c8edf 0x6c200ec7b10039 0x540d8400f801e 0x6600c81b0802b)) (q (w 0x14f20d8c8550361 0xd6c29d453d86b6 0x14f62a3853c8a77 0x14fa29dc5470a75) (w 0x153c2a1453f86c6 0x1e1e0f989c28a87 0x1bb20cdc3630335 0x2384381435386a6)))))))) (q (q (q (q (q (q (q (w 0x6c647181b08ddb 0x1c7a381c82b0e09 0x23cc39c470591ce 0x1ce6477873c8e3f) (w 0x1dba39ec8070ec9 0x23ac3bf476591ee 0x763dd801c8edf 0x157a3bfc5291705)) (q (w 0x28cc5b1478d9486 0x1e561bf84188f1f 0x19b43d2c9e1081d 0x1ec61e48b428f53) (w 0x22123feca330e1d 0x201e20d84350f62 0x8b40d285a10bd9 0x214e57388218f0a))) (q (q (w 0x21fa146c2cd0519 0x42455948558ca2 0xd2431c48639046 0x1e042ed866110cf) (w 0x2d8c4c98a7f1446 0x9c0ed486b8cda 0x21be01582dc804f 0x21ce00a800f0331)) (q (w 0x2d1243bc2f71695 0xffc2f548e38792 0x2ace17b834e9387 0x2d0e2be857f1339) (w 0x2d1600680af1621 0x17725c1c9930ddd 0x1cbc0b64bbf935e 0x18ec50884a08e5f)))) (q (q (q (w 0x2f065d185349423 0x103a5e1c3d30751 0x4b43bf4bc59436 0x2f2651e816c978f) (w 0x13c1ef4bcb881e 0x22125e7c419179b 0x60452f4bd1976a 0x17b4116878497a7)) (q (w 0x133c3364bd58bce 0x2f5e4488893169e 0x1d9c5ecc25d0bb9 0x2a465488b4e97b7) (w 0x106c21b896b0bb9 0x2f7e193868a97bb 0x2f864b58a5b0699 0x1bf25f1c6231731))) (q (q (w 0x2ed25f2c3890702 0x26bc2ec4be788b6 0x2fae20d840a97d3 0x17725f6c50f16a5) (w 0x1a545a94bef94fe 0x1a563ff8a5b0a1e 0x1ffa5f8cb83069d 0x2bc2354b9f973e)) (q (w 0x2fd6026820c97e7 0x17745fbc67d0cc1 0x1a5634a882297f3 0x2fee1a789810c79) (w 0x17ac2f382490aea 0x64007884497fb 0x1acc0b54bff802a 0x10945e4840a8d67))))) (q (q (q (q (w 0x224c2da87a09793 0x3fc16b47a19122 0x162c5aa4c018516 0x2efe2da8bbe9807) (w 0x12e2602c4670971 0x13745f14c078746 0x17dc4ef865e9813 0x302e30985390b6a)) (q (w 0x1c42606ca230cc5 0x1032607c5f70eee 0x1ff42794c118716 0x148c22888071827) (w 0x201e21a88850792 0x197c60aca230e85 0x2ece29c85b51766 0x2f4260bc14509e9))) (q (q (w 0x2f464448b2f0a46 0x1cb2508c0df1421 0x1d2260cc5b50792 0xe1c2af84f30e6a) (w 0x16cc2f54c1b8792 0x302e6058890983b 0x223c44986131765 0x30366068b629767)) (q (w 0x12c41bf8bb31121 0x223c6058451110e 0x2eac24f4bb39126 0xdfc3c88a0f1326) (w 0x150c2da89a90cbe 0x223444184511122 0x215444a88970c26 0x16d44484bab9126)))) (q (q (q (w 0x2ec44c94c0b8cbe 0x2ecc5d58887096a 0x184c4498c0b0f22 0x141c42a8895112e) (w 0x21f417686389757 0x3dc08485770fb2 0x2ebc5698823111e 0x2eac597852517a2)) (q (w 0x224c605879712fe 0x2224242848b0a0e 0x225444b86130a2a 0x22341be889910aa) (w 0x1e5c32f4bab9106 0x17dc57387770b66 0x11444488539100e 0x225444b8613111a))) (q (q (w 0x16825d9c88f10aa 0x2b9c5ea85cd034a 0x221c5bb8c0b886a 0x121424585071766) (w 0xdf444c85151112 0x2ece5d58883111a 0x13cc2fb85a50cbd 0x50c3cf85a59446)) (q (w 0x307e30987810f06 0x88c096814309e9 0x13043ec817f1046 0x15d460f8637098a) (w 0x1144448853117aa 0x210c440888b110e 0x222428d87ff0a0e 0x225444b86130a2a)))))) (q (q (q (q (q (w 0x22341be889910aa 0x218a111cbab1106 0x1e04519863917da 0x15d45d8899316c6) (w 0x2214448853117aa 0x2ecc1118bb5096a 0x146c3ff84850916 0x225c30985151112)) (q (w 0xdf444c8855112a 0x88e5d58883111a 0x88c5e88c0b175d 0x1454242848b1756) (w 0x88e441888d06fa 0x218e3cd86f906a1 0x296c0c0866512d6 0x2eae16f889914be))) (q (q (w 0x16d45d583290f41 0x226428388931122 0x2f341d44bab8ffe 0x14e44038c1b110a) (w 0x2eac5cc888f1122 0x146c283888708a2 0x215444a85151112 0x88c32385750c96)) (q (w 0x22341be848b0922 0x1c342044bab9106 0x60434a4bb38bb2 0xf245d984250f66) (w 0x2ed444288910b6a 0x15d44468893160a 0x1a56258837f0c8e 0x157c56c8bb10f45)))) (q (q (q (w 0x2e6444788910a72 0x12c425a837f0d2a 0x146c44c84851756 0x215444a85151112) (w 0x124411186470aea 0x220c446837d0916 0x208c0808ac48447 0x14945e88baf096a)) (q (w 0x12144448223165e 0x22341be848b0a2a 0x1c841a742239106 0x131417b80d90942) (w 0x25ac52f87d91046 0x1a560c3818502fa 0x1c864db869102d9 0xca45d5c9e70cc5))) (q (q (w 0x1f625d7c6130a1e 0x1e6c0c486f910ee 0xca45d7866312d6 0x12da43bc6130a1e) (w 0xac0ca4bb3819e 0x28461768a1097a3 0xca4346c68d0c75 0x2d72605c6130a1e)) (q (w 0x17da60fc4c501b2 0x302c3ff4c21954a 0x131452f82f702fa 0x1c82611ca170fb2) (w 0x61441187ff025a 0x364250472182fe 0x1d82612ca0f1046 0x16123b0c5c30e02))))) (q (q (q (q (w 0x2a3a613c6b50e9e 0x1ffc52d8b4b0a1e 0x184c389882302fa 0x133c393471385ee) (w 0xe1c29c849f0b56 0x2d3a547c4510792 0x184c29c89911502 0x26dc38a8bea9503)) (q (w 0x25fc3778b3e97d7 0x1db2614c6ad12ee 0x1f644b8896b05ee 0x19ac29a817f0302) (w 0x2b0c44985251046 0x1c823b6c523110a 0x302c44c4721942e 0x208c52f8c1e9857))) (q (q (w 0xbdc61587ff02fa 0x114439087d9098a 0x307e1e488908e43 0x2ec444883c913c5) (w 0x221c25884b506fe 0x22624f1c8850e42 0x21dc44c4c239846 0x114434a87ff1846)) (q (w 0x2ec44d746959126 0x2ed425a888f12e2 0x2b0c4498695110e 0x1a5629a841b13c6) (w 0x25c644883c917d5 0x10224f1c88514be 0xdfc1e4850f1826 0x2ec425b88911132)))) (q (q (q (w 0x2fac389889897d7 0x5f40bf87ff0fb2 0x14d420d888513c6 0x1c8444386950896) (w 0x215444a8223112e 0x2f742da88988e27 0x297c44889930ece 0x2b1456188930a6a)) (q (w 0x1c84443845d0e26 0x220c446837d0d2a 0x88c42a8895112e 0x1c4e329887e8d2b) (w 0x1a5634a89e39112 0x17062e085bf1339 0x3092615c2750bf1 0x18ec3ff878102fa))) (q (q (w 0xbdc22886131816 0x221c3ec89e31132 0x1a5425d84cb09be 0x225c441888d06fa) (w 0x26a226fc855112a 0x223c1ce86958a86 0x132c442876d1586 0x21544448b2f0a46)) (q (w 0x88c441888d06fa 0x2eea26fc4df112e 0x1c4c26f476d8652 0x2eee2c58b9489bf) (w 0x220c2498807111e 0x12d2403c855112a 0x2fac5d88c258896 0x1ffc2878807110e))))))) (q (q (q (q (q (q (w 0x150c44c8a5f02fa 0x21545e984491122 0x220c446837d09ba 0x2212403c8850836) (w 0x137429a880712e2 0x88c441888d06fa 0x296c3c9480789be 0x2f740be87690ffe)) (q (w 0x224444c85b514be 0x16d44d78bdc8ed3 0x1da644987691122 0xd3c347c68f0bbd) (w 0x2b0c3b488988f27 0x13741118535100e 0x137c441888d06fa 0x7642b6476993c6))) (q (q (w 0x150c2c58b8d0212 0x11645bb84b516de 0x148c0c088890892 0x21544428a511652) (w 0x22341be84dd0a6a 0x279c59a48079106 0x177a4b8c66b0652 0x288c53f86630dca)) (q (w 0x143c1a686f10dea 0x1b963ff889914b6 0x1b92347c68f0699 0x1494411817d12d6) (w 0x10dc20d866b1112 0x137456188930a6a 0x137c3b488070e26 0x220c446837d0446)))) (q (q (q (w 0x4b428784f48447 0x1b9605a8b4489bf 0x201e5bb876988de 0x6144b58ab30fb1) (w 0x2f6c518840893cf 0x26a421285b506fe 0x29461e4888d1126 0x5a431c81150c6d)) (q (w 0x1cdc39889b112fe 0x218a0b4cbed025a 0x208c5cd866305ee 0x1ffc2ba824902d2) (w 0xffc28e8b550bd6 0x294421d85350a0e 0x150c44c88070c26 0x1f643d988871122))) (q (q (w 0x263c50b8bd31846 0x88c1bb888d1106 0x215444a8897110a 0x61c4f341699112) (w 0x1af43ff86f9100f 0x9245d7487790ee 0x14742f587ff13cf 0x224c21d853507fe)) (q (w 0x88c0b4889910ee 0x215444a88971112 0x21de5ad84f282d3 0x179a50bc02d0971) (w 0x25fc31b8a518aea 0x297a559c4f30e62 0x1c241c84b2982fa 0xfc45594b5b8d76))))) (q (q (q (q (w 0x22345ff4ab3878a 0x2f4e0d9856c9737 0x197a3b1c68b0ec5 0x2bc2374bdb8b6a) (w 0x170a5eec4b70962 0x16342b545c38ebe 0x2af62ba8abc8ebf 0x12d25f5c5370bf1)) (q (w 0xedc2f34bff819e 0xe242074c238776 0x30be15e827a985b 0x115a5f5c27517d5) (w 0x30c62fc85f70142 0x12da603c10b180d 0xf942d54c3386fe 0x1a2c3a94c3587da))) (q (q (w 0x2afe55f8c30986f 0x2f6a61cc03f0cf5 0x32c0924c3b8c26 0x15cc1dd856c8197) (w 0x2946528855e987b 0xd3a61fc3a3096d 0xf045ea4c418dde 0x31162d985ee9887)) (q (w 0x225c38987211111 0x127a390c895110e 0x36453a4c47870e 0x1c8642a87209893) (w 0x2e925d0cba11681 0x201c5f08b8714b6 0x224c35e86f9100f 0x12ec26a8ba0970f)))) (q (q (q (w 0x110421d82229743 0x201c4494ba58a6a 0x1af437c8ba1174a 0x225c44c88950e42) (w 0x146452d8c0c8e43 0x225430987210a0e 0x2f72403c8971132 0x2f725d2c373076e)) (q (w 0x31125f0c3730732 0x18e432f82490aea 0x1be44bf8a23069e 0xbdc35e87a316c6) (w 0xdcc28f81850fb2 0x14bc298816906e2 0x226444a8613080a 0x1c845c38507112e))) (q (q (w 0x5a642a8897100e 0x16361b8858d17a9 0xb52390c0cf1849 0x41c25b48078512) (w 0x30361dd8af8970f 0x15b42b5803303b1 0xb6c1518290988b 0x4140eb8c4b85ba)) (q (w 0x2ef65de84b6989b 0xdf2627c59506f9 0x15aa266c4d7099a 0xee45ca4c518b22) (w 0x124457c4c538ad6 0x315e2c58b9918ab 0x25be24583f912dd 0x31661b9859515f1)))))) (q (q (q (q (q (w 0x217262dc62b0c95 0xefc57c4c399872 0x1b1c1004c5d86e6 0x15d457c4c5f8d06) (w 0x1e8c3bb85f698c3 0x319614382dc98c7 0x18aa633c2fb0c95 0xbfc3264c698566)) (q (w 0x31b6112826c98d7 0x31be1b983770445 0xfc61f883f31701 0x31c62cf81a70c55) (w 0x197a5cfc50f173d 0x17645cf88e30be6 0x264c5eb87670f22 0x16d44f183c9112a))) (q (q (w 0x15d42c588911126 0x31bc0b4888d15f2 0x2f744434b9f9132 0x16cc528837f070e) (w 0x2b643ab8b150b56 0x14e43d18b6317ae 0x220c44c8b9f111e 0xf2444a84eb111a)) (q (w 0x294663789e31122 0x1e9c5cfc451188d 0x4c428586fc8f4f 0xe04411817d0ffe) (w 0x127c27c80d301b2 0x1ca439a8c2d0942 0xf2447189b70e2a 0x221c3ec84511122)))) (q (q (q (w 0x2bb426984e707c2 0x22544f18a510976 0x2204445888d1106 0x17aa0b4c1691086) (w 0x1894633450b8836 0x278e06b816a9087 0x5a2528c3250695 0x2e0c5a5416990aa)) (q (w 0x30b61e2879497af 0x283c0a1849f09e6 0x319e1ce856a988f 0x31ce20c83b90751) (w 0x223c63ac5390abd 0x31de20c89f106fe 0xe7c63cc029096d 0x31f6243837c98f7))) (q (q (w 0x31fe2cb858b03b5 0x320630d82770bf1 0x320e1b9839317b9 0x2da642c10316ad) (w 0x184c33140c38186 0x322622584b8990f 0x1a2a645c6bb0e11 0x1582646c25704b6)) (q (w 0x18e2647c57f0376 0x3a40b74c918576 0x325601581d89927 0x106264bc3f315c1) (w 0x40c25a4c998776 0xfd42f34c9b88ce 0x10bc2c589f1193b 0x32862548418993f))))) (q (q (q (q (w 0x2f5255ac42f1569 0x328e1be84330b2a 0x12d2571c43315c5 0x7d42f64ca588ce) (w 0x32a65e689f0994f 0x2082655c393179d 0x32745ea482187ea 0x20864108ae6993b)) (q (w 0x2f52656c0f505ad 0xdc43278bcf0776 0xfcc57b44338866 0x32c636d827a995f) (w 0x2f52659c58b18cd 0x105c2824cb58aea 0x157a65cc4b9196f 0x75c5cb4cbb8766))) (q (q (w 0x32f6241846e972f 0xe7425b80af1769 0x2cc0558b56997f 0x15ac1e089a89983) (w 0x1dee394877a9987 0x762628c39518a1 0xbfc3244cc583da 0xfd420c4cc78b26)) (q (w 0x332e22884a09993 0x1cea666c451093d 0x184c5024ccf8c26 0xe4c23384b099a3) (w 0x3642288b5c99a7 0x134c5d0889696bb 0x2e8625d8b5d110e 0x2252624cc49110d)))) (q (q (q (w 0x22245d08cd590aa 0x208c3898ba18fb2 0x27ec29a817d030a 0x22340b4888518de) (w 0x129a66bc8991106 0x292266cc4f3146a 0x1f64624839318f6 0x14bc0be81851046)) (q (w 0x27ec66b851d0446 0x22340b4888518de 0x1a52624c1871106 0x2b9c667469586e2) (w 0x27ec269839d112e 0x22340b4888518de 0x1a52667c4bb1106 0x5a4442873b073a))) (q (q (w 0x1a5644b8883111a 0x23c5ac817516ad 0x2acc2f585730896 0x10641fa88210a86) (w 0x333c2d98b668e77 0x225c30986950e76 0x27ec26984d115d2 0x22340b4888518de)) (q (w 0x222428785f11106 0x12ec62487ff1132 0x2b245d08b788d2b 0x16cc44b85eb09ce) (w 0xd3433286130492 0x1bbc3c88a5b0cc6 0x1a544438451188e 0x221463789fb0976))))))))) (q (q (q (q (q (q (q (q (w 0x143c441888d02d2 0x31243ff88991112 0x31dc63088968d2b 0x2b6451188911876) (w 0x143c44987a316c6 0x17c43ff88991112 0x14d4624851f07e6 0x223463789fb0d2a)) (q (w 0x1cee0b488851106 0x15d4448874718ed 0xfcc5c2873b0bce 0x1a5429a8c490a3e) (w 0x220c4468c6f13f6 0x1e8239dc169110a 0x2264444850f14b6 0x225a3a3cc490ffe))) (q (q (w 0x1d1c62b85eb13ce 0x2e141f9873b0752 0x1a5429a851f06e2 0x221463789fb1112) (w 0x1ffc441888d02d2 0x5a644c85f11892 0x5a234ac5010831 0xe5434a41698e26)) (q (w 0x5a60b48cd48e27 0x5a239dc3b9179d 0x1ec20b4c8990ce6 0x2fb23a3c3c91826) (w 0x3084391472f8e5e 0xdf41ff85e68f43 0x22362c5856a9107 0x18aa4f3c64f15f1)))) (q (q (q (w 0x69c3248ab3891a 0x2e86159864896f3 0x1a325fcc66917f1 0x168a346c6690c26) (w 0x652610c3c103ee 0x12da623c02f015e 0x135425b4c49873e 0x31de17b88b298c3)) (q (w 0x2942667c3291169 0x9343414a5185e2 0x4d43434cd58496 0x146c1be4cd78266) (w 0x337629a8cdb8a3a 0x337e125824d0339 0x22a400c80151091 0x333e667880099c3))) (q (q (w 0x3312671c6130bed 0x3382662c02b0486 0x122c56e4ce1801e 0x3396107824695bb) (w 0x15b2506c0d91419 0x120c5f94ce78396 0x33a65078a9497e7 0x2f161c38bc5173d)) (q (w 0x28d627c8a35093d 0x33ae0a581471091 0x33824bac9750ac1 0x15dc5fd4ce19152) (w 0x26642b14bfb84a2 0x7cc0ee49998c7a 0x33be0e5824699db 0x5b2678c3ff15cd))))) (q (q (q (q (w 0x2082679c12d0a4a 0x12c2824c439886 0xf6420c896f19eb 0x315662a864699ef) (w 0x31c657c8c711609 0x17da67cca930bb1 0x33f62b28cfb8eea 0x33fe2588c47096d)) (q (w 0x2a323bac7750bf1 0xb9c5034d0185ce 0x2826504834e940f 0x2bac681ccbd096d) (w 0x2b40cc4aeb873e 0x341e1dc83a69a0b 0x1194684c4b9096a 0x343610b8a9c9a17))) (q (q (w 0x281e3358667140d 0xb6a687c3dd0a09 0x2a643704d1183a6 0x2822370c66b0cce) (w 0x7cc0ec4a0985ce 0x1f5a689c56b0ae6 0x15ca68ac7e50202 0xdfc2b24d17873a)) (q (w 0x346e1ce8d129a33 0x53c563c14d158d 0x7bc14882d69a3b 0x347e62581db034e) (w 0x2a72690cd030971 0x17da691c1c1036e 0xe4c6384d258a72 0x18445fb85da9a4f)))) (q (q (q (w 0x2fde326864b0aea 0xe3e1aa8c8b071d 0x1f72645c6530f6d 0x15d42b04d298ca6) (w 0x34b6329889a9a57 0x2a942fd4d2f914a 0x154463389349a63 0x194c4624d338a9e)) (q (w 0x34de0df88c49a6b 0x15442a985e71279 0xf041dd84b69a73 0x16c43ab87429a77) (w 0xb46834d3d8aca 0x1922683c4b9096a 0xac6254d2b9a56 0x12ec6194d3f9a3e))) (q (q (w 0xac01685729867 0x350e30986389a83 0x12d26a2c5eb1191 0x17f26a3c45d0916) (w 0x3fc4eb4d49954a 0x13144ca4d4b820a 0xb540828d04932b 0x162c2b64d4d85b6)) (q (w 0x199c06f8a089a9f 0x1f04598824f0cd6 0x14844f4818102fe 0x24a454f86ce9aa3) (w 0x248c262863b0c3e 0x1bcc4bf852111b2 0x93c3358667069e 0x120401c85c08d9f)))))) (q (q (q (q (q (w 0x162c08c811b166e 0xa6432586490976 0x236442f89230c22 0x1aec38c842a8903) (w 0xe404385c10857 0x144408c811b02b6 0x170459b40398a26 0xe425d84c31586)) (q (w 0x217c4918b1f13e6 0x1444283852111b2 0x2cb4328892c8073 0x198a08dc2770233) (w 0x148433384810072 0x162c2ed8b368073 0x198430886490aea 0x1b3c497811b0072))) (q (q (w 0x37c50385210652 0x1bcc34f86f11446 0xd3c37a869714fe 0x93c335866705ce) (w 0x46613c81188073 0x37c50389310072 0x20343e08b31049e 0x2c2c0be818102fe)) (q (w 0x35440df81bd036a 0x2cb201cc52113d2 0x3fc16b815b850e 0x1e4430448193d2) (w 0x27a401c88a50902 0x2c3a01cc521163e 0x12064f4810501fe 0x24b434fc6131261)))) (q (q (q (w 0x248c08c8a9e8d77 0x6cc578411991b2 0x24a408c82388d9f 0x46c0da81bd131a) (w 0x2cc406f82c51aa2 0xd3c3778a0302fe 0x199c0c087c1049e 0x19ac4f4803905be)) (q (w 0x6cc11d41198a42 0x56c4fa411b8cd6 0xb7458f89f300f2 0xd3c377898d0236) (w 0x19ac01c82df0cce 0x12040c087c1049e 0x27a42908119114a 0x4663288b2c8073))) (q (q (w 0x2c7c4f480730071 0x46e3338aca8073 0x520adc3bb1495 0x124429a41bd8462) (w 0xee452547198c96 0xd3c4c08aba93eb 0x19ac33382f7098a 0x148401c84d89597)) (q (w 0x2a7201cc9f313d2 0x572029c05300aa 0x17e202ac12f0172 0x134c4fe40b98a72) (w 0x27ce1c3840c89b3 0x258254ec4250bbd 0x2d2c3fc4af18cf2 0x80434386ca965b))))) (q (q (q (q (w 0x54007871e9aa3 0x3c4264d539282 0x102a6aac8c3002a 0x10946a247fd8ffa) (w 0x6541234d458836 0x6c400a800f032e 0x91c0258bd09aaf 0x35661a0889a97a3)) (q (w 0x356e18f8651051d 0x355a6accd59104d 0xcf435f4d578032 0x13fc242846e8d7f) (w 0x3c00a870289ff 0x10944c34d5d906a 0x1ec41b882d0aee 0x102a4c3c6691a82))) (q (q (w 0xf2456b8d5f8e1a 0x29644168d61884a 0x9843d7883b130e 0x19ac3348d5d04be) (w 0x150c41c824905be 0x184c32988311056 0x209c328883d1082 0xa1c112831e9ac7)) (q (w 0x20d44138d630032 0x20d400c8d5c9ac7 0x143c4318ace9abb 0x261c38148638652) (w 0x184c43187f90282 0x20e42a1883d1062 0x19a432886531082 0x218c3fc49879056)))) (q (q (q (w 0x210441c8831027a 0x1ebc41d8653130e 0x8a412f82611ac6 0x209c16f86690492) (w 0x1cb24c3cd5d107e 0xf24194882f1482 0x1fe468385b50a1e 0x4f405988391062)) (q (w 0x19ac334831f0ca6 0x358e4168d5d040a 0x20f45378aa312f9 0x25f641f86690ca2) (w 0x20dc0d9883f0aee 0x3574102824703a6 0x20bc52084f49acb 0x12ec3c884b50286))) (q (q (w 0x302c28783290cc2 0x20f441887f91546 0x49c5e8813d0166 0x8bc18f86510ca6) (w 0x359441d8a730b66 0x74c16782cb1082 0x19ac3348987048e 0x20d441f882b05be)) (q (w 0x261e4138d5d040a 0x29bc5518aa90c71 0x19a413a8289107a 0x261c52f4aa9907e) (w 0x1afc17e830105f2 0x35961308bd0930f 0x358633586691ac1 0x1e124c3c33d130d))))))) (q (q (q (q (q (q (w 0x359e2f485ed07f6 0x68a4c3c17f130d 0x33f26b4c07100ee 0x76a6b5c38708a2) (w 0xe926b6c02b00fa 0x7bc1234d6f987a 0xdfc2b94d7183ea 0x35d64d087329ae7)) (q (w 0x11ba6bbc25d1ac1 0x301c6834d798ca6 0x35f646180189af7 0xc3a6bfc24505b9) (w 0x74c0414d8189a6 0x35b26c2cd071b07 0x34ec57c4d8796ae 0xc3c6c084b7074e))) (q (q (w 0x119c4c388c31b13 0x2d416e81ef08ba 0x1c4514807d1a0e 0x34ec2d04d8b8212) (w 0x363e58a85ec9b1b 0x224608803700a5 0x1d9c34d8a31010e 0x9742bb85df0ee2)) (q (w 0x36346c788c9084a 0x362c14982fb119a 0x254516866b0cd2 0x212c46088c3116e) (w 0x1edc45d89870fba 0x1174462880300d6 0x2d416e824303de 0x1c4514807d1a0e)))) (q (q (q (w 0x150c2b640378212 0x25fc31e857500a7 0x19a4212840d0e22 0x12ec3db88bb0cd6) (w 0x7e46c74a31919a 0x362e265830f03ea 0x134c6c58a311191 0x2d425a84b906fe)) (q (w 0x74c16e82a30516 0x424516898705be 0x28c6035807d1186 0x28a4518817d006d) (w 0xde4de810900e2 0xde01b80771379 0x102a518c3c90811 0xdc4dd4d8b8792))) (q (q (w 0x1ac038801c806f 0xcc6814d8d80ee 0xaac6c44adf95be 0x361418f845d08ce) (w 0xb740f781d3048a 0x3626009800d050e 0x1ed2568cad10969 0x1f0c6c48d918672)) (q (w 0x51c080807d00d6 0x364e01b89871b1a 0x4044c3831915a1 0xdc1048077032e) (w 0x365e4c3830a9b2b 0x365c2698b3d060d 0x22b26cbc9870c56 0x35dc4574d998672))))) (q (q (q (q (w 0x366419c88a5116a 0x12dc69d83a71732 0xabc51784d30c8e 0xdfc3d28732945f) (w 0x28bc18547a589e6 0x194c6c989871b2e 0xb7403e8101006e 0x117405a8101048a)) (q (w 0x1dc0cb8d9508ce 0x28a2517c0370412 0xce444f8d778212 0x82403b8a2f0036) (w 0xce46754a2f806e 0xb726cac1471452 0xc745174d9783a2 0x2772517c17d006e))) (q (q (w 0x277611980770672 0x277408480771451 0x361463249dd80e2 0x134c1854d99801a) (w 0x364c04284b51b32 0x40401b807d00e2 0xcda6ccc98713ba 0xc1c6c481ad02fa)) (q (w 0x2d418f82ab1ae2 0x51c080807d1b32 0x364c0428a2f13ba 0x319a042c037130e) (w 0xdf24eeccbf0c8a 0x6040414a2f88ba 0x4c0ed8d8993ba 0x28b43288543001a)))) (q (q (q (w 0x191a6c9c1ef061e 0x121c24184b70ad2 0x360425a4d9988de 0x194c01581db1b32) (w 0x36660f7830f0ca2 0x366256fcadf1451 0x263c08489871b26 0x2b7a6c9c037010a)) (q (w 0xaac18f814b028e 0xdc32986511b26 0x2144c782cb0212 0x17c0328a2895bf) (w 0x7e42b640658212 0x364e25a8d071b02 0x15b45cc81f9061d 0x12dc29a83a70892))) (q (q (w 0xddc2438483090a 0x1cc6c9846f06e6 0x340c6bd4d938016 0x364c5148079005a) (w 0x2c7451686530a86 0x319403282dd0546 0xdc4c3810915be 0x28a256fc085131e)) (q (w 0x42425c804d005a 0x361c0bd8d849af7 0xa1c6328ad103de 0x35ec0068013028e) (w 0x36241874ad18212 0x7bc2a1820d0356 0xa1c6328467168a 0x424516800d0026)))))) (q (q (q (q (q (w 0x2144c78adf15a2 0xb72568c987006e 0x28a40158b458632 0x263c56f8109009a) (w 0xde5688037010a 0x103a042c02d096d 0x22c2568c66b1826 0x2b044854adf8ca2)) (q (w 0x304e30989569583 0x35ee3e786130f95 0x34826c2c6131259 0xcfc4434d218ca2) (w 0x2b46ad4d879146 0x14e44554d89863e 0x366619c88aa9b27 0x22926cdc3391001))) (q (q (w 0xce445a4d9d8672 0xdc41b9851e9b3f 0x368e2da88389b43 0x369625a8b6f0219) (w 0x20ac1048067032d 0x19c03081949b4f 0x369e4158da7048e 0xdf2029c65100a5)) (q (w 0x357221ec43d0886 0x2e726d4c26504c2 0x36ae324864b0782 0x12341b98b9d0c99) (w 0x1c0a5cecdab0c56 0x21026d6c06300d2 0x83a6d7c321159e 0x6946b88db1809a)))) (q (q (q (w 0x36d62bb85da9b67 0x2646174db784a2 0x2c542c64295852a 0x102a617c37306d6) (w 0x148c1e489b70e2a 0x36ee58a85349b73 0x13da6dec3c91061 0x11141be4dbf8792)) (q (w 0x1d403d8d04888b 0x2e4a6e0c2d505b6 0x16d42d585f709da 0x20f4338883914de) (w 0x1d543cf86531062 0x9742ef88270ece 0x1ebc31188410ce2 0x10d421b89fb1076))) (q (q (w 0x184420d88351056 0x1d025c9c8370aea 0x1d142af4dc38b6a 0x20e453787b10e8b) (w 0x157a3d8c3870a46 0x341d34cfb99f6 0x121c6e2c46f17ba 0x1ec44174dc79752)) (q (w 0x13ac20d882b1b8e 0x20dc31f83bf0aea 0x2fa23d8cb93105a 0x168a5c9c6710b6a) (w 0x19140fc8be98782 0x37262c9856c9b8f 0x11ae1d2800d08d5 0x1a0a508c4c51421))))) (q (q (q (q (w 0x6ac19a4dcb8dae 0xfcc5e743338666 0x19b219ac3a91496 0x33624d0c5391342) (w 0x13143ee4dcd88a2 0x13143ed4dcf919a 0xcc67f4dd19166 0x37561df85a29ba7)) (q (w 0x375e3eb84c50ec9 0x18146ecc0b50521 0xddc22446058552 0x377629a8ddb86e6) (w 0x6526efcc5515f2 0x256a6f0c149029a 0x28a44eb4de38792 0x145c1eb85049bcb))) (q (q (w 0x12c41dd8b7687af 0x37a64cf85609bcf 0x91a60acc150ac1 0x2b41484deb809a) (w 0x1582148c2db05aa 0x33c0d98ccb1486 0x15d432282d705aa 0xb042504ded8976)) (q (w 0x267c39485fd0ac2 0x2d8c33689b7154a 0x37c633988409bdf 0xb5c4128a6f1bdd) (w 0x26dc39484a1019e 0x114432285750976 0x37b26f7cdf10be2 0x17c46f786bf14de)))) (q (q (q (w 0x332c3bd85fc9bdb 0x165c6b3477b88a2 0x12c41dd864c9bdf 0x29e607f8a789be7) (w 0xf2429c8d7509f1 0x11441c388eb0cd6 0x19440e988f30e0a 0xce403e88d319d6)) (q (w 0x51c6ca819513ae 0x6cc093814b1456 0x35d603e885899d7 0x150a6cac3391145) (w 0x124c01c454386c6 0x311e1b08c468073 0x31a25f9c4ab17e5 0x2cc27f4df58922))) (q (q (w 0x17362a985cc89ff 0x325a6a5c1091a95 0xd846574c9786be 0x36b60368dac995f) (w 0x21ca56bc67115ad 0x19bc64348738032 0x2b3e3388ace990f 0x365a665c5211995)) (q (w 0x35f46aa4df78216 0x2d4e2918b529aab 0x5b226fc52509bd 0x148c5f64d7d8a56) (w 0x2e961de8ba497db 0x2f825cfc523173d 0xdd462c4df989ae 0x29463378a5098b3)))))))) (q (q (q (q (q (q (q (w 0x36da649c5291925 0x135c6f94db78cea 0x302e3378c0a9be7 0x1e9a626c00d1899) (w 0x63c6a847a78a46 0x36ae53b8daa9aa3 0x268a6f7c1a51bdd 0x19bc5a049a38cea)) (q (w 0x2f0e1b88bc29683 0x2f225d7c66f175d 0x19c44b84bc98a56 0x2a2e3398a8a92e3) (w 0x28d22e0c54b0b81 0x148466c4a358a42 0x2d762928b5c99b3 0x33da504c3391411))) (q (q (w 0x6346914cf7802e 0x2d0e2a48b429a47 0x218a506c5291419 0x48c6c048638cf2) (w 0x2fee19d8bfa9b03 0x1ea260dc5271835 0x19bc4354dfb8a56 0x2ff633b8bfc90d7)) (q (w 0x2fda614c6771851 0x19dc59f4bf78ce2 0x21ce0d88872967f 0x320a666c5211999) (w 0xd046494dfd89ae 0x34863298d209927 0x238a61dc6751875 0x149c5e248e38a46)))) (q (q (q (w 0x1d1e2938746978b 0x3732431c25d10c5 0x149c5474dcd8a42 0x2fee33c8bfa951f) (w 0x312a50bc029142d 0x99c6c74dff83a2 0x380e1948a8a9c03 0x2672702c5390ac1)) (q (w 0x381e2dc899d8b6e 0x3826019856919d9 0x15441178d571735 0x83a5cdc5ed0bd6) (w 0x382e1238deb044e 0x1e12706c15b0831 0xe1c2b14e0f86e2 0x384e07f86a49c23))) (q (q (w 0x359a5e2c3c91789 0xa9416b4e158aea 0x28a405a8d089c2f 0x17a270cc03705ae) (w 0x254a70dc5510aa6 0x15ca70ec90f070e 0xe9c25b4e1f882a 0x74c0e48a729c43)) (q (w 0x389601482da9c47 0x2b3a707ce0f0b41 0x74c6d54e279446 0x3fc14582dc9c53) (w 0x15b461e85a29c57 0x33a667484a48b47 0x19ac33483870aee 0x38be70980189c5b))))) (q (q (q (q (w 0x38c64a9857712cd 0xddc24284490a69 0x30dc2c34e3386e6 0x38d62c586488b0f) (w 0x38de6a681d10329 0xb5252cc07b14b1 0xaa416b4e398502 0x15dc4b14e3b8c92)) (q (w 0x15dc4ac4e3d929e 0x643b24e3f9296 0x39064a2800f002a 0x28b26b7cd6f0ae5) (w 0x390e00889d71a96 0x2474722c6131241 0x39261e485b09c8f 0x183a725c03705ad))) (q (q (w 0x2ac0aa4e4d8c22 0x394670585ea9c9f 0x51626f81450cc5 0x394e20c85011585) (w 0x20b272ac0fd05ad 0x11442fb4e579b16 0x396e28e8ae89cb3 0x198272ec4fb0961)) (q (w 0x19a42da8539182a 0x397e263838e982b 0x25144a086131291 0x27b43098d529cc3) (w 0x3c00a80190eca 0x16c1184e639cc2 0x640cd45c98b92 0x39962a7800f002a)))) (q (q (q (w 0x21ca733c1d30b45 0x640ca4e6984fe 0x39b6243862a9cd7 0x39be3e584251215) (w 0x39c64b0861312b9 0x39ce40d850f125d 0x39d640c850f1259 0x15dc2fc8a930bb5)) (q (w 0x317a549c6690a72 0x63c0238e77842e 0x39ee32988309cf3 0x22ca375c6b90dd5) (w 0x39fe4588e7d8c26 0x228a740ca41105d 0x14e45c44e839ba2 0x3a1e2488c709d0b))) (q (q (w 0x32662cf83bf1931 0x31ce639835d0831 0x15dc31c4e898a66 0x1b3636687069d17) (w 0x13d410c847b0402 0xd5c335815f02ba 0x4a4344415d808e 0x97c6ae41298256)) (q (w 0x19f456b42199b4e 0x29fc56b447b959e 0xcb413f831e8cfb 0x368e6d1883a9b4f) (w 0xb5a746c03105b5 0x3a3e1448807005e 0x734748ce6905ad 0x1b241004e93805e)))))) (q (q (q (q (q (w 0x39a417d82d49d2b 0x15ca74bc8351aba 0x10341bf8e998a86 0x164c10c4e9b8cd6) (w 0xb54324827f050e 0x814123421983a6 0xbfc74b825f1d3b 0x74c21287af0432)) (q (w 0x192417d8da88433 0x86441d858b0bda 0x866413841b14be 0x3a7e0e98a6100a5) (w 0x86454e870d1d35 0x97c3d782490cd2 0x8140e982470ca2 0x2ac18f4219904e))) (q (q (w 0x29641438c651d37 0x15d410c882d1d43 0x36a4114883b1d3e 0x357410281d3048e) (w 0x86641382ff05f6 0x81412382291d41 0x21046b088309d43 0x20b43d786531072)) (q (w 0x29042504ea19d42 0x3a966d48a5e9d47 0x3a86124825f1d41 0xb52753c04b0e05) (w 0x35040fc819f050e 0x209a754c56d14c2 0x13146744eab8ca2 0x40c41f80cf105e)))) (q (q (q (w 0x1c0c1bf8e9718ca 0x35042b98ea90aea 0x209c33586690ada 0x33a64c387d305be) (w 0x13142508aa30f41 0x1c0c081882f1482 0x39a416e80cf0052 0x261c3e9866b106a)) (q (w 0x33a441b8a6f107a 0x1afc10282090a86 0x20fc7558a5f104e 0x15dc2f4883a9d53) (w 0x1e042d6863d0b66 0x19a43938a0f099e 0x20bc2628ea3107e 0x19ac6328103019e))) (q (q (w 0x1f4c16f883903f6 0x33a441b8a6f130e 0x1afc10282090a86 0x20fc7558a5f104e) (w 0x37da674cea903f2 0x209c10487030632 0x18ea751c6bf14be 0x20fc16f86691546)) (q (w 0x3a8c1228ce89d53 0x357417d8ea394be 0x209c35f82050392 0xbfc74b4ead94be) (w 0x1afc7568ea31d5f 0x3a8e4138a5f040a 0x2d12756ceaf104d 0x3ab467487030052))))) (q (q (q (q (w 0x209c10482050d7e 0x388c41d4ce994be 0x15842d685770b66 0x3aa43c089730eaa) (w 0xbec537883f098a 0x7240e98d5d106e 0x1afc41a8ce90366 0x209c41c820503f6)) (q (w 0x17c44c387d314be 0x2b82674cea3105e 0x12d425c8a2d0772 0xf245488dae95c3) (w 0x194c53788310a1e 0xcbc3fc86690ca2 0x218c73d4a91904e 0x2a44416806f0f5e))) (q (q (w 0x209c19787f914be 0x1c5421a8e569523 0x29bc41885610e92 0x15d420d86510ca6) (w 0x2a4441d85e91736 0x6cc0e988371072 0x814114822f048e 0x209c33582ab1aba)) (q (w 0x2a4619d8a5f05be 0xc7c381813d00b5 0xb2c024808b07fa 0x91c2f5823103a2) (w 0x209c10281ab1b52 0x1bc43187ae80b7 0x1c0c09e8d630ff2 0x20c441c82df0096)))) (q (q (q (w 0xb3c18f88270ca6 0x6ac54881d10596 0x22e4138a5f040a 0x20ec0458ea1048d) (w 0x2a4452f820500b6 0xec40ae405b904e 0x15842b285ad07d2 0x25cc3aa815f09ee)) (q (w 0x1e6c3c886a70286 0x1fe4194850f0cca 0x49c0258703027a 0x6cc0e882cb063e) (w 0x16c2d9822d048e 0x19a4419883714de 0x814328833b0cd6 0x20c441c8a9114be))) (q (q (w 0x86202dc8270ca6 0x16c4138e9f0c82 0x297c4c381ab061e 0x22e2628cca80b7) (w 0x8240aec04b063d 0x20bc0afc1030e06 0x18e43c08a0f0116 0x15cc06785750062)) (q (w 0x19a40e982dd0ada 0x261c3e982df104e 0x37dc0af88268433 0x12e40d98d1882bf) (w 0x2904417815f05ba 0x25cc3cf85f70896 0x209c3288a6f107a 0x6cc2258cfc87d3))))))) (q (q (q (q (q (q (w 0x12dc16e84b506fe 0x12ec262882f02be 0x29bc1f487810c76 0x20c45518219106e) (w 0x1944329883d0a86 0x39a46ae82fb107e 0x19a441a8a9100b6 0x261c3e982df104e)) (q (w 0x33a441e405b94be 0x16c420415f9d56 0x7bc0af824680b7 0x1afc02d8a5f03ea) (w 0x4400b870280b7 0x8660158e2482bf 0xfa61df83bd0c99 0xff626984e7021d))) (q (q (w 0xb5c71d82891565 0x134c2738649021e 0xa2413f862a8c83 0x16c32086be9523) (w 0x3a4c16a4641904e 0x12345598a910356 0x20d43208e8f0c92 0x190635f805b104e)) (q (w 0x33a635f805b0431 0xb6a67ecda9048d 0x33a435f805b07fa 0x2c542e385ea9a33) (w 0x39a46d48aed09ba 0x209c41a82d704fe 0x358e0af86bf00b6 0x358a6d3c1411b4d)))) (q (q (q (w 0x7cc52f8e2907fa 0x190431f8ce91a32 0x20c21fec6bf00b6 0x2e6c32886530f62) (w 0x19062c58827063e 0x359432082d119f9 0x8cc0af8d5d1b52 0xff435f864b0c9a)) (q (w 0xacc0ae464180b6 0xff4325882704fe 0x57638186bf00b6 0x20f453787750ac1) (w 0x6cc16b82750512 0x209c0ae8cfd0c82 0x20dc32586110aea 0x16c1fe864d0b16))) (q (q (w 0x1afc02d82190d7e 0x1ebc1248d6082bb 0x29640308deb105a 0x20c41b9859f03a6) (w 0x209c32886530c56 0x33a4381883b1082 0x1afc41c81ab02ba 0x192c02d83fd0c9a)) (q (w 0x192a320c05b07fa 0x35ac41647b180b6 0xeec6f98419105e 0x1934418805107d2) (w 0x20f46388a6f08de 0x189c3128653063e 0x20dc3d886110566 0x3a5c73481b303a6))))) (q (q (q (q (w 0x33a438186411aba 0x16c413883502ba 0x91a028c3fd0d7e 0x72402d83fd160e) (w 0x14652f80510d7e 0x19ac3258ded0c91 0x20dc41386531062 0x1afc16a8a5f03a6)) (q (w 0x15d46f4415d80b6 0x2acc2fb864d0ef2 0x29bc0ae86110566 0x20f452f81d3106e) (w 0x20bc328831f1482 0xb5c0d981030156 0x209c028828705aa 0x22a028c6bf00b6))) (q (q (w 0x20bc5378a410f42 0x33c0818aa3106e 0x20f441887d303a6 0x194c53d82d505ae) (w 0xa1c41f805b0ca2 0x321a045c8270d7e 0x576335850f182e 0xb5a045c0510115)) (q (w 0xff6143831f0156 0x3a9a045c08b14bd 0x3f43e946418052 0x184c2bb8c148f43) (w 0x395474085f68f63 0xbdc3a187d3154a 0xb540d9897d0ac2 0x2104309805b0d7e)))) (q (q (q (w 0x1944537883f107a 0x3a542d8497d904e 0x30d427685bd0df6 0x1d5c5118c870cc2) (w 0x13b622786130cd2 0x1d0c31d8b7d0ac9 0x1f4c17b84ed0f06 0x112c520882f1caa)) (q (w 0x20e433488331052 0xb540d986531062 0x2104309805b0d7e 0x1944537833b107a) (w 0xcb475244ed904e 0x143c2d987f91c46 0x1e7c3c88c870cc2 0x25f42be84ed0bee))) (q (q (w 0x20dc53787b11076 0x1c0c01f8a5f03a6 0x20c40d9802f0c26 0xb5c41c8841107a) (w 0x1944329831105aa 0x209c33488350642 0x14441f86bf00b6 0xa416947b18116)) (q (w 0x209c0e88cfd04fe 0x2c1e52f86bf00b6 0x49c194815d1061 0x369c18f87f90ca6) (w 0x20f4028883f04fe 0x209c35f87b10ca2 0x5760458b070e06 0xb441bf8d21105d)))))) (q (q (q (q (q (w 0x20b418f8565070e 0x33f403a8bd10366 0x57c35f88271b52 0x2c1c3818a5f0f62) (w 0xca42764b7d8116 0x369c3fc884102ba 0x15f435f882704fe 0x20ec5838703007e)) (q (w 0x22c028883f0aee 0x13b655285f882bb 0xc7c5be82750ee9 0x2c1e6d48bd114de) (w 0x15dc41d8a5f02ba 0x22c0af8051107e 0x209c3d88651107a 0x22c0af8b0682bb))) (q (q (w 0x209c3d88651107a 0x9fc4be408b94be 0x14435f88270116 0x1444be408b82ba) (w 0x16d41a38a9282bf 0x20fc41c8aa91082 0x1afc328883d00a2 0x20ec0af8275104e)) (q (w 0x168a045c15d0116 0x74c4e8824703ee 0x20dc02885cf14be 0x1afc32885430116) (w 0x9fc16a415d904e 0x209c52f81d319fa 0x20ea0afc6bf00b6 0x22c41b815f02ba)))) (q (q (q (w 0x5762288c1a8117 0x194441e8aa30115 0xb52028c82700a2 0x1afc02d8287048a) (w 0xb52045c051104e 0x22c38181d10632 0x297c10486bf00b6 0x359a028c051104e)) (q (w 0x40c16b405b9c1e 0x57e0e982d48117 0xd1e3378b65190d 0x19323d8c15117a1) (w 0x297e324897d9566 0x35ba549c1091a21 0x31340e98aa980fa 0x13c3eb4b078a86))) (q (q (w 0x12c4057841918f6 0xbfc7324b65896e 0x6043d54b7d85f6 0x2ba427d8bb49737) (w 0xe7428b89ef0832 0x14a429287e50fce 0x2cc260ac7e10fd6 0x27bc4b78485176a)) (q (w 0x27be3f087eb13f6 0x1cc5748cbf0fad 0x1f843f589f107e6 0x30543e989ef00f2) (w 0x145c389837c982b 0x27bc60a8b310a2a 0x1fba4f7c7e10fd6 0x16cc2f387f10b6a))))) (q (q (q (q (w 0xd343788a230cca 0x1b43d58329049e 0x1f420c87d90776 0x19ac33385070a02) (w 0x14541be85190fa2 0x1fdc28b87e10fd6 0x30563f285290fa6 0x13ee25884fb0831)) (q (w 0x30541c98ae916c9 0x1f843f5851506fa 0x9744b84c158a2e 0x157c1bf8b64982f) (w 0x93c1a686ef12e6 0x31542ba807d0fb2 0x199c3f585f10a72 0xca44f787ed0cd6))) (q (q (w 0x5f43e881810f56 0x134c3f385250fa6 0x1f725b2cc151662 0x33a63f98c4d8ca2) (w 0x2eba5b2c7ef16ca 0x1fcc28e87d1049e 0x12d46a3846706fa 0x1cc3d58d150fae)) (q (w 0x10643ec839300da 0x19ac3f087eb00fa 0x1f9c29287d30072 0x1fd42978b3118f6) (w 0x1eaa036cc1516ca 0x20840c087f1182e 0x1fac3e88da100da 0x1f4c5b287ef13de)))) (q (q (q (w 0x5f460a87e70a4a 0x30543f385250fa6 0x13440ba84b680db 0x1b43fb49ef8726) (w 0xca412e868e80db 0x1b2347c66b0cce 0x2a64545406d8a62 0x27946434b658652)) (q (w 0xca412787f5069a 0x1c43d587d918aa 0xe6c1dd87d700be 0x1f4c33586670a0e) (w 0xdf428c87d10a56 0x1fac28b8ae90a2a 0x1fcc23287f70fc2 0x149c3f28b1b08c6))) (q (q (w 0x2d9202fc06d0fc6 0xe6e33587f50c26 0x15d43f884250d1d 0x1eac1cd8af918b2) (w 0x12dc08487db0302 0x1f4423187f300be 0x1fdc28a837d0a32 0x1fac58d851715d2)) (q (w 0x14ac3e987e50fc2 0x141c03687e30a4e 0x184416f8e0280bf 0x1fca1cdc6470c9a) (w 0x19ac5b286130c9e 0x4243ed839b0fea 0x17c25884b50776 0x1f441be8ae90fee)))))))))) (q (q (w 0x145428b87e50fa6 0x2c6c293852b0a32 0x1fac335806d0fc6 0x1dba02fc5070fc2) (w 0x24e400c8015001e 0x64007819680db 0x5400788588737 0x5724f2c9030032)) (w 0x162c622415d8a72 0x22fc5e288bc96cb 0x305646388cb118a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(19,1035923583082487945),(26,3122240455364105195389349438561857214248787978),(27,118209916428351),(28,14630510679),(40,10603716638),(41,1044962120163614886),(42,85837127803408787347546131),(45,74962293214230104172232872),(47,121506236194840),(50,968374535870103697),(54,98967590600810),(66,118761685434503),(69,968375087236792467),(92,13651113095330943262770),(94,1117012568180719711),(97,64383048328715367900954771),(101,534854176828931903333271257224),(140,133605294260319),(141,113643491624267574021652505),(148,123615100178952994481725446),(159,86322065752154),(161,3383643),(162,2596457949339478538940431663882269),(173,1049465171377447046),(174,284758551638698843234070356047),(175,1040432681274720431),(180,95663820357678),(188,963856642188427294),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,14905419600110310195234),(207,873791246241448070),(208,873793445264703622),(209,873797843311214726),(216,107214464712872),(222,4787213223945863495938016134922379),(226,10846928735012546469894),(227,10847144912192706764806),(236,819750800968704134),(237,1035923583082487942),(238,1035927981128999046),(239,1035927981531652230),(256,1342097980676988938),(257,1342130966025822218),(261,102266259734699),(262,95669055742090),(263,102266125508746),(264,102266259726474),(268,12349530247),(273,918844286824349742),(311,131953275027600),(312,257522660594037598166517596182),(317,1378131176279400466),(318,282280554021248159845097685010),(326,837771247530205330),(327,1089971177462849682),(328,8929061902373466046630),(330,168229104672791),(336,126034796609696959604080660),(389,136351858475160),(390,11806492702015035400209),(409,12685099164),(410,4665501444231601647912746288169094),(419,37783396492988639789695036),(425,80273610948675),(436,14794739153262386675778),(455,247614002861602096447494873094),(456,12027736550504451858438),(461,68915929865476964667949194),(466,963883583378350214),(467,1035941177416278150),(468,69521130771167260737863874),(488,12175328519691929477130),(491,986403780873633931),(493,119860593524939),(494,113263389532298),(495,119860459298954),(500,136903225057464),(503,10551929457416385806361),(504,136903627743435),(510,6936818046012461760659),(533,277328795044833386145847509058),(537,133606837706953),(542,1026937277300359313),(546,72846193301957052991029393),(550,2028466291749516060052333485178886),(553,1026940025743884441),(555,12470404365078758055954),(564,1089990970954121427),(565,65894353330339971014918343),(566,1089988771796639890),(567,1089990970819895442),(568,1089990970954113170),(573,37783101309053563100954672),(576,8043744287073070301279),(601,68916704763853643288092819),(614,9187505488733838868674),(615,3481963),(620,1121515618052587615),(623,12765709898993713274909),(624,1121530461929537689),(626,931003754997659810073753878577),(630,1878064824006230066),(637,66801232180508277658476742),(639,133055739748507),(645,132506990280785),(669,194620672491619),(670,194621209362531),(671,1884387),(672,16242229475),(673,1982691),(706,13282160193960348811304),(707,2434149150677748454006948261855266),(708,13282196226605859799080),(710,132506654998729),(718,1117024664621465768),(719,1080992019110232232),(720,1117020816129196200),(721,9150666051479267508390),(722,4650209049288385189583074884517069763633700946),(736,2535581007851665260734022372622370),(737,14610325769466728251436),(738,13429788193594314162220),(740,4868283441238436891917220618305674),(741,16108069036),(742,15906611372),(769,134702658117778),(770,134704335896755),(784,13724918087124272185396),(788,136355885498580),(789,134706416484532),(790,136355885252793),(794,911162559004888571988586995760),(800,711653963410325534),(822,233105055793214),(829,14351864145614343323654),(830,15680295474736128458800),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,963869287847886934),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,309521584070553927758970847288),(839,37783101295544413486030865),(840,3514655),(841,3547439),(842,995415928132460742),(843,3481873),(844,3514641),(845,3547409),(847,981851247072927834),(848,3547417),(850,828762948898046099),(851,3547421),(852,3023135),(856,1121530462063755417),(857,4722789855321559089174),(858,14499591230488700059682),(859,14647165183078376472610),(860,14794739135668052885538),(861,1089990964712218714),(862,237503102304318),(863,12215107647),(864,3186983),(866,3350823),(867,3186987),(870,11031603362225638146114),(871,100615380688935),(872,166584602312766),(874,113812541005919),(875,3186995),(876,3219763),(879,3187043),(880,74959009054180370175803414),(881,3449143),(882,1035943925054292115),(883,12654745688531666354198),(884,3547447),(885,11695686131284848214050),(886,80273610948709),(891,4722789852024165097494),(892,3547457),(893,14647165200672710262850),(894,2028448957264014187361744988487686),(895,3318099),(896,14942313105852063088706),(897,711649014735487006),(898,1035908187906162790),(899,15052993570294320398402),(902,3023183),(905,8523391177981945307337),(906,3514703),(908,1121515068766945464),(909,3187027),(911,1089951383434608754),(912,118761684885527),(914,3449175),(916,3514711),(918,2596457946921700691196017059119164),(919,2535566148037980298555893070667802),(922,3514715),(924,1080944184179867760),(925,8043757811619606397129),(926,702641815480746012),(928,316946806196426614562297086022),(930,1508763056686776390),(931,264950301641537240492568870991),(938,3383659),(939,3416427),(941,264948790558054204299589271594),(943,1085494518957547718),(944,2271899778577775247328590166507564),(945,13466573562360965169186),(946,1116972981198831736),(948,73148498570860252624249006),(950,37783396497488938868645913),(951,80273610948714),(953,15237533085669964701778),(954,1616856045618741298),(955,3449203),(957,284755831186615783449415794710),(959,1288077325875011610),(962,15906472108),(963,136355079839911),(964,1697913690944749606),(966,1544791853705740358),(967,190773858123838),(969,38689795660247137822113840),(970,114363102478407),(974,576512433511170096),(975,3383667),(976,7932924197298468274200),(977,230906032537662),(978,60147527928094857838059594),(979,316947410474810426097557692478),(980,4722789864670293966910),(984,66195846802871445708161179),(1003,684627416971264024),(1022,1562800753113423946),(1027,1094477526137757862),(1040,74962293182703809416749256),(1057,1121529912375042229),(1058,783706608773414958),(1060,819735405792378934),(1062,102264380407942),(1065,74962293182703809416757448),(1066,16308879406),(1068,927821796849270862),(1070,14315123807345938333762),(1072,981864992377716826),(1073,37783101309053011734274065),(1075,113643749955257345633656881),(1077,309521584107542002496432750654),(1079,100617260548231),(1081,1026919683100868776),(1083,287236849347507371761057022026),(1085,98967590600828),(1089,596757225045801650684908077250),(1094,1121528813870399686),(1137,38689574245281106435366974),(1204,1094495120471548102),(1205,95667176218673),(1206,196819561537603),(1207,1026942225639678146),(1208,37783101309055213106495517),(1209,3383655),(1210,1445712661903589414),(1211,3383583),(1212,2629919),(1213,563001634628960285),(1214,9187582063672540201140),(1215,3449209),(1216,3088705),(1217,38690090862208706842918960),(1218,3088753),(1219,12416393279),(1220,1441214009541328913),(1221,2596448045819016551326958003372054),(1222,3383599),(1223,12215238719),(1224,13872496542763753201752),(1225,227057741840446),(1226,13872528070710125060121),(1227,38690090862203211029659704),(1228,316949223900487379383126261798),(1229,36574286196931022469922886),(1230,153825742750172195952898288667683769876514),(1231,3481959),(1232,316947410622438425180156444710),(1233,36574286196931022201487422),(1234,15200693644017212915768),(1235,100617260548153),(1236,74962256293719262832951494),(1237,1026940026280878283),(1238,1044962122311188519),(1239,202868486029374),(1240,3547423),(1241,91277699689437103546294314),(1242,11806492730052984635439),(1243,235304079048766),(1244,2482463),(1245,12483739711),(1246,12483674175),(1247,8043712770668483002454),(1248,1396182408629731366),(1249,1085489020191482032),(1250,936862535705477259),(1251,132506722082992),(1252,309521583996834513706558095408),(1253,596757225119620152176533700742),(1254,574470071142725062103885766746),(1255,1121528814205984944),(1256,1044962122311065775),(1257,1121523864993988761),(1258,963866538195730510),(1259,963850593868234838),(1260,819742548590772270),(1261,716152614094340142),(1262,75264155684704447117074579),(1263,3121523),(1264,3481935),(1265,86441664369585258934517785),(1266,927840490828922958),(1267,9187523509179930837204),(1268,119861130018911),(1269,119861129740383),(1270,80273610948732),(1271,118211393167519),(1272,1040449725382910154),(1273,12322888963682485272655),(1274,1035947225669755014),(1275,3481903),(1276,427872754080202769),(1277,1026937277300465858),(1278,117661569892447),(1279,981902378725531702),(1280,125908712865887),(1281,3383607),(1282,4464634531777159331896),(1283,3505129099475332309014),(1284,4722614207239979999254),(1285,2810143),(1286,3247018808627530293273),(1287,3383639),(1288,316949224343168704206558650393),(1289,3468240117676453912598),(1290,7896026205551691227270),(1291,14430126215),(1292,4722789855322700111910),(1293,2810191),(1294,1117010361103884343),(1295,1117010367546572857),(1296,1040432131183337622),(1297,3416445),(1298,986407080079573139),(1299,87420503179310),(1300,7932924192900087103622),(1301,842260551895662682),(1302,14430003350),(1303,68916704768357243050016915),(1304,100949253964441708053258310),(1305,3416411),(1306,27506309415048039130251290),(1307,86870076629022),(1308,1121524408642306150),(1309,1950092725592473622),(1310,2744607),(1311,9187528005075795230806),(1312,842259997576028190),(1313,2941271),(1314,65289927187888124550340744),(1315,136905573990457),(1316,62871780463815627174445190),(1317,1035945575462789254),(1318,125908443971679),(1319,38689094629935189986885658),(1320,1441220608355975221),(1321,1044962120432017583),(1322,117660831694943),(1323,8929260079443331440723),(1324,932341340737519646),(1325,95667981099054),(1326,10469851197),(1327,1121529363692978356),(1328,15503745190),(1329,1085481321395232934),(1330,1117012564959494239),(1331,13208413754460270542886),(1332,1117005967889727583),(1333,1117010365936238687),(1334,711631969956159518),(1335,1089957978155278366),(1336,972895731307430035),(1337,74962293209726508034556072),(1338,576512433510932502),(1339,16711983288),(1340,842274297670262931),(1341,842274297670213779),(1342,132505715417264),(1343,3481969),(1344,309521584070648513799190675530),(1345,132506721845357),(1346,1085469226834428073),(1347,833263249520951440),(1348,1715941830933577784),(1349,4612208486565859000376),(1350,3800457151938784780305),(1351,284758853980834210783664201807),(1352,1103498469489172659),(1353,8523364137141049614495),(1354,15200693644016407478328),(1355,316950433453554850310979813432),(1356,136349642858551),(1357,8043708237934213775455),(1358,111225898279992691517685777),(1359,2170465435547780508135207559380998),(1360,113643749955256794804297784),(1361,1116979576859156510),(1362,3416435),(1363,3088755),(1364,69823804974932690222702726),(1365,132506990542897),(1366,34760417784597621097512998),(1367,136346555850807),(1368,13651153631026661179442),(1369,134706416525492),(1370,8892357580805304344770),(1371,13208332681418425950255),(1372,11806492734451031138352),(1373,113643491664804369251631160),(1374,132505110683753),(1375,503637179181652529255754080857739783372866),(1376,1089984367642452046),(1377,132505916866767),(1378,113810124980270),(1379,986390583647101062),(1380,131953073455153),(1381,36574175471426185153871897),(1382,131951059410991),(1383,14020088508102268911676),(1384,27808651527896491276943423),(1385,8412683686994054316182),(1386,118211393167510),(1387,13577366650333239574576),(1388,3449191),(1389,69519986937908557633470598),(1390,8412710713540291920066),(1391,102816551944246),(1392,8412710711340798935190),(1393,1085485721589465289),(1394,1080963428250878096),(1395,74962293209726508034818248),(1396,1026940026482163906),(1397,73148055835488931839885447),(1398,1121521666105114818),(1399,13688060629973029552184),(1400,16107184252),(1401,1116994424494465176),(1402,8412683683694915371158),(1403,8412710709141372993730),(1404,9187568547375831777492),(1405,1026942225773822146),(1406,995415928669397142),(1407,930969599781064652067789275161),(1408,136903694680169),(1409,136903694032953),(1410,75264635363109006095352008),(1411,73148535446319706003595423),(1412,1914089222441615402),(1413,1035947775424774239),(1414,132505044336838),(1415,8043744266731232739423),(1416,8486326530506415587462),(1417,125908712800351),(1418,1085492868750647490),(1419,1121529363693240532),(1420,981897980679020598),(1421,981897978665754648),(1422,1094477526070509718),(1423,119861130412127),(1424,7896134285344537362527),(1425,117661570195551),(1426,117661569466463),(1427,963883579619401744),(1428,11678228543),(1429,1080981572138434655),(1430,96719895442927891702546462),(1431,981902378188660782),(1432,981902376712265752),(1433,819750799894061102),(1434,940872212958198064136441004061),(1435,1080983771698561119),(1436,977398780709625990),(1437,1121530462063894697),(1438,136905573990569),(1439,931027632500442595834974421017),(1440,37783396492988639521259576),(1441,2454431560583041301546289728946210),(1442,842273747109200022),(1443,2028466290842674116885172300431366),(1444,136903627784342),(1445,1441220604396503069),(1446,1080982672120594589),(1447,13356005721448725102666),(1448,1121528813870252208),(1449,104576031414278396255133725),(1450,1085495068847743184),(1451,1040449725517127830),(1452,62871780463815627778539664),(1453,2069053393575331976329668780900358),(1454,34759975017706604036612121),(1455,1085494518957400233),(1456,1035925232752582790),(1457,228707009282110),(1458,75264524642109965081100456),(1459,38690238436163497690366014),(1460,2596448045819939095722619451408464),(1461,38689094494807957900247062),(1462,783713206849847430),(1463,118761685926023),(1464,113813011087441),(1465,114363102478471),(1466,132505044336775),(1467,69521204589670402503540930),(1468,9187568547375093317801),(1469,118211594469465),(1470,1121521114201645228),(1471,75264635363109006095343816),(1472,136903963369680),(1473,176480206962750),(1474,15906570445),(1475,972895730300870791),(1476,13208413754460270772294),(1477,950360688727310483),(1478,1121523315976634537),(1479,1044962122311065769),(1480,1121523315976364201),(1481,37783101309060161110409278),(1482,70126220951341723301773506),(1483,1040455772629557383),(1484,1121530463808970968),(1485,87421375152144),(1486,616567288431679170616388649127),(1487,103367400792108542938767439),(1488,1121523863249158325),(1489,9150562459341049888927),(1490,1089990971021205705),(1491,7302553858654636807934968194465862),(1492,75264118741673954950840514),(1493,38690238436154699449598000),(1494,69521167687175055829696706),(1495,37783396492986988508872733),(1496,118209178165311),(1497,118761685827607),(1498,1040450275608510671),(1499,1121528814205984976),(1500,1612380482799722594),(1501,616566985868164851538708725954),(1502,100953275899617768179892303),(1503,316950433158366405036788400176),(1504,74961518347386323484606623),(1505,69521315265630145689002178),(1506,34760565381073157921366095),(1507,10551947485560401289245),(1508,34155069322977379661070353),(1509,28412671679812291208142874),(1510,14631403723),(1511,981899081869263046),(1512,7158129430352400441490),(1513,127558852821031),(1514,132506722107596),(1515,4722929484504274239517),(1516,13577380161132188794897),(1517,114852675792886373922201692),(1518,8929206035155875692742),(1519,123617277192007761833295906),(1520,8929264583050610270409),(1521,9187573055923462799573),(1522,16617114724944771795730637837180223498),(1523,8966158070098450620623),(1524,1117024664621359272),(1525,1666456668710273139),(1526,104576695564619044209549341),(1527,15680308985535077679152),(1528,576512433511137328),(1529,119861331779735),(1530,11678351531),(1531,616559428347343398083389521968),(1532,309520072839564486373655674928),(1533,4464621029226359226415),(1534,72846488431799447537041464),(1535,118761685925911),(1536,1094475876803010707),(1537,9187564043226448634064),(1538,1094492920239800467),(1539,1040449725516931207),(1540,1121529914053157077),(1541,37783396492986990253768733),(1542,75264561522081818073440455),(1543,1508769654561849426),(1544,12322888963682015502343),(1545,1089939837421527146),(1546,73148498570861350457376847),(1547,37783101309055213106339857),(1548,21270183513565901537836806884918157372),(1549,2170475350252355925755882562535503),(1550,132505111232621),(1551,783676368243744814),(1552,1117024664621359281),(1553,132506990485703),(1554,118761685434451),(1555,2271889873848535090615370251567138),(1556,86749319824808420141678617),(1557,1666430276203339874),(1558,114363101438023),(1559,132506655162569),(1560,916177787583101432530488442964),(1561,118207567044679),(1562,1630361895557636173),(1563,13318999609771288756258),(1564,2819502548305685706285523610517510),(1565,114852565094406983399596124),(1566,127008761258150),(1567,1040450275608019079),(1568,1855553419382030384),(1569,614091105752709611690147807435),(1571,116009685147786),(1572,972895730904776839),(1573,8929061901822569136274),(1574,16308699160),(1575,75264524651118265860980930),(1576,1121523315976560841),(1577,70126220951343373106135234),(1578,9187568547375831818456),(1579,75264561580636860640370904),(1580,1121529364297220297),(1581,9187568538578664751284),(1582,9187568545176003158217),(1583,247603725590029681966163705866),(1584,118210788794518),(1585,38689906390261073732845630),(1586,842273746773524627),(1587,1044962122311327951),(1588,134706416484541),(1589,1121523865061089449),(1590,797232803033186448),(1591,117109666349102),(1592,616567288431679170618536394952),(1593,8486479672687237652682),(1594,13208386729564038815814),(1595,1116992766971658265),(1596,118761685827719),(1597,118761685901447),(1598,9039931532844889342146),(1599,9187564044322335940742),(1600,13651153627726985224245),(1601,8929206035155875651785),(1602,8523364151436311453843),(1603,14020088512500852293692),(1604,118210788769875),(1605,14698020880),(1606,15089945614031377539106),(1607,13208413748962376736809),(1608,930969599633468175430514532391),(1609,157236001693727),(1610,100067236446375),(1611,1026942225639629000),(1612,8855486620551492485288),(1613,1094493471136735379),(1614,132506722107595),(1615,9187564043225576104141),(1616,8006855317922267128010),(1617,75264524628591471295561922),(1618,1094493471136465043),(1619,1085495067505270953),(1620,8523377664984039940300),(1621,8043748804420351656137),(1622,828762948696793241),(1623,1026942225236975816),(1624,1801469541252227090),(1625,9187564043226314367183),(1626,132505111461993),(1627,8117553796213210931354),(1628,66499000721098271890817174),(1629,13208332681419164295238),(1630,1089990971155439762),(1631,1040450275608486035),(1632,1040449725315375251),(1633,74962256293719262833090758),(1634,12215263399),(1635,1121530463137489065),(1636,1067467474789310662),(1637,12618090910408166268950),(1638,12618090910408166268998),(1639,100066027610166),(1640,37783396492985339241529400),(1641,8966090515553747280019),(1642,14315123789751940145186),(1643,122407096840658888262115334),(1644,27808651550416138681237526),(1645,1026942224498704541),(1646,8412688189493700214941),(1647,14905419600110645796898),(1648,819754099772031030),(1649,13651153631026661310546),(1650,6862981525173181923466),(1651,1044962122311000233),(1652,10201481240),(1653,463042471359269041020626583615),(1654,1049465169229701254),(1655,1040428282691272873),(1656,614091105752709613889171071176),(1657,1288079525368029213),(1658,990912328639266955),(1659,68916852369334729495330955),(1660,13688060625574446301264),(1661,35063091988392191936053318),(1663,7969961822627082592394),(1664,3800457151388491915281),(1665,73148055835491134084399250),(1666,873796744135131270),(1667,1035946125889749142),(1668,8486470663288824971398),(1669,69521315270132641979064454),(1670,16616688737389691836617105506075492358),(1671,66499000698578074529382538),(1672,1040432681274695830),(1673,8523413684433464967302),(1675,1040455773166624934),(1677,69823804979453883109982342),(1678,120407194820742),(1679,599232499111764944048062873734),(1680,968382784086392978),(1681,2089335797133173826439968242941962),(1682,13651113095330943262802),(1683,41377130306210330752672156457958498503),(1684,14698086424),(1685,108208048433037489554079782),(1686,14698332214),(1687,12214550582),(1688,1878064824006098994),(1689,125908511481958),(1690,15436832870),(1691,1035930172567969831),(1692,15369633904),(1693,128107534688406),(1694,32342566145363964701524006),(1695,73148498426729119146492050),(1696,15503999111),(1697,113643749973274493660758072),(1698,8707700969084058984465),(1700,1878064273109434418),(1701,824246153117778006),(1702,7158165463547197513866),(1703,1121528813870399654),(1704,19948973322278186973741062),(1705,8929034874177625145458),(1706,102266662387880),(1707,8412526042313250930856),(1708,102266796490815),(1709,56826413423925238221193362),(1710,810742502202261534),(1711,1661879944915574858),(1715,132506721845420),(1716,873797845257543826),(1718,1035941725024346271),(1719,8523413693231168536710),(1720,101716571013289),(1721,127008760971335),(1722,6457076578412705923150),(1723,7932924197847889428614),(1724,1089987672217706642),(1725,1089950282781990928),(1726,1288072928298262554),(1727,824256600089125014),(1728,977399329055998120),(1729,69823066965553753869074566),(1730,8929205985121787617370),(1731,963870387493060671),(1732,56826413423925238221193367),(1733,12322906978081263190095),(1734,96217938935824),(1735,8892375604000108069040),(1736,100065222320144),(1737,8486321992267675230262),(1738,117659958689855),(1739,824256600088952967),(1740,126456051843135),(1741,100066027626524),(1742,119858981978175),(1743,12214829119),(1744,121510666248348),(1745,1080950780377014302),(1746,65289927304997658451706002),(1748,8892141388779454971934),(1749,9187577558973266985127),(1750,113809252556830),(1752,12483657899),(1753,102266997956777),(1754,111225898316026438285582384),(1755,13577348635934797389871),(1756,4722848418062922276926),(1757,8892357585203820658882),(1758,8043492043707663343646),(1759,104576031423286146071388186),(1760,7637825846010816356518),(1761,2596457948433337635110013647847494),(1762,4908912642396202648349303235002568),(1763,131957033476281),(1764,1121523315976249510),(1765,11326751249810657181730),(1766,34760011924705551143452694),(1767,1116994972370542679),(1768,9150404799260976144438),(1769,7969961820426247159943),(1770,1117024664621293736),(1771,74959009283906837427200087),(1772,1089987120784113843),(1773,1080981022584717456),(1774,8855428066060157960336),(1775,616567288431688177817791086736),(1776,8080547694432385982598),(1777,68175828475979),(1778,6752183951195412414550),(1779,70428415467721786926940354),(1781,96768768655499),(1783,136905372336297),(1784,10604257310),(1785,1121514518809747640),(1786,134706416558269),(1787,968374537145409671),(1788,9187568546825404866761),(1789,4722722307926835839007),(1790,9187568539678377894089),(1791,73146875099735434166681735),(1792,72846340947968885301567633),(1793,4612208486565858967581),(1794,13208386729564038815782),(1795,18777556488058129388781529378379333666),(1796,128106460790951),(1797,1067455378080784550),(1798,70428415458710739180142726),(1800,13208337187767973437478),(1801,828762948898119827),(1802,132502963716201),(1803,851281496925184150),(1804,4665486585323208845665267998572607),(1805,16175112368),(1806,1035941172315086919),(1807,1040455772763971750),(1808,69521204589668203077222534),(1809,614091105974070521880817033383),(1811,15385147569556775731260),(1812,75264635363083714307678375),(1813,1094475325906346131),(1814,2454451367623817491130021256298518),(1815,68915560944106289157628051),(1816,1117019159747502185),(1817,8855410050012246818960),(1818,1121530463808970936),(1819,58639691477383589835980938),(1820,828762948898177171),(1821,9187523484988258820246),(1822,9150675058121249792105),(1823,1117019159009247337),(1824,1116991675178483832),(1825,7195054434899507363926),(1826,963836848563445846),(1827,1089988765688963158),(1828,13355924648408021327914),(1829,7932924208294122405951),(1830,1094498968359288949),(1831,8043492070650799120522),(1832,8892267494516890919078),(1833,8892317050607614156998),(1834,968375087236792473),(1836,13651113095330339184727),(1837,8412710712440646025373),(1838,8154447287659701821638),(1839,20106601897586539520666268628722851846),(1840,136355684065397),(1841,9150675030637351862389),(1842,124806650757288),(1843,74962256293718160435437736),(1844,8412557571359201657000),(1845,564559297457987292910505246854),(1846,134706416476340),(1847,8929151952371149840465),(1848,1090003059340124272),(1849,9150566931049000927325),(1850,8929206002164486258781),(1851,247606445894493750965576155146),(1852,30225912776724953459679272),(1854,9150404784419448447030),(1855,9150675031733708955702),(1857,9150548930945954291766),(1858,108203325485551235583762502),(1859,5050926655077383331691285249196232),(1860,1035947225669820618),(1861,113643749955257346237980728),(1862,896317493198766215),(1864,68915671629080378624770198),(1865,68915671629080378624761991),(1868,133056410730662),(1869,6936818042713054306451),(1870,842269899086995622),(1871,1044962119693820079),(1877,16308748318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2578003,get4 s2578003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2578003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dba622c539124d 0x1f9257bc01115ee 0x9c25b7c0e901ae 0x446e94271837e) (w 0x14944164cfd8016 0x4b44014d158a46 0x209c06c88bc9a33 0x3644514d478fba)) (q (w 0x22826b0cb6f0fb6 0x726b1c8ad1b16 0x3c3824d65802a 0x35ae49a80150032) (w 0x25426a9c0191aa5 0x17b26c5c8b3037e 0xef44b44da78872 0x14ac5e54daf876e))) (q (q (w 0x374e07482c69797 0xd325fdc2f717f5 0xb9c1a54de984a2 0x3cc07d81969bdb) (w 0x1236246862881f7 0x142707c24f0ded 0xd0c0284e25867a 0x15542a886469caf)) (q (w 0x13402481bc9cf7 0xe1c1e4894a8093 0x257a0dec40d0816 0x2fc2740c6790cee) (w 0x19cc0a24bf185d2 0x12d20a2c3290a1e 0x29e471b4e8f815a 0x6ac5794e9580e2)))) (q (q (q (w 0x19c42128bbe95e7 0x2f7e1928bde9d2f 0x1df2750c1850fc9 0x3a8e14e8621191a) (w 0xa42752c1b50b09 0x4f44eb4ea78be2 0x372e6e5827a9d53 0x16b2544ca890cc1)) (q (w 0x35046b74ead899e 0x311e1ec8c469d5f 0x32b255fc79f157d 0x51c4eb4cad930e) (w 0x3ace273864a9d63 0x170a6e4c1cb1b91 0x89c6b345c38d6e 0x111c2f546b7939e))) (q (q (w 0x99413086849d6b 0x2a0e2ba8a829d6f 0x2c5275cc25d1539 0x10b45e14ebb9812) (w 0x3afe072867a9d7b 0x33b2760c64f13d1 0x1b043414ec38056 0x3b1e2ca8d8e9d8b)) (q (w 0x1622764c6751d15 0x3b2e2b085650762 0x17ac53e83ff06f9 0x3afe0708ebe9d9b) (w 0x20ba767c17d13d1 0x122c7664ed19ac2 0x3b4e25d85349d9b 0x8e276ac4350bd9))))) (q (q (q (q (w 0x171c62749b99372 0x1112627c5eb0bda 0x341221fcc4f087e 0x344416a8deb0052) (w 0xaa45ce444583a6 0x14e42fe4ed79b56 0x33966f58ce49db3 0x17125c7c1f9171d)) (q (w 0x1d5c2d847638ec6 0x3b2a76dc53916c6 0x3b7e3458edd8ea6 0x3b8615282ab05a9) (w 0x202a5dcc5751771 0x219c6da4ea19d42 0xa42433c6770aee 0x19f437a4ee38392))) (q (q (w 0x3b96309881c8cfb 0xba44004ee79032 0x3bae2288ab09dd3 0x1e041a5865b0c75) (w 0xcb41978ce09ddb 0x3bc61278ab89ddf 0x4e2779cc1d12bd 0x129a09cc6810d46)) (q (w 0xd3a77ac35506b2 0xcaa77bc2e504b2 0xca4404432b8dd6 0x8bc11489ce8dd7) (w 0x3bee22884de9df3 0x2a422c9c5930ae1 0xb9c3d54efd8922 0x31dc3ed4eff8f6a)))) (q (q (q (w 0x37c3e94c779532 0x1f62780c4931ac2 0x3640b74f038676 0x3c1e128879c9e0b) (w 0xe6e0d880150735 0x177a505ca0b1995 0x6fc50c49af935e 0x354e4a08d529433)) (q (w 0x3c263e682e90f69 0x2582785c19505a9 0x24aa786c8170652 0x33ca787c817025a) (w 0x73c1484f119362 0x15342a486369e27 0x3c5e0f685e89e2b 0xd3c0d982df05b5))) (q (q (w 0x162c3264f198476 0x244407488a49e37 0x3c7e09986fc9e3b 0x15aa790c69119e5) (w 0x3aa2791c36306ba 0x2e0c4da4ea98282 0xd2c4da8f0c9e4b 0x3c00c8d649e4f)) (q (w 0x3c2e0cc8f0a9acb 0x2fc2076c69d01d9 0x3c1a34ec67704a2 0x2a443254f078cf2) (w 0x1a0435181369e53 0x1a8e181800e826f 0x3cae197832d1ab9 0x3cb648385b51211)))))) (q (q (q (q (q (w 0x2432774cee91035 0x3902797c8a105d2 0x1cf2798cce105d2 0x3cce00a800f0032) (w 0x5400780190e71 0x9e0f880269e6b 0x7c62f4822f1acd 0x2ab61c385391559)) (q (w 0x13e279bc1b31ae5 0x381279cc135079e 0x3c4439b4f3b837e 0xf240968bc89e23) (w 0x255474589589793 0x33cc45f4f3d9296 0x3c467888bec9e7f 0x32e07e80cb1ca9))) (q (q (w 0x218279fcf3f1005 0x3d0600c8015001e 0x3d0279ac93d1e69 0x1f0c6b24f41924a) (w 0x3d0e796890e9acb 0x248448f8e470cc5 0x12e40198d089e8b 0x66c6614f4785b6)) (q (w 0xe745da810319ee 0x15ca67bcc0716ae 0x17aa7a4c2cf095e 0x3d2e65489f107ea) (w 0x66a7a6ccc3096d 0x14127a7c1030216 0x2d044ae4f51878a 0x34cc7a64f5392c2)))) (q (q (q (w 0x311c4f84f4d873a 0x26a46ea8bb517c2 0xe746998c671986 0x3d32623c5a30aae) (w 0x69c7894dd58aae 0x3d362a8856a9e27 0x2f727a9cf5312bd 0x3d561ce8bb5090e)) (q (w 0x39aa7abc39d096d 0x3e00a81b1001e 0x15dc0d8c9931529 0x39ae2c78d66952b) (w 0x33da7accb591a2d 0x12b459c4cf788c6 0x4b445f4b398062 0x3c43524f5b9006))) (q (q (w 0x29dc5ce82908d4b 0x26be2bb89ae8523 0x25744aa8e710171 0x304e2da8c129ebb) (w 0x2d9a7afcacf0fdd 0x194c3f34f618b6a 0x73c0fb856c9ec7 0x3cce4088f329ecb)) (q (w 0x3d9e015860b05b9 0x392a52cc07d14b1 0x5dc3204e4b8212 0x190615c8f0082ef) (w 0x30ba4f3ce7b13cd 0x5c7214c2f86ea 0x27ce29389f29c87 0x3ae2518c5231461))))) (q (q (q (q (w 0x149479c4eb98cf2 0x2f0e1b68bc29e03 0x278a71dc2fb1c75 0xce46f649e38682) (w 0x26d633c89b49bdb 0x3af26dac6751b69 0xcec1864ebd86da 0x3bde19c8ef6861b)) (q (w 0x3172539ce1b14e5 0x42470c4c5d86ea 0x385e1558e169c33 0x38ca2c3c5490b0d) (w 0x63c62f4e338906 0x39de0c78e7698bf 0x170a3b0c54b0ec1 0xdcc76345c38a96))) (q (q (w 0x3c162938f049d8f 0x2862778c33b1de1 0xcfc34e4a19867e 0x1d8e2a587628d3b) (w 0x9c24e5ce1b1395 0x14840de4271867e 0x2fc619c8bf0837b 0x10fa627c1ad189d)) (q (w 0x14ac53a443f835a 0x2e7653b8b9c9e73 0x3b5a3d4c5230f51 0x2ac0bb4ed794ee) (w 0x390e00d8e4282ef 0x26d26e9c3411ba5 0x148c6df49b58676 0xef61de8c5c9b7f)))) (q (q (q (w 0x3c1262ec36b1d8d 0x19dc7784ec78686 0x1486290877a9de3 0x2efa3bdc67717e1) (w 0x386c7664bbf8ce2 0x10fe134843e97e3 0x65a766c3431e71 0x2532782c10501fe)) (q (w 0x340a79cc95f1eba 0xe6a681ca17005a 0x37647a34f69844e 0x2a942d24dd985ae) (w 0x194445e45a59466 0x3db629c85209ed7 0x200a6e7cdcf1179 0x38c27b7c8bf0a1e))) (q (q (w 0x249a7b8c1b11682 0x3dce2528ccb070e 0x27ca7bac5b51b69 0x3bd446a4f77884a) (w 0x3dee14381989ef3 0x32c27bec6531199 0x3dc471e4cb18012 0x13143f64f718362)) (q (w 0x184c4674f7f922e 0x74c53084449f03 0x16e02d8a729f07 0x1994330850f1dcd) (w 0x28326c2c6611b0a 0x248442087f71c3a 0x29cc117805a9f0b 0x3dc67b88f529f0f))))))) (q (q (q (q (q (q (w 0x33927c4c4290e01 0x3e2e6b3805b03e6 0xe3e2b08023071d 0x22431c81170c6d) (w 0x1dc43b5869b12fe 0x38da08bc425153a 0xdc143869b80e2 0x3e362498e431c96)) (q (w 0x317a5d9c37f1765 0x109c7c44f8f808e 0x3dbc6434f89833a 0x3b8e0d38ee29f23) (w 0x345c6ea81f3188d 0x194c7874c4798ce 0x3e5632888cc9f27 0x3d4267eccfd05b9))) (q (q (w 0x143c47f4f518896 0xe7421a8f589f2f 0x145c617837c9eb3 0xc4416b4f998a2a) (w 0x32162338c849f37 0x3e76008801700fd 0xdfc2fe86cf0ac9 0x1b3e25a84b70896)) (q (w 0xa827cfc1b31c09 0xa1c04540bb8176 0x3e860e48dea8543 0x28927d1c28b0115) (w 0x40c5884a258206 0x1c439c4fa5850e 0x224a7d4ca791f4f 0xc8418f4fab8676)))) (q (q (q (w 0x3ebe06081249f5b 0x170643488e90b81 0x3ec616e80b51895 0x1cf256dcadb18c9) (w 0x28a27d9c1470276 0x31927dac1491a96 0x52c3b24fb78206 0xe1c4854fb9828e)) (q (w 0xcec5c1830c9f77 0xdcc2418e209707 0xa1c56d4e2188de 0x3b662288ed895b7) (w 0x332c2528fbb129d 0x38867108d089f77 0x2b9a7d0c2651f41 0xdc47dec37907ea))) (q (q (w 0x91a7dfcbcf0832 0x2e2a7e0c2650392 0x14e44624b8b816a 0x3f163728d1e9f87) (w 0x3f1e038807d07b9 0x3f260d6826d1c35 0x3ed27e5cab50831 0x20b20a6c493029a)) (q (w 0x39227dac8391b7e 0x12ec25a4fcd8a72 0x194c0148c4a9f9f 0x3f460e8800d0c9e) (w 0x22f22e4c3330b91 0x1e47e9c8270a52 0x22f429388ba9fab 0x3f563298fd51faf))))) (q (q (q (q (w 0x3f664f48079163d 0x3f6e41c85291231 0x23fa7eec3d315d9 0x345668a88310a56) (w 0x1f727efc6531fad 0x233446488c51596 0x259c56587f69fc3 0x125424c8cfa9fc7)) (q (w 0x20d42958902892b 0x20dc29589048933 0x20ec29589089fcb 0x42c0068d3e9fcf) (w 0x3fae1948cd09fd3 0x233c66883291005 0x33427f6c66b1196 0x3fbe44a889914b6))) (q (q (w 0x3f547e8864f1fd1 0x118c74c4fd18ca6 0x3f440eb8c070746 0x397c31e4fd19faa) (w 0x1bcc4b9897f0abe 0x262421384290dde 0x199c2bb825d0f26 0x3f62213c2f70cd6)) (q (w 0x149445f44299fa2 0x249c29288369cbf 0x24c429288409fab 0x20d429289249fb3) (w 0x249c29189049fd3 0x2bae0068aea9fe3 0x2422681c00d1a05 0x1f027f9c92b0a46)))) (q (q (q (w 0x3d9c50b4ff58a46 0x1aea50bc4290216 0x340a35dcac10a46 0x10a40858fd1142e) (w 0x1c0c29588588853 0x2104295890e942f 0x1c0c29288609ecf 0x24ac292883a9fa3)) (q (w 0x222429288229fef 0x12b44fd84189047 0x397c4134ff98996 0x1f9c29287d29cbf) (w 0x15dc17b87929ff7 0x3ffe3288e5e9ffb 0x199c7fe50018212 0x188c5bf4ffd8cd6))) (q (q (w 0x193c8008118a007 0x40160648162a003 0x10b44fd845b15a5 0x134c265862ca00f) (w 0x326c316cfa30c1e 0x3ffa7d1c28b08ce 0x1cc6f250098c9e 0x10a4804853f1f46)) (q (w 0x193c08c90010072 0x40364c487b6a017 0x2c42807c533096d 0x119c6f2860b00e2) (w 0x40048058d151a12 0x10a432780390232 0x20f4540883aa003 0x14a441b500b906e)))))) (q (q (q (q (q (w 0x14a441d5011922e 0x12743b950139236 0x12544c8899b0f02 0x15dc41e8a6f1546) (w 0x12567ed8a6b0a52 0x2b5400d8a2f15a5 0xdfc2258b7a893b 0x2e2469286370a53)) (q (w 0x1e5c4b9879f12fe 0x15dc29c86670f22 0x402c292892c8ee7 0x26467fb8fd51502) (w 0x28be49485251071 0x2514535c7731875 0x250449c89491cc2 0x1dcc32f4b7b927a))) (q (q (w 0x25043338e61128a 0x39ea3b9c9490b6a 0x14ac4854fdb89a6 0x20e42958906a017) (w 0x402e805883ca02b 0x2dda80bc44b1a49 0x406e638901988b2 0x3492535c61314d5)) (q (w 0x277e333865f13be 0x12c280ec4d11905 0x149441e5017a02e 0x125445e501f925a) (w 0x194c80090112026 0x2aec05889a6892b 0x25cc02587811452 0xdfc2548b890a0a)))) (q (q (q (w 0x14e41e98ff90832 0x256c4a4896515d2 0x269e25d842911f6 0xb7416f81b31331) (w 0x12c51480b105ae 0x10641bf84a90a0a 0x199c57483d31ff2 0x266a4ccc4bb0852)) (q (w 0x14e45408c2d985a 0x40464a089391cc2 0x404e1ae835f0831 0x12ec4d390111332) (w 0x16d45b449998aee 0x199c49c89491cc2 0x1aa42ec49a78aee 0x33c2da812702ce))) (q (q (w 0x23ac41588fb0a0a 0x27ec4d58361145a 0x15dc4cc841b134e 0x132c25d866b0cce) (w 0x25120b3c653119a 0xd7456e89492022 0x59c280852d0832 0x18ea0b3c4d10976)) (q (w 0xb7416f81b30f12 0x12c51480b105ae 0x3fe41bf84a91972 0x199c57483d30832) (w 0x14b680984bb0852 0x1aa600b801b0e71 0x1aa456e89fb0a59 0x2554738895d0a72))))) (q (q (q (q (w 0x10a40b3893d12be 0x400469a84d10996 0x10542584167892a 0x1254354c4590a5b) (w 0x230c4fd81670a6a 0x1e2632981670a6a 0x26661b0835d0961 0x12c41c98b7b06f9)) (q (w 0x141c28b851509fa 0x266480087891332 0x59e69a849502ce 0x266c54084071175) (w 0x101e30985390976 0x1d9c1bf879f202d 0x14d420d85d90e82 0x29ac2da8507080e))) (q (q (w 0x29a42bb85390c26 0x3f9c80a900b1ece 0x199c24a81671fca 0x3f4a0b3c6532002) (w 0x4fc0c544078ca6 0x12c407e84110a0a 0x10dc4fd8459096a 0x134c5c08e7b1332)) (q (w 0x59c2758429080e 0x2bb47068af8892b 0x1d0652a8a4d13f6 0x134c2588e7b1a4d) (w 0x145427e85010e82 0x400421484950a2e 0x266480d449582ce 0x1e2627e8de68e83)))) (q (q (q (w 0xdcc1de8af90a6a 0x126426c89990e82 0x40040b3849513fa 0x12e40818fd082cf) (w 0x34544f48429138a 0x5c00d8fd0892b 0x112c6928a2e89b3 0x266c29c8a2e8e83)) (q (w 0x1e7c3a0849506fe 0x3f6430986370f02 0x12ec2658ae913f6 0x3fa468a89e90cce) (w 0x15dc21484d9203e 0x33e469244959faa 0x112c51786670b6a 0x14d420d8fd50aee))) (q (q (w 0x3f643098ff7092a 0x1d068008167203e 0xdfc51785391b85 0x106c7ec87410962) (w 0x27a433384950a6a 0x3fdc2bb9001203e 0x28ba24ac1671faa 0x12542838fd914d6)) (q (w 0x27a480f8ff71faa 0x2e0224ac1672002 0x31c424884870a5a 0x125453284d316fe) (w 0x27a468a8fe9203a 0x1f8a0b3d00102ce 0x149c3f144959596 0x26ae293890c8e83)))))))) (q (q (q (q (q (q (q (w 0x3c2c16e80f5061d 0x68c0cf81950332 0x22f45648fe0938b 0x59c03e817f0302) (w 0x14bc65c4a818ca6 0x37943728a2516d3 0x4240a6807300fa 0x59c2148a810926)) (q (w 0x241424a890c9503 0x391c08b44958a4e 0x247c47e87e50aee 0x2c9c12e8495122e) (w 0x4004333817f0302 0x45e5408b2b02ce 0x271403886531a3d 0x4247218d0908ca))) (q (q (w 0x10a454081170926 0x347a08bc1672002 0x10a432981751aea 0x1cc0b384052002) (w 0x17246aa449582ce 0xa0414882ff1d7a 0x5f40c0821104de 0x3fc03e8adb1622)) (q (w 0x400421484950026 0x3792108c11702ce 0x4242698073144a 0x59c21482110926) (w 0x9be7ef8211822e 0x12dc22c8c0d074d 0x4242698d091cf6 0x10a408b821104de)))) (q (q (q (w 0x27aa08bc1672002 0x5f412e880b12e2 0x84648c81810f7e 0x2cdc01c891102ce) (w 0x2fec3ee426f822e 0x233446288c910fe 0x1b940bf84b50976 0x424214807d1f4a)) (q (w 0x10a4514816704de 0x12560b3826f0212 0x12d4582848718e1 0x42424a84d31cf6) (w 0x9bc08b901d02ce 0x9be0b380732002 0x15dc2b18c331575 0x1bcc4bf86ef12e6))) (q (q (w 0x377c69d8c70892b 0xc7c80645c989a6 0x2f418784950556 0x724122817f0b92) (w 0xb740c082df0366 0x2d43728b8b0166 0x4246848e2108ba 0x2c4c58f8ff11fe6)) (q (w 0x40040b3811704de 0x310c74441178852 0x293452a816795da 0x394c4f484351786) (w 0x27a45e18bd502b6 0x9be08b84350852 0x125641085511939 0xdf457183931cb9))))) (q (q (q (q (w 0x2f542a888528b93 0xe4c57383ff0dcb 0x90c7c548219f7e 0x28a40588b1105ba) (w 0x12a42e38cb90096 0x145c5868ff915ce 0x1b9424a837906da 0x10d421484d309a2)) (q (w 0x2c6329826f022e 0x2f54571855106f9 0x266428b85150a02 0x45c21a80b11586) (w 0x58c0c540b184de 0x324025806310a7 0xa2c1418fd10662 0x2e2198c4290ca2))) (q (q (w 0xcc480f861315de 0xbdc7ec866704ea 0x90c02d43319ff6 0xcc458882dd0392) (w 0xfd42008a2f1ff2 0x299457385c707fe 0x135426584d115d2 0x45c21a84bb09a6)) (q (w 0x13647f48fd504de 0x3f42198c0b10852 0x40c07e818b00c6 0x337428f8485096a) (w 0x13645618b550b2a 0x25c67f484350852 0xf40c583010195 0xddc5c285eb011e)))) (q (q (q (w 0x165c2ca8cdd12e2 0x9bc21a882116aa 0x2c421484d91fd2 0x2c608b83311586) (w 0x31cc24a83c11939 0x14040b38ac284df 0x15440ad841906be 0x10d42148ebd17aa)) (q (w 0xdc45ea4167822e 0xcc67df815b1496 0x202c24ac2f71815 0x25c601c89111d9e) (w 0x45c21a84290661 0x120456d4a4d82ce 0x31cc1ea807d161e 0x45c21a842915da))) (q (q (w 0xe446b8a010162 0xcd2240ca4d02ce 0x19542408ac318b2 0x46408b84350852) (w 0x29340b3803911ae 0x3f145b484b482cf 0x534327865300fa 0x2c40b381090852)) (q (w 0x15442a985e68903 0x3e947d18654949b 0x1f458880730332 0x42424084290a7e) (w 0x59c05884931c86 0x59e1948a048163 0x1f8c40486130ed9 0x149c485890f121a)))))) (q (q (q (q (q (w 0x19ac0bf817d117a 0x13144d5448193fa 0x2c82240c481117a 0x17aa4d5c0170036) (w 0x12043a04a558b9a 0x12064fe817f117a 0x3f5c0588653163d 0x40c68547418162)) (q (w 0x22ec295882693fb 0x345432980b11503 0xeec1d34aef8162 0x1c43298d3e961f) (w 0x124c4fe84631bca 0x10a457781091a12 0x22fa590c0b10e82 0x243a5b4c8bb0a46))) (q (q (w 0x2da25bdc9310a46 0x3eb25e1c0b11642 0x31941438a05048a 0x34840b986bb1f4a) (w 0x2c6c17b8bc30ca2 0x2f425d84d50952 0x34243358b810a6a 0x1d042148aef0212)) (q (w 0xe9a5e1c0b11642 0x2fee25b817d1b42 0x134c2688cf115d1 0x2c845898bc317f6) (w 0x10a457781091c86 0x1d0424980b1022e 0x2bbc084900e9643 0x1d045908441074e)))) (q (q (q (w 0x2c621481170162 0x11b427481231715 0xf6467a41178906 0x2bbe20389e88e83) (w 0x1d044e28149196d 0x45e1ae8395022e 0x45c3a0cf4d1985 0x2f0e1af8fdc9643)) (q (w 0x26345fdc23b10fd 0xb7c0d9834f0dde 0x14142368b8b1f62 0x1f4564817502e6) (w 0x60433586671786 0x14d459084dd0ca6 0x2bbc32785430852 0x2c8632988c30162))) (q (q (w 0x1f74606c2f713f1 0x31bc0d988cd0f6e 0x199c08b84e90ae6 0x2c1c0c08ac30852) (w 0x163432785430ca6 0x2bbc590817f0162 0x17b4116826c822f 0x2d7c08b8bb70b16)) (q (w 0x194c3278b070a86 0x2c45778b210302 0xe54461837c822f 0x194c280841906ba) (w 0x45c28a85170162 0xe41088910822f 0x163657781170423 0x17b44e885c704d9))))) (q (q (q (q (w 0x247c5db858b15da 0x24744f58b5f12e2 0x2cc445e86510a86 0x14d40c084bb02fe) (w 0x2c457788d71402 0x45c01c858d1236 0x391c70189ea92e3 0x202c45e82f70ca2)) (q (w 0x19ac0bf817d1662 0x2c1e48f8a018072 0x141c08b803915de 0xffc5ea4b2192e2) (w 0x25c45908bb70b16 0x45c01c858d1236 0x3f7c58f41178162 0x120208bc1170b1b))) (q (q (w 0x2c8632789718ca6 0x32fc67f819b1a2d 0x3d3c6024c43873a 0x2e2a602c5430336) (w 0x3fc25c826d15e6 0x3d2c04781951eb2 0x26a468b8b5f03a6 0x134457483d3180a)) (q (w 0x13c62184d309aa 0x34cc4f8839d06be 0x45c05885570852 0x5c00d8a16980b) (w 0x2a063298a80942f 0x36cc7334cb7980a 0x141402780831526 0x194c2a187410952)))) (q (q (q (w 0x5340c085350c9e 0x2c46028117196e 0x14bc57e4cb98852 0x45c65b81091972) (w 0x16444b48c5495fb 0x145c28a837d0732 0x134c73d8b811332 0x2bf608b80b115fa)) (q (w 0x32de29184250f81 0x222265cc66b0475 0x32e4661c8850a46 0x27442b68ac90366) (w 0x26344bf863d0aea 0x2c433386ef0de6 0x3fd43de4cb98a86 0x33d63288b6899e3))) (q (q (w 0xbdc67889891972 0x12ec26a81811636 0x2f468a8ff30a6a 0x301457e81171702) (w 0x2d46c182dc9973 0x121467cc46f0026 0x10a40c0852f096a 0x2bf468a81090162)) (q (w 0x33d465c8117180a 0x203257ecc0515fa 0x199265cc8090a46 0x288c685c6511ede) (w 0x2d2c50286f10d76 0x16cc5bd8cb90652 0x2f458d82f717fa 0x2e04602866b0cce))))))) (q (q (q (q (q (q (w 0x14d425d817f02fa 0x1eb268fcafd022e 0x1e2c4fc86f91696 0x19ac333863d1fde) (w 0x349c17b87dc9a4f 0x15ac2ba88cd119e 0x1c462584a90366 0x2e04084801307ae)) (q (w 0x12ec0bf817d0302 0x124c721853515d2 0x193c2a18653149a 0x347c0a68afd0162) (w 0x36020a6c1170852 0x74c54982dd0546 0x150c5af814d0106 0x60429a8d1f0c9e))) (q (q (w 0x45c0848c050852 0x2a2a0a6cafd0162 0xca405e86bb05ee 0x14bc65c805f18ae) (w 0x141c335817d02fe 0x5347cc8c0516f6 0x124c7218afd149a 0xb7268fc0b1022e)) (q (w 0x12d425b860b0ad2 0x347c5aa852f1a4f 0x293408b8109029a 0x345208bcafd0162) (w 0x45c602814d9502 0x45c21a814c822f 0x266422c89fa95fb 0x150c62384d3176a)))) (q (q (q (w 0x155c6998afd022e 0x192a602c14d0162 0x150c5da8c471e92 0x13645748f55096e) (w 0x10a4699839d180a 0x10b40588afd0aae 0x2bbe5778117029a 0x2bf467b84d312d1)) (q (w 0xe742ab8d3315de 0x2f9a57ec14d0162 0x1364602c9fb15d2 0x155c2148d3315fa) (w 0x45c0a6842d0162 0x5365778ec115de 0x2fea577cfc91b75 0x224257ec66b0d26))) (q (q (w 0x2b5c3f787c7181a 0x2b244668afd0ee2 0x233c4f38aef1192 0x312c0d981cf0ad2) (w 0x379422c80710ca6 0x5fc51284b7096a 0x10a404885330a62 0x390c08481170836)) (q (w 0x246058814d0926 0x17a44e88af3150d 0x14dc2d9857505ae 0x17dc330863904ea) (w 0x1e7c511897f1562 0x1bbc37886f3125a 0xbdc5458b4b0a1e 0xca45cc80bd0d76))))) (q (q (q (q (w 0x32e458d844b090e 0x2ba40be817f096a 0x199c21d8447162a 0x390c08481170cd6) (w 0x2c4c058814d0926 0x45a512c09116f6 0x376c67c4aef8a66 0x45c2148a250302)) (q (w 0x4240488aef096a 0x2bd2048c0b1029a 0x2442168d33073a 0x155c24981091c86) (w 0x2460a681170162 0x2cac404868f121d 0x22f42ba858b0a4e 0x6041de8b95164e))) (q (q (w 0x194c240854302fa 0x53408b841b0162 0x24458f84291356 0x26ae5c78f128903) (w 0x21340a680730901 0x27ea214c6530852 0x15ac22f85510036 0x52420984150a0a)) (q (w 0x53408b85430852 0x45c29880b10902 0x10a61088b368827 0x24424084350826) (w 0x193c048c14d022e 0x2443288b690827 0x424699900688bf 0x155c328845f117a)))) (q (q (q (w 0xe47218091022e 0x246058814d0826 0x244412852b1141 0x45e0088a168163) (w 0x2a220a6c5751359 0x2c2209c66b0cce 0xf4c574445f85d2 0x35c4c5448186be)) (q (w 0x23343ee8a990c26 0x199c44d88cb104e 0x49c32980910cd6 0x12a43298505119e) (w 0x2a0452684810832 0x14ae26a84d30976 0x14143c581271475 0x120417680d70c7a))) (q (q (w 0x20f471e88b112c6 0x199c4ae89410fe6 0x12ec54080910cd6 0x266a4c5c4d509a6) (w 0x14e4309841906fe 0x231c46688c90902 0x12ec32988c3118a 0x150c5408c471316)) (q (w 0x194c467852b09a6 0x14ac2818ca08a57 0x140e3298fd31502 0x2b4c008801b0219) (w 0xd84216809113f6 0x269c4a2452b93f6 0x311c2958935127a 0x150c26984d50996)))))) (q (q (q (q (q (w 0x3f4c21a841b0976 0x140e3298a810a06 0x140c54086a90a69 0x14ac46189fa8a57) (w 0x140c4cc85350ca6 0x140e3298fd31502 0x17aa295c25d0f25 0x345c65483f5198a)) (q (w 0x149445246a993e2 0x39da292c091104a 0x16ac0238549037e 0x9dc2af85650cc2) (w 0xdfc2d98c8f0b5a 0x3efc57385390172 0x1e7c51186a91faa 0x1e043c189730eaa))) (q (q (w 0x13447fd82ed0c76 0x199c56184bb09aa 0x3fa468a89e90122 0x407c53286130a4a) (w 0x11e2a18503145e 0x184c68a8c2d1321 0x407c7ea85391fee 0x27a40238c471da6)) (q (w 0x140c5178a651a2a 0x324405c40478a86 0x25cc3cf897f0ac2 0x14e42ec87670ed6) (w 0x311c2da8fd50aee 0x11c20d84351fee 0x27a43338a2f0a86 0x299430985251a2a)))) (q (q (q (w 0x91a023c503203e 0x11c7ec47558492 0x47408640478a06 0x12dc325802f0ed7) (w 0xe747aa8cbf1a2e 0x27a42698d150122 0x2c14243852c9317 0x27ec1de85431316)) (q (w 0x3fa44f484d31332 0x134c5c08ac31a2a 0x140c68a89e9008e 0x150c3548c46808f) (w 0x136600884d88a07 0x2b5c3b886f91311 0x1904768452d84ba 0x1aa632780468c83))) (q (q (w 0x11e3548fff008d 0x27c465483d51885 0x18e413a8e4c8d53 0xb163358667058a) (w 0x16442da89df1fc9 0x19347f3844b0c22 0x29a462c8df30c96 0x402c023850708be)) (q (w 0x18e222fc2df1ece 0x1ba44bf82c7029a 0x30ec067879b0f2e 0x30bc1cc8fe7096e) (w 0x11c283866b0cce 0x3d9c30990150162 0x2ba46f38bd48163 0x11c28b81170932))))) (q (q (q (q (w 0x1e0465a8638829b 0x5342258d250f3e 0x141c3338a6b1fce 0x11c7b386130a2e) (w 0xdf405890151fca 0x45c24c8ae90a2a 0x1e22058c0470a2e 0x29a457c814d8b22)) (q (w 0x117c2a1900b0162 0x2ba428a837d202a 0x11c28b81170932 0x14bc4cc85c88163) (w 0x45e28a8517149a 0x117e49c87731269 0x13444a288f706f9 0xe4c27d449989a6))) (q (q (w 0x14bc02345c986fa 0x13ee1ce84fa8ee7 0x172449e8e7b08bd 0x141c08b899909f6) (w 0x2c43b985150a2e 0x11c298864f008e 0x140464c40b1880e 0xfcc65441178b36)) (q (w 0x117e410840793e2 0x34544f48047086a 0x3f5227dc0b11fd2 0x13ec7fb8c4714d6) (w 0x29942838a2f0a86 0x27a468a8fd9203e 0x2a5a27dc0b1008e 0x402427d45018cce)))) (q (q (q (w 0x90474d8fd089f7 0x397c11d882300ea 0x2a9425a80b90576 0x1d0c22582490d26) (w 0x157c67d85eb0e96 0x18ac1bf83ff0552 0x37d42488bdd06fa 0x19ac16f864b0c22)) (q (w 0x14e468a8c7b0a4a 0x134c62a8575203e 0x3fa426c89e909f6 0x8ea2cdc0470162) (w 0x12141be83ff1556 0x1ba416380cf096a 0x6fc2b0874b0d26 0x14947f480470cd6))) (q (q (w 0x27a427d84d309b2 0xc0c7d745258162 0x99c01e818b01e6 0x17347e885eb0032) (w 0x33740238a6300ea 0x345463d84d91fd2 0x2c44f484fb09a6 0x165c2cd85251046)) (q (w 0x28bc7ea901f0a72 0x3fa462a8ced0aea 0x134c63d86a9008e 0x27a468a84d909f6) (w 0x2c12079c0910162 0x3fa407985259d0e 0x134c63d86a9008e 0x27a468a84d909f6))))))))) (q (q (q (q (q (q (q (q (w 0x3ce0588fff0162 0x4322cdc1851b41 0x334c56a859b18f6 0x11c04880f31906) (w 0x27a427d84d31a2a 0x2ed458240f38162 0x10c44fd84850922 0x13ec26980f3086a)) (q (w 0x27a468a8fe909b2 0x1412023c0470162 0x226a058c0471a3a 0x3fb446640f38122) (w 0x225a26cc04702fa 0x2a6426c44fb9fde 0x135425d865301e6 0x1f6c73f876c89b3))) (q (q (w 0x19ac45a88b31002 0x166e023817d0122 0x253c4098feb12a5 0x1f3c0b387ac8b93) (w 0x19ac2e48a8d1af6 0x1db6023818102fa 0x1db44a88a8d0f99 0x13ec3b6c0470302)) (q (w 0x1dce0b8850489f7 0x11c1b0835f145a 0x39c47868a048f13 0x1e5e023817d0cd6) (w 0x1e5c55d89812019 0x1362410c0470302 0x1aec0b344d98c9e 0x2a6a411c66b16f6)))) (q (q (q (w 0x260600880170036 0x12ec0be88231971 0x136458c8a99017a 0x262e02384d50122) (w 0xca45fe85b31a15 0x2dec5a586f11446 0x26463338cb90cd6 0x26424cdc1bf1381)) (q (w 0x3e5a4c8c04702fa 0x199c2ee8665196e 0x269c2da85c0934f 0x974194861d0c3e) (w 0x160c2c08b7b19e2 0x25fc53f863d0c76 0x1bc437986f51446 0x262c4c88ff31312))) (q (q (w 0x2f465c8cf11532 0x5f40c084d91632 0x12ec02380910cce 0x9745f744d989aa) (w 0x2b046bd86f5084a 0x19ac3338a050696 0x39840b388108b83 0x24a20b3c66b1292)) (q (w 0x3cb42da861f8a46 0x187c483498b9fe6 0x26460bf8c768c3f 0x17024d3c0470122) (w 0x19ac1948a051826 0x381a4d6c0470302 0x18ec55085dd0c2e 0x25fc53f85830b02))))) (q (q (q (q (w 0x109437986f50f26 0x1f3c487825d1312 0x256c43c88f9128e 0x199c3cb89ad12ca) (w 0x1e5e02381810cd6 0x16d429d8c3112ad 0x217420986df0e36 0x14ee2a486310aee)) (q (w 0x304c3098e6f0bb1 0x14ea2ecc6670c72 0x109433e453b91d2 0x1eb440a825d1312) (w 0x19f640b881d1012 0x2a2a4efc4d90a69 0x193c4f4c3291cc2 0x14641be89491022))) (q (q (w 0x277c28385170a2a 0x13644cc89a70cd6 0x2b0475c8d7a934f 0x6042e084130c62) (w 0x33d435d4413808e 0x2c64174866b1516 0x277c28380bd0122 0x2dec66e8cb90652)) (q (w 0x269c58984d91302 0x170612e8aca89b3 0x269e26c864f163d 0x2c7a4efc527121d) (w 0x13664d384d912e2 0x8ea4b8c4c50fc5 0x19ac32880f31a6e 0x1ed443188ae934f)))) (q (q (q (w 0x26344d34a059002 0x2154564834f0dde 0xfcc22f89f100fa 0x1364335866706f2) (w 0x11c0bf8c770302 0x28144564a178122 0x1d45648a07114a 0x183c0678d0504ea)) (q (w 0x124422f8af7096a 0x147c29f837b090a 0x31dc4cc8a171952 0x5fc0c0852f00be) (w 0x1364023809102fa 0x281e32888ce940b 0x1b540234a05940a 0x5fc63b8b4a8dab))) (q (q (w 0x285e02380910cd6 0xca4567879b0df2 0x25fc27289a68f37 0x199c37786f3131a) (w 0x285c77887ac89cb 0x1f442a80f309ca 0x2ff41fa865113e2 0x6040be84bb0cd6)) (q (w 0x24426a804718ee 0x1b54502853515d2 0x181c5ab44e589b2 0x1d061ce874102ea) (w 0x2aec4938b351295 0x1bcc511897f1192 0x269e1948a170de2 0x2054409825d1391)))))) (q (q (q (q (q (w 0x1d044d388170f5a 0x6040be84bb0ca2 0x24426a804718ee 0x22bc4cd894c8e83) (w 0x136427287409337 0x13965038a050a6a 0x20443e188631a71 0x1d0649289391292)) (q (w 0x5f43a084e51f29 0x13540238c770302 0x13960488a050a6a 0x39c44ab88631259) (w 0x269e77386131af6 0x204c2da85770a01 0x2a2c1948f0d102a 0x1582280c66b134e))) (q (q (w 0x1bbc21389730386 0x254c4c48e310a72 0x22d44ad87cf12c2 0x311c2808965128e) (w 0x1014283845f00be 0x6040be85430926 0x244023817f18ee 0x3fbc3b6859a88bf)) (q (w 0x139426c866b00fa 0x11c0bf8c7702fa 0x14d428184bb0122 0x139426c809108be) (w 0x16cc2818ae688bf 0x1bc44af8a230cca 0x2a641948a1710c6 0x60440d8e730f9a)))) (q (q (q (w 0x11c333817d02fe 0x22cc49784e509b2 0x117c4ac89670122 0x60454c874088bf) (w 0x22a4023817d02fe 0x11a22fc45f0122 0x36c50444e580fa 0x1f0c12e84270386)) (q (w 0x199c0bf81810fd6 0x2444548545008e 0x3292213c53901b7 0x1d0602385038202) (w 0x2584495850f0a01 0xca46c2476d902e 0x380c3d649a78cce 0x27263358d7b0f9e))) (q (q (w 0x22a44a48a9913d1 0x2bec0bf864f1022 0x19ac29a85070a32 0x136480980470122) (w 0x12a405849e988be 0x120456e841916e6 0x27a422f84d92026 0x9b42f6893c8903)) (q (w 0x24e4272853901b6 0x6b40d48493080a 0x153c2a88c67126a 0x193c4a080470302) (w 0x117c26c8481128a 0x36c01c8b0681b7 0x117e29a80470a0e 0x59a240d01309b1))))) (q (q (q (q (w 0x24544a284c50c9e 0x17c22f848115f6 0x14d40be817f18ee 0x117e06d80470122) (w 0x202a08cc0db0231 0x11c0be8a1d1816 0x27fc22f84bb123e 0x46448e80911222)) (q (w 0x2f3a08cc0db0072 0x4644f54481882e 0x27a6327811981b6 0x1be41868a170f9d) (w 0x18f403e878b0446 0x12ec3338c9d0aea 0x36c27483770302 0x5fc63b845f09b2))) (q (q (w 0x26a2111c091008e 0x194c4018223082e 0x1e4058854302fa 0x27a406d84e90906) (w 0x13648098afb02fe 0x2c622f80470232 0x9bc2e486531041 0x5f425d866b0162)) (q (w 0x5fc63b845f01b6 0x13644f48091008e 0x2c608c8f7d0232 0x117c058837b1745) (w 0x168a058c0db008e 0x24b206dc195033e 0x368208cc90b0a46 0x1344023853502fa)))) (q (q (q (w 0x27bc0cfc0b1163e 0x2802111c0b1008e 0xe4111891f0a0e 0x1cec29a4223808e) (w 0x2c40cf83710446 0x88e12e847a833f 0x25847868e710cc5 0x105e4e487cc84df)) (q (w 0xdc427e817515c1 0x134429a804706ea 0x2a2a22fc0b1033e 0x3ff223dc3290c26) (w 0x277c49044d984ba 0x117c590819e89fb 0x202c29388088a47 0x2cac71386f08b93))) (q (q (w 0x202c2e088128e77 0x11c0be83291e1a 0x6040be83290f5a 0x9747f145c1808e) (w 0x67a410c95312c2 0xca456749df8c9e 0x148c38980b093d3 0xeec34a4713833e)) (q (w 0x148c058837516aa 0x38f408d419f833e 0x184c7238e7112fe 0x17041a58a8b0de6) (w 0x5fc63b866b0cce 0x248208dc091008e 0x5f44e4811b1042 0x11c0bf8c770302))))))) (q (q (q (q (q (q (w 0x1e6c4af411b8122 0x46c4b3881b12b2 0x141c02f8713033e 0x11c0bf817d08be) (w 0xf042b5411b93be 0x166a0cfc3b90a86 0x12ec03e819f09f6 0x19ac4ef811b0a6a)) (q (w 0x31dc0be85230162 0x2c6048804702fe 0x2a2a08dc99b1125 0x193432382df0c22) (w 0x228c29388a0833f 0x193c67a43b98122 0x74680870488bf 0x1f442a807301e6))) (q (q (w 0x11c0bf805f0302 0x31ec80986a90e82 0x117e328852f08be 0x13ee023839f170d) (w 0x117e01c845f1ed5 0xe422f8b811ed5 0xc1c53b445f8162 0x117a291c1af0352)) (q (w 0xdfc5ee445f8c9e 0x2ea429c855f090a 0x187c4c58c571fe2 0x15d45bd81191302) (w 0x19945898b1f18aa 0xca433386f11446 0x2d2c37789730a0e 0xb9c65c866b16f6)))) (q (q (q (w 0x14bc6d080911632 0x11c0bf805f02fa 0x26640a68afa8a4f 0x14bc293852318aa) (w 0x536048804702fe 0xb9c62c873b0695 0xee45928afb0652 0x53459185c909fa)) (q (w 0x141c0be866b0cce 0x148c293805f0a5e 0x536048804702fe 0x22843da8eb9115d) (w 0x117c0a680b08773 0x13f62c58c52829b 0x1632293c5b50b5d 0x536058814d1702))) (q (q (w 0x16cc0d58a870bd5 0x288c3258665060e 0x2d2c54586f10c22 0x24433586670652) (w 0x11c0c0817f0162 0xc322c6c52f0a0e 0xc3629c81bf12ea 0x205440c88130ffe)) (q (w 0x22622cdc6670f5a 0x25944ad8953061a 0x199c2cd858d0f9e 0x315c2ba818102fa) (w 0x5fc2918c550b2e 0x117c0588091008e 0x1634400430d8a5e 0x165c0be830d116a))))) (q (q (q (q (w 0x11c0bf852318aa 0x14bc22f80b10122 0xca41278baa861b 0x22d440087b50c22) (w 0xb7c59982e70c96 0x19ac33384e5061a 0x17c283818102fa 0x2c4023817f029a)) (q (w 0x149202fc52f0122 0x13ec6fe805f0d52 0x14bc0a6845f2026 0x2c4023817f0a46) (w 0xfcc240405f8122 0x368462b830d8752 0x148c297845f02fa 0x53402388d702fe))) (q (q (w 0x24401c805f0162 0x17e023805f0852 0x45a214d0131945 0x31548098afb0b22) (w 0x148c214852f08be 0x1454048804702fe 0x2c40a6805f0a2e 0x23244f488ce80bf)) (q (w 0x2cba08bc803118e 0x14e42b081bf00fa 0x2edc2f38b0b0aea 0x25cc51186650b66) (w 0x218c37786f1166e 0x199c28783291696 0x2474488814d0cd6 0x1efc0be880b08be)))) (q (q (q (w 0x27fc17381810072 0x2e040bf8b310122 0x248402380b100be 0x17c5c080391232) (w 0x7b46f744298162 0x2d942c5856d0903 0x128c06f87dc89cb 0xb9c3ee44a3941e)) (q (w 0x128c377834f0a2f 0x141422584e51592 0x22f41bf817301e6 0x194c80983a90832) (w 0x199c2918bc300fa 0x6040bf80910cd6 0x12ec5c0814d008e 0x2c402f853509c6))) (q (q (w 0x17e214845f0a86 0x1362058c66b1c05 0x2220a6c05f0836 0xa4c0ce808983d6) (w 0x1c0412482651e82 0x236442f89cd0bd2 0x16f4264850f0aea 0x18e42d9854b0b76)) (q (w 0x1aec4d38823190e 0x106c3338cf50232 0x2c54239844719e2 0x2c6c02f8b131302) (w 0x32e45bd832902fe 0x3a920f5c04702fa 0x1c044fc8a8d0ea2 0x152c2dd84c911b2)))))) (q (q (q (q (q (w 0x269c4118baf0c72 0x2da432881190d76 0x1a5c0f58cc3049e 0x1bcc37a8a2312fe) (w 0x199c5bd8a170de2 0x33c42e780bd0cd6 0x260458a8473088e 0x5f465c805f1626)) (q (w 0x11c0bf8a991636 0x14b205ec0911632 0x5fc0c08cf11532 0x2c6402f841b008e) (w 0x106c29641eb8122 0x7ac5bd442980be 0x2f630f80bd1fe6 0x2a6a0f5c17f008d))) (q (q (w 0x2c7c0238101020e 0x2f8c22d8ba888bf 0xc1c32644a389a6 0x2e645c6858b0c4e) (w 0x330c6f5845e89b3 0xdfc0d981bf096e 0x15d42f2855f0ac2 0x2ea429c84870c8e)) (q (w 0x150c08c84d91fe2 0x3fcc4b98b150946 0x19ac5a584290dde 0x2604589861f00be) (w 0x604678817d1972 0x2c6c02384d305ce 0x2c6458f80bd03d6 0x2dea08ccb7b0122)))) (q (q (q (w 0x2f41f482df0852 0x11042218ff319e2 0x2f602f861f0232 0x183a08cc14d1295) (w 0x257a0a6c4850922 0x2f421b84350eda 0x14044ac43e980be 0x9743c98e310852)) (q (w 0x199c63b83e9082e 0x10d420d80910cd6 0x44c02f80bd086e 0x155c6998c04882f) (w 0x110e36a805f085a 0x38c4214811912b1 0x19ac333825d0f26 0x44c63b805f0836))) (q (q (w 0x15dc16241198122 0x4643da87cd0f8a 0x1bbc3798a0312fe 0x10d432888c9201a) (w 0x14fc02f80bd086e 0x33c048811318ee 0x17c4fd900708b6 0xb1605e84430daa)) (q (w 0x24f43e182ed0851 0x251445489391292 0x10dc21a8091058a 0x14aa162c05f017a) (w 0x1eac3f88c770aee 0x401c07b87f50fda 0x11c048866b0cce 0x17c21b84350836))))) (q (q (q (q (w 0x1faa07bc4430daa 0x11c07b842982fe 0x1eb207bc0bd058a 0x4643e087cf0a1e) (w 0x11c0be83e9082e 0x31dc02f80bd086e 0x150c62380910226 0x17c05e843501ee)) (q (w 0x1fc454c886281ef 0x1f9c3f787db0f56 0x5f40bf87d10fee 0x10dc21a80470122) (w 0x3de07b805f017a 0x11a08cc25d0f6d 0x17c21a8b370422 0x1ce207bc0f7017a))) (q (q (w 0x346a108c1470296 0x244221854300fa 0x134c05e84fb008e 0xca43e842c581ee) (w 0x1be44c4834d05ce 0x19ac3338ad70ee2 0xfa612e805f0836 0x121c02381750969)) (q (w 0x10d421882c5160a 0x134c36a8e7b13f6 0x3de02f80bd01ee 0x2442162c17d008d) (w 0x10d459b8919182e 0x202c02f84370f7e 0x3dc01c80bd058a 0xe601c80f71242)))) (q (q (q (w 0x15d44658d431199 0x1bcc0d9897f0ada 0x199c1948a170dc2 0x244023817f18ee) (w 0x200c01c864f0a86 0x33c079804702fa 0x2c5422c84b50ca6 0x17c29887890a66)) (q (w 0x193c01c40bd8072 0x161412c808881ef 0x18e428987010ea2 0x39c413784c9098e) (w 0x288c4bf86970f2e 0x285c37886f30dea 0x23b449d88170fe2 0x106c33380bd12be))) (q (q (w 0x11c0bf8c7702fa 0x17c07b85570122 0x11c01c81811916 0x110480c8b148113) (w 0x17c29887890a66 0x1bbc2898abe817b 0x14e426484c70162 0x25343cb8e71142e)) (q (w 0x24ec40b87f112ba 0x22405e895f11da 0x5f4249803909d6 0x244023817f18ee) (w 0x194c463408981ee 0x17a2044c0390112 0x14e449a856d198a 0xda43cf871d1862)))))))) (q (q (q (q (q (q (w 0x144428986ef0992 0x1fac0588a1702ce 0x24f44a08e611022 0x154c46f89451272) (w 0x150c04485450aa2 0x5f40bf8c7701ee 0xe427580470122 0x194c46740898926)) (q (w 0x22601c80890163 0x14ea05ec3b70961 0x16042df85b50a22 0x17644d68413190e) (w 0x19f4194803909d6 0x173c023818102fa 0x25641f487cc82cf 0x1e7c44d88cb02ce))) (q (q (w 0x25fc3788a230dde 0x285c37a8a7f0de6 0x5f40488c770cfa 0x173c023818102fe) (w 0x22424980390ca6 0xc8c05d416781ee 0x16dc383868b04ee 0x160c31885dd0b72)) (q (w 0x1bc437a879314fe 0x2624264825d098e 0x20743fb87cf0f2e 0x199c0be817f0302) (w 0x17c20d80470cd6 0x23e443c895b0b9e 0x22d41748965128e 0x259c07b80890122)))) (q (q (q (w 0x1b5457d408982ce 0x1dca05dc05f0862 0x116425a84b10822 0x11c36a837d15d2) (w 0x2ec02f8431085a 0x3de04480390177 0x354c63384271269 0x251449c893d0c9e)) (q (w 0x153c0d481ad0aa2 0x101421a80f7035e 0x124c01c805f0112 0x2bec6d783bc8113) (w 0x134c4cc8e7b00be 0x112426c837c81ef 0x12d40b8850507e2 0x266402f80911752))) (q (q (w 0x6040f58e7b0176 0x2ee02384d301ee 0x2c5407bc6531191 0x2ec22c8e7b1332) (w 0x193c2a1805f077a 0x59e04484d30072 0x1edc34783e91029 0x7ac20d865301e6)) (q (w 0x15d4023818102fa 0x2ec22c8e7b15f2 0x193c2a1805f077a 0x59c04484d30072) (w 0x974173879281e7 0x3cc45a87cf0fee 0x116457c857502ce 0x19ac33383bd0176))))) (q (q (q (q (w 0x39ec02f841b0122 0x604327854303d6 0x11c04484d30072 0x2ee19482228113) (w 0x231a044c0891fad 0x11c0be87b707d2 0x232446780911136 0x17c0448437086a)) (q (w 0x11c0bf80390ca6 0x11e3bd88cc8073 0x258202fc66f11c5 0x2132044c6750cde) (w 0x238a048c101020e 0x21843b789ed0ce6 0x112c233802d10b2 0x26ec04884b5096e))) (q (q (w 0x21451440918ca2 0x141c04881091936 0x200c3398bd6810b 0x19444dd8c77119e) (w 0x218c46440918072 0x231c3db88cf1006 0x42404840f3917e 0x11c44d409182fe)) (q (w 0x2b320b3c039008f 0x59e0b382490bd6 0x8ec044898d1881 0xb7c0d988cd159a) (w 0x349c16b82dd16aa 0x147c1bc8b8502ce 0x182c1d38855137a 0x12d425b8071090a)))) (q (q (q (w 0x60400586510122 0x200a048c5311b42 0x17ac12488cf12f6 0x3684251851f170a) (w 0x26ec04280910a62 0x3ca0b3c0390ca2 0x59c44d85170302 0x191a079c17f0ca2)) (q (w 0x12dc30083a71a4e 0x2440798109096a 0x5f46d080850016 0x2467048cfe810b) (w 0x147c2b98b8515cd 0x368425884850c0e 0x92402340f3949a 0x53428f8b850bd6))) (q (q (w 0xc468283a70ace 0x2d5404880f31b42 0xe43288531149a 0x27b402f8764808f) (w 0x30fc42c88610ede 0x121428f8b8515ce 0x141c25a844b08ce 0x35640238a4d1b42)) (q (w 0x11e2988651010a 0x233c46286731431 0x20202fc0391136 0x984133818b0d46) (w 0x192c124805f10fe 0x2ddc5c286010bd6 0x128c60185970a3e 0x19445268b55008e)))))) (q (q (q (q (q (w 0x11e2988da1010a 0x23245f686710f1d 0x22ec46388cf1006 0xe46ac8827117e) (w 0x2460168c7880bf 0x11c042865100bd 0x26c44f187dc808f 0x17e3db87370312)) (q (w 0x180425b876b0c95 0x29346018b77074e 0x2fb4337878e81e7 0x231c4678803119a) (w 0x3cc41388bf1176 0x2146ac85311b42 0x11c009800b0ca2 0x6243fb40478072))) (q (q (w 0x2fb4096805e81e7 0x233c40188c91792 0x226c45f88bb118e 0x19446ac8047104e) (w 0xb72023c039010a 0x12d425b860b0f0e 0x10fc07e818a80bf 0x165c1d38015096e)) (q (w 0x2c2518c031086 0x59e2988a4d16aa 0x17c0678e2502d5 0x17e01c8651104e) (w 0x2134305810b19f9 0x17c601816716ee 0x230c64d853116aa 0x26c43c881170ca2)))) (q (q (q (w 0x4b45a987370286 0x22fc45d88c71006 0x19442838047104e 0x1faa023cda1010a) (w 0x29d202fc8a901ae 0x34ec7128673019e 0x209c28d8b1516aa 0xe44618cdb119e)) (q (w 0x10946af8ad6822f 0xe40c387b704ba 0x233c1e481171192 0x11c45f88bb118e) (w 0xe9a023c651010a 0x21608484b70122 0x194445c852f008d 0x2463128b98808f))) (q (q (w 0xe40df86d10479 0x59e1fc89c2822f 0xa320b8c0391831 0xc0472a41eb815a) (w 0x9be06b88008447 0x3ae2146c3c9169d 0x19d44aa42c58aee 0x31dc1a7436992b2)) (q (w 0xfc601c879c87d3 0x259a137c26f0fa1 0x243a208c6730cee 0x12145d644138dd6) (w 0x109e19d8de8882f 0x20b2221c6731261 0x2ea224c80909be 0x3c3c39740bb884a))))) (q (q (w 0x117e01c89551076 0x39aa251ce8f1b49 0x65c5e844fb834a 0x3552280c141027a) (w 0x1e92134c26904d6 0xe425a84b70896 0x14460e5859284d7 0x7561d181d50ae5)) (q (w 0xe8e0a0813d10b1 0x65a289c67315e1 0xe479245258412 0x25340df88ae8a57) (w 0x14ee06b8a088a5b 0x2a2c039149d 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073959),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(19,126455515504777),(26,3122240455364105195389349438561857214248787978),(27,118209916428351),(28,95),(35,1094496220117393614),(36,71335035919336430667890827),(40,10603716638),(41,1044962120163614886),(42,85837127803408787347546131),(45,9150670554525783654568),(47,1031424380426772503),(50,968374535870103697),(54,98967590600810),(66,69521204589668203077492895),(68,16107184249),(69,968375087236792467),(72,9187573055923462799541),(88,1794172),(92,13651113095330943262770),(93,37783101309053563033591825),(94,972895731106586825),(97,64383048328715367900954771),(101,534855084556336815274632355976),(109,614090803558139176332473483398),(118,118477903405421912725274630),(121,9731801112),(123,16107921520),(125,7932973744041330139274),(139,4722830387719816208426),(140,102264245985329),(141,767595368392434672892147269682),(148,123615100178952994481725446),(155,163418362162067680691423887366),(156,222849155601896803509655912454),(159,86322065752154),(161,3383643),(162,4612208486017445126173),(166,1094498969097773234),(173,1049465171377447046),(174,284758551638698843234070356047),(175,1040432681274720431),(179,132505983885488),(180,95663820357678),(184,2596457948433337581060219975884860),(187,10403110942),(188,963856642188427294),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,14905419600110310195234),(207,75264192533107112520695868),(208,873793445264703622),(209,873797843311214726),(216,38690090808160015501213752),(222,12323460919185893883983),(226,10846928735012546469894),(227,10847144912192706764806),(234,1040455773166362759),(236,819750800968704134),(237,1035923583082487942),(238,1035927981128999046),(239,1035927981531652230),(245,102266997989527),(248,132506721951920),(256,1342097980676988938),(257,1342130966025822218),(261,102266259734699),(262,95669055742090),(263,102266125508746),(264,8855279415932480438384),(268,12349530247),(273,1121514516997619865),(308,1085469776858718353),(309,65289927034732198289334346),(311,6715317487937110900759),(312,31435871654542306642878486),(317,1378131176279400466),(318,282280554021248159845097685010),(326,109412398870107956041179215),(327,1089971177462849682),(328,616567288431679147526644490420),(330,168229104672791),(336,968376736571383955),(354,13577348635934461648913),(389,136351858475160),(390,569519219266552935536223912130),(405,307039355139001662269479469084),(408,614091105752664574044606685318),(409,12685099164),(410,4665501444231601647912746288169094),(419,37783396492988639789695036),(425,80273610948675),(436,136355549028458),(455,487301631484064890391735115939970007236679),(456,12027736550504451858438),(461,1026919682631098536),(465,7600900817820719300686),(466,963883583378350214),(467,1035941177416278150),(468,69521130771167260737863874),(476,111230030769542853118722102),(478,136905439715529),(488,12175328519691929477130),(491,986403780873633931),(493,119860593524939),(494,113263389532298),(495,119860459298954),(500,96723215973969597569679408),(503,10551929457416385806361),(504,70372905418800),(510,6936818046012461760659),(515,8523391177432659263695),(520,2031745),(521,113260167282749),(523,69521389057112788866498754),(531,1441222257086529583),(532,15369232408),(533,277328795044833386145847509058),(537,133606837706953),(542,1026937277300359313),(543,9187564032778806075537),(545,14630789210),(546,8523269561548874842287),(548,856716772695067061192363753550),(550,2028466291749516060052333485178886),(553,1026940025743884441),(555,12470404365078758055954),(559,39881261830077277384602241333862055965),(564,1089990970954121427),(565,65894353330339971014918343),(566,1089988771796639890),(567,1089990970819895442),(568,1089990970954113170),(573,37783396492987538264752157),(576,136905372278951),(582,136355885498585),(586,37783396492986990253547545),(588,977399330868134008),(590,8412683685344585105555),(593,65289927304997659861041304),(601,68916704763853643288092819),(614,9187505488733838868674),(615,3481963),(620,616566985868164852638689968280),(623,12765709898993713274909),(624,1121530461929537689),(626,9187564043226314096814),(630,1878064824006230066),(637,132506654736553),(638,616566985868164853188513087682),(639,133055739748507),(640,58639802126322834567553158),(641,1094493471136538771),(645,132506990280785),(648,1121523314097250473),(649,1966209),(651,102264782397495),(656,34760233285634986286137366),(657,136904567079064),(658,7158178969948368552070),(659,13356005721448724906026),(660,118203473354823),(661,576522878871601199),(662,8855473083357954695207),(669,4722614207239980048409),(670,194621209362531),(671,1884387),(672,16242229475),(673,1982691),(674,4722780864068645797914),(706,13282160193960348811304),(707,297137347494716228791800496162),(708,13282196226605859799080),(718,1117024664621465768),(719,1080992019110232232),(720,1117020816129196200),(721,9150666051479267508390),(722,69288605738238080202272175032671887442),(737,277331515939561726010775109666),(738,13429788193594314162220),(741,16108069036),(742,15906611372),(769,134702658117778),(770,134704335896755),(784,13724918087124272185396),(788,136355885498580),(789,134706416484532),(790,601707171408358357520178626707),(794,911162559004888571988586995760),(800,7896026205551489114135),(822,233105055793214),(829,14351864145614343323654),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,963869287847886934),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,309521584070553927758970847288),(840,3514655),(841,3547439),(843,3481873),(844,3514641),(845,7158165463547801493650),(846,544997683627483183),(847,981851247072927834),(848,3547417),(850,828762948898070675),(851,3547421),(856,1121530462063755417),(857,4722789855321559089174),(858,14499591230488700059682),(859,9187564043776405405867),(860,14794739135668052885538),(862,237503102304318),(863,12215107647),(864,3186983),(866,3350823),(867,3186987),(870,11031603362225638146114),(871,7505377983709173572520184189345890),(875,3186995),(876,3219763),(879,3187043),(881,3449143),(882,9150670554527931400392),(883,12654745688531666354198),(884,3547447),(886,80273610948709),(891,4722789852024165097494),(892,3547457),(893,14647165200672710262850),(894,2028448957264014187361744988487686),(895,3318099),(896,14942313105852063088706),(897,711649014735487006),(898,1035908187906162790),(899,15052993570294320398402),(902,3023183),(906,3514703),(908,1121515068766945464),(909,3187027),(911,1089951383434608754),(912,118761684885527),(914,3449175),(916,3514711),(918,2596457946921700691196017059119164),(922,3514715),(924,1080944184179867760),(926,702641815480746012),(930,1508763056686776390),(931,264950301641537240492568870991),(938,96218677297201),(939,3416427),(941,264948790558054204299589271594),(943,1085494518957547718),(944,277331515939597768003812868140),(945,307042983687456028022492430370),(946,1116972981198831736),(948,73148498570860252624249006),(951,80273610948714),(954,1616856045618741298),(955,3449203),(957,66526762164272),(959,1288077325875011610),(962,15906472108),(963,136355079839911),(966,1544791853705740358),(970,114363102478407),(976,7932924197298468274200),(977,230906032537662),(979,316947410474810426097557692478),(980,4722776353871411855422),(984,66195846802871445708161179),(1003,684627416971264024),(1022,1562800753113423946),(1027,1094477526137757862),(1057,1121529912375042229),(1058,783706608773414958),(1060,819735405792378934),(1062,102264380407942),(1065,544750442628953973734476218508),(1068,927821796849270862),(1070,14315123807345938333762),(1072,981864992377716826),(1073,37783101309053011734274065),(1075,931042135182645058132356423741),(1077,309521584107542002496432750654),(1079,100617260548231),(1081,1026919683100868776),(1083,287236849347507371761057022026),(1085,98967590600828),(1089,596757225045801650684908077250),(1094,1121528813870399686),(1137,38689574245281106435366974),(1204,1094495120471548102),(1205,95667176218673),(1206,196819561537603),(1207,1026942225639678146),(1208,7600743172038122463310),(1211,3383583),(1212,2629919),(1213,563001634628960285),(1214,9187582063672540201140),(1215,3449209),(1217,38690090862208706842918960),(1218,3088753),(1219,12416393279),(1223,12215238719),(1224,136351656960057),(1225,227057741840446),(1226,13872528070710125060121),(1227,38690090862203211029659704),(1228,14497276099),(1230,153825742750172195952898288667683769876514),(1231,3481959),(1232,316947410622438425180156444710),(1233,36574286196931022201487422),(1234,15200693644017212915768),(1236,74962256293719262832951494),(1237,8929264587446643253417),(1239,316949224232528776009104212016),(1240,3547423),(1241,91277699689437103546294314),(1242,175929444204591),(1243,235304079048766),(1244,1292567181137403946),(1245,12483739711),(1246,12483674175),(1247,8043712770668483002454),(1248,1396182408629731366),(1250,74960558977053760920043654),(1251,132506722082992),(1253,72846340956976084891861126),(1255,1121528814205984944),(1256,1044962122311065775),(1257,1121523864993988761),(1258,963866538195730510),(1259,963850593868234838),(1260,819742548590772270),(1261,716152614094340142),(1262,75264155684704447117074579),(1264,3481935),(1266,927840490828922958),(1267,1121523865262686420),(1268,14020088508102268911645),(1270,80273610948732),(1272,1040449725382910154),(1273,1504258906229702735),(1274,1035947225669755014),(1275,3481903),(1277,1026937277300465858),(1278,69521315270132644193656966),(1285,10588949062300115591190),(1286,3247018808627530293273),(1287,3383639),(1288,316949224343168704206558650393),(1289,3468240117676453912598),(1290,7896026205551691227270),(1292,4722830405312002261039),(1293,2810191),(1295,1117010367546572857),(1296,1040432131183337622),(1297,3416445),(1299,87420503179310),(1300,7932924192900087103622),(1301,842260551895662682),(1302,14430003350),(1304,12322906976431257542726),(1305,3416411),(1306,27506309415048039130251290),(1307,86870076629022),(1308,1121524408642306150),(1310,2744607),(1311,9187528005075795230806),(1312,842259997576028190),(1313,2941271),(1314,65289927187888124550340744),(1315,136905573990457),(1316,62871780463815627174445190),(1317,1035945575462789254),(1318,16175112400),(1320,1441220608355975221),(1321,1044962120432017583),(1322,1085489020191244460),(1323,8929260079443331440723),(1324,113811198722078),(1325,95667981099054),(1326,10469851197),(1327,1121529363692978356),(1328,15503745190),(1329,1085481321395232934),(1331,13208413754460270542886),(1334,711631969956159518),(1335,1089957978155278366),(1336,972895731307430035),(1337,9150670557827942449320),(1338,576512433510932502),(1339,16711983288),(1340,842274297670262931),(1341,842274297670213779),(1342,132505715417264),(1343,3481969),(1345,132502963200105),(1346,1085469226834428073),(1347,833263249520951440),(1349,4612208486565859000376),(1351,284758853980834210783664201807),(1352,1103498469489172659),(1353,8523364137141049614495),(1354,316949224232528776009641082936),(1358,111225898279992691517685777),(1359,2170465435547780508135207559380998),(1361,1116979576859156510),(1362,3416435),(1363,3088755),(1364,69823804974932690222702726),(1366,284758551601733291994249576486),(1367,136346555850807),(1368,13651153631026661179442),(1369,134706416525492),(1370,8892357580805304344770),(1371,13208332681418425950255),(1372,11806492734451031138352),(1374,132505110683753),(1376,1089984367642452046),(1377,132505916866767),(1378,113810124980270),(1379,986390583647101062),(1380,131953073455153),(1382,131951059410991),(1383,14020088508102268911676),(1384,27808651527896491276943423),(1386,118211393167510),(1387,13577366650333239574576),(1388,3449191),(1389,69520134534379144305860742),(1390,8412710713540291920066),(1391,102816551944246),(1393,1085485721589465289),(1394,1080963428250878096),(1395,74962293209726508034818248),(1396,1026940026482163906),(1397,8929206034605582499975),(1398,1121521666105114818),(1401,136351858401432),(1405,1026942225773822146),(1407,930969599781064652067789275161),(1408,136903694680169),(1409,136903694032953),(1412,1914089222441615402),(1414,132505044336838),(1415,1049465170840576134),(1416,8486326530506415587462),(1418,1085492868750647490),(1419,1121529363693240532),(1422,1094477526070509718),(1428,11678228543),(1430,96719895442927891702546462),(1436,119310837670039),(1437,1121530462063894697),(1438,136905573990569),(1439,931027632500442595834974421017),(1440,37783396492988639521259576),(1441,2454431560583041301546289728946210),(1442,842273747109200022),(1443,2028466290842674116885172300431366),(1444,136903627784342),(1445,1441220604396503069),(1446,1080982672120594589),(1447,13356005721448725102666),(1448,1121528813870252208),(1450,1085495068847743184),(1451,1040449725517127830),(1452,62871780463815627778539664),(1453,2069053393575331976329668780900358),(1454,34759975017706604036612121),(1455,1085494518957400233),(1456,1035925232752582790),(1457,228707009282110),(1459,38690238436163497690366014),(1461,38689094494807957900247062),(1462,783713206849847430),(1463,963853886832238615),(1464,113813011087441),(1465,114363102478471),(1466,132505044336775),(1467,69521204589670402503540930),(1468,9187568547375093317801),(1470,1121521114201645228),(1471,75264635363109006095343816),(1472,136903963369680),(1473,576512433108410385),(1474,15906570445),(1476,13208413754460270772294),(1477,116010826260627),(1480,1121523315976364201),(1481,37783101309060161110409278),(1482,70126220951341723301773506),(1483,1040455772629557383),(1484,1121530463808970968),(1485,87421375152144),(1486,75264561576132708304060583),(1487,103367400792108542938767439),(1488,1121523863249158325),(1490,1089990971021205705),(1491,7302553858654636807934968194465862),(1492,75264118741673954950840514),(1495,37783396492986988508872733),(1496,118209178165311),(1497,118761684787223),(1498,1040450275608510671),(1499,1121528814205984976),(1500,1612416770911297634),(1501,616566985868164851538708725954),(1502,100953275899617768179892303),(1503,37783101309054662612598832),(1504,74961518347386323484606623),(1505,9187505489833484738763),(1506,34760565381073157921366095),(1507,10551947485560401289245),(1509,2914918868505602547738),(1510,14631403723),(1511,981899081869263046),(1512,7158129430352400441490),(1513,127558852821031),(1514,132506722107596),(1516,13577380161132188794897),(1517,114852675792886373922201692),(1518,8929206035155875692742),(1519,15089999657227509891106),(1520,8929264583050610270409),(1521,9187573055923462799573),(1522,16617114724944771795730637837180223498),(1523,8966158070098450620623),(1524,1117024664621359272),(1525,1666456668710273139),(1526,104576695564619044209549341),(1528,8892326058356624605360),(1529,119861331779735),(1530,11678351531),(1531,616559428347343398083389521968),(1532,309520072839564486373655674928),(1534,72846488431799447537041464),(1535,118761685925911),(1536,1094475876803010707),(1539,1040449725516931207),(1540,1121529914053157077),(1541,37783396492986990253768733),(1543,1508769654561849426),(1544,12322888963682015502343),(1546,73148498570861350457376847),(1549,2170475350252355925755882562535503),(1550,132505111232621),(1551,783676368243744814),(1552,1117024664621359281),(1553,132506990485703),(1554,118761685434451),(1555,2271889873848535090615370251567138),(1556,86749319824808420141678617),(1557,1666430276203339874),(1559,16175128777),(1561,118207567044679),(1562,1630361895557636173),(1563,13318999609771288756258),(1564,2819502548305685706285523610517510),(1565,114852565094406983399596124),(1566,127008761258150),(1568,1855553419382030384),(1569,69823436044572409723961478),(1570,8486484121854260568154),(1571,74962330121229603585056975),(1572,972895730904776839),(1573,8929061901822569136274),(1574,16308699160),(1575,75264524556531677361733805),(1576,1121523315976560841),(1577,70126220951343373106135234),(1578,9187568547375831818456),(1579,75264561580636860640370904),(1580,1121529364297220297),(1581,9187568538578664751284),(1582,1121528813668868272),(1583,30225064158939170161885194),(1584,118210788794518),(1585,38689906390261073732845630),(1586,842273746773524627),(1587,1044962122311327951),(1588,134706416484541),(1589,1121523865061089449),(1590,797232803033186448),(1591,117109666349102),(1592,616567288431679170618536394952),(1593,8486479672687237652682),(1594,13208386729564038815814),(1595,136351656902713),(1597,118761685901447),(1598,9039931532844889342146),(1599,9187564044322335940742),(1600,13651153627726985224245),(1601,8929206035155875651785),(1602,8966158069548157690003),(1603,14020088512500852293692),(1604,118210788769875),(1606,15089945614031377539106),(1607,13208413748962376736809),(1609,157236001693727),(1610,100067236446375),(1611,1026942225639629000),(1613,1094493471136735379),(1614,132506722107595),(1615,9187564043225576104141),(1619,1085495067505270953),(1621,8043748804420351656137),(1622,824256599015235647),(1623,1026942225236975816),(1624,163424407602926079720237907974),(1625,9187564043226314367183),(1629,13208332681419164295238),(1630,1089990971155439762),(1632,1040449725315375251),(1634,12215263399),(1635,1121530463137489065),(1636,1067467474789310662),(1637,12618090910408166268950),(1638,12618090910408166268998),(1639,100066027610166),(1640,37783396492985339241529400),(1641,8966090515553747280019),(1642,14315123789751940145186),(1643,122407096840658888262115334),(1644,27808651550416138681237526),(1645,1026942224498704541),(1646,8412688189493700214941),(1647,14905419600110645796898),(1648,819754099772031030),(1649,13651153631026661310546),(1650,837766299459616934),(1651,1044962122311000233),(1652,10201481240),(1653,463042471359269041020626583615),(1655,1040428282691272873),(1657,1288079525368029213),(1661,35063091988392191936053318),(1663,7969961822627082592394),(1665,1089990971020722311),(1666,873796744135131270),(1667,1035946125889749142),(1668,8486470663288824971398),(1670,16616688737389691836617105506075492358),(1671,66499000698578074529382538),(1672,1040432681274695830),(1673,8523413684433464967302),(1675,1040455773166624934),(1676,837755298705039387),(1677,69823804979453883109982342),(1680,968382784086392978),(1681,2089335797133173826439968242941962),(1684,14698086424),(1685,108208048433037489554079782),(1686,14698332214),(1687,12214550582),(1688,1878064824006098994),(1689,125908511481958),(1693,128107534688406),(1694,32342566145363964701524006),(1696,15503999111),(1698,8707700969084058984465),(1699,963872585443115031),(1700,1878064273109434418),(1701,824246153117778006),(1702,7158165463547197513866),(1703,1121528813870399654),(1704,19948973322278186973741062),(1706,102266662387880),(1707,8412526042313250930856),(1709,56826413423925238221193362),(1710,810742502202261534),(1712,963870386016215063),(1713,100952906816086719758729270),(1714,810742502202146832),(1715,132506721845420),(1716,873797845257543826),(1717,1035926881885814886),(1718,1035941725024346271),(1719,8523413693231168536710),(1720,101716571013289),(1721,127008760971335),(1723,7932924197847889428614),(1724,1089987672217706642),(1725,1089950282781990928),(1726,1288072928298262554),(1727,824256600089125014),(1730,7707914878258862014830773967618108),(1731,963870387493060671),(1732,56826413423925238221193367),(1733,9150620988537844391975),(1734,96217938935824),(1735,8892375604000108069040),(1736,100065222320144),(1737,8486321992267675230262),(1738,117659958689855),(1739,824256600088952967),(1740,126456051843135),(1741,100066027626524),(1742,119858981978175),(1743,12214829119),(1745,1080950780377014302),(1747,1085495067438088337),(1748,8892141388779454971934),(1749,9187577558973266985127),(1750,113809252556830),(1752,12483657899),(1753,102266997956777),(1754,13577348635934797389872),(1755,13577348635934797389871),(1756,4722848418062922276926),(1757,8892357585203820658882),(1758,8043492043707663343646),(1759,12765628834750780792858),(1760,7637825846010816356518),(1762,4908912642396202648349303235002568),(1763,131957033476281),(1764,1121523315976298665),(1765,247604330274331943912413085714),(1766,34760011924705551143452694),(1767,1117010367815549017),(1768,9150404799260976144438),(1769,11437373169657520111647),(1770,74962256293718162583183510),(1771,74959009283906837427200087),(1772,4908912641489139218137072927146134),(1773,1080981022584717456),(1774,8855428066060157960336),(1776,8080547694432385982598),(1777,68175828475979),(1779,70428415467721786926940354),(1781,96768768655499),(1782,1441222253529718809),(1783,136905372336297),(1784,10604257310),(1786,134706416558269),(1787,968374537145409671),(1788,9187568546825404866761),(1789,4722722307926835839007),(1790,9187568539678377894089),(1791,73146875099735434166681735),(1792,72846340947968885301567633),(1794,13208386729564038815782),(1796,128106460790951),(1797,1067455378080784550),(1799,38689094467781410722856977),(1800,13208337187767973437478),(1801,828762948898119827),(1802,132502963716201),(1803,103916131229846),(1804,569517405434962017292318195775),(1805,16175112368),(1806,1035941172315086919),(1807,1040455772763971750),(1808,599232500292500697545736077446),(1809,614091105974070521880817033383),(1810,1294399),(1812,75264635363083714307678375),(1813,1094475325906346131),(1814,2454451367623817491130021256298518),(1815,68915560944106289157628051),(1817,1080981022718935184),(1818,1121530463808970936),(1819,58639691477383589835980938),(1820,828762948898177171),(1821,1121523862846480534),(1822,9150675058121249792105),(1823,1117019159009247337),(1824,1116991675178483832),(1826,963836848563445846),(1827,1089988765688963158),(1828,13355924648408021327914),(1829,968374537145278527),(1830,1094498968359288949),(1831,8043492070650799120522),(1832,8892267494516890919078),(1834,968375087236792473),(1835,10603716655),(1836,13651113095330339184727),(1837,8412710712440646025373),(1841,9150675030637351862389),(1842,124806650757288),(1843,74962256293718160435437736),(1844,8412557571359201657000),(1846,134706416476340),(1847,8929151952371149840465),(1848,1090003059340124272),(1849,9150566931049000927325),(1850,8929206002164486258781),(1851,30225396227355194209665034),(1852,30225912776724953459679272),(1853,16711983320),(1854,9150404784419448447030),(1855,9150675031733708955702),(1856,16644964481),(1857,9150548930945954291766),(1858,108203325485551235583762502),(1861,113643749955257346237980728),(1862,896317493198766215),(1864,68915671629080378624770198),(1865,68915671629080378624761991),(1866,7158178974896976421023),(1867,309519165923775795572653817873),(1868,133056410730662),(1870,842269899086995622),(1871,1044962119693820079),(1872,117653515763736),(1873,2434178864865948503441732438204450),(1875,6863017558368784269427),(1876,7896048723000072126550),(1877,16308748318),(1878,1914089222441812010),(1879,1040455773099507878),(1880,64684431147823790384267350),(1881,136905573728409),(1882,132506990280849),(1883,8892294512816187367510),(1884,1657386792259280913),(1885,75264598474125008059375810),(1886,1035948325181448397),(1887,117570471175457090184601610),(1889,128108541165735),(1890,10884029392041627942946),(1891,10551929466763308425241),(1892,13872496542763753201720),(1893,891425031574052344718489354278),(1894,576504186167091222),(1897,14765654105),(1898,132506722099376),(1899,75264561576132708304052391),(1900,111829881547431942942285874),(1901,316947410622438425180424880170),(1902,1010267275345448851108805279782),(1903,487304290122605574901487157182466651111458),(1904,103916131229862),(1905,8929061902373466005673),(1906,702628070175957020),(1908,1116992773615460380),(1909,111830250545370408986271794),(1910,8357145077019869316715452056453176),(1911,6973711533059362496566),(1913,9150521906047507890285),(1914,1540282755446235158),(1915,1441222253194059793),(1916,1121528813870096557),(1917,104576695600647841765384221),(1918,1103503417291497651),(1919,819738704729284624),(1920,12765628834200420605963),(1921,95667712679960),(1922,7158160953350030549130),(1923,508958439100612655),(1924,1116992772810154000),(1925,7158165463545855164550),(1926,131951865233469),(1927,8855419025868774957083),(1928,37782879876059936514629661),(1930,1693423836756484184),(1931,1085497268139008167),(1932,792372905794208221732836605999),(1933,1121528813870317752),(1934,8043744286519219970071),(1935,136128068440738034159215693611858126782470),(1936,1932094272082010141),(1937,15571148995),(1939,96722920708957629336453167),(1940,75263602219316446341030067),(1941,6973711525362110013470),(1943,1117005969499996217),(1944,9150404814659709632569),(1945,810742502202245148),(1946,1080962878159519856),(1947,127008760193063),(1948,111834788989416825252872242),(1949,108203104088588605979025455),(1950,931005871798895127404382863416),(1951,10552519497145681166367),(1952,981883686357368922),(1953,131955220652110),(1954,940909392186893088302765359164),(1955,69521167673662056447795350),(1957,72846304009446391815987376),(1959,1022435325195247754),(1960,990912324880195659),(1961,614091408352576911636838203448),(1963,1040450275608486038),(1965,981886983817388059),(1966,111834567619415312622739506),(1967,114853561236600261303566360),(1968,316950433269073898224575283262),(1969,102814538481688),(1970,1040455771018895529),(1972,1067478468093370536),(1974,284758551601751309691830812694),(1975,981886983818158173),(1976,41210976806737212578782457340136767544),(1977,6937153602757642903437406078885910),(1978,111225787635561995961163824),(1979,12322934004626561294353),(1980,1540348726613663766),(1981,7158178974346951868550),(1983,8486466127797655748697),(1984,102262702514291),(1985,1040432681274704047),(1986,569517103203394519795109658686),(1987,9150670554526656102568),(1988,18777373889420711654804180977653661713),(1990,7932942225442484772927),(1991,30225912736189258144243752),(1992,940900323176949431902776746044),(1993,8855279414280326471707),(1996,8892371100401084883138),(1997,851283146259751062),(1998,107214061944976),(1999,13208620921142909927527),(2000,1085468127255666827),(2002,69521167570066619963170950),(2003,8855225372736348012656),(2004,594267742928275589940359774320),(2005,131953073193023),(2008,8929174493463661822102),(2009,6899798441129537486876),(2010,104579684166843116713918490),(2011,968376736504135827),(2012,9150427321111833264248),(2013,6937183316948720518830955654995990),(2014,74962293182692814099144904),(2015,74962293182698311858643142),(2016,1085468127255675049),(2017,1035930176594993251),(2019,112163810566303),(2021,72846193301955953345216706),(2022,109412029908202684592807978),(2023,118211594076249),(2029,16711983319),(2049,616567590663134074275762970824),(2050,4462655056206179551408873255616652),(2057,13960339651),(2062,1089990971021189321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2578003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca2b3cdbd1071 0x160e01c83c90ffa 0x37122c6cbf305ad 0x105e0238b77082e) (w 0x2f822c9cac11219 0x65a2cdccdb1cb6 0x16de16e8df70206 0x5ba0b5c03902d5)) (q (w 0xe424f416f8072 0x5b601c816c893f 0x13d227bc03909ed 0xe427944f58072) (w 0x129601c84a489e7 0x1282253c039094d 0xe427c44a18072 0x102e01c840a89f3))) (q (q (w 0x1022206c0390819 0xe420744098072 0x16e601c8a74881f 0x25ea2e0c0390ded) (w 0xe450945c98072 0x180601c872c8bb3 0x2daa303c0391681 0xe44c9460b8072)) (q (w 0x199e01c89968c3f 0x1af2335c03910d5 0xe43d1467d8072 0x1a5601c8b628d1f) (w 0x19b2351c039136d 0xe443b466d8072 0x1aee01c8a108d53 0x3042359c0390d65)))) (q (q (q (w 0xe45de46bd8072 0x5a601c81688da3 0x2e4a36ac0390eb5 0xe44d046e18072) (w 0x1bde01c8c628dd7 0x358a389c0391345 0xe45b3471d8072 0xd1e01c83468e5b)) (q (w 0x3a5a397c0390ef5 0xe45df473b8072 0x1d6e01c8eda8e83 0x3bd23b5c0391431) (w 0xe4707476d8072 0x1a7601c869c8ee7 0x3dc23bdc0391e0d 0xe454a47898072))) (q (q (w 0x1e4e01c8f528f1f 0x3dca3cbc0391ec1 0xe40d8479b8072 0x1e7601c8f788363) (w 0x2e0a2d2c0390b49 0xe47dd479f8072 0xe601c89ae8f47 0x1e9671a858b12f9)) (q (w 0x1fca3e1cf210d45 0xfd45e647fd8312 0x208621a85eb0752 0x105a411c67312c9) (w 0x324c41e441795f6 0x21ae39484a490ab 0x19066b086411049 0x127a43bc6731241))))) (q (q (q (q (w 0x1e3670e89530f1a 0x10d46398a4d1785 0x19cc45a48df89a6 0x19a437384a092e7) (w 0x25d633987f68dcf 0x17aa4bdc67312a5 0x1634307497d845e 0x22341ae84fc8b1b)) (q (w 0x2606339894889fb 0x3a324c4c67311f5 0x19cc467498b8066 0x103a4c9c651131b) (w 0x265e1c387458e8a 0x208a4cdc673121d 0x19cc4ad48239326 0x2c3465784b09327))) (q (q (w 0x1b9e06f86e69343 0x14d24d1c02b03b9 0x37ac04049a795f6 0x14cc32549ad83ba) (w 0x1aac51984f4935f 0x270e7618246936f 0x243c47f84510891 0x6f448c444991fa)) (q (w 0x27cc48841bd8792 0x34640b549c9924e 0x36ec0b3851e939b 0x6cc765451f9332) (w 0x278e0148d0293bf 0x39b24f5cbb30819 0x27be5cc8f1b055e 0xc1a2cdc5190b35)))) (q (q (q (w 0x120402949f9855e 0x150c26c44818b16 0x121403e876893ff 0x5a23b4c109096a) (w 0xd2c16f8249088a 0x35ba222c34d084e 0x74c68880290a86 0x75c1d08e989403)) (q (w 0xe865798ce483af 0x24b4501c6531195 0x281e0c38818940b 0x29c2045c2810115) (w 0x42c6244a098206 0x284e58085da9423 0x1934325859518f9 0x2866256864c942f))) (q (q (w 0x259450ec3291031 0x28be51e840c944b 0x1f2a51dcd3b0b3d 0x26e40b74a4f84ba) (w 0x11dc04f86fc9373 0x7c0f18d0c813f 0x8ec11c80970086 0x26c4349816f02da)) (q (w 0x11945ab4a658536 0x2edc1168b5094d3 0x161e0f48586845b 0x29941a64a6b8bb6) (w 0x3c62532c6f9069e 0x5aa538c6f90d26 0x26c433e4a75824e 0x2a2651186949503)))))) (q (q (q (q (q (w 0x19f2546c6e91ba5 0xcec3bd4a958df2 0x20f40c08e6e8ef7 0x389461483ee952f) (w 0xca42134a99898a 0x1ab43718dd29537 0x261c53d869a9543 0x21be4378b108d37)) (q (w 0x261e03d80750331 0xb5c0e882870329 0x1c342054a7b85b6 0x17dc14c8dca8e1b) (w 0x286c5cf4aab8bfa 0x74c2b94a1b93e6 0x2afe21a822c9577 0x2b0623480cd016d))) (q (q (w 0x317a565c3c915a1 0x1512569c21b0532 0xdfc2064ae188a2 0x2bc622884f895df) (w 0x306a57ac53912b1 0x6243e74af78a72 0x36450583ee95f3 0xfbe25d84e70fee)) (q (w 0x314a505c99f18e9 0x3e1457ec58b0a86 0x139c26984bb0cd2 0x2c341bf8a0c960b) (w 0x2f0c5ae8442941b 0x5f44208b05141a 0x12ec41185f10cd2 0x139c4ba84d310ee)))) (q (q (q (w 0x144c4c084111312 0x110c09683ee960b 0x208c3348a0d1786 0x260426988770976) (w 0x25d4582881d0a26 0x1b9a1f7c41109ce 0xc7c4b9827505ce 0x9b463682db0452)) (q (w 0x233c03e8d6d02ea 0x139c4ba84bb024e 0x2edc1f78df10302 0x165c32283f50bd6) (w 0x2624576843b193a 0x26045e1844308a2 0x144c41184d310ee 0xa6454f46e78822))) (q (q (w 0x17f40b481b701a6 0x15842d88ccb0bee 0x133c392877700fa 0x1ccc398838d133e) (w 0x14e437384f9146a 0x110c2ba8a3908a2 0xf145e1895b193a 0x12ec2e788230cd2)) (q (w 0x139c4ba84d310ee 0x10444c48aed0876 0x144c4a388f91302 0x9b2069c3ef1be2) (w 0x2afc5a88a8716f2 0x34c1d4807d0b16 0x134c41185f10302 0x2624576843b09c6))))) (q (q (q (q (w 0x37c428989810822 0x14e44ad40d387de 0x11444a985750f1a 0xffc2218bb70bce) (w 0x138c25d882315ba 0x2bb421d84d310ee 0x144c4c084111312 0x1c40c541b781a6)) (q (w 0x8ac049805904da 0x179c2f584030b2e 0x2624576843b09ce 0x16628989810822) (w 0x256c54780b10885 0x21dc02c85b31046 0x6dc4a9841109a6 0x2c14069899b0976))) (q (q (w 0x208c2f8898915fa 0x34c20884d30a26 0x179c2ba899680b3 0x266c411895b0a72) (w 0xfd45db8953078a 0x2624576843b00b2 0x134c43b85131302 0x353202cc0d30822)) (q (w 0xf5403c864518fe 0x10ec03e8b0d193a 0x16633980588127 0x1644c08c551585) (w 0x104428988230be2 0x315c21a830c8163 0x165457d88230be2 0x26044c484110162)))) (q (q (q (w 0x2c602c85131586 0x110c2288af71325 0x2d542ba859515f6 0x2c44cd88771312) (w 0x14d462b897b0a0e 0x16441185f11302 0x5a2069c4110a26 0x22344bd41b78476)) (q (w 0x1044289837f070e 0xe36058899b10ee 0x110c1f7c6531319 0x11446078a308807) (w 0x191c30883ef0886 0x106c4cd887700b2 0x2eec4bd8539071a 0x34c22085f10a86))) (q (q (w 0x208c4c989890162 0x100a1f7c4110a26 0x157c3a487151462 0x106c4cd83ef0aea) (w 0x2eec4bd8539071a 0x34c22085f10a86 0x208c4c989890162 0x3542058c4110a26)) (q (w 0x27414c838b1a46 0x1584021854b0436 0x17dc2fe855f12da 0x2b6427c8e490b56) (w 0x1c445198757154a 0x102c1e485390e1e 0x25ec4cd841b0792 0x15d422c84430896))))))) (q (q (q (q (q (q (w 0x31645d484870c8e 0x2c5421a88230be2 0x2c44c089890a26 0x2764c980590822) (w 0x34e3348a2f02dd 0x34c6f8810913fd 0x12c4067811d06fe 0x2744f78f1b096a)) (q (w 0x16405888230be2 0x262458a841b0822 0x144c21a899b1302 0x68c03a8168813b) (w 0x4044b9830704e2 0x25ec57d86690ed2 0x31ec62a85970aea 0x315c20b89a106fe))) (q (q (w 0x17c462c89811312 0x47406785131046 0x192c16f8485096a 0x2c404e85350922) (w 0x27b2069c0590822 0x315c20b8c7b0ce6 0x208c2f88c590a6a 0x16428989891302)) (q (w 0xe3604e80b10822 0x315c20b8a0900c6 0x12d408e80d30316 0x14d4248864b090a) (w 0x31644c0809d19ba 0x16441185f10162 0xfbe4c485130822 0x25cc138806f02d1)))) (q (q (q (w 0xb7c069818b07de 0x12d432580cf023a 0x337433484850922 0xdfc62a857512f6) (w 0x262462b84171342 0x17c40588c591302 0x14d428984111046 0x62a069c059013a)) (q (w 0xc0c543827180fa 0x1fa1f7c08f0356 0xc1c00c817f04c2 0x62a1f7c08f07de) (w 0x6ac136807d148a 0x23c325862b056a 0xc043b4818a8807 0xf41c6840307de))) (q (q (w 0x2bec069851f011e 0x315c20b8c7b19ba 0x14d462a85971312 0x2c462c8981013a) (w 0x104402c88230be2 0x47462d438d8a26 0x62c13684b50356 0x4c039807508de)) (q (w 0x34c28f808f071a 0x2bec62a84170b2e 0x27429a8cdd18ae 0x17c402c80b118b2) (w 0x10444c489811046 0xc0c1cd40598a26 0x91c0b4409d860a 0x34e39a8dbe8163))))) (q (q (q (q (w 0x3c8a182c75d0b89 0xdfc207438d8b16 0x100e12787cc87df 0x11a2208c99911ad) (w 0x28f46be44419b8a 0x3c8c5ca44438816 0x1f142e2c58b0a27 0x5c00d801c8c57)) (q (w 0x1b9e30f8c408ce7 0x13d2186c30d1585 0x16437344f588a2 0x1e3622884a68ebb) (w 0xd2a43bc9cd117d 0x263c0b44973952a 0x25ee3bb868e92eb 0xede5ca83b70ad5))) (q (q (w 0x1f8a4c0ca7f0cd9 0x29fc31a49898312 0x129a31ac66d0dce 0x2a24330498d8e52) (w 0x265e54a84449327 0x5b20dec1bd0815 0x1a524cdc6a30d22 0x3c0478f49a19a62)) (q (w 0x28cc286850909f2 0x1a5447183890702 0x1bda4ffc3c91bf6 0x16c2506c54d0a8e) (w 0x27fa51ac18f0326 0x11446fd8a0d06aa 0xf2434a8757146a 0x283621c85ea93ff)))) (q (q (q (w 0x2e8251acb090cd9 0x27e43264a398556 0x133c33649f98c8e 0x16d43388992947b) (w 0x2d3c7c785ac9327 0x268e4d18246948b 0x9f2547c0b5051d 0xb0c16383250132)) (q (w 0x95c37c86e90696 0x9f6373867d04b6 0x5ba54ac0590c3d 0x202c0be882f0c82) (w 0x228c3f282e71696 0x365402c86a30d22 0x2b7649086ef0312 0xd3417383291d41))) (q (q (w 0x2b743df825d069e 0x365402c88a31242 0x365402c861f0dde 0x2bde0f38c2695bb) (w 0xc7c417814b1d61 0x164124823f0a76 0x6ac51c82a31ace 0x10545a8453b8366)) (q (w 0x247c2c5856b1d6e 0xc0c29d87e495fb 0x19245cc8c5315fa 0x15b42b5803311ae) (w 0x2eea019c91f0b16 0x190c1578c5915fa 0x359a181c91f11ae 0x3c6c55981ab198a)))))) (q (q (q (q (q (w 0x228c45e80330606 0x246c48f858b0ada 0x3aa418f403395ba 0xb0c405832104ea) (w 0x1be43748b4b0696 0x365450f86390f16 0x19bc31788a3117a 0x91c0d9802b1242)) (q (w 0x15ac20a83b68607 0x235c18185750bda 0x1cba181cadd1236 0x228c181853b8492) (w 0x18e42ba80528607 0x287c1a786f312fe 0x22f4124823f1b2a 0x190e337862f11ae))) (q (q (w 0x287c379c61f1349 0x15d43c5c62f1b2a 0x81432189a59ace 0xcc3378e470606) (w 0x248456e891b117a 0x270c0d28d668067 0x8144d243039346 0x19bc56e891b117a)) (q (w 0x2b7448d83031242 0xc0e01988a30a76 0x17e43a982bb1d95 0x267c3bb82e517be) (w 0x19b434786e707e2 0x216c48989190a72 0x1a8a29dc249122e 0x37bc4d146438e2a)))) (q (q (q (w 0x27524d2cadd1236 0x5bc343882f079a 0x16f41608279033a 0x16b42fc80230376) (w 0x1ddc2af82930ac2 0x1a144d8899f099e 0x19f4336868f0aea 0x359c6f785390eb6)) (q (w 0x26940fd82051232 0x244c02c8d950a76 0x247445188d510b6 0x248456e891b117a) (w 0xc0c48f8033122e 0xe0c21a88fc8047 0x16ec2f5868b0e0e 0x16b40dd85b30b7a))) (q (q (w 0x267c267855f0ac2 0x359c29c866d0aea 0x26940fd82051232 0x235442d8913117a) (w 0x245c56e891b1146 0x365402c86190c36 0x6ee4908613123e 0x19642d58e790b59)) (q (w 0x1b9c1f884cf05ca 0x92448c85390cda 0x186c02c8d950376 0x248401989170046) (w 0x8cc48e88a31226 0x15d44c140238a86 0xce2f585e70492 0x2462020c0410271))))) (q (q (q (q (w 0x102c32989110792 0x23f420d86a30e2a 0x10d40118d87117a 0x1e2a0ddcadd1236) (w 0x29940bc43039c8e 0x1b9c40582e70fca 0x5e62f682490b92 0xc0c79d8a3f123d)) (q (w 0x247456e88a30aea 0x361c336899f110e 0x19f449081790046 0x235442d89131232) (w 0x361c56e891b1146 0x1640dd8023110e 0x5e61e48a348047 0x5b40b780e50251))) (q (q (w 0x22f432880228253 0x6ee51b883e8047 0xc0e197832d1aad 0xe0e22883c909f1) (w 0x14ee45288a1115a 0x20c441c83831079 0xfcc20c4383905a 0x1d6e0bf8e248d17)) (q (w 0x1e2e3778781167d 0x228e210841d0e0d 0x1a8a4c1cae91585 0x1cb2435c38710d6) (w 0x3e4c46449a58c26 0x2e04269841693ab 0x94090803a943f 0xf0c2b881ef011a)))) (q (q (q (w 0x138c2c883950c9a 0xee29c86f6804b 0x39a479a82ab05ad 0x3e6a090c1c9127a) (w 0x19f437c834b05be 0x114456543958642 0x24ac1c3850f0787 0x1f448d86531212)) (q (w 0x25541ca8e251f1a 0x16440b865112ba 0x74c4a68121065e 0x3ea4712412192c2) (w 0x744102831f0596 0x91418f43958242 0x72449e83951cd2 0x1b3c48d43958242))) (q (q (w 0x12ec2628ad90eee 0x3a043c987f10d1e 0xbec16f82f912be 0x24f47348f3505ae) (w 0x3a044bd459192ba 0x9d41658ed71e72 0xe542c88205063e 0x19444ae89550a72)) (q (w 0x4840e9894d0392 0xdfc644891a8243 0xe563758ae10a8a 0x164609e81410e71) (w 0x24ac4aa850f0729 0x25340d9815100b2 0x164440b812712c2 0x74c4ae81d10242)))))))) (q (q (q (q (q (q (q (w 0x12c39c43958ca2 0x38940e88121072a 0x4860e881210422 0x924373421185b6) (w 0x84416f8395848e 0x164602c81210412 0x1644367c0711c49 0xa1c03b87388b23)) (q (w 0x389409082dd0b22 0xb7c02c83950f27 0x3d721cac2110242 0x3504347894d0eee) (w 0x1ce413a87930a86 0x257c02c8591050e 0xe522c8c121163a 0x164417f8f35040a))) (q (q (w 0x48416e827f0422 0x20ec71285b88243 0x84609080cf00b2 0x48407f81051f4d) (w 0x389434a41218422 0x33c2dc421180b2 0x164609088c8872b 0x1e4e4ad850f1029)) (q (w 0x23324bdca3d0b61 0x38943ae4a3585d2 0x215642a88b0946f 0x33ba11bc251046d) (w 0x16ac4744a3d84ca 0x1882565c35706b6 0x6243e5462188fe 0x2bf61a0805095bb)))) (q (q (q (w 0x492386c70d0bb9 0x25bc5f8408d811a 0x134c759810e960b 0x2c262dc8702960f) (w 0xa2452f81f71bd5 0x2c2e16882cd04fe 0x167c1b983c11e51 0xf0613f828914be)) (q (w 0x91c589c26110e5 0x2a4258cc27f1f82 0x134c3258efd1bba 0x2c6414483c11402) (w 0xb4410482cd14ee 0xf0603080751616 0x33c71280591611 0x192a500c175050e))) (q (q (w 0x117c4954b09960e 0x241476c88fc88bf 0x2c2e47f890b120e 0x39b423684830c95) (w 0x2c6e1288ad688db 0x20ec4208da30bb5 0x1e361c3878c963b 0x280650082cd0431)) (q (w 0x158430d84551a45 0x29bc41885f90bfa 0x20f441988290ca6 0x8443368aa5133e) (w 0x81c58c805902d2 0x165c41b88730426 0x297c3d288410aea 0xfc168827f04ea))))) (q (q (q (q (w 0x1441668a771402 0x82458c42078512 0x8c62e3823090e7 0xe52583cab3160d) (w 0x81e1038e2500b2 0x3db4444439582fa 0x22544438891111e 0x1f1443587be963f)) (q (w 0x21ac52b84a09643 0x202c12785c89647 0x2c2c5908b231242 0xcec34787250eee) (w 0x6041eb8093163e 0x12ec02c801706fa 0x33c13a839509ba 0x1654143846d0296))) (q (q (w 0x2c0ad82d110e6 0x297c50082070212 0xb3413f87a514ee 0x295c2fd40938512) (w 0x24621cac9f3129e 0xe5451f891d0172 0x1a8c3bb87151616 0x106c19d86530d1e)) (q (w 0x2a4429a8ac318de 0x24c32586111dfa 0x9d452f87a500b2 0x21cc2e7827f0512) (w 0x42416882cd14ee 0x1a8a049ca01040e 0x225205cc0590676 0x2802103c95d0ef6)))) (q (q (q (w 0x121c23743958782 0xf5e269864a8783 0x5d4712839502d1 0x17ee786834c88db) (w 0x25dc53f86ef0bb6 0x243a439c16f0d5e 0x28fe48488091536 0x2a6c10188050d99)) (q (w 0x86c2a585b50b7e 0x43a366c5df0842 0x106c5c086cd15f2 0x26e42fd8a9d0bbe) (w 0x25dc53f86ef147e 0x33c439816f0d5e 0x17ee72b803f0016 0x2bba366c25112c1))) (q (q (w 0x21ce5c084b10836 0x27844398189021d 0x395c067816f0d5e 0x944484410f959a) (w 0x15d42fd810f0d5f 0x2c1c3258e6d14be 0x368c5fb410f8016 0x1fe4420832904a2)) (q (w 0x24c236810f1076 0x192c54884731dfa 0x28040058175160e 0xb34144828704fe) (w 0x192c5488b4d00b2 0x9fc1438289160e 0x24c500800b059a 0xf04325410f82ea)))))) (q (q (q (q (q (w 0x13b410843c1997a 0x11b641e883714de 0x187c2dc87671639 0x33c0318acd09db) (w 0x297c2ba80591402 0x38940b4827f059a 0xe54087828902ea 0x16427640938126)) (q (w 0xca43d6410f9c4a 0x258422f8816859b 0x3aec11643959212 0x1094206445f835a) (w 0xece1d9858689db 0x2c6c56b875502d1 0xbec3128e348b0f 0x18942c688428bf7))) (q (q (w 0x19322c6c2fb0506 0x23ba312c30109ce 0x2bf43594755871a 0x37c252484382ca) (w 0x21fc0a38ac490e7 0x2b6c56249b980a2 0x3fc5624a0180f2 0x280643f8a01147f)) (q (w 0x29be43f82871589 0xbdc6058b290ffd 0x2a4644a8899098a 0xbec5948c6f1581) (w 0x22243348a91112e 0x21143ec8e4b110e 0x29bc656807305ae 0x19443298a0103ae)))) (q (q (q (w 0x22144dc8a3f10fe 0xcec19c805110fa 0xce44ec8050908b 0x193243ec8450466) (w 0x1f4028487f95da 0x9645554885908a 0x1d0c37c8aa506a2 0x17a42ba85610e96)) (q (w 0x8bc43184511212 0x279448788ff0426 0xaac32985391012 0xc7c48583210606) (w 0x72412182450ca2 0x240419c86690366 0x3e3447e88571206 0x14403587bd10fa))) (q (q (w 0x22ec422890705be 0x288448282dd110a 0x2540a3828714f2 0x221445d807710b2) (w 0x1c443e884500a2 0x21623a1c84500a2 0x1d0c08280ff144e 0x2114119887d110a)) (q (w 0x12b44fa474380a2 0x1d0c0b28e24895b 0x21161b883de8e87 0x36ea43ec09305b5) (w 0x102442c37d14fa 0x21c04b80e702b2 0xb52020cd7d02de 0x165c2f6487d90fa))))) (q (q (q (q (w 0x73417f887c91fb 0x26e62a98f68839b 0x12624fac0631491 0x52c7d944998996) (w 0x9621880249403 0x1a92513c37518b9 0x347d246a585f2 0x27f600689fc947f)) (q (w 0x26ca213c679084d 0xe3422f49b3867e 0x29be4cc8cfe88bf 0x2b6a548cad10e85) (w 0x19e454d4ac5801a 0x2b463378afe9537 0x2c1211bc33b046d 0x29345aa4adb9c36))) (q (q (w 0x29365268ae695df 0xea2573c99916ed 0x2be602783a9a026 0x315257ecf2318a5) (w 0x26646f34aff9cf6 0x2c1e6758e24960b 0x5ba58dce2d0e85 0xdcc80143438686)) (q (w 0x5c63388170963f 0x12d21dbcf23076d 0xd8450b4b21816a 0x2c8e19e85c8942f) (w 0x27d257bc54915ed 0x19c43cb49f58016 0xe633a80388f2f 0x27a222c6790889)))) (q (q (q (w 0xd04094409f86b2 0xd0619d8f268253 0x361233cce7b18e1 0x266420b4b258cde) (w 0x2260448788882f 0x29c23c4c33d14c9 0x19dc0194a658676 0x19de02c834c8067)) (q (w 0xcf40b789770dde 0x12b601884ac867b 0x1e3a240c38d0901 0xdec58f478f8cea) (w 0x45e19f811694e3 0x2c8219fc1ab0f49 0x19bc4d247a5815a 0xda61b48f3c934b))) (q (q (w 0x5a2044c62f0111 0x20924dac9b500fa 0x92c57b4b1f85d2 0x2c9e1138a729643) (w 0x249a0dec1bd1391 0x24443e0892b1eee 0x2cae3218f769393 0x2292597c6430379)) (q (w 0x2332598c7e701ae 0x13ea599c7dd05ee 0x15b20ecc1d903da 0x33ba59ac58f1e2e) (w 0x13ca59bcce703ee 0x15a43264b418286 0x34009808096a7 0x2d8e6f1893096ab))))))) (q (q (q (q (q (q (w 0x20fa31ac25d0c69 0x28d444d4b65963e 0x22bc174895e946b 0x20dc745883e96cf) (w 0x20ec12e87ae96d3 0x2dde12e83f096d7 0x2de64018329119d 0x2dee3fb878b12c1)) (q (w 0x14d2589c2651625 0x28825c1ca4d09a2 0x14dc2a085fd04ea 0x39d44b245378be2) (w 0x122c4b788828a83 0x220e13288fc8917 0x23f63e982f7107d 0xb7c16b8e550212))) (q (q (w 0x1e8608487a0970f 0x62a5c6c04f15c5 0x3aac41e4b8f8446 0x2e5646f89a69727) (w 0x119c642853f0c59 0xfc2316cc9b0516 0x1445964b9f96d6 0x27a45118210965b)) (q (w 0x1fe442085071076 0x2e8641a882b19b6 0x117c2458c6b1ab9 0x20e45d085fb0b16) (w 0x315a5d0c82b106a 0x265a245c58b0916 0x1fe4194805900a2 0x122c41d884119b6)))) (q (q (q (w 0x265e41a882b1742 0xca441f8051068d 0x2e4c42087f91743 0x20d44158cdb132e) (w 0x1e444f449978a0e 0x14441c8ba38c3e 0x19c466d87f90a0e 0x20d441588411076)) (q (w 0x1aee22886ba8ce3 0x14c457785750de5 0x20fc0dd8aa316ca 0x3aac41e86710916) (w 0x20d44158051132e 0x21042838ba08377 0x20d44158cdb0ff2 0x2a243314671907a))) (q (q (w 0x16428380510c22 0x210466d87f90652 0x3aca379c8351056 0x31cc41649978602) (w 0x25bc64b882f0f4e 0x20c402884bb09a6 0x20dc41a882b15f6 0x6ee338883d0376)) (q (w 0x19f437c8a471695 0x16437981bb148f 0x1fe442080510ce2 0x14641a882b19b6) (w 0x1641f441bb9d56 0x22b455c89588ce3 0x23d44ce89588de7 0x15dc2bd857910ea))))) (q (q (q (q (w 0x26762ef85dd0a92 0x102a544c0371c49 0xe1c7424ab98792 0x1a5c34880409743) (w 0x10633686a307e2 0x1e2a34bc9b702d5 0xb9c3f349b7898a 0x2eae0c387b69753)) (q (w 0x1e225d6cba10e09 0x24ec4768059159a 0x1645cf4bbb90da 0x26543f34b9f9c4a) (w 0x265602c8911125e 0x20025dec4cf0b55 0x2f625dfccf31926 0x2e844934bc3884a))) (q (q (w 0x2e8649789291222 0x31ec4f8804f1885 0xe3e1c7855e809f 0x1f425e4c64f008d) (w 0x17c462c4bcd85ee 0x114432887ca97af 0x15d40ae87c497b3 0x18aa0aec5e7176e)) (q (w 0x57420d83bd0e8e 0x16cc3c88c870f9a 0x114427986010286 0x101432887cb0a86) (w 0x5c20aec7bf0792 0x1efc0ae87c917b2 0x36443db87b31f1a 0x164287833b1c4a)))) (q (q (q (w 0xfac2d5415d8652 0x78c2b043eb87c6 0xfec5a841e383d2 0x3f0c463462b939e) (w 0x1ece6c988ac8e8f 0x103a4e7c7530b11 0x1b2c1014bb78e2a 0x10c1c586fc8d97)) (q (w 0xeb422a844f1c92 0x14e46df840f07d6 0x27841e48ab911c6 0x1a8c39a866d099e) (w 0x3dfc605895297b3 0x5f4409817f1f1a 0x19444a78a7905be 0x366419d888f1c4a))) (q (q (w 0x142c4a64bef918a 0x8bc28788630b06 0x90c122831f12a6 0xbfc17d8c651ad6) (w 0x1d0c2288bef12a2 0x6043e28f8d122e 0xb7c143817d1026 0x252c328894f14f2)) (q (w 0xcec4478e25028e 0x249a285c8c51b32 0x1c4382850b0ca6 0x3894462833b111e) (w 0x389419d888f00ee 0x160e4c085de8a17 0x20f2431c5b512a5 0x1e224c0c8f10f12)))))) (q (q (q (q (q (w 0xca44094bef849e 0x114434f4bf192a6 0x75a34fc5fd0bf2 0xefc5e741d78ca2) (w 0xe5e2cf8371072e 0xe5c21a85950619 0x7e432980110c8a 0x21145ba430d83ae)) (q (w 0x2c186859d0b42 0xc360fc81d70ca6 0x2394432893317dd 0x396448943978f8a) (w 0x15342a38923127e 0xc361868218877f 0x1f043e68eeb0f9d 0x167e5518b688b3b))) (q (q (w 0x1643a18acd0dcd 0x5a2422c2df080a 0x10143a1884500f6 0x25947ba8956908b) (w 0x20ba491c94f12c6 0x235442d8bef00f2 0xefc33e81690f7e 0x1d0c03d8695154a)) (q (w 0x1014328865300b2 0x20c476c883896d3 0x21a43c44b75906e 0xe5e1cb8ed911d2) (w 0x217c46c8bef0f81 0x1e402c8b75072e 0x19f4564816916d2 0x1ec34a8aa5077e)))) (q (q (q (w 0x194c0eb80590e86 0x26020ebc4050ca2 0x5a40eb887100f2 0x2a941df867d1592) (w 0x1643a1807b0d2a 0x75e32984050ca2 0x9d416b802f05a9 0x10d4017c84503ae)) (q (w 0x179c1fa83de83af 0x194c00581d716e6 0x39a2017c02f061a 0x154416d82dd03f2) (w 0xc3656486e683af 0x150a1cbc10505b9 0x1a401748458ca2 0xfce1f98b72805f))) (q (q (w 0xfca42fcbef0cf9 0x13bc25043f387f2 0x128639484a087f3 0x180c18080f905ad) (w 0x180e00683011d66 0xd0a5b4c00d1bfd 0x209c1a1c0b90d22 0x5a43018b759a8e)) (q (w 0x180e202874300f6 0x180a5f9c4d31421 0x2fcc0178bf300f2 0x10143a1867c8c07) (w 0x2ad47df4bf380b2 0xe9c1b989ca97ef 0x395413f8b1300ea 0xd7453d82db03a2))))) (q (q (q (q (w 0x61406549cb81fa 0x272c1ba837b007a 0xd743c38a7b00c2 0x3f416d81c903a2) (w 0x35e2065c0fd096e 0x9c09284b50912 0x3f416d82a10196 0x102013ce550512)) (q (w 0x69c572404184ba 0x122607e8d108197 0x1e1e2b681f90b45 0x1cac50786f91dd9) (w 0x3fc082873c9397 0x2fee532867c95cb 0x206c30987971029 0x15d474f88128f2f))) (q (q (w 0x1974400866b10ce 0x1ffc1f8872f1006 0x1fe43d68bef04ba 0x1fec407817f0312) (w 0x1e043b3867d100a 0x184c3cb86750c3e 0x102c404466b9036 0x1eb4383843707ca)) (q (w 0xfa431a8a51191a 0x20143fd880f0572 0x131c35187150dde 0x106c33a861f0992) (w 0x1e5c28387d10a6a 0x19ac5e686070976 0x150c4e843e59036 0xf9440083410ffe)))) (q (q (q (w 0x3a2c31c88130aea 0x1bbc3c0866b179a 0x17c433a85cf0c3e 0x1f421f2c81b0c26) (w 0x2e02263cbcd15a2 0x9743e346358836 0x3c7328d4e8cd7 0x1eb66628d168f2f)) (q (w 0x11a3fdcc951a2d 0x25bc5f34407880e 0x20260238407156a 0x219e2cb8ca70c99) (w 0x312a05ec0bd15cd 0x35bc0068031168a 0x302a4b7c5431d32 0x22cc6e88b4598ee))) (q (q (w 0x10146cd83b90b16 0x2f3619c85750e86 0x1ffc3ec8495112d 0x1e446438896892b) (w 0x13cc44981430b16 0x296c1e4850f02e2 0x35ba44bc8910ffe 0x2f9e0e98abb005a)) (q (w 0xf242878b410ecd 0x2f9c4568d9b179a 0x17c42288543112e 0xcec2498743080a) (w 0x2b7c4dd4b418672 0x1c40cd4adf8672 0x74c2a18e2b020a 0x18245104bcd9c4a))))))))) (q (q (q (q (q (q (q (q (w 0x2f3656f8543179a 0x300e44a86511379 0x300a5e6c33b179a 0x2a245494c038676) (w 0x300c602c1d31d5e 0x10147128adf179a 0x10146024adf8e86 0x30bc4494bcd8e86)) (q (w 0x224444b81710a26 0x143c4438451080a 0x2b7c5e68a5b0ffe 0x5c63a1833b1c4a) (w 0x10142b9898b1add 0x135424a48938e86 0xf2413584bb09a6 0xcec3ff850f0e86))) (q (q (w 0x2f340b881091122 0x150c56f833b1c4a 0x144a0b8cadf0be2 0x150c20280231682) (w 0x30bc3ad8adf0be2 0x1ac6c880bb115e 0x263c4568d9b0a1e 0xce40b887431c4a)) (q (w 0x134c5a288b2892b 0x1d6c24a826b0976 0xf246cd850f15be 0x1d0c0b88339115a) (w 0x125659c89f882e3 0x5c6712817502e1 0x5c444bc17d1c49 0x296e2a18bcc82e3)))) (q (q (q (w 0x1c141c083891871 0x33c07f81051b9a 0x15433186190a16 0x1cdc0a186a70f22) (w 0x1fb430084f30b76 0x295c34d850f0792 0x2fc4409894f1296 0x2394499886511ce)) (q (w 0x1d0c33484eb122e 0x38947c6889702e2 0x2a0c2b141438ca2 0x2b640d982430cca) (w 0x1c4463281211446 0x103c38f80bb0e1e 0x1c40c080770f96 0xca471287430cd2))) (q (q (w 0x414038871e8703 0x2a44228838101fe 0x143c3288e250792 0xe063a18143070e) (w 0x3fc08280710edd 0x130c3b045639c4a 0x288c01a84ed0cca 0x1c9c39186a113c2)) (q (w 0x1d0c33484a70e56 0x130c2118a1a806b 0x84c01a80dd168e 0xaac560800f08e6) (w 0x31940e48245063e 0xb7c3b78095050e 0x60453d80770f8e 0xf1c1e5856300e2))))) (q (q (q (q (w 0x24e44ab84511522 0x23ac43488e9126e 0x1d0c27583870702 0x19447128f8d112e) (w 0x44c194850f0286 0x78c12c8350806b 0x1ddc0ae80551556 0x1ac37c86a7133e)) (q (w 0x86c39b87330e62 0x19a436a84f30c02 0xca428783391c4a 0x1563a183c90a72) (w 0x44e1238bb90bd1 0xacc7a281b31a55 0xc7c5118ee10556 0x3adc1a8827f0de2))) (q (q (w 0x16ac2d981130492 0x14e4334899f099e 0x44e7128f8d123a 0x6cc33d838b1a79) (w 0x186c123868318be 0x198c12482590262 0x1ccc3cc83511b7e 0xcec33481130dea)) (q (w 0x216c46a89130652 0x50c328891d0a72 0x143c05d81210792 0x1d0c7128f8d1232) (w 0xc647828d7e82bb 0x9541a843818412 0x19a4089815d0dea 0xf2419481430ca2)))) (q (q (q (w 0x2ec09088d70702 0x38947c689190a1e 0xb7c74a40bb8e86 0x246402a84550176) (w 0x24740a1891310b6 0x38947c688d70ca2 0x235c3df869b0fca 0x1fba02ace251f1a)) (q (w 0x2ee3a187f30786 0x2ee05d850f0fa1 0x1d5c56c828d174d 0x1c0438787110ea2) (w 0x2f1426184c5081e 0x2a44284850d0a72 0x1d0c1e4838708a2 0x203c40288190227))) (q (q (w 0xe1c05d8035102a 0x50c32888970e86 0x202a01ace2502fe 0x225c0c0803500aa) (w 0x365a01ace251f1a 0x1560a58a0115ca 0x2ee16e81d1160d 0xf246a583871b99)) (q (w 0x33c082876f0e3e 0xc6c02a850f0176 0x50c01a81470296 0x225c71287430ca2) (w 0x134c73f86a8806b 0x8c683826b0896 0xf243ad87db0226 0x194445888ad0f66)))))) (q (q (q (q (q (w 0x22744538743080a 0x143c19c81711156 0xd644b80351b36 0xd601a81751c49) (w 0x393202ac41b1579 0x288c46586630516 0x2a44387844b08a2 0x213445e8387081e)) (q (w 0x19a436780771c32 0x26ec46284051c4a 0xd45bc84eb1ede 0x14fc3a183c9112e) (w 0x6043db414382e2 0xe060bf8dce82bb 0xd601a8143118d 0x112c2288f47110d))) (q (q (w 0x22420a1c743080a 0x6cc7108887155a 0xb6c562821904ea 0x1014275814305ae) (w 0xcec44789750e86 0x2a420a1c5f1137a 0x221c1c38451183e 0x143c44787431762)) (q (w 0x5c401a833b0ffe 0x221c08988908433 0x223c10c81431512 0x1f64440888b02e2) (w 0x300c01a833b0eb6 0x278c7104113806a 0x10144438109147e 0x26f419d89750e86)))) (q (q (q (w 0x2ca20a1cc030be2 0x342201ac113006a 0x392443441138166 0x16920b8c18f0326) (w 0x20e4520883d1546 0x91468b42198ca2 0xf1e59389c28787 0x9f21e5c0750ec9)) (q (w 0x15b445881b305d2 0x15d471e889513a2 0x21c43a086e104a2 0x9f64b18543127e) (w 0x1a8c39a8bed140d 0x39bc4b28823006a 0x101454b895d080a 0x61c52744738b9e))) (q (q (w 0x3644e583f88987 0x258c48e82f71532 0x13ac41e8b511e96 0x2e043c5896287f3) (w 0x29f41fc88210c3e 0x23cc21a8ac30976 0x13ac28389651046 0xfe46dc890a87f3)) (q (w 0x1bf21fcc2491046 0x14241fc81350846 0x232c329892d0a1a 0x16e46be809701aa) (w 0x5f40c3883d0f96 0x1a4449f88f110e2 0xfe64b288230d46 0x24744a780d910d5))))) (q (q (q (q (w 0x14d45c08b510976 0x1fcc41e818b088e 0x225474a88ca8ac7 0x158c0c087cb049e) (w 0xbdc17389631162 0xfe440c8b4b05be 0x9244ae88f30a0e 0x208c4b2867d0df2)) (q (w 0x26bc2f543f98fe6 0xbdc2d9861112c6 0x288c332866305be 0x208c34a83f912e6) (w 0x206419487f30492 0x9744ae896502fa 0x25922b1c1810f96 0x232c329892d006a))) (q (q (w 0x2892334c67d0c03 0x1f2c12783f102fa 0x225402c86010302 0xbbc19189728d37) (w 0x2064095867b19aa 0x5b406880d5030e 0x26c43008ecd0f12 0x1a6c41e8bef0f96)) (q (w 0x19a443888f1127e 0x34644a87f300b2 0x31fc16d80cf0685 0x9244b186030bda) (w 0xfc416f82f71162 0x18041a58ded040e 0x34448584370df2 0x1a6c41e8bef0f96)))) (q (q (q (w 0x19a443888f1127e 0x34644a87f300b2 0x1f2c06881871449 0x19a434d883d17de) (w 0x225449f88f110e2 0x93c56e40d180b2 0x2602103c0d1112a 0x225449f887102fe)) (q (w 0x19f410380d100b2 0x13e2068c0590c02 0x1cd409986b30136 0x8fc6b342078d46) (w 0x16e40ba883c8cd3 0x1a6e06786011046 0x24b2350c1850fe5 0x3e0c45846a79572))) (q (q (w 0xd36124834c8d53 0xd3236ac4c510e5 0xc0416b434d8c02 0x1bf6071816a8de3) (w 0xeda24dc49b0819 0x2882380c22d0b16 0xa744b9470f8546 0x1c466468bdf1326)) (q (w 0x319235bc58b0d6d 0x10542b5471f83a6 0x1fca398cb510b16 0xba417b88b10912) (w 0x3c6a244c2df01a2 0xb7c244896309a6 0x247430080590dce 0x7b42b847378492))))))) (q (q (q (q (q (q (w 0x1084535476183ee 0x1d9c19283270912 0xfc437387410b6a 0x180443889570c3e) (w 0x2574124890b0aae 0x247439b882312ca 0x134c61085708913 0x12241ce8f570486)) (q (w 0x1cdc48e80d10d36 0x1cde2698be88913 0x6c416f82ed0d51 0x1fcc4e389630aea) (w 0x12ec26a8ae909a6 0x122430088f31282 0xbb6068891d1046 0x19b44f086a712ad))) (q (q (w 0x106c50186011046 0xbb456185351216 0x121434d84b485db 0x59c56d8be106fa) (w 0x23cc4a082ed1f32 0x28720b3c489123a 0x1a545118acf0b36 0x23cc4a0850712ae)) (q (w 0x208c4b2891d0c02 0x242a176c16712ba 0x3d5c4ab844b11c6 0x2474300869b096a) (w 0x280c2a0892d1046 0x106c2618ad68913 0x61c73745419702 0x29fc2a08c4704fa)))) (q (q (q (w 0x247430085430cda 0x59c4ae882312ca 0xbb64ab848905da 0x311c13e84731215) (w 0x2594300854312ae 0x134c0b3895d1046 0x194c496891d05da 0x3b541db41679196)) (q (w 0x75a13ec58b16a2 0x21540e989d11d3a 0x232c34d867d1362 0x59c068860102ca) (w 0x1fca176c0590a86 0x1226173847382fe 0x1ba416380df08e5 0x59c30081b30cfa))) (q (q (w 0xbb441e848900b2 0x11cc03b8aa888e7 0x150c0b3849301a2 0x2f9a239c2ed107a) (w 0x20f423988b100fa 0x59c24980d105da 0x1a6c68841678a86 0x180437382df01a2)) (q (w 0xbb602c81670492 0xb9c3f981851449 0x1b9c17688b108e7 0x59c124860107e2) (w 0x336c512416780b2 0x1b9a176c8f31282 0x164239c3f108e6 0x37c43544898c02))))) (q (q (q (q (w 0x97424445419216 0x16e2244c95d0f96 0x62441e87f301ae 0x2812353c6010302) (w 0x1a8c38a89571572 0x122421a86011216 0x122620d80590d4e 0x247449684d5134d)) (q (w 0x16e40c580e919e6 0x1804479894102ca 0x1b9a354c81900b2 0x5fc3f982e70ac6) (w 0x158e02c89570c02 0x16e435480d70d41 0x20f2350c0590c02 0x26c424486a10ac6))) (q (q (w 0x158e30080590cfa 0x2594332834d1839 0x16428382ed069b 0x258c27387f285db) (w 0x1804373872f05ce 0xea448546a180b2 0xf140c484d50ac6 0x59c4e181fb0b5e)) (q (w 0x133c4ab85ed0572 0x9242f585b30cda 0x1e4417685350d42 0x180402c861f0dde) (w 0x15022b1c48901a2 0x258c269891d0752 0xf142b187f30f16 0x270c2d981fb0b5e)))) (q (q (q (w 0x1a8412485ed0bd6 0x133c17685350976 0x187c33686ef0f22 0x59c4a7860100b2) (w 0x34424489570572 0x25944118ba28a83 0x14d466e85071032 0x255c30088f31282)) (q (w 0x12262a0895d0912 0x20f43f980d702dd 0x9743e581810312 0x16433e86a11362) (w 0x15044ae86010912 0x1f2c12e84728913 0x16a239c6010d4e 0x258c3978249078e))) (q (q (w 0x2c545ea85950b32 0x23cc4a0847312ba 0xdc415c816701a2 0xf1e02c848906e6) (w 0x12ec229878b0fe5 0x11ce30088f31282 0x97417b87fd0f95 0x12ec4b189230112)) (q (w 0x59c4ae861f0ece 0x264a044c60100b2 0xd243be8acf0c42 0x259449f88710e22) (w 0x180402c861f0f22 0x1a6c71d8a5e8913 0xbcc24485db0aea 0x187c3b382df05de)))))) (q (q (q (q (q (w 0x18041e388b100b2 0x122631789650b6a 0x130e5a584c31031 0x139c3f98489069e) (w 0x187c37789570112 0x259402c860112ba 0x1a6c3228e908113 0x92446585ed189e)) (q (w 0x180447989410dce 0x220c1e388b100b2 0x242a244c4dd01a2 0xfd43328c7307f2) (w 0x9241a485eb0b66 0x139c2e7896502ce 0x16430f87910912 0x2bb426989570c02))) (q (q (w 0xfe604488f31282 0x50402b827f2009 0x29ec40c82d70026 0x232c19083290d36) (w 0x122416f83f907e2 0x250457684dd09ce 0x164068860111e6 0x2244b283c71162)) (q (w 0xca43298b2487f3 0x6142d988191196 0x1e2c1b887f3149a 0x59c300879108e6) (w 0x258c04484bb12ca 0x164300861f07f2 0x2472044c5330a5e 0x5bc06c840d1766)))) (q (q (q (w 0x6140be87f3107a 0x1c5433e89b10112 0x106c30080590d46 0x38821fcc4351216) (w 0xa8425b86531316 0x11cc4f9891c88e7 0xfe440c8b4b05be 0x2244b28167129e)) (q (w 0x1a8c38a861f0dde 0x18041e388b100b2 0x1a6c21a890b0836 0x34ec5ea43f99196) (w 0x1bbc17683710d36 0x180402c861f0f22 0x122604483f90a6a 0x187c3c886ef0699))) (q (q (w 0x14d4283860100b2 0x2bfa1a6c08907f2 0x1fcc4db89630b2a 0xd341948819030a) (w 0x14d41768489123a 0x187c377879107f2 0x2244b280590c02 0x248c2da8a1285db)) (q (w 0x259437382df12ae 0x257430f87670112 0x180402c816705da 0x29ec16f84c28113) (w 0x1bbc4b280d111e6 0x257430080590c3e 0x1a6c1e388b105da 0x9743e580d100c2))))) (q (q (q (q (w 0x232c176895d0112 0x3e0c1418b128113 0x1a4c11e40d182be 0x1e545c441678cfa) (w 0x1d0c33a866d133e 0x1fac3f087e313f6 0xa0e26987f50996 0x16b414d82171685)) (q (w 0x1e4426786370cc2 0x187c33684770f02 0x19bc30389a50dee 0x29343fb85b30c26) (w 0x1fd41f087df0faa 0x2c210bc7ed0a72 0xeb44ce8249046a 0x16ac0fd821b0366))) (q (q (w 0xe3c4bd85611712 0xf143b3899f099e 0x187c33686170c2a 0x19d42bb87130506) (w 0x22429c82170fe2 0x124c3f487ed189a 0x134c3fa84d10976 0x27ec3a18ae907c2)) (q (w 0x132c3f587e10fc6 0x1645fd40b18fde 0x90c081824902d2 0x345c3eb8f4b198a) (w 0x17c42a189e3188e 0xf4c1ea874309a6 0x132c4fd80b113e2 0x1fac3f08ae90fc6)))) (q (q (q (w 0xd43f340b199d2 0x85e3ee86530fee 0x15d42b5837f0f51 0xf2430f87810c6e) (w 0x1fdc3f386130cde 0x194432980890a86 0x1fbc26987f50976 0x222141c2170162)) (q (w 0xa0c3ee42ed8c9e 0xd3630989928507 0x18743838c8d1b69 0x1c4c2108767053a) (w 0x16d4370861f0362 0x12ec3f487df0faa 0x1fac3f08ae907c2 0x15dc33a80b10fde))) (q (q (w 0xa0c3f684d30fea 0xa7610b87f10fee 0x16cc29c83c91779 0x293404487e70cda) (w 0x1fb43288653042e 0x1fd43fb866f0fde 0x2c5414180b109a2 0x1fac3f084cb053a)) (q (w 0x222058c4d30fba 0x1fd430982838ca2 0x308c3288bdc853b 0x1f4466d85190a36) (w 0x197c33185b30652 0x2c43f087eb0a0e 0x4e21e3c7f70cde 0x102c55c8097079a)))))))) (q (q (q (q (q (q (w 0x5f43e98d7d0b72 0x26c43ef87d502ae 0xf4e33689e10cfa 0x31dc3d0865108e5) (w 0x62c5a5816505be 0x111c35e83d30fa2 0x2b0c29a87e30836 0x1be43c889e1078e)) (q (w 0x2c433e861f0cda 0x19bc3f687ef053a 0xa7610b87f70fea 0x14d46dd845b0179) (w 0x2e343eb43c79586 0x92476a43d399a6 0xa7614e87dc87ab 0x1f4c6be84f10815))) (q (q (w 0xd428787d102fa 0xfe447187ee87f3 0x19f433689b113c2 0x116422587e7006a) (w 0x36ec20d80bd00b2 0x2c43f087eb1702 0xfe63f1829d0fee 0xfe420b8bc918b1)) (q (w 0xfe614e80b10fd6 0x62a1e9c3d318b1 0x140c0c5441780e6 0x147c04784170fae) (w 0xf4c5ca8ac319b6 0x1f8421a80b118f6 0x11ce14e87eb07f2 0x7aa0a6c53f0299)))) (q (q (q (w 0x2d24325814d0ca2 0x2b0c23984850922 0x53614e80b107f2 0x10143a18491148d) (w 0x7ae05880591586 0x1fc3b587690fb5 0x23c20b82710fb2 0x5340f5851f0492)) (q (w 0xf4c5ca8cdb0fa2 0x2b0c21a8c7b00b2 0x1fac3f6829d07f2 0x1fe3fb80b10fc2) (w 0x2022027c435009d 0x3e645ee414d92d2 0x14d42588485029a 0x7ae2d989a4829b))) (q (q (w 0x9c601a8249175d 0x1fd413881eb0bd5 0x101c01a808918ae 0x336c57d87d10fce) (w 0x14d4283814d0732 0x2c403f87f70fd6 0x36e43f741eb8fc2 0x2c403f804f0fc6)) (q (w 0xd40f5841b0fc2 0x9c63fa87f70cde 0x1fbc14ec6431461 0x27bc258805906fe) (w 0x1f8c3fb803504e2 0x1f84058807f009e 0x1f9a138c1eb0836 0x1f9a138c2711a52))))) (q (q (q (q (w 0x1f8c3f7864f053a 0x12c41bf82170cde 0x9c45f1845b0fea 0x13c0f5841b162a) (w 0x1f843f587f700fe 0x3e34781404f8162 0xce43ee87db1c4a 0xb7c02c86e700ff)) (q (w 0x1eac12e87e114f6 0x1c402787f10302 0xfa20f5c7db0212 0x106c2ba853515fe) (w 0x85e2da87410bb6 0x1d9c10b825d1735 0x1fbc33e861f0df2 0x1fc405886510fee))) (q (q (w 0xae402c807f009e 0xca43fb41eb83d6 0x94402c807f07e2 0x5f43e8804f0fe2) (w 0x7ae3ee81eb0fb2 0x3d7a10bc25d0f55 0x13c3f882111446 0x9c63fb850703d6)) (q (w 0x1fbc146c5390519 0x1fb43f182110eae 0x3134044859b1906 0x1f4428c8cdb0fce) (w 0x1fac3fb82710652 0x13c3f880b10fc2 0x1d043f7427183d6 0x3c447b1439984ba)))) (q (q (q (w 0x61c3f187d10fde 0x1f4c1cc87ab086e 0x1fc403f87dd03d6 0x14d420d87f7009e) (w 0x5ba027c2710162 0x1c5c206407f93d6 0x1f9c262892e8163 0x7ae25284a708a2)) (q (w 0x12d2138c0d7009d 0x2c3446943998c0a 0x2fda1e9c35d06be 0xfe62d083730776) (w 0xdac203c4d315cd 0x9c45b7441786c2 0x134c665802284e3 0x16454044738976))) (q (q (w 0x10143a1899a8913 0x49c4cd449180b2 0x51c41f84050e86 0x16e441f44a580b2) (w 0x164202874300fa 0x10143a185b8894f 0x1ec1e544c380b2 0x14e462f85ac8797)) (q (w 0x133c14d85b5064e 0x259c4978959026a 0x1b9c248866d07e2 0x1d0c11989430ca6) (w 0x194404481e1080a 0x254403e883f0492 0x164123826512be 0x23dc12381f700a6)))))) (q (q (q (q (w 0x106c12e874083c3 0x133c5a783c50832 0x14e4375866d06fe 0x259c6b3895912be) (w 0x72c12181f312a2 0x194404481e10366 0x1d0c0d2806f0f9a 0x161a0f0c059080a)) (q (w 0x186c1098ef71f12 0x39044af87cd0c32 0xa14589806f0bf2 0x22cc4d181dd04ea) (w 0x250c47a83fd063e 0x340f0894510ea 0x22429c855712ce 0x19f437c84a50ca2))) (q (q (w 0x187c3b3868f0eee 0x164202874312b2 0xfc4124830283bb 0x24bc4a28cf31036) (w 0x1d0c33e89b10ca6 0x7ce02c8321080a 0x129a0eec1e103ba 0x7ca0fbc91f01d2)) (q (w 0x2d5c0fb449183c2 0xc7c4598d05016a 0x7744a8849107fa 0x1294009800d11ee) (w 0xa1c142830883bb 0x7dc0f9831e83ef 0x77625281e103ba 0xf2c0ee807d107d)))) (q (q (q (w 0x25646dc892e83bb 0x61c40d41e180b2 0x238c32b86f683e7 0xd433684cf0b56) (w 0xa720fbc0590792 0x1b241c586fb1976 0xf244bd82011aa2 0xc2602c868f15b2)) (q (w 0x784283841b1705 0x247c18480431b7e 0x7dc22a8451089e 0x257c2d985bb0b7a) (w 0x1cd4267828d0b56 0xf24351866d12f6 0x14e44b3892f006a 0x194404489590ca6))) (q (q (w 0x8cc4a188f512a2 0xf2e02c81dd121a 0x78420783ad16b5 0xf244a188f50002) (w 0xe142074491925e 0x8046a886c90df6 0x23d42dd83858922 0x1a8c38a82331286)) (w 0x39241e485ab0436 0x164497866d099e 0x923 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073959),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(17,14362787926),(18,136904701501641),(19,5030634338325754408089176340095129),(23,963884132261617799),(25,72846488431799449416089656),(26,8389353535),(27,118209916428351),(28,4464621029225822404656),(29,38689906390266022139150398),(32,174243349034593245306869834730768999637009),(35,1094496220117393614),(36,71335035919336430667890827),(39,14429650968),(40,1089992619281596446),(41,1044962120163614886),(42,132498466873425),(44,129),(45,9150670554525783654568),(47,1031424380426772503),(50,968374535870103697),(54,98967590600810),(63,827030392408698227366784647199),(66,69521204589668203077492895),(68,1982578),(69,968375087236817043),(70,7969822186296669536401),(72,9187573055923462799541),(73,1121499123834839191),(78,9187505471138766872729),(79,2028471242300489109506482273075206),(88,237499880955974),(92,3506223),(93,56524034377051842955886655),(94,8486475169637500330190),(97,64383048328715367900954771),(101,131953543487632),(104,73451135912689120964960431),(105,15827788350986566361114),(109,614090803558139176332473483398),(118,118477903405421912725274630),(121,9731801112),(123,16107921520),(125,7932973744041330139274),(135,1080950778967228438),(137,69521167655619618109808774),(139,576517380843626538),(140,102264245985329),(141,767595368392434672892147269682),(144,1080966727188471920),(148,123623216890473809235402781),(155,163418362162067680691423887366),(156,222849155601896803509655912454),(159,86322065752154),(161,8486484154293343141951),(162,4612208486017445126173),(166,596756922814324230678744973506),(173,1049465171377447046),(174,12483551248),(175,1040432681274720431),(179,576494840318345254),(180,11677450286),(181,1288063580369010710),(182,157234323775514),(183,157234323775510),(184,199017712181283),(187,10403110942),(188,38689611206323248063561770),(202,873790146729820294),(203,873792345753075846),(204,873796743799586950),(205,124804368777350),(206,14905419600110310195234),(207,75264192533107112520695868),(208,873793445264703622),(209,873797843311214726),(216,4722911475605067776056),(219,1360182749138649126),(221,121509457936414),(222,12323460989013405073487),(226,10846928735012546469894),(227,10847144912192706764806),(230,1121499123834757255),(234,1040455773166362759),(235,8597025012095827361942),(236,8892371075109162901638),(237,1035923583082487942),(238,9150517408498885935224),(239,1035927981531652230),(240,9150566911254771392574),(241,1612345298024603689),(245,846825948315481241548315213846),(248,132506721951920),(249,136349173612572),(251,37783175096033157212422223),(256,1342097980676988938),(257,1342130966025822218),(259,4722776351121827160083),(261,102266259734699),(262,95669055742090),(263,102266125508746),(264,3408030),(267,684626315781218328),(268,69291039780907777474912566006814269470),(273,1121514516997619865),(278,1121528813870252205),(280,72845344643625127272333452),(283,1360149213027319846),(308,1085469776858718353),(309,65289927034732198289334346),(311,6715317487937110900759),(312,83566574952471),(317,1378131176279400466),(318,9187564043226314358960),(321,1532018),(326,896306371617738378730550288463),(327,1089971177462849682),(328,616567288431679147526644490420),(330,168229104672791),(334,38689574240771459292643390),(336,968376736571383955),(354,13577348635934461648913),(358,702640715096104976),(374,1794162),(385,68915745429563624255717533),(386,14315231909132372639788),(388,80076315231497168894443141128726044007945438394204170),(389,136351858475160),(390,8855220860889174884408),(405,307039355139001662269479469084),(408,614091105752664574044606685318),(409,12685099164),(410,4665501444231601647912746288169094),(414,32988570312726),(415,9187568552323835166893),(416,11806997156855179313199),(417,3154370582),(419,4612231017210392854588),(422,37783396492999086156791868),(425,80273610948675),(436,113648177709826064551591992),(448,1117010367815606361),(449,856727655241278079823123824666),(450,1125679805584094230652172254382517893225494651468794567021634701844498),(454,136905372786883),(455,59485062437019639940397353020015870024),(456,12027736550504451858438),(458,72543592885122282973691966),(459,824256599485046919),(460,9039877491847176020118),(461,1026919682631098536),(464,74960263838165128617181336),(465,7600900817820719300686),(466,963883583378350214),(467,1035941177416278150),(468,8486466158589753508040),(473,297137347494756763937762803746),(475,8560329705974331482318),(476,111230030769542853118722102),(478,136905439715529),(479,1666464917665529957),(480,9187568539678109270162),(481,8523413693780991533227),(483,601711705359855810590960967874),(485,9150620991290315456632),(488,12175328519691929477130),(489,16174833742),(490,132506722099249),(491,136905573982392),(493,119860593524939),(494,113263389532298),(495,119860459298954),(498,74959156763271189135605788),(500,96723215973969597569679408),(501,1630361895557537869),(503,183631797149770),(504,70372905418800),(505,121509928083591),(508,5030634339232965340198051218210984),(510,6936818046012461760659),(513,1116971880478548015),(515,9187514494833246453960),(516,1504246261309063238),(517,183623811194954),(518,183623811194950),(519,183623744045126),(520,14497112150),(521,113260167282749),(523,1121522765482541251),(531,175929444237359),(532,15369232408),(533,277328795044833386145847509058),(537,133606837706953),(542,1026937277300359313),(543,9187564032778806075537),(544,599232500292505204447992463560),(545,2951834876850181759002),(546,96722588838731328396967996),(548,856720401538786439463030382670),(550,2028466291749516060052333485178886),(553,1026940025743884441),(555,12470404365078758055954),(559,1121529914053157037),(564,1089990970954121427),(565,65894353330339971014918343),(566,8929260046458921828382),(567,1089990970819895442),(568,1089990970954113170),(569,103372345032980684209872918),(573,37783396492987538264752157),(576,1121528813870080169),(580,2351166),(581,616567288468577162365918314690),(582,136355885498585),(584,22655706398074063536324708473102324283368073052178),(586,616564264862611900152912478359),(588,119311441690744),(589,12322825909438941618199),(590,8412683685344585105555),(591,1540279456911474758),(592,1932092624492707862),(593,65289927304997659861041304),(598,126458401448087),(601,68916704763853643288092819),(609,13891788822),(611,930978063257944152151251673116),(614,9187505488733838868674),(615,3481963),(620,616566985868164852638689968280),(623,12765709898993713274909),(624,1121530461929537689),(626,9187564043226314096814),(630,1504264403250888721),(633,1558296054712647754),(634,12765664863547799822362),(635,1558296054712582170),(636,1558295504352788506),(637,132506654736553),(638,75264524642109967430238414),(639,133055739748507),(640,58639802126322834567553158),(645,126453904359487),(648,1121523314097250473),(649,8560329705974331457736),(651,102264782397495),(656,34760233285634986286137366),(657,136904567079064),(658,7158178969948368552070),(659,13356005721448724906026),(660,118203473354823),(661,576522878871601199),(662,8855473083357954695207),(667,111834013960417611940257874),(669,856720401243530424248489656346),(670,194621209362531),(671,1884387),(673,1982691),(674,4722780864068645797914),(691,981871585487577118),(705,4722875446807511941168),(706,13282160193960348811304),(708,13282196226605859799080),(710,9187573047676252905653),(712,131953677688944),(713,1117025762320228430),(717,73148535509389344387907741),(718,916150590515426508145647042576),(719,7626800098751578003512968018853918),(721,9150666051479267508390),(722,8458081755156015649691427482067026),(731,532372856547274895651708911754),(732,70372905181206),(736,576491541850480662),(737,277331515939561726010775109666),(738,75264524642109967228846280),(740,68723637878813),(741,16108069036),(742,15906611372),(748,252231819058208790),(765,9187573055923462529205),(769,136903090692231),(771,4612231017210124419128),(773,4722645736836559159318),(783,27717009470),(786,136904768413849),(788,136355885498580),(789,1121528813870227632),(790,1094492920844050579),(794,136903963369553),(800,963870386419859479),(801,22482518078),(819,4722911482202137542712),(820,8892375574860365389991),(821,79172421369905),(822,28455206974),(824,11807033199947460100144),(825,107212048482320),(827,175926021685296),(828,75264561576132710451806408),(829,14351864145614343323654),(830,28992077886),(831,14499438098204019736582),(832,14647012050793696149510),(833,14315123789751604543522),(834,963869287847886934),(835,14942159955973048975366),(836,15089733908562725388294),(837,995409880751382726),(838,309521584070553927758970847288),(839,28186771518),(840,3514655),(841,3547439),(842,27918336062),(843,27808651527887142542065686),(844,3514641),(846,66528037232687),(847,111833681639768119432634418),(849,28723642430),(850,100617461899411),(855,1080977165501472815),(856,1121530462063755417),(857,576494839244472342),(858,14499591230488700059682),(859,1121528813869990059),(860,14794739135668052885538),(861,316949224343263281998092230681),(862,1504258905759932423),(863,12215107647),(864,3186983),(866,3350823),(867,3186987),(869,1819512526527094794),(870,131949717233711),(871,11745189951),(872,12323397936965059477583),(874,12618117929805699014681),(875,3186995),(876,3219763),(879,3187043),(881,3449143),(882,9150670554527931400392),(884,3547447),(885,38689869460746876463071270),(886,80273610948709),(888,1121496924475826326),(889,96723215973956401953751088),(891,4722888963654916128830),(892,3547457),(893,14647165200672710262850),(894,10551929457416385806355),(895,3318099),(896,75264524642109967228846253),(897,711649014735487006),(898,1035908187906162790),(899,15052993570294320398402),(902,38689795678261537472593968),(903,8523229028602338467990),(906,3514703),(908,1121515068766945464),(909,3187027),(910,12323352882822884491318),(911,8523238035801190350995),(912,118761684885527),(914,3449175),(916,3514711),(918,4722929496601989447742),(919,8120623152),(920,9187564043226314301616),(922,3514715),(923,1080992018237939880),(924,1080944184179867760),(925,37783101309046415067316241),(926,702641815480746012),(929,639039),(930,3837386691974577864774),(931,126456320385123),(938,136904701403248),(939,3416427),(941,1253439),(942,4161208368),(943,1085494518957547718),(944,127006882013353),(945,307042983687456028022492430370),(946,1116972981198831736),(949,576517380843634735),(950,188022327369750),(951,80273610948714),(953,4722618710289381769233),(954,1616856045618741298),(955,3449203),(957,7583793199),(959,1288077325875011610),(962,15906472108),(963,9150666051479267647654),(964,1072094763337013064904982413343),(965,124528251687765581851246617),(966,103367400792108542871592982),(967,4464621029226359275576),(969,85769021268059),(971,75264524642111064458494120),(973,846820508149126327687409426454),(974,188030850195478),(975,70372502659089),(977,846824135369716858559388114966),(978,118761685672083),(979,316947410474810426097557692478),(980,4722776353871411855422),(982,8523413693780991590577),(984,66195846802871445708161179),(985,1035927977571672118),(993,576510784243490845),(1021,69823804979453883109982376),(1027,1094477526137757862),(1028,601711705396749299288270102722),(1040,596756620213925433949422108848),(1057,576490990953775126),(1058,1859771),(1060,819735405792378934),(1062,102264380407942),(1065,544750442628953973734476218508),(1068,927821796849270862),(1070,14315123807345938333762),(1071,316942875637797182850906447889),(1072,981864992377716826),(1073,1035890044017926246),(1075,1121528812863619241),(1079,1035928531555958934),(1083,86446239720617420114878486),(1085,98967590600828),(1086,1121499123901980838),(1087,9187523509178924023992),(1089,1121528812326477993),(1090,72846193337987499277435056),(1094,1121528813870399686),(1097,69823804974937639165935679),(1105,123314603015258981840576578),(1135,9187564042676088807631),(1137,38689574245281106435366974),(1150,1116979579207491614),(1205,95667176218673),(1206,196819561537603),(1207,73148535446330701119840422),(1208,7600743172038122463310),(1209,70372905418808),(1210,12215238702),(1211,3383583),(1212,2629919),(1213,4722848421910810181674),(1214,1085481872090595501),(1215,3449209),(1217,72846193337989148746285250),(1218,3088753),(1219,932351787507507346),(1220,113259429085208),(1222,1932092074401251350),(1223,12215238719),(1224,136351656960057),(1225,4612208498113751007292),(1226,113648177610738079072419930),(1227,136905573720217),(1228,14497276099),(1229,70372905181210),(1231,3481959),(1232,4722888963653842223154),(1233,8486322025807343861928),(1234,4612231017211466842174),(1236,74962256293719262832951494),(1237,8929264587446643253417),(1238,4665464295148688608783003817214086),(1240,3547423),(1241,11142297321521979711530),(1242,11806848539715736944696),(1243,124528251687765581784137753),(1244,130304208887976),(1246,12483674175),(1247,8043712770668483002454),(1248,1396182408629731366),(1249,8597218666330316988586),(1250,74960558977053760920043654),(1251,132506722082992),(1252,827016490278295077665666449487),(1254,86445058993852979754557462),(1255,15053083657681976754216),(1256,1044962122311065775),(1257,1121523864993988761),(1258,1080949679992332315),(1259,963850593868234838),(1260,819742548590772270),(1261,716152614094340142),(1262,75264155684704447117074579),(1263,891425033308082321392344514600),(1264,3481935),(1265,133055538454663),(1266,927840490828922958),(1267,1121523865262686420),(1268,14020088508102268911645),(1270,80273610948732),(1271,9187568552323835429075),(1273,1504258906229702735),(1274,7674777888649368551563),(1275,3481903),(1276,9187523502580377649304),(1277,1026937277300465858),(1278,8486488680436113793171),(1279,2596457949037800486361735711146015),(1280,842260551895662620),(1284,972895731307700371),(1285,15680250435441118732358),(1286,1085497266461343889),(1287,3383639),(1288,972895730905047175),(1290,7896026205551691227270),(1291,75264524628593670587252920),(1292,9187523502031762817175),(1295,616563661211430903971785015490),(1296,1040432131183337622),(1297,3416445),(1299,136905372541104),(1300,7932924192900087103622),(1301,842260551895662682),(1302,14430003350),(1303,157785287942214),(1305,3416411),(1306,136351925583929),(1307,10603659312),(1308,136904768463029),(1309,8855486620552029077654),(1310,1085494515534741673),(1311,8486470650642897944723),(1313,2941271),(1314,492749638781132747009060418479361062436904),(1316,62871780463815627174445190),(1317,1035945575462789254),(1318,9150670557827942711496),(1320,1441220608355975221),(1321,1044962120432017583),(1322,1085489020191244460),(1324,113811198722078),(1325,8929264563806404862015),(1326,10469851197),(1327,1121529363692978356),(1328,15503745190),(1329,1085481321395232934),(1330,15975704609036242911279),(1331,13208413754460270542886),(1332,8523382168583599734931),(1334,711631969956159518),(1335,972895730300936330),(1336,9187573055373639868629),(1337,9150670557827942449320),(1338,1288114709740118038),(1339,16711983288),(1340,842274297670262931),(1341,58639802162356030840946826),(1343,3481969),(1346,1085469226834428073),(1347,833263249520951440),(1348,14429921343),(1349,4612208486565859000376),(1350,15975272211790069809183),(1351,1089987120515678387),(1353,8523364137141049614495),(1354,3383358),(1357,1441220607818981405),(1358,111225898279992691517685777),(1359,2170465435547780508135207559380998),(1360,10588822942266880737311),(1361,1116979576859156510),(1362,3416435),(1363,3088755),(1364,69823804974932690222702726),(1366,284758551601733291994249576486),(1367,136346555850807),(1368,13651153631026661179442),(1369,134706416525492),(1370,8892357580805304344770),(1371,13208332681418425950255),(1372,1504261105521393743),(1373,1040455772025577647),(1375,1121528813870244013),(1376,329429556983314167756427346892381201023123),(1377,132505916866767),(1378,8486344547653704138899),(1379,986390583647101062),(1380,131953073455153),(1381,24294293571),(1382,131951059410991),(1383,14020088508102268911676),(1384,113643639274792352479641625),(1385,289710916110942006585965477898),(1386,118211393167510),(1387,13577366650333239574576),(1388,3449191),(1392,38689869393186286123597850),(1393,1085485721589465289),(1395,8486475169637500305608),(1396,1026940026482163906),(1397,8929206034605582499975),(1398,1121521666105114818),(1399,132506722214096),(1400,12765664862997775466522),(1401,136351858401432),(1402,1116958686003912803),(1403,277330306866150144393750085666),(1404,8486466158589753491595),(1405,1026942225773822146),(1406,8560329705974532849870),(1407,1121529363693281496),(1408,136903694680169),(1409,136903694032953),(1410,8597218685024632193230),(1412,75264635110867839376048262),(1413,916148777569752264777151397938),(1414,132505044336838),(1415,1049465170840576134),(1416,8486326530506415587462),(1417,8892357563211104788655),(1418,1085492868750647490),(1419,1121529363693240532),(1420,596756014607177867081553363110),(1421,299615645461891783584133873686),(1422,111230030553340381506175006),(1423,819742001720664094),(1424,277330306866150144393750110242),(1425,68722698215453),(1426,940907577912458740395236229180),(1429,38689795655747387626340369),(1430,11806627861685533605918),(1431,69521278372098009280929854),(1432,8043600154838469697559),(1433,136351925338169),(1434,1085497268072366249),(1435,1040455770481967273),(1437,1121530462063894697),(1438,136905573990569),(1439,931027632500442595834974421017),(1441,2454431560583041301546289728946210),(1443,2028466290842674116885172300431366),(1444,136903627784342),(1445,1441220604396503069),(1446,1080982672120594589),(1447,13356005721448725102666),(1448,1121528813870252208),(1449,9187518998981891260583),(1450,113260302065808),(1451,1040449725517127830),(1452,62871780463815627778539664),(1454,34759975017706604036612121),(1455,1085494518957400233),(1456,1035925232752582790),(1457,119855089573963),(1458,1116992773749678110),(1459,1117024661197946937),(1460,8929061901823173116039),(1461,1080950781651591198),(1462,783713206849847430),(1464,113813011087441),(1465,114363102478471),(1466,963872585443115055),(1467,576522878871633937),(1468,12483526717),(1469,1020125462122142018523431108670),(1470,1121521114201645228),(1471,75264635363109006095343816),(1472,136903963369680),(1473,74962293209726507498004688),(1474,15906570445),(1475,9150553435097082044446),(1476,13208413754460270772294),(1477,116010826260627),(1479,75263565195218960180805776),(1480,1121523315976364201),(1481,10604134430),(1482,5050916747929848818396837545836738),(1483,1040455772629557383),(1484,1121530463808970968),(1486,75264561576132708304060583),(1487,1080950781651681310),(1488,7261716725888061932480330596040783),(1490,1089990971021205705),(1492,981868287690743863),(1493,12483534864),(1494,487322567697236210098364656279447784841295),(1495,37783396492986988508872733),(1498,1040450275608510671),(1499,235850546364486),(1501,15975961310915394396191),(1503,86444911419900391756120095),(1504,74961518347386323484606623),(1505,13577380161132188786705),(1507,10551947485560401289245),(1509,2914918868505602547738),(1511,981899081869263046),(1512,7158129430352400441490),(1513,127558852821031),(1514,132506722107596),(1515,1121528812863561843),(1516,174243681686432774924282416076835116269602),(1517,114852675792886373922201692),(1518,8929206035155875692742),(1519,15089999657227509891106),(1522,16617114724944771795730637837180223498),(1523,8523413693231168676015),(1525,1666456668710273139),(1526,104576695564619044209549341),(1527,1072094763337013064354354159633),(1528,126454307012669),(1529,3539151),(1530,11678351531),(1532,309520072839564486373655674928),(1534,72846488431799447537041464),(1535,118761685925911),(1536,1094475876803010707),(1539,1040449725516931207),(1540,1121529914053157077),(1546,73148498570861350457376847),(1553,132506990485703),(1554,118761685434451),(1557,1666430276203339874),(1559,16175128777),(1561,118207567044679),(1562,1630361895557636173),(1563,13318999609771288756258),(1565,114852565094406983399596124),(1566,127008761258150),(1570,8486484121854260568154),(1571,74962330121229603585056975),(1573,8929061901822569136274),(1575,75264524556531677361733805),(1576,1121523315976560841),(1579,75264561580636860640370904),(1583,30225064158939170161885194),(1584,118210788794518),(1586,842273746773524627),(1587,1044962122311327951),(1588,134706416484541),(1593,8486479672687237652682),(1595,136351656902713),(1599,9187564044322335940742),(1600,13651153627726985224245),(1602,8966158069548157690003),(1606,15089945614031377539106),(1607,13208413748962376736809),(1609,157236001693727),(1614,132506722107595),(1615,9187564043225576104141),(1621,8043748804420351656137),(1624,163424407602926079720237907974),(1625,9187564043226314367183),(1630,1089990971155439762),(1632,1040449725315375251),(1634,12215263399),(1635,1121530463137489065),(1636,1067467474789310662),(1637,12618090910408166268950),(1638,12618090910408166268998),(1639,100066027610166),(1640,37783396492985339241529400),(1642,14315123789751940145186),(1643,122407096840658888262115334),(1644,27808651550416138681237526),(1645,1026942224498704541),(1646,8412688189493700214941),(1647,14905419600110645796898),(1648,819754099772031030),(1649,13651153631026661310546),(1655,1040428282691272873),(1657,1288079525368029213),(1661,35063091988392191936053318),(1666,873796744135131270),(1667,1035946125889749142),(1671,66499000698578074529382538),(1672,1040432681274695830),(1673,8523413684433464967302),(1675,1040455773166624934),(1677,69823804979453883109982342),(1680,968382784086392978),(1681,2089335797133173826439968242941962),(1686,14698332214),(1687,12214550582),(1689,125908511481958),(1696,15503999111),(1698,8707700969084058984465),(1699,963872585443115031),(1700,1878064273109434418),(1701,824246153117778006),(1702,7158165463547197513866),(1703,1121528813870399654),(1704,19948973322278186973741062),(1706,102266662387880),(1707,8412526042313250930856),(1709,56826413423925238221193362),(1710,810742502202261534),(1712,963870386016215063),(1714,810742502202146832),(1715,132506721845420),(1716,873797845257543826),(1717,1035926881885814886),(1719,8523413693231168536710),(1720,101716571013289),(1721,127008760971335),(1723,7932924197847889428614),(1725,1089950282781990928),(1726,1288072928298262554),(1732,56826413423925238221193367),(1733,9150620988537844391975),(1734,96217938935824),(1735,8892375604000108069040),(1742,119858981978175),(1743,12214829119),(1745,1080950780377014302),(1747,1085495067438088337),(1748,8892141388779454971934),(1749,9187577558973266985127),(1750,113809252556830),(1752,12483657899),(1753,102266997956777),(1754,13577348635934797389872),(1755,13577348635934797389871),(1756,4722848418062922276926),(1757,8892357585203820658882),(1760,7637825846010816356518),(1763,131957033476281),(1764,1121523315976298665),(1767,1117010367815549017),(1769,11437373169657520111647),(1770,74962256293718162583183510),(1771,74959009283906837427200087),(1772,4908912641489139218137072927146134),(1773,1080981022584717456),(1776,8080547694432385982598),(1781,96768768655499),(1782,1441222253529718809),(1783,136905372336297),(1786,134706416558269),(1787,968374537145409671),(1788,9187568546825404866761),(1790,9187568539678377894089),(1792,72846340947968885301567633),(1794,13208386729564038815782),(1796,128106460790951),(1797,1067455378080784550),(1800,13208337187767973437478),(1801,828762948898119827),(1802,132502963716201),(1803,103916131229846),(1805,16175112368),(1806,1035941172315086919),(1807,1040455772763971750),(1808,599232500292500697545736077446),(1809,614091105974070521880817033383),(1810,1294399),(1812,75264635363083714307678375),(1813,1094475325906346131),(1815,68915560944106289157628051),(1817,1080981022718935184),(1818,1121530463808970936),(1819,58639691477383589835980938),(1820,828762948898177171),(1821,1121523862846480534),(1823,1117019159009247337),(1824,1116991675178483832),(1826,963836848563445846),(1828,13355924648408021327914),(1829,968374537145278527),(1831,8043492070650799120522),(1832,8892267494516890919078),(1834,968375087236792473),(1837,8412710712440646025373),(1841,9150675030637351862389),(1843,74962256293718160435437736),(1844,8412557571359201657000),(1846,134706416476340),(1848,1090003059340124272),(1849,9150566931049000927325),(1851,30225396227355194209665034),(1853,16711983320),(1854,9150404784419448447030),(1857,9150548930945954291766),(1865,68915671629080378624761991),(1873,2434178864865948503441732438204450),(1875,6863017558368784269427),(1878,1914089222441812010),(1879,1040455773099507878),(1881,136905573728409),(1882,132506990280849),(1884,1657386792259280913),(1886,1035948325181448397),(1887,117570471175457090184601610),(1890,10884029392041627942946),(1891,10551929466763308425241),(1892,13872496542763753201720),(1893,891425031574052344718489354278),(1894,576504186167091222),(1897,14765654105),(1898,132506722099376),(1899,75264561576132708304052391),(1900,111829881547431942942285874),(1902,1010267275345448851108805279782),(1903,487304290122605574901487157182466651111458),(1905,8929061902373466005673),(1906,702628070175957020),(1908,1116992773615460380),(1911,6973711533059362496566),(1913,9150521906047507890285),(1915,1441222253194059793),(1916,1121528813870096557),(1917,104576695600647841765384221),(1919,819738704729284624),(1922,7158160953350030549130),(1924,1116992772810154000),(1925,7158165463545855164550),(1926,131951865233469),(1927,8855419025868774957083),(1928,37782879876059936514629661),(1930,1693423836756484184),(1933,1121528813870317752),(1934,8043744286519219970071),(1941,6973711525362110013470),(1943,1117005969499996217),(1944,9150404814659709632569),(1945,810742502202245148),(1946,1080962878159519856),(1947,127008760193063),(1948,111834788989416825252872242),(1949,108203104088588605979025455),(1951,10552519497145681166367),(1952,981883686357368922),(1953,131955220652110),(1957,72846304009446391815987376),(1959,1022435325195247754),(1960,990912324880195659),(1963,1040450275608486038),(1965,981886983817388059),(1970,1040455771018895529),(1975,981886983818158173),(1979,12322934004626561294353),(1981,7158178974346951868550),(1983,8486466127797655748697),(1984,102262702514291),(1985,1040432681274704047),(1987,9150670554526656102568),(1990,7932942225442484772927),(1992,940900323176949431902776746044),(1998,107214061944976),(1999,13208620921142909927527),(2000,1085468127255666827),(2005,131953073193023),(2008,8929174493463661822102),(2010,104579684166843116713918490),(2011,968376736504135827),(2012,9150427321111833264248),(2014,74962293182692814099144904),(2015,74962293182698311858643142),(2016,1085468127255675049),(2019,112163810566303),(2021,72846193301955953345216706),(2022,109412029908202684592807978),(2023,118211594076249),(2029,16711983319),(2057,13960339651),(2062,1089990971021189321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2578003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39cc197832d1c81 0x129602c83210cc6 0x2c4c2f5841b03c1 0x1984253c95f0b66) (w 0x187c3c889451326 0xe140bc44cb80b2 0x23d428684cb0cba 0x1a8c38a82331286)) (q (w 0x3904109892f0792 0xe1602c8557166e 0xe145ed84a70e59 0x16430f8791128a) (w 0x92426a83e8870b 0x106c1bf85eb029a 0x23dc4a281e1081e 0x16cc2da895f00b2))) (q (q (w 0x5364b3892f0792 0x15c0be8ae90945 0x141c7398163030a 0xa9c3b2814d0e5a) (w 0xc7c1c2827f050a 0x259c24885f3094a 0x25142a18b3703aa 0x17c40ee890d11ee)) (q (w 0x19f437c86a30e2a 0x1154225861f0f22 0x24bc228891f089e 0x15e02c83cb0aae) (w 0x1bec0f083ad081d 0x5e402182010d92 0xc7c13a89a10cae 0x39cc28684f9065e)))) (q (q (q (w 0x238c38a87350a12 0x256402b83c90d46 0x250c47a86510112 0x84c0ee890d0466) (w 0x16449780351c82 0x80603b8fb8829b 0x3192153c3c9081d 0x3fc51083cb048a)) (q (w 0x1d9419c88b3050e 0xe16712807700e2 0x5e420d84251de5 0x2564329892f03c2) (w 0x9040fd890d00b2 0x1ac3e6807d070a 0x259c0be8e7287d3 0x194c497805711c6))) (q (q (w 0x25641f486510112 0x1f44868201070a 0x614138405780b2 0x254423f803a8403) (w 0x150c2278abb11c6 0x80445986510112 0x206c09a867b10ba 0x33cc6be837f0042)) (q (w 0x107c4f08691081e 0x1a8c2dc82070846 0x250c47a81e10cda 0x256449783c910ea) (w 0x15c41f838500b2 0x7ca01dc653121a 0x24bc351869119e6 0x194c01d80590f9a))))) (q (q (q (q (w 0xee02b883f070a 0xe6a0f0c0590b71 0xa1c16982fd05f2 0x3a406c88b30fea) (w 0x206a100c0cf128a 0x15e405f87070252 0x112c23c895f016e 0x15d42fe85f90bde)) (q (w 0x10542b2855f0582 0x21d44a188f506fe 0x33c03a807b0eca 0x259a094c0d70fea) (w 0x117425942d38b6a 0xb4c4af8fcb085e 0x9044a281290832 0x22cc06b87f5063a))) (q (q (w 0x1a3c3bb8ad91f6e 0x16cc1e286a30d22 0x19b426785ad07ce 0x23dc044853912f6) (w 0x247c68b8951070a 0x1d403d87650402 0x91402b883f040a 0x7ec4ac86510a86)) (q (w 0xc6402c803b03ba 0x20fc2dc803b03ba 0x4a602c838500ae 0x2d94100cb6b146d) (w 0x48c24682b685a7 0x8b40488796870b 0xfa602c899a8123 0x107e45f8035119d)))) (q (q (q (w 0x25544b089ff1255 0x108e02c8e251076 0x51222ac0590b05 0x164020447988a2) (w 0x123671f89548083 0x16422886130ded 0x14342df872c8923 0x4cc37e44a380b2)) (q (w 0x118e23180888267 0x18a2252c60f0111 0x17c42a144a78be2 0x132e30680888967) (w 0x222268c6090111 0x1641a744f18bfe 0xd4602c8350869f 0x11ba147c5f1051d))) (q (q (w 0x16431d446f8be2 0x140e02c863c89f3 0x18e2286c0590c6d 0x116c044451b80b2) (w 0x1186230808888b7 0x11c2234c5f108d1 0x119c04444718be2 0x147e02c85dc88cf)) (q (w 0x1992297c0590cbd 0x1642ed454180b2 0x158e02c86608a87 0x19522bcc0590cc5) (w 0xa2404445838be2 0x161e31180888513 0xd2a145c28b0111 0x1642ef434b80b2)))))) (q (q (q (q (q (w 0x16e602c85c08b43 0x182a2dfc5f1162d 0x17c45ee45c180b2 0x177660480888bb7) (w 0x19f22efc0590ccd 0x16434745ff80b2 0x181602c86948c03 0x19b2304c0590d45)) (q (w 0x164471460b80b2 0x183e60080888c1b 0x315a30ac0590d65 0x17c41de461d8be2) (w 0x187e2f88ba4877b 0x1e9a310c5f11bf1 0x17c46fe462380b2 0x10ce21980888c53))) (q (q (w 0x19e231bc5f11895 0x17c463446398be2 0x18f62f88afe8c77 0x13fa327c5f11be9) (w 0x1646dc44ff8be2 0x195602c86ea8ca3 0x1bda32ec5f11739 0x16454e465f80b2)) (q (w 0x198e2f88d7a8cc3 0x398a332c5f11ce1 0x201c04446678be2 0x19be2f88c148cdb) (w 0x1ea233ac0591bd9 0x17c4559467980b2 0xfc602c83f08cfb 0x3c52347c5f11dad)))) (q (q (q (w 0x1643b5469580b2 0x1a8602c8ecc8d37 0x1dca351c0591ded 0x17c414846a780b2) (w 0x1aa62f88c468523 0x2c92359c5f11bb1 0x17c479c46c98be2 0x6c602c81b08dc3)) (q (w 0x3b8a2d2c0590b49 0x17c480e46e78be2 0x1bde02c879e8dd7 0x22237dc5f10f45) (w 0x17c44f146fd94e2 0x1c4e2f88fb08e23 0x388238bc5f115d5 0x17c44d5472d8be2))) (q (q (w 0x11e02380888e83 0x151208bc059022d 0x17c42c9454580b2 0x1d962f889ee8b27) (w 0x1e2219fc5f1067d 0x164570476980b2 0x1dce02c8a648ed7 0x2b02220c5f10881)) (q (w 0x17c4736477d8be2 0x1c3602c870c8f13 0x1f0a3cac05913fd 0x1644bd479980b2) (w 0x5e602c81788f3f 0x210a1c1c5f10705 0x17ec04447a180b2 0x1e8e2f88a5e8bf7))))) (q (q (q (q (w 0x2c2a1e0c5f10781 0x117c04447a78be2 0x1ea602c8b1c88bf 0x11b23e1c5f11979) (w 0x1644d0446d8be2 0x1f5602c8b2a8f97 0x2221a0c0590681 0x3214044458d8b1a)) (q (w 0x1f6602c8b2e8faf 0x25ca3f0c05916ed 0x1645e147e780b2 0x1aee02c86ba8fd3) (w 0x222028c5f100a1 0x164379462d8c5a 0x1fce40480888de7 0x122a3fec05910bd))) (q (q (w 0x17c452d448b8be2 0x14ae02c852a8fff 0x2f62186c0590619 0x17c41df480780b2) (w 0x20262f88b68877f 0x8622cfc0590b3d 0x1645f7421980b2 0x20662f88a8e901f)) (q (w 0x222411c5f112dd 0x164103483d9c56 0x166e2f8859a840f 0x59a068c0d10111) (w 0xf1c044416780b2 0xa7602c829c878f 0xe1202cc0590c85 0x24404443858be2)))) (q (q (q (w 0x2464b581b68113 0x88c07e84db0731 0x1d720dbc3010d62 0xd46cf439984ba) (w 0x38cc23745f19b3a 0x210e0d28a848c87 0x215645280351169 0x2176494803512b5)) (q (w 0x182242fca950f21 0x34e01a850f01a6 0x28ac500812713da 0x52c03e88590ede) (w 0x1812435c14700ee 0xb9c3f348719466 0x34c0be873c90e7 0xb940dc82c2910f))) (q (q (w 0x17d43cf8c5f1aa2 0x15e42de861b0be6 0x4c409785410c1a 0x5f439e83290a1e) (w 0xd4c11989ed110e 0x1b8c54a87910dda 0x21641e483390c02 0x2182097c07700fa)) (q (w 0xa0c03b812f0ca6 0x332097c0770ede 0x47c24781610562 0x532066c4b5016e) (w 0x1fbc17384d319a2 0x334208fc4bb0672 0x47c26d814d05d2 0x53208fc3390976))))))) (q (q (q (q (q (q (w 0x29bc704819f068e 0x1b41148247023e 0xa0c43583390572 0x1e4c189832112b6) (w 0x11ea08fc6531252 0x1cdc325413185d2 0x4c44ac8e350c92 0x1e4c40a811f0556)) (q (w 0x256c32989290672 0xc44066845d0c76 0x12cc59b886b0202 0x1b2066c3130506) (w 0x2cdc066832d065e 0x33618982830966 0x25644d18def12a9 0xfc417482490cd6))) (q (q (w 0xc8418980cd0fce 0x4bc03583390572 0x37bc59d8b7e819b 0x385428d411f9272) (w 0xba430983690263 0x47a0a6c95b00ae 0x13b208fc1a70f12 0x1f1c33586610ab2)) (q (w 0x2c3c31f85da82c3 0x197c0b089551ace 0x1d9c4a589070c22 0x5863048715152a) (w 0xb7c3f3817d14b9 0x47c1cd8161056e 0xc7c1028241029a 0x117405480b50f02)))) (q (q (q (w 0x1dc6838a950896 0x1f449c806b0672 0x146a08fc86b0202 0x15c174814d8c26) (w 0x15d475c89551a9e 0x12cc03587c700a6 0x1e043b3895b0506 0x19f4324895882c3)) (q (w 0x12d416f8e091382 0xa1405a82c30972 0x6cc122831f04ea 0x2a5430086e302c2) (w 0x241c00d83390572 0x47c435810100fa 0x4bc06686530506 0x24ac4f4880c819b))) (q (q (w 0x103c31a83c90a0e 0x47e25b837f0da2 0x58619c841310e5 0x584207811f16c5) (w 0x134c02784b706fe 0x1e44329817f02fa 0xce43048715152a 0x117426985da823f)) (q (w 0x47c2c58d07161e 0x47e14186530202 0x58679785930a35 0x12ec5b183ef096d) (w 0x1e0428d81b10c26 0x67e3048715152a 0x5840dcca950f01 0x47c02b82e9033e))))) (q (q (q (q (w 0x1f419c80770aea 0xae408082830ca6 0x6e619c81b8823f 0x974192853915ed) (w 0x1cbc3f3865f04aa 0x12ec1da84b50896 0x164c0dc816109f2 0xce442b87bd121e)) (q (w 0x404141806b00fa 0x24aa0b0c62f0572 0x175c20785ed0792 0x12dc368837f0836) (w 0x14cc5bd41b98492 0x181c331825d02fe 0x1c540dc84bb0bbe 0x67c54a86090e5e))) (q (q (w 0x194c035833902c2 0x58608f81010506 0x134c25a845d0b7d 0x1f40b0819f8076) (w 0x58608f81010506 0x47c0b082e9033d 0x334080807d0506 0x35dc42440cd825e)) (q (w 0x4be269826a823f 0x5f4400850f1169 0x27641e4812f114a 0x1f9a097c8a50466) (w 0x5f463b88010652 0x194c2f8812f02fe 0x4be08088b5115a 0x91418f83210fcd)))) (q (q (q (w 0x3e341438c6505be 0x47c080812f0542 0x1c44358077019a 0x4063088578819b) (w 0x1dc51680710329 0x58663b875c825f 0x3ab20cfc1d31045 0x241c0dcc60b0a72)) (q (w 0x16b2135c743120a 0x182c2678179188a 0xda61138db086a7 0x38940668e4b131d) (w 0x1d64392878c87df 0xd42d789531242 0x12ec5c2444b8792 0x1d64392879b08f7))) (q (q (w 0x244449385390b5a 0x112e2d983530896 0x2fd412282dd0be1 0x1e141f7844b019e) (w 0x16cc1a983690632 0x16b21b4c22703f6 0x1b3c30584cf0e8e 0xda4329820f0416)) (q (w 0x9ac11381fb0b66 0x2b9a105c5b303f6 0x23ac50f43698882 0x13c17b851a87df) (w 0xc9c19281851686 0x26942b187930a12 0x154c1f789590c26 0x252c43488e90b66)))))) (q (q (q (q (q (w 0x18044bf892912b6 0x194c42e8a950f22 0xfec1f083710416 0x188a1f0c2270f0a) (w 0x24a41f0891908f6 0x89c329878510ba 0x252c2d981fb04d6 0x82e10588c70416)) (q (w 0x67e0e985b7033d 0x1ada1f0c0c502c5 0x15b21f7cd4f047e 0x31c0b144418cd2) (w 0x22ec0bc88be818f 0x5a401a88888897 0x3f3c281447b9132 0x28c122803b1ade))) (q (q (w 0xc2c63b82b70152 0x123e1898d410632 0xe1606083850a69 0xfec300897f091e) (w 0x67c1f78377094e 0x35040cb85750632 0x11042c789b906da 0x172c10584b3041a)) (q (w 0x83c18985cd0f0a 0x67c2f88227009a 0x194c18c878506da 0x82c026820f041a) (w 0x112c463419f844e 0xbb420f81fb0b66 0x16320cfc19f0506 0x182a105c5fb0a7e)))) (q (q (q (w 0x1d0c49489bf1416 0x20da1fdc37f080a 0x2052220c81319e6 0x157c29c8a6d0f32) (w 0x182c4d8899f0882 0x26e41f084418bfe 0x173420287431106 0xc740cb837f0802)) (q (w 0x124c1fd807d0626 0x15d41b88b731496 0xa0c10682411ace 0x10bc026820f0ca6) (w 0x154c1bb83f51f96 0x67c113878506da 0x31dc25d81b08897 0x2a405180bf096a))) (q (q (w 0x112c094844102c6 0x292c24985b707f6 0xdc42e684050e86 0xddc7e5837f0802) (w 0x2dcc0cb82450aa6 0xa0c329831d06da 0x1f410783190626 0xfd41208d670aea)) (q (w 0x1e14217804d041a 0x2efa05fc227033e 0x5bc40580cf1442 0x3b4c66643fb99e6) (w 0x3914287852e8883 0x1c94220880b1242 0xfec35586ad1446 0x1e0c769850c87f7))))) (q (q (q (q (w 0x1fe4417850f0432 0xa0c1fd88411546 0x33c5108f1c8433 0x1c941c281ea87f7) (w 0x20c41fd816f0d5a 0x26e41f08219137e 0xf0c1f784fb0252 0x12cc2ba80bf0aae)) (q (w 0xc4c18c807d1ace 0x65c18e86530506 0x83c106837f0482 0x10040268fcb16e6) (w 0xddc1b6842f07ea 0x16cc2a985cd0f0a 0x67c2028743044e 0x231c32a88c4809b))) (q (q (w 0x89c02685ca817f 0x8662bb8e04809b 0x89e28f83b30a85 0x226c1c2c65310a9) (w 0xf0e26a8c768767 0x22cc1d984bb0c0e 0x34ba1fdc4d3116a 0x12ec30487291996)) (q (w 0x10be1fd80230766 0x22ac3d981c51d95 0x10ec5a886c10e9e 0xbbc45786830d6a) (w 0x97412c824f04aa 0x1ed42e48b4b0492 0x200442388a70302 0x180456c8a950dde)))) (q (q (q (w 0x1f6c32080dd0c5e 0x22a42178aed09ce 0xfec01188b5113e 0x264430340dd8766) (w 0xecc45a80dd1166 0x10ec2f742558976 0x9242e985b3115e 0x15d41948b230ac6)) (q (w 0x31dc303425988a6 0xecc45a80dd1166 0x95441282590976 0x3744598e7d0a1a) (w 0x22d454a87810f22 0x227c45488010766 0x31dc0c280dd8976 0x1afc25d862f0c0e))) (q (q (w 0x139c6b081e084ab 0x1afc12a88b309a6 0x180212ac8b5104a 0x95212ccccb0e4a) (w 0x1c3206ec0dd02fa 0x78212ac5b50792 0x96414143b38c82 0x190444d84050e86)) (q (w 0x34bc0be8e830046 0x10be06e828287f7 0x10bc5618399115d 0x10be20287430f6a) (w 0x336c28e84311955 0x34b463b889b085e 0x61c44f88a907f6 0x1ecc2da8a4487f7)))))))) (q (q (q (q (q (q (q (w 0xbbc33b8327115a 0x1ff412e834f05e6 0x6140c387db0f6a 0x2a5430586ef099e) (w 0x227442388a7116a 0x22bc0be8e25104a 0xb7c58085a085e7 0x2a540b0875d0ece)) (q (w 0x106c03f442f84ba 0x1a4438a84318a6a 0x22840f086090c82 0x1c72220c8251586) (w 0x2b8c1d9444b880a 0x1c54412844b1142 0x32ac1ed43b38c12 0xf1427984510046))) (q (q (w 0x16f418443c5914a 0x2b8c1f585ab1142 0x113c01188ad0f66 0x13dc279813508a2) (w 0x22ac44e88a7040e 0x182c26786090e6a 0x22841e488ac840f 0x8c25f8b5c8613)) (q (w 0xc242028ae30856 0xf141d9820707c6 0x229c30487fd0e6a 0x173c412889d108e) (w 0x22941d587db0f6a 0x336c28e85190a62 0x61445a84410a0e 0x5f4712889f1152)))) (q (q (q (w 0x81e179818701ba 0x614320859b0861 0x209444f88a902de 0x1a44450820701ba) (w 0x5f471286090e2a 0x38940c2842e85e7 0x1ed420d80dd02fa 0xbcc21a88af086e)) (q (w 0x61401283fa8613 0x37444f88a919ba 0x81e1798309040e 0xbce2ba858b0771) (w 0x226a184c519008d 0xd2a1d5c2070506 0x187c1b443b385d2 0xf6e611875e878b))) (q (q (w 0x3b7a1fdc4510f95 0x8144d1442b849a 0x120c234442f834a 0xdd42a885128863) (w 0xbdc37b43758a9e 0x112e06787728883 0x3c6c5cc82af0f2d 0x2162227c26504c2)) (q (w 0x120e578876f0792 0x123e09381471456 0x263430444bf90e2 0x14761bb84a689ef) (w 0x194c430861307f5 0x12cc6b7451f93b6 0x147a298c07700fa 0x12fc18f8275050a))))) (q (q (q (q (w 0x1d5412e873a8a3f 0x363442c81950ede 0xc7c02b828513b6 0x194c2f884bf0a3e) (w 0x8c122807100ee 0x16d43f4405783a6 0x23ac3aa88fb0f76 0x9645d4451f91a6)) (q (w 0x2dc06780ef058e 0x12ec218851f032a 0x29fc51c864b05e6 0x12fc300860b0dc6) (w 0x17c415880230366 0xaac15982a50ca6 0x143c0bf84c681df 0xa96300897f068e))) (q (q (w 0x2652158c3b31169 0xac430982a502fe 0x18042ff897f0df2 0x3bc01d85f10046) (w 0x15c19083030ca6 0x74c1218375001e 0x1c403585310396 0x24ba01dc07d00ee)) (q (w 0x13f45eb40578792 0x194c23d40ef8b8a 0x13d2152c03b0397 0x217c56742f38a1e) (w 0x10c612c892486eb 0x252225fc5b50371 0x230c3298925006a 0x7dc03e890289eb)))) (q (q (q (w 0x35ac29c845110f6 0x3344e889390d0a 0x15440d681a9035e 0x147e2a78283124a) (w 0x12ec58880cf0861 0x251448185bf005e 0x3b6424881f704ea 0x15441bd8d6b0a72)) (q (w 0x1ddc492845110f6 0x6bc0d686850c02 0x10a2298c2830352 0x12ec73d8945098a) (w 0x153c2b5837f199a 0x180439285310aa2 0x1a1449284f50a3e 0xa0c0d481af035a))) (q (q (w 0x12642df451f9272 0x15441bd8379128a 0x20442878329068e 0x6a443d851f02fa) (w 0xa0c49281ad035e 0x111c6b2437989ea 0x6bc124824f0bde 0x154c2a881ad0352)) (q (w 0xde61bc88c28a3f 0x147e128851f1279 0xa0a298c2831185 0x1a1406c88c30862) (w 0x39ec7ed87eb0976 0x357427a8555132e 0x6bc0d681a906f2 0x21ec29c849086f3)))))) (q (q (q (q (q (w 0x6b40d481af1272 0x251449284f50506 0x6b43428d6b06f2 0x10c646181a9035e) (w 0x135428182f70fd5 0x2e241bf85db0976 0xdec2bb89390a72 0x25fc2188379128a)) (q (w 0x230c141860115b2 0x6bc0d481ad1ad6 0x92470d437b89ea 0x1fac26a80268a83) (w 0x15041a782df05ee 0x17fc37c837b127a 0xde44a284311186 0x2f4c11d402789ea))) (q (q (w 0x5a428f860b13ee 0x15442a7802713a2 0x318402f402789ea 0x3f6c79882c7019e) (w 0x13d40d681af0352 0x29dc798405f9152 0x6b40d481af05be 0x148c2738e7a86f3)) (q (w 0x1ba427a85fe86f7 0x34cc15389028863 0x15043974523924a 0x15061bd89451152) (w 0x24f453385231271 0x182c56c89e10a82 0x245402f837f0c02 0xde427a84311ba6)))) (q (q (q (w 0x9c454837b128a 0x3b242b6893480bf 0x15442a785310cce 0x6b40d781a906f2) (w 0x18044bf805f0366 0x24f41bd894509ea 0x10a202fc0270a82 0xde44a4883515a2)) (q (w 0x2514300897f00be 0x14c427a802706f6 0x6a40d781ad0d0a 0x5a428f872e8353) (w 0x22a427a88c3019a 0x20d4013837b128a 0x230c32981a900be 0x17e25d850c804f))) (q (q (w 0x1c5a0d4c10b1011 0x29d40bb41ad8216 0x194c23841af819e 0xde605788270506) (w 0x2e4c2ed83d90831 0x1c0c257836113f6 0x2bc1bc84ab1422 0x2c2447e437b804e)) (q (w 0x1d0c3ae43d985be 0x10dc5b583d9080a 0x121c2428ac30a6a 0x12ac50880fd06f6) (w 0x130a1bcc0af06f2 0x16e21bcc379019e 0x1d04733437b8492 0x10a6564867687b3))))) (q (q (q (q (w 0xde405780290221 0x1d0c0f08a588223 0x10c605780cf080a 0x10c40148b6d0219) (w 0xb4a218c379015e 0x10dc202874303c2 0x2d942954437886a 0x10dc4fa44719076)) (q (w 0xde421884af019e 0x12bc4fa44378222 0xf02255c1110862 0x27ec22c845b023a) (w 0x4441b084370956 0xde4218800b021a 0x10c403a8027015e 0x14fc252400b82ea))) (q (q (w 0x29cc2e3805a815f 0xd86013837c8223 0x26a21bcc02715d1 0x9c58a437d804e) (w 0x10de0138b7e8863 0x114a22dc02715d9 0x9c00c4453804e 0x5601380148033)) (q (w 0x1332252c0270c39 0x9c66e44ab804e 0x10f6013843c895f 0x2ad2261c0271b75) (w 0x9c6c744cd804e 0x147e0138d5689eb 0x38ba291c0271cd1 0x9c7114531804e)))) (q (q (q (w 0x153e0138e928a83 0xe6a024c0270091 0x9c24e439b804e 0x15460138e00893b) (w 0x396a2a9c02715f5 0x9c66d4555804e 0x276013809c8ab3 0xc0a2c6c027142d)) (q (w 0x9c50f4303804e 0x3e013800e8b1f 0x2e522cdc0271631 0x9c43f45ad804e) (w 0x172e0138b128b5f 0x122a2e6c0270fe5 0x9c3cb448b804e 0xf1e01383c68ba7))) (q (q (w 0xfe22ebc0271109 0x9c06843f9804e 0x226013808881a3 0x113a2efc0271305) (w 0x210c02d4027804e 0xfc423f8ea2889f 0x11fe4c983750fce 0x6ac17d854f10f9)) (q (w 0x17be15f875c8a9f 0x338a02cc059081d 0x3d5a2f8c35906b6 0x1622f9cbb50016) (w 0xce402cc35706aa 0xd545db80b88beb 0x17d4468461d86ae 0x327c25585f28beb))))))) (q (q (q (q (q (q (w 0x196c33a87de8cc3 0x2a9440285f7030a 0x1cac391850f0df2 0xd54074876d19b2) (w 0x196e1ac835b06ae 0x17d432d807d1051 0x194c46c88f90506 0x17c455385028cb7)) (q (w 0x12ec2ba88f505d2 0x23542f98c671966 0x12cc2fa88f90cb6 0x2cd43fd45f18506) (w 0x20a40bf87de8cb7 0x23543ce80e901be 0x1d5c56585b30cb6 0x25d405c86050e52))) (q (q (w 0xae414184b30be2 0x17c645b85f50672 0xafc2ba89d30f39 0x180456c85650abe) (w 0xba417388f50fbe 0x17c4472835b06aa 0x1542d545f585be 0x2784267855f0812)) (q (w 0xd54300860b15b2 0x239419c835b06ae 0xd3a02ac8e90be2 0x17fc37c87250bea) (w 0x157c2ba85e90492 0x16cc1aa860115b2 0x1d0c30584cf0b56 0x17c447288e906b6)))) (q (q (q (w 0x23e202ac05506ae 0x17a630584cf169e 0xd641ad86130cbd 0x17d626985f28be3) (w 0xd6c1ab85e911d1 0x15619c805511da 0x18122f4c283116d 0x17a41ac835b1a92)) (q (w 0x1f9c19488f88cb7 0xd641aa84f68cc7 0x199e4d8816e89ef 0x1ee2334c7150171) (w 0x198c37b8805030e 0x265c3ef46638676 0x198c319811511ea 0x197c3948611093e))) (q (q (w 0xd6c1aa84f70c12 0x227419d85e906b2 0xa64590411580aa 0x197c3ae852b0362) (w 0x23d43ef82f70cb6 0x17cc25d84d309aa 0x1874468811511aa 0xd941ac884f06b6)) (q (w 0x22042ab833b0bd2 0x179c2d98aca822b 0x134c32344f7886a 0x13dc4768b8911ea) (w 0x184456c896d0aea 0x181432f86010eae 0xcec1ac835b06aa 0x220408a88e50bd2))))) (q (q (q (q (w 0x234430e888089ef 0x191c47a44f789ee 0x25b425d86310aea 0x1ca43088ad9093e) (w 0xd54304865f0c02 0x17a419d835906b6 0x2354440811511ca 0x1b6413d411589ee)) (q (w 0x7940e284f78d86 0xa6456c856512da 0xd5432d865f0c02 0xd64003800306b6) (w 0x17a408a823300aa 0x71430b84f68533 0x25b42fb85fd03ca 0x1c8c4cf8aa50aca))) (q (q (w 0x1f7c262849f0e4e 0x22dc7c688d50eb6 0xd5447282991c4a 0xd64003800306b6) (w 0x4541198055113a 0x3892003c5e911ea 0x227408a85e90ffe 0x17c447c429980aa)) (q (w 0x1c14c85e911ea 0x25b40f281c4800f 0xc1ad83550aca 0xe08a823300aa) (w 0x79436285d1139d 0x10242b280031596 0x1de44f0899f099e 0xd5c1aa8cfb0bee)))) (q (q (q (w 0x17a41b2835906b6 0x17f40f28ad28007 0x15944b68acb0b62 0x1c8c4cf84cf154a) (w 0xd6c1ab83550e4e 0x17a41ac800511ba 0x1647481150466 0x12ec32385750e89)) (q (w 0xc3088005093e 0xa647c688e511aa 0xd5c1aa80591c4a 0x18bc08a835906b6) (w 0x1c45b8055113a 0x195c565400391a2 0x197c519875709e6 0xd641ad83570c0a))) (q (q (w 0x194c46c84050e86 0xc2f488b711f2 0x153c0e6839a8007 0x1e254846a800b) (w 0x2e0202ac13502d9 0x25e41a54059887a 0x25e41a7411582d6 0x1174061416b82da)) (q (w 0x7360818a688187 0x1bbc2138b670fcd 0x14aa0f2c33b152a 0x1da214cc9091e5e) (w 0x8ec0c685ef114e 0x182c4fb85ff0d42 0x6241dc43558006 0x362c39788ab0aee)))))) (q (q (q (q (q (w 0x182c4fb8a7f0476 0xd5e2958c7704a2 0xc1f480431d7d 0x20ec0be8f0c86b3) (w 0xa5c66a823d06b2 0x2d9c16382c30e5e 0x21b4457852d12be 0x180437183571276)) (q (w 0xd5e0f2860b13ee 0x2d9c186817b1e19 0x5b20bdc23303ca 0x11c475f823d0086) (w 0xb1c14b8cd502f6 0x1b8c4fb86910236 0x182c30481e50e5e 0x24ec119852d0c02))) (q (q (w 0x2d9c4af88af10da 0x12cc233411b8006 0x375403180690e72 0x324c067802316ae) (w 0x182434888af03c2 0x257c457872f159a 0x364350411b8236 0xa5c14f83fa82f7)) (q (w 0xa7e0c387c883cb 0x15f42af83af0a19 0xd662c88faa861b 0x19ba1adc2ed083d) (w 0xd963a184eb0926 0xebe4678b790d19 0x1ca42078f51093d 0x289c3a485530e2a)))) (q (q (q (w 0x22e40d982430aca 0xee64de8743070e 0x154c21d8fc70a09 0xbec2e58a271ca2) (w 0xee416d82dd0e26 0x22e419c889b0e8e 0xee64de8e25118a 0xf741b8843b1f79)) (q (w 0x1026389850486e3 0x113a1d7c507075d 0x10245c5824315e6 0x1d0c20283710a0a) (w 0x1c442683391136 0xebc4de8e2500ee 0x5d41dc88cd1666 0x22fc0be817f02e6))) (q (q (w 0x261475c43719c4a 0x233459985770a06 0x2de41a843af8e86 0x233a1dcc7710df2) (w 0x109412e83b915ae 0x226c46383590e86 0x184471443b98672 0x32c5fc8e371bd6)) (q (w 0x233c14885b51c26 0x231c1dc82df068a 0x1edc12e8425075e 0x38940be818102fe) (w 0x1d0c46288b9137a 0x226c1b2837106b2 0x4bc16d40cb8672 0x392c54486b30502))))) (q (q (q (q (w 0x38943a184050212 0xa064de83391136 0x1592148c3811c49 0x6cc13a86110eea) (w 0xd1616d82d70c96 0x232429a8515189d 0x1c544f98f770836 0x6cc12185650e92)) (q (w 0x1d0c1c388b9137a 0x9247058d4486cb 0x1be438a835113e6 0x26f43a1874b0e92) (w 0x18f41bb8d0e86a3 0xd442af857513ce 0x35541b2871316f2 0x1d1c1a282df05f6))) (q (q (w 0x23141c3840502fa 0x1edc03884bb0e86 0xa444048ac700d6 0x26f414088bd0196) (w 0x32e71283391136 0x3fc08280711099 0x226c4de8e250196 0x32e1ad841f0672)) (q (w 0x32c71287ff06b5 0x32e4de83391136 0x57c54984d11125 0x226c0e487ff1b66) (w 0x32c4de8e250672 0xbfc373835a8503 0x26f419c889b0196 0x373c58d83588523)))) (q (q (q (w 0x4247d08b33117a 0xb6c6a680cf01ea 0x32c0e488b91c4a 0x23344de83391136) (w 0x5721a8c8c5068b 0xdc41ac835b875e 0x373c4628e2508a2 0x32c19c889b05fa)) (q (w 0xd961a88a89117a 0x65a1adc35b1c49 0x38947e08fa100ee 0xce444d80cb1172) (w 0xd6c1ac4371937a 0x373c1b2883d06e2 0xa441a882fd1512 0x7247128281118a))) (q (q (w 0x26f419c889b0196 0x37ac41e884c86a3 0x32c0e481f500ee 0x26f471283391136) (w 0x1de44f084ec86b7 0x2aa42b8853706fe 0x3c143db83af118a 0x37ac03b806b06b6)) (q (w 0x7d40fc8dcf1ae2 0x1d0c17f82fd1512 0x32c0e488b91c4a 0xce444d8359137a) (w 0x2314148834483eb 0x7d61a881f50502 0x7d47e08fa1041d 0x6944de83391136))))))))) (q (q (q (q (q (q (q (q (w 0xcec0e580cb8196 0xa0c71287ff03eb 0x3340e541f98196 0x33432981428397) (w 0x7e40658e250926 0x2ab422888da8287 0x9d4144876f0ca6 0x4446b88e70366)) (q (w 0x1c453d82db05ae 0x29e40a181f90e86 0x50e71280cb03ea 0x236c2b28a430f19) (w 0xa0c32983870a72 0x352c3828e370ede 0x4140678a790e86 0x32c0fa81b31c4a))) (q (q (w 0x389403881f90286 0x148446d420f83ea 0x375c47586530a72 0x29e46828d4b0e0a) (w 0x50c07a8105019e 0x32c336887d1c4a 0x83c16a827503f2 0x3d671281f500e2)) (q (w 0x414515803513d9 0x389406581470296 0x1ccc4f0840e8287 0x28ac3b7848f0792) (w 0x32c0a3814b080a 0x7e63a183871c4a 0x7e4107c0771c49 0x7e414480ba83f3)))) (q (q (q (w 0x11ea05dc0cb0286 0x53c05d81438676 0x50a05dce250196 0x50e71280cb029e) (w 0x10140cd8be70e09 0x52c07a80370e86 0x83c71280cb028e 0x248205dc0bb0286)) (q (w 0x2ec0a1c911006a 0x389401b80cb029e 0x194c0a140bb81ea 0x389407a80370196) (w 0x7e607f8c648287 0x32a01ac03510c1 0xd44ed42818ca6 0x1c40fc833b1c4a))) (q (q (w 0x38940fa820f0502 0x17ac4e440358196 0x103c0de83c90836 0x14e42b287490e2a) (w 0x3c117850b070e 0x194c18f82ab10ba 0x74c03582450486 0x50c71280370e86)) (q (w 0xa0c16581ef0366 0x32c07a8035059e 0x32c1c281f50176 0x278415340358672) (w 0x19e201bc0350c16 0xd426084bd168e 0x32e01a86088177 0x122207ac0350bfd))))) (q (q (q (q (w 0xc5f24143806a 0x7d671c8ea683df 0x7e62f984db0d51 0x1612107c6690819) (w 0xd4302422f8ea6 0xa4601a88728503 0x2a52153c53912a9 0x60421442fd806a)) (q (w 0xa4437788af0b22 0x5fc3f88f0d152a 0x12d219cc17d006a 0x25e4649433b89aa) (w 0x23221a2c0350766 0x1ff414f43518506 0xc01a893b10da 0x20ec464812102d2))) (q (q (w 0x20ea14fc0350672 0xd6601a833903c2 0xa7c457818504e2 0x151214fc3391076) (w 0x24ac4b0850f184a 0x3a448d84d5019e 0x3c3c40b803504e2 0x20ec1ac80f7053e)) (q (w 0x277435443598672 0xa8451f84b3072a 0xd419c80f70242 0xd64457829f1192) (w 0x1fc44cb895e86b7 0x51406c86110cca 0xd6c48d84510d2e 0x205c49589610a1e)))) (q (q (q (w 0x22bc07b883b1e1e 0xd419c829f06b2 0x51601a861481b3 0x8ea06cc0d906a1) (w 0xd411c423b806a 0x8f601a823c8473 0x19da14fc035069d 0xd40b7434f806a)) (q (w 0x5b601a816c82df 0xd2a163c035058d 0xd4161434b806a 0xb2601a82c88587) (w 0x17220f0c03503c1 0xc54f4351806a 0xd6e01a8b4a86b3 0x17021b2c0350c0d))) (q (q (w 0xd459f4371806a 0xe1601a8bae8703 0x182a1cac0350c01 0xd430643af806a) (w 0x102601a8bfc8773 0x22206c0030d01 0xc34340098006 0x109e0018688883f)) (q (w 0x19ea214c0030e0d 0xc33f443d8006 0x119e01a8a8a889f 0x5a2235c0350c45) (w 0xc66b4169806a 0x122601a8a5088f7 0x348a247c0031aa1 0xc5a1449f8006)))))) (q (q (q (q (q (w 0x130601a8650897b 0x197a262c0350ca9 0xd41a344d1806a 0x13ce01a8bca868f) (w 0x19e227bc0350e75 0xd41f84503806a 0x142e0018ebe87e3 0x4da09cc0030271)) (q (w 0xd43c741378006 0x6c601a81b08a2b 0x19c201cc0350071 0xd42a24521806a) (w 0x151600187688a6f 0x21da2a7c0351399 0xd43b54565806a 0x111601a84448ae3))) (q (q (w 0xca2bec0350eb9 0xd43c54033806a 0x16c601a89a48b23 0x1e622e0c0350f29) (w 0xd44c945c9806a 0x179e00188a28ba3 0x5e22f4c0350f3d 0xd42214179806a)) (q (w 0x17c601a8f108887 0x1f2a2ffc0351369 0xd43ea4601806a 0x181e01a87d88c0b) (w 0x1f82304c03516f5 0xd43f3460b806a 0x185601a8f3e8c1b 0x1ff230ec0350de5)))) (q (q (q (w 0x14aa311c0350006 0xc403452b806a 0xd422a4631806a 0xf9601a83e488ab) (w 0x32c2319c003101d 0xd425146518006 0x59e01a81668947 0xa721f4c03507d1)) (q (w 0xd4248429d806a 0x24601a80908923 0xe00180350081 0x4ca020c03500fd) (w 0xd41a6407f806a 0xd3601a89b68267 0x582238c03508e1 0xd41d94161806a))) (q (q (w 0x12fe01a84be8767 0x9620d7c035035d 0xd41ba4259806a 0x6e601a81b886eb) (w 0x2fa1a9c03506a5 0xd415840bf806a 0x11fe01a847e8563 0x199a2f7c0350bdd)) (q (w 0xd402a4655806a 0x45601a811480ab 0x5aa1ccc0350731 0xd414c416b806a) (w 0xd5601a83548533 0x46a1abc03506ad 0xd41fd411b806a 0xd601a81e487f7))))) (q (q (q (q (w 0x163a0f2c2fd0ddd 0x7640ef458f882e 0xee066803a83b3 0x3362f987c316ad) (w 0x209a0efc80902d1 0x23040b4862300e6 0x1d403187b71096 0x9241f846578ca6)) (q (w 0x197e5bc877a8cb7 0x198e71d82fb1431 0x209a332c1b3017d 0x974784466782de) (w 0x3d437c83f10696 0x210454d87f88cd3 0x7d42ba8f9e8cdb 0x33c0b7466f8c9a))) (q (q (w 0x14546198a668ce3 0x16ac10d848e8a2b 0x301a10dc3c91c92 0x8e2265c53f0996) (w 0x267c1d7453f849e 0x151407a46759c0a 0x19e614188ce8cef 0x15f419382f50d05)) (q (w 0xbf4377848907e2 0x209c76387dc8cf7 0x5ec3fb467d9176 0x259a0bdc90f1082) (w 0x5e233fc7f705ee 0xf4c47746818b6a 0x29840d981668d0b 0xd7455d816903f6)))) (q (q (q (w 0x15ca0b3c19b032e 0x59c1ae8d13048a 0x21320b3c19b032e 0x2c3447745738506) (w 0x7ec4f6876f097e 0x1c142b9835f06ba 0x1a1e0cb88d302ce 0xebc2678fcd11d5)) (q (w 0x1c14343819703f6 0x194c2b9886102ce 0xe1c5db80ca82cf 0x59e0b3884c832f) (w 0x15ce2db8df70036 0x2e622dbc0fd11f9 0x359a344c62b0956 0x3c6a19fc58b067e))) (q (q (w 0x1a361c6862b0956 0x1a341c682af0d11 0x1a363878d10855f 0x9ec17782970695) (w 0x1ab67c181688d2f 0x103a359ca5302d1 0x113c07646b78716 0x1afe37482c881db)) (q (w 0xdb424984990821 0x1266308856286db 0x1c2235fc6bf01e9 0xf9440b444f889e) (w 0x6cc16443e5903a 0x11562ba84548d87 0x1b1625b87c30971 0x5a2367c59f1075))))))) (q (q (q (q (q (q (w 0x161c057406b80d6 0xe4c00584b0815f 0x1bc0b4400b95aa 0x1b46309850c8727) (w 0x5a236cc06102d1 0x94433b426784ce 0x51439085368ddb 0x103438583d08a6f)) (q (w 0x10c02285e887a3 0x1bce07482c8881b 0x5a2383c26102d1 0x14440b44205840a) (w 0x229423588aa8a23 0x170448647099142 0x24bc4ac883f12ce 0x1c36206816c8e17))) (q (q (w 0x1c9412c879b11fd 0x37e384839501be 0x10ba384c88302d1 0xb7c1cc426184c2) (w 0xe2128002885f 0x1512387ccd50cf5 0x1c5e07a8169159a 0x210441c845103ed)) (q (w 0x7de4178a6d1062 0x1c8645685c11149 0xeac4528efb1001 0x63c0c6823c8e47) (w 0x1c9e1d588008e4b 0x1562395caa11925 0x1a544a147338b2a 0x113609a844c8d2b)))) (q (q (q (w 0x183239dc4bb0361 0x1d0616f873d96f2 0x140a3a1c69102d9 0x6243db47458042) (w 0xc9c2648af68e93 0x18342be83650a36 0x1e0442587dd1666 0x1326466861305fa)) (q (w 0x13240c28b791f21 0x1be451188cf0912 0x59446680f50422 0x342264c5cf0aae) (w 0x7821d0c1d30742 0xe8444d874b84e2 0x614599857d0492 0x28cc4678bed1006))) (q (q (w 0xe8646381650422 0x5a43118bab0c29 0x32c34888c10742 0x594108875702e2) (w 0xe8645d88bf0992 0x2d62264c4bb1585 0x345c1ce8f4b011e 0x1a2c5e74759886a)) (q (w 0x404c21c8f9c8d17 0x1ec03a884c8eb7 0x1a4031884c8ebb 0x1d84579826c80d3) (w 0x2d647a784cb05b2 0x13547a589f51492 0x1d7403484350eb2 0x5942f9839d0fae))))) (q (q (q (q (w 0x662034c5830742 0x9245108deb0516 0x1be432a829f019e 0xdec72842d983a6) (w 0xbe46a3843506f7 0xb7c6d98a631aaa 0xbe60b281d301a2 0x624265c34d0fb9)) (q (w 0xbf431187b70872 0x1a445e82f902d2 0xe84460884b119a 0x33c34640698b06) (w 0xd7455d875a85f3 0xfd4204468d86c6 0x28d421a85df161a 0xe742e684bb119a))) (q (q (w 0x1a41d085830be6 0xfd425d84088b9b 0x1a2c5868bcf1586 0x2de408a43f5886a) (w 0x283c36a41159eb6 0x4540c287dd069a 0x3a421a83f506fe 0xe84466889b146a)) (q (w 0x22e42e68069117a 0x456285868280d3 0x5a41ec8beb1441 0x184c0f080cf0dda) (w 0x23241088aa5119e 0x594460884b119a 0x153a204c0690743 0x1edc0c48271030e)))) (q (q (q (w 0x232406583990d22 0x1a4204889b146a 0x1a44644409917e 0x1be03787b68a9f) (w 0x28d434e81690732 0x17362a788cd1136 0x1cfc36f8c8d0cf5 0x233c5a784890a7a)) (q (w 0x5c446088c70792 0x22ec07a86f90aae 0x59410888cd0eae 0x14f645f84090a9e) (w 0x34442a7c0cf03c1 0x3d403d82d905be 0x9442a245df9172 0x212c07a85df02d2))) (q (q (w 0x102429e88c91182 0x152c2a1406980d2 0x173429e44098a92 0x10c11e406980d2) (w 0xdfc107453d838e 0x177e3a48d468b9b 0x2de44668347119d 0x1a2e55d81688cf7)) (q (w 0x195c68b81cd0329 0x7d478541cd972e 0x3940b741f583a6 0x63411b886c8dab) (w 0x141c28c867a831b 0x1164218423780d2 0x3f429a8411096a 0x12d2208c49309aa)))))) (q (q (q (q (q (w 0x124e26184590ce2 0x124c25d85330701 0x1bbc208804f1172 0x32c34882fd0f02) (w 0x22ec24d81e08703 0x14d420d80cb0e2a 0x3e0428644118976 0x15d417e87810822)) (q (w 0x8dc1c088bd0a26 0x1a425988cd185e 0x212c37688c8846f 0xf640b483819182) (w 0x1a417684b3046e 0xc3c17c837a846f 0x74c0fa82df0246 0x12cc5af8b970cae))) (q (q (w 0x1a3461785531586 0x8dc21a806902ca 0x15d436886088247 0x12ec2e78bd508a6) (w 0x2db427442f98f02 0x23321bdc65706ee 0x48c1bd82fd05f2 0x7342a98ac3086a)) (q (w 0x12cc5cb8c2f0d1a 0xe840b28069046e 0x8de1b287f68247 0x48e034812305d9) (w 0x2de40918a350c19 0xdee0c2874a85f3 0xbb409182f9040e 0xd4c135406980d2)))) (q (q (q (w 0x19d411a81b88247 0x3b5450685750b66 0x16f435c42078492 0x9ec5bc86db0ac6) (w 0x2ccc17482f5030a 0x16c217cc84b1182 0x11d425e85bb186a 0x18341b2851b064e)) (q (w 0x12242fc80a105f2 0x1e043c887770eae 0xe5410884d10dde 0x2314463874705fa) (w 0x17a17cc6131096 0xbe4466405f8aea 0x596467816500d2 0xbe62ac85550015))) (q (q (w 0x2de21a9c1831035 0x1ec0b443a1830e 0xf660b282ec80f7 0x351a033c06702d1) (w 0x10d42654411830a 0x14cc2c84453830a 0xf1c0c284bb0fba 0x317a249c2fd1172)) (q (w 0x36d40bc825704b6 0x124c46483810b6a 0x23144608405008e 0x1bbc2448767118e) (w 0x4d47ad88cd05fa 0x9745d5449b917e 0x124c46485b51b6a 0x3d6c24d88bb05f2))))) (q (q (q (q (w 0x231c46288cd1172 0x1a440b682fd0ece 0x59446780690196 0xbe61e4819682cb) (w 0x36d40b4825d00dd 0x114c46485b51b6e 0x1d9c7ad82f91176 0x5b417e88cd117e)) (q (w 0x1a4445e88c5118e 0x233c03481650196 0xf8c02283d080d3 0x1a2022c9f3081e) (w 0x152c2b1406987b2 0x141c080406f8a9a 0x1e3407380ba8203 0x1a44235838700fe))) (q (q (w 0x24ba05dc0cb0e52 0x2a1a0b2c9510f1a 0x13f45a88f1b004e 0xede2c583b70e02) (w 0x1512044c8670111 0x27421e8c6930e4a 0x96c14f43d98966 0xbec04543e385ca)) (q (w 0x114e02685ea8117 0x124e24584d70949 0x1a2425587890969 0x184426449b8c56) (w 0x135c5eb40618352 0x12ae17f86e6894b 0x28b44cc84db0219 0x138225ec0110036)))) (q (q (q (w 0x25c448644cb8b0e 0xdac1ae837c89af 0xe34330436386c6 0x28346648bce86fb) (w 0x107c36544398872 0x45c34d8043042a 0x22ea10ac0e101ca 0x138646288bf0f1a)) (q (w 0xa72263c4c71035 0x243c70e8931084a 0x2bba14ec9610f9e 0x237c2d685350b2a) (w 0x6141f244e9886a 0x36e0cd80da89fb 0x5a20cdc1c902d1 0x1dc0b441c983a2))) (q (q (w 0x20e119808280ef 0x5a20e8c24702d1 0x8cc106424784ca 0x996119826c841b) (w 0x5a2104c20902d1 0x1c40b441d383a6 0x916122816880e3 0x5a2121c24302d1)) (q (w 0x1f40b4407580ea 0x906120816880fb 0x5a2131c26302d1 0x8fc0b4425f84be) (w 0x76e11981da847f 0x2c42136c233150d 0x8cc68945198466 0x15561198d1a8a67)))))))) (q (q (q (q (q (q (q (w 0x5a22c3ccef02d1 0x2f440b445919b52 0x16f66e081688b77 0x5a228fc51f02d1) (w 0x38dc0b446099b1a 0x15062a081688c57 0x5a232bc23318fd 0x27440b446619ad2)) (q (w 0x1a263d881688cf7 0x28fa346ce6702d1 0x3f040b446b98466 0x1b461198ac48d97) (w 0x139236fc23316c1 0x14040b444e58466 0x15462a881688a03 0x5a2373cdc902d1))) (q (q (w 0x15cc0b441d583aa 0x1c064e181688ae7 0x21ba39fc9ad02d1 0x29ec0b447498466) (w 0xc0e18181688eb3 0x5a23aeca2102d1 0x268c0b441218242 0x1d8651e81688ebf)) (q (w 0x5a20afc15f02d1 0x261c0b4459b8b36 0x76611981d88ed3 0x5a22e5c5cb02d1) (w 0x1c7c0b4476b966e 0xf2e1e581688e3f 0x5a2094c12902d1 0x3440b441dd83ba)))) (q (q (q (w 0x246119809081a3 0x5a2292c52502d1 0x9c0b4412f825e 0x9861308168804f) (w 0x5a21f7c3ef02d1 0x8cc38b403b8076 0xf661ec81688e2f 0x5a2119c2330eb5)) (q (w 0xb640b444ab8956 0x7d60fa816885b3 0x5a2030c06102d1 0x143c1ba41698352) (w 0xdd603488268353 0x18323adc32107e1 0x9740ae476d85d2 0x1dd60be8b788ee3))) (q (q (w 0x151c2fc47798c1a 0x5fc3ee454d8a9a 0x6143e9478385ce 0x10dc24386388f0b) (w 0x5fc3fb46399692 0x1e3e0c487d28f17 0x1cce0c5873313f1 0x5f43ee8b790521)) (q (w 0x9442a1479582fe 0x1e0c3b8857c8a87 0x1e5e1928e768ee3 0x1fb2153c2a71299) (w 0x18143e3479985ce 0x12623cec9071296 0x1f740c28eb316f2 0x126646782df05ce))))) (q (q (q (q (w 0x12641cc8bab0e79 0x233c2da82fd0f22 0x209c4648069118e 0x12643b888c88933) (w 0x184475987aa8933 0x6322e8c5d104ba 0xc9c113418d831e 0x1d9c113418f8b6a)) (q (w 0x1dec17e82e1064e 0x1a7634e82510a56 0x1fa421285a70815 0x1284065453f8a7e) (w 0x243c5b184428943 0x30dc2c444439082 0x7f412589b28b13 0x3d44d8870c8b4f))) (q (q (w 0x142c13c83708e1b 0x1d4c76581c3083e 0xc9c5ef819d0d06 0xbf4377834b064a) (w 0x8a0e1c39515b2 0x17e430886b11926 0x1ddc07a89b10572 0xc942154683872a)) (q (w 0xbf4377834b0afa 0x3b7a215c39515b2 0x1c340e146b185ca 0x2de40c387b70d46) (w 0x1bbc24c85cf0696 0x231c460884b05fa 0x70e034862f119e 0x1f740f082bd0d05)))) (q (q (q (w 0x1a40e182df05ce 0x70e4628747104e 0x70a15ec7750765 0x1c1c62741c38f2a) (w 0x1c24229875e8d07 0xd2c1bd8b788d47 0x130a1bdc2fd0dde 0x3acc2658b790202)) (q (w 0xb9c3ee818509ce 0x70c034837b05be 0x233c45c82fd0f22 0x1e0c1a540698932) (w 0x1a4413817d16f2 0x2332034c2fd0dde 0xdd417e86ef057a 0x70e5ef822e8203))) (q (q (w 0xabc26c811d0935 0x9f419f84f509a6 0x4762c585cf0eaa 0x8be2be84e70a2d) (w 0x139408e8249004e 0x1a408082b90966 0x8bc04442af8932 0x17746b384310492)) (q (w 0x173c3aa82af08be 0x126403481010b16 0x4066628b5080d3 0x3bc26980270239) (w 0x1a444d40278966 0x8be16f8200823b 0xabe08184651691 0x19ba15ec0751099)))))) (q (q (q (q (q (w 0x231c46287b7085e 0x3af422d839515b2 0x3dc15e801b055e 0x1ec1ba83930b06) (w 0x213207bc07d023a 0xaf603a807b0c5a 0x209c0f084110c29 0xbb415e80f51362)) (q (w 0x3de03e811d01ee 0xc0432284af0315 0xe4c03a841503ea 0x2984259868b0cf6) (w 0x9408e807b03a6 0x89a012c0f706ea 0x1d9c19383250692 0xbf42da847f05b2))) (q (q (w 0x232441388cf01ea 0x155c42588c1118e 0x18bc01281d314c2 0x47403d80f706ea) (w 0x351c0f0402580fa 0x13a20fac82701ef 0xdd4113c58307a6 0xaf603e8025080a)) (q (w 0x62057c461015d 0x2bc26686830e12 0xbb4105801b0516 0xdd43018075109a) (w 0x1f408e8025057a 0xa2e03e8374815f 0x9414584b31a9d 0xaf608e80af03a6)))) (q (q (q (w 0x2df435984150459 0x344145858b1a9e 0x47405781d3057a 0x93c3db4025804a) (w 0x1cc03c8a28815f 0x1eda068c1090c5a 0x5fc0c08b330dee 0x1392145c375004a)) (q (w 0xe843db42bd8966 0x9445f9863307e2 0x212c46088c9104e 0xa6c0c742d9804a) (w 0x369c12483d0831f 0x230407a86230f6e 0x16b21bdc0251096 0xf4621a88df17ae))) (q (q (w 0x12cc7b2808f04c9 0x200a208cabf16a2 0x1edc0c3820706a2 0x231c46288cf0c46) (w 0x9416c884b1182 0xa2c012811d0822 0x14da208c2d9086a 0x3dbc7ad882109ba)) (q (w 0x35540c38269087e 0x188c2cb85950f6e 0x47433c820b06f6 0x13a445f88c11096) (w 0x9411984110516 0x13c4663420b85b2 0x2afc2fd85d316be 0xa2c08e84110416))))) (q (q (q (q (w 0x2c0dd420b85b2 0x209a005c4d31702 0x4245ab41bb8416 0x12cc4ee8b8a8417) (w 0x47a068c0d10416 0x82e301862d00e6 0x6ec464817d0cbd 0x10141134269804a)) (q (w 0x3532113c2690516 0x327456186df0c8a 0xea457c83351042 0x180c17684330416) (w 0xf4c21a8227023a 0x94202806904d2 0x992105c28b0376 0x12cc15e8b910302))) (q (q (w 0x2d4455f81bb004a 0x9a4145820b086a 0x7b42788d4e844f 0x60413682651c6a) (w 0x10d455f8b51044e 0xa2c012820b04d2 0x27f409740258376 0x9445d412f8212)) (q (w 0x74c097872c8377 0x940b481090c6e 0x2c63b980b0825f 0x5a601289fd025d) (w 0x22ec46282c50f6d 0x29fc0c08025119a 0x135c37d41ed875e 0x3dfc3cd420b91fe)))) (q (q (q (w 0x7ac105838702ca 0x7b60f6837482cb 0x7b60f6833906e9 0x2d2451d84590b7d) (w 0x26c4333420b89a6 0x12ac10580cf01ea 0x1992105c1ed023a 0x2d2425b871306fe)) (q (w 0x89e0f6811d09a6 0x16fa134c565104d 0x61c5a68643160a 0x40c01284d304d2) (w 0x3d44d88227019e 0x82e10581ed023a 0xc3db818901ed 0x9442588271176))) (q (q (w 0xb6a001c4eb117a 0x82c00140f78e82 0x13847bb85de8007 0xebc4f088bd1176) (w 0x82c01280cb0e52 0xe46488c50006 0xc03481691135 0x8841778ec482d3)) (q (w 0x1fa42be83f1038a 0x1edc12e84250d7a 0x15ec31281810fba 0x2fc3a3855f0aea) (w 0x230444d88bb070e 0x29fc01280691096 0xc1d7899f13c2 0x23140f68169117a))))))) (q (q (q (q (w 0x21843c68858817f 0x7160c0800282d3 0x4245048a3b0b7d 0x82e25584d3025e) (w 0x3ae425d8b030af9 0x22fc3db846b04ba 0xbf43b380251176 0x77e08281de8443)) (q (w 0x71410582211179 0x2fc00181ed023a 0xbb4001c8c9118a 0x1bf40238058817f) (w 0x231c12e825480b3 0x9445d88bf0f6e 0x105c02c8635119e 0x2fc0018025008e))) (q (q (w 0x16617c88c68007 0x22f401288bb117e 0x232405f83750006 0x4644644003918a) (w 0x5f45bc83f10302 0xe0441340038006 0x8ea05fc1810006 0x1edc75c84ed0aba)) (q (w 0x29fc01288bb118a 0xebc4fb89e1159a 0xe4648003017e 0x233c463825d09ed) (w 0xe8401288bb0f6e 0x47417e86ef088a 0xe45c88c90006 0x2fe07c81c905b5)))) (q (q (q (w 0xb6a023c047078d 0x231207cc1b30a9e 0x3e401288bb1c22 0x15d445e83af133e) (w 0x4741808625036e 0x165431e40f986ea 0x2e042c783090233 0x6de2698003004a)) (q (w 0x134c0db841b0081 0xebc4f080f51362 0xabc030818a8083 0x47407c861506ea) (w 0x6ec02080f51362 0xbb4023404186ea 0x134c00180250082 0x3e40fa404186ea))) (q (q (w 0x4642c740418082 0x9422c84310986 0x6da023c4d30006 0x6ec10786150836) (w 0x12dc1bf80b90d22 0x134c0208343019e 0x11c231406186ea 0xd0c0678b4900c2)) (w 0x23c04106ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1966266),(2,9187320822454533054599),(3,65894464010804413272228039),(4,1805962143481282566),(5,9187446936990343479326),(7,98967590600871),(10,98967590600843),(12,98967590600851),(14,657604719695413264),(17,14362787926),(18,1695930),(19,75264524642098969964339246),(23,963884132261617799),(25,8892393607397393727544),(26,517963990765641781),(27,58829979639878),(28,544997684231667760),(29,8523238029752802369582),(32,8486376074499288580127),(34,454634856566628982002629350540937854599174),(35,8486470654491389837343),(36,8707709978488713052299),(38,1941675),(39,14429650968),(40,995405479415799838),(41,1044962120163614886),(42,157236269932555),(43,9150566911256583331915),(44,837726161647362127),(45,9150670554525783654568),(47,1693481567559557236),(50,968374535870103697),(51,9731891246),(52,1523767),(53,10671497262),(54,98967590600810),(55,208915598712892),(56,10671448110),(58,13892673582),(59,10671415342),(61,13892640814),(62,13892837422),(63,1288079527045750803),(65,927820697337643055),(66,69521204589668203077492895),(68,9187564043225643221106),(69,1121514516997644435),(70,7969822186296669536401),(72,1360166259886776358),(73,1121499123834839191),(78,1121498023584948377),(79,2028471242300489109506482273075206),(87,102264245461039),(88,55313890630922803205242927),(92,3506223),(93,2454456319384417372527687511588895),(94,8486475169637500330190),(95,828762947018874926),(97,64987621918987124745617555),(99,66498779238556251163148428),(101,428),(102,69823509831548701609443443),(104,75264155635160451558662291),(105,4612167953620597448730),(108,16107331696),(109,74962256293700565766062214),(110,119309226369078),(111,569518312129322200471960215577),(118,212942008510136900825406062598),(119,75264524642109967228846195),(121,9731801112),(122,432),(123,837770147146203286),(124,1035930179481051167),(125,7932973744041330139274),(128,9187564043225106137255),(135,1080950778967228438),(136,9150670554527729844392),(137,69521167655619618109808774),(138,2028377149487147582856308617043978),(139,56628540203050),(141,74962256185607575356956703),(142,1523894),(143,7932816104309470052406),(144,1080966727187955758),(145,69521278336062067315662890),(148,136351992184878),(151,64986625817327890875703342),(152,113647919167146770964578360),(153,4612231017211802509372),(155,10276976397484404739489798),(156,27202085446041802861789190),(159,86322065752154),(161,287),(162,2080587798),(166,13872514559911175979064),(173,1049465171377447046),(174,12483551248),(175,1040432681274720302),(176,136351656902704),(178,56829527426905171605481103130450649110),(179,94018043199622),(180,56828918895174176700687689473816453142),(181,30789547057178),(182,19193389082),(183,19193389078),(184,199017712181283),(187,10403110942),(188,486447589735653418),(189,7600770210680665727023),(198,166042362306595),(199,61147023404446352143336129904047947810),(202,873790146729820294),(203,56630687948874),(204,873796743799586950),(205,100616656707630),(206,14905419600110310195234),(207,15906488491),(208,873793445264703622),(209,873797843311214726),(212,4612194984015260254237),(214,8043748803868984664179),(215,19194405015),(216,66527433523256),(220,517973337956999210),(221,1523790),(222,12323460989013405073487),(225,2535578530763325079249585648762914),(227,10847144912192706764806),(228,100616522227758),(229,118210050646062),(230,69823804997472681343860919),(232,96768433111086),(233,127005875298350),(234,1040455773166034990),(235,8597025012095827361942),(236,1085467576962695215),(237,1035920284480225327),(238,9150517408498549981230),(239,6863013041571997048878),(240,253974),(241,1612345298024603689),(242,321),(245,846825948315481241548315213846),(247,2028456387322359838346022978994186),(248,132506721951920),(249,136349173612572),(251,65894353087092807665573918),(252,72544072590571531473723507),(256,1080950781651648542),(257,1342130966025822218),(258,102815948431406),(259,596749666196792103724871196719),(260,102815813951534),(262,94569476735023),(264,3408030),(266,262474420197709230964178378775),(267,684626315781218328),(268,108203325485551235583762470),(269,7342497225312352008637223834566662),(273,1121514516997619865),(278,1121528813870252205),(279,1080965625998868510),(280,72845344643625127272333452),(281,1085481322737287215),(283,5608355197190440157208),(284,166029477404714),(285,166029477404710),(286,166029410254886),(287,97318256042030),(288,11879669806),(289,11879637038),(290,11476983854),(291,132503030800430),(300,517963990832963606),(303,97318390079534),(304,8892366574258851520558),(305,97318121644078),(306,797231703320035375),(307,132503030603822),(309,8486430078658799058986),(310,833263249386504239),(311,6715317487937110900759),(312,83566574952471),(317,1378131176279400466),(318,9187564043226314358960),(320,416),(321,1532018),(324,102816619585650),(326,896306371617738378730550288463),(327,819754100241612915),(328,4026982425),(330,168229104672791),(332,9150666037732418633775),(334,594280740135318609962887635031),(335,21475295280),(336,968376736571383955),(338,69823362131476081516896302),(339,1080990362124550243),(344,1441251944639176764),(353,1396146674501828646),(355,1396146674501730326),(356,1396146124410372118),(358,702640715096104976),(361,9150666024536669028382),(377,104576695600647841765367834),(382,413),(385,6973711529760827613230),(386,14315231909132372639788),(389,136351858475160),(390,113652235457531251960594505),(405,307039355139001662269479469084),(408,614091105752664574044606685318),(409,12685099164),(410,4665501444231601647912746288169094),(412,16107430000),(413,118211594100886),(414,32988570312726),(415,9187564043223495475315),(416,1441283832623333423),(418,544983387694620703),(419,563016481593065532),(421,21475328056),(422,15201202598604196995097),(423,21475328048),(424,8389001245),(425,1116976829959176220),(426,819698566112337951),(427,9150666050928169631791),(428,264949393471234821048244518918),(429,175930249510941),(432,116561924391106),(433,136355549864131),(434,563016481593032760),(436,569518312498405754068088193139),(438,14430003320),(440,30790016974870),(442,16644522142),(444,119311441690818),(446,1121528813870309583),(449,856720401243422337857432567834),(450,4612231017210325631005),(454,136905372786883),(455,59485062437019639940397353020015870024),(456,12027736550504451858438),(457,13892722734),(458,420),(459,824256599485046919),(460,7583760401),(461,98967590625448),(465,7600900817820719300686),(466,963883583378350214),(467,1035941177416278150),(468,8486466158589753508040),(469,12215099446),(471,424),(473,175929981108279),(475,75264524642109967228846224),(476,481935743771099215),(478,136903225057395),(479,1666451723256750181),(480,9187460449436949430387),(481,1117012019029393465),(482,569518312498405754068289568883),(485,9150620991289979502638),(488,75264524637602518840918131),(490,132506722099249),(491,136905573982392),(492,1044962119424827438),(493,1085497268072366281),(494,113263389532298),(495,119860459298954),(496,66497856869814173953056908),(497,175929444196393),(498,1117024659453141020),(500,253978),(501,1630361895557537869),(503,9187564043226314006574),(504,491568),(505,121509928083591),(506,8892312542059512668216),(508,614091105863399083881348481192),(509,522480784801194034),(510,6936818046012461760659),(513,1116971880478548015),(515,9187514494833246453960),(516,202317723639856),(517,183623811194954),(518,58830448975883),(519,183623744045126),(521,113260167282749),(527,1823976541990764550),(529,72543592668925858406916175),(531,1841990940500246534),(532,1837523629186318408),(533,170161124152290926953622041072106723393570),(536,132505379938498),(539,9187577558973267239112),(540,8892312542059513118865),(542,1751918947952836614),(544,66523607801873),(545,8043708244530343575578),(548,856720401538786439463030382670),(549,1950159247186976791),(550,16617195862012035563948715911994892294),(551,1472695771055865862),(553,132505111232683),(554,128100688592944),(555,12470404365078758055954),(557,136903761952962),(559,1121528813869965426),(563,563013731270230072),(564,981902380739747955),(566,8486213906426910621726),(567,981901281160478835),(568,9150666024536668233758),(569,103372345032980684209872918),(572,37783212025546253090938909),(573,14942272545964605792262),(576,1121528813870080169),(577,7018223798290547864202894191026202),(580,175930250043445),(581,75264524642107217510154355),(582,1117024664419123305),(583,1697298636805591089158),(584,4612231017210795745367),(585,75264524642107218516787315),(586,616564264862611900152912478359),(589,5050916748231600545349192463335539),(590,968387733029568659),(591,255045873156951779398740230154),(592,48384350765078),(593,563013732679770189),(594,1121528812796452979),(595,136355885252723),(597,9187316318854703898670),(598,126458401448087),(599,972891882144678045),(601,1859699),(606,1121514517802959006),(607,4612203994514123972650),(608,58829979648079),(610,517972787932479526),(611,931005868699490840600908587036),(612,132505916792921),(615,3481963),(616,63779392733266),(623,12765709898993713274909),(626,9187564043226314096687),(633,355825057190371354),(636,1693419988130136120),(637,132506654736553),(638,1117024659251814428),(639,121510196109427),(640,58639802126312938828513326),(641,50033081270342),(645,14351814606019314769930),(646,1693419988130267224),(648,1121523314097201198),(649,8560329705974331457736),(650,886430053425704782943010357286),(652,8486326530504804843567),(653,1693419988130267192),(654,136355885195379),(655,810744701494034478),(656,1441288232415461424),(657,842273747646120104),(658,7158178967747667476526),(659,13356005721448724906026),(660,118203473354823),(661,7583760431),(662,8855473083357954695207),(663,1711436585663037532),(664,6789226072426199376019),(665,8523413684433464639535),(669,856720401243530424248489656346),(670,6126015639875505131857889691000838),(671,911224825362320089969479507985),(672,74962293209700666021568558),(673,1657386792527921199),(674,15975330754186642210847),(678,203417369485362),(679,1237023),(680,8892375595202806685742),(681,121510733349058),(682,69823804979453883109654575),(684,121509458231453),(689,1711436585663037500),(691,981871585487577118),(696,517964540790104090),(697,64986515114352048893673518),(700,1711436585662906428),(702,458800),(706,13282160193960348811304),(707,1040428282355720238),(708,2434166482744992814041768730624034),(710,9187564034978970435768),(711,9187514494833112236232),(712,8892141388778313203742),(713,1117005965138223182),(717,72844680538322124657705006),(718,916150590515426508145647042576),(719,931005871429635979609993838622),(720,1657386792259289136),(721,9150666051479267508390),(722,1032479775976032704315389599826),(723,11142315362309238022189),(727,1121523864255873208),(728,563016481593196636),(731,74961333740304307300278302),(732,30789547057174),(733,7158129427602614665262),(734,7637825846010816282670),(735,1121523865061326963),(736,37783175096029308653264927),(737,277331515939561726010775109666),(738,75264524642109967228846280),(740,6107160605),(741,1085466478256726062),(742,109406776320047),(744,5050775596769664656614691917144088),(745,9187564043223227007144),(747,8892321552007949729968),(748,252231819058208790),(749,8043753311868605218931),(750,1121528813870293106),(755,15053052125886106181711),(756,58830449360938),(759,30239791308823),(760,4612167953620597465117),(761,127008090284239),(762,136904701567183),(765,9187564043223428407410),(767,1441265690883268664),(768,63779392602162),(769,136903090692231),(770,508963388580814865),(771,1035947775424593999),(772,87420972679184),(773,7583793169),(774,491576),(775,828762947421626482),(782,1441288232415084592),(783,981902930294153331),(784,9187519000082476769395),(785,450385803542257681),(786,136904768413849),(788,9187460451637516640371),(789,58639691477374792870477870),(792,284758551601791844287769075746),(795,6863013045421294633075),(796,616566683599771424287074992243),(797,134704403030131),(798,1121523865396904051),(800,963870386419859479),(801,72543592907666668718784627),(807,134705007009907),(808,16322417255883433553510406),(810,29058392086),(811,9187564044321865908271),(813,1450044),(814,75264487744095128156168307),(816,873797844183695406),(817,9187523502031762809013),(820,1116992772810612796),(821,79172421369905),(822,11806627861684728225822),(824,19194372127),(825,107212048482320),(826,517972787999858726),(827,450386354170511391),(829,1044962122311065646),(830,86445796998760756637524015),(831,136349643407417),(832,4612194984015260409898),(833,75264524556531677361709102),(834,13087146062),(835,770195809891303502),(836,66195846802871445372493870),(837,1040455772025577518),(838,74962256293718160435380270),(839,75264487744095128089059443),(840,3514655),(841,3547439),(842,206724829847640),(843,11807294338350325112850),(844,3514641),(845,56628540211247),(846,37783101313562658608635938),(847,111833681639768119432634418),(848,43433863667734),(849,75264524637596469849096238),(850,100617461899411),(851,252227419736555537),(852,74962256293718162583183475),(854,1040432681274703918),(855,1080977165501472815),(856,3991996744684384869592982976155753736374108194),(858,14499591230488700059682),(859,1504258905692782599),(860,8486470650642897723439),(861,36574286205931623916429337),(863,30239925518358),(864,3186983),(865,1396207697397170198),(866,8043748798918967836787),(867,3186987),(868,940900322070005173692329197628),(869,1085468126920122414),(870,131949717233711),(871,931005871798895143896989761566),(872,8486344547652093501487),(874,157233854013447),(875,3186995),(876,9731924014),(880,111834788980404120722473010),(881,3449143),(882,9150670554527931400392),(883,1121523315976249390),(884,3547447),(885,981902930159935603),(886,508961736628650015),(888,1121496924475826326),(889,11437373169107428753439),(891,3758481425),(892,3547457),(895,3318099),(896,8597218666330316947502),(897,711649014735487006),(898,1035908187906162790),(899,132503030833198),(900,1121528812326428718),(901,74961444524351538907209815),(903,117270416733627991317667874),(904,119861196939379),(906,3514703),(907,8855085728705661911071),(908,1121515068766945464),(909,3187027),(910,12323352882822884491318),(911,8523238035799512604718),(912,539796867865422245702060654623),(913,856720400357830003531671060511),(914,20267261987),(915,12214255644),(916,3514711),(917,391843957598109727),(918,569518312461471699435135221875),(919,8120623152),(920,9187564043226314301616),(921,41377109976754773113256885620701331600),(922,3514715),(923,1080992018237939880),(924,1080944184179867760),(925,119305132638264),(927,4665464295148688577252307927875630),(929,28789956634),(930,409871001766256647),(932,1035928531555762223),(933,10200997919),(939,3416427),(940,58639802162356029163126830),(941,1548336),(942,1040432131183132718),(944,1085494515199189038),(945,307042983687456028022492430370),(946,9187564043225643245683),(948,932351787507269678),(949,1040455770146414638),(950,8120664119),(951,80273610948714),(953,1950159254032089135),(955,3449203),(956,12483551288),(957,7583793199),(958,296761785104262134830914751935056557793395),(959,1288077325875011610),(962,86871954931736),(963,9150666051479267647654),(964,134704335847539),(965,10671325208),(966,103367400792108542871592982),(967,86871149625368),(969,85769021268059),(971,37782621486516772542939146),(972,1035911484024496183),(974,8486430094602053435479),(976,30238650351638),(977,1121523862913581171),(978,118761685672083),(979,916145150349553544317935140914),(980,13577884589029197217822),(982,8523413693780991590577),(985,1035927977571672118),(1036,950359589014364275),(1040,596756620213925433949422108848),(1058,1859771),(1060,819735405792378934),(1065,544750442628953973734476218508),(1068,927821796849270862),(1073,1035890044017926246),(1085,98967590600828),(1086,1121499123901980838),(1094,1121528813870399686),(1150,1116979579207491614),(1211,3383583),(1214,1085481872090595501),(1220,113259429085208),(1224,136351656960057),(1231,3481959),(1240,3547423),(1248,1396182408629731366),(1250,74960558977053760920043654),(1251,132506722082992),(1252,827016490278295077665666449487),(1255,15053083657681976754216),(1258,1080949679992332315),(1259,963850593868234838),(1260,819742548590772270),(1263,891425033308082321392344514600),(1266,927840490828922958),(1275,3481903),(1284,972895731307700371),(1290,7896026205551691227270),(1299,136905372541104),(1300,7932924192900087103622),(1301,842260551895662682),(1303,157785287942214),(1305,3416411),(1318,9150670557827942711496),(1322,1085489020191244460),(1326,10469851197),(1334,711631969956159518),(1335,972895730300936330),(1340,842274297670262931),(1343,3481969),(1350,15975272211790069809183),(1357,1441220607818981405),(1361,1116979576859156510),(1367,136346555850807),(1368,13651153631026661179442),(1371,13208332681418425950255),(1372,1504261105521393743),(1375,1121528813870244013),(1377,132505916866767),(1382,131951059410991),(1387,13577366650333239574576),(1388,3449191),(1395,8486475169637500305608),(1399,132506722214096),(1400,12765664862997775466522),(1401,136351858401432),(1402,1116958686003912803),(1406,8560329705974532849870),(1423,819742001720664094),(1430,11806627861685533605918),(1432,8043600154838469697559),(1433,136351925338169),(1438,136905573990569),(1444,136903627784342),(1447,13356005721448725102666),(1449,9187518998981891260583),(1450,113260302065808),(1451,1040449725517127830),(1455,1085494518957400233),(1457,119855089573963),(1458,1116992773749678110),(1461,1080950781651591198),(1464,113813011087441),(1466,963872585443115055),(1468,12483526717),(1472,136903963369680),(1473,74962293209726507498004688),(1474,15906570445),(1475,9150553435097082044446),(1477,116010826260627),(1479,75263565195218960180805776),(1487,1080950781651681310),(1488,7261716725888061932480330596040783),(1492,981868287690743863),(1494,487322567697236210098364656279447784841295),(1501,15975961310915394396191),(1504,74961518347386323484606623),(1507,10551947485560401289245),(1515,1121528812863561843),(1519,15089999657227509891106),(1526,104576695564619044209549341),(1528,126454307012669),(1535,118761685925911),(1557,1666430276203339874),(1559,16175128777),(1565,114852565094406983399596124),(1566,127008761258150),(1576,1121523315976560841),(1583,30225064158939170161885194),(1586,842273746773524627),(1587,1044962122311327951),(1593,8486479672687237652682),(1595,136351656902713),(1600,13651153627726985224245),(1606,15089945614031377539106),(1607,13208413748962376736809),(1609,157236001693727),(1614,132506722107595),(1632,1040449725315375251),(1638,12618090910408166268998),(1639,100066027610166),(1642,14315123789751940145186),(1647,14905419600110645796898),(1648,819754099772031030),(1675,1040455773166624934),(1680,968382784086392978),(1687,12214550582),(1696,15503999111),(1701,824246153117778006),(1703,1121528813870399654),(1709,56826413423925238221193362),(1710,810742502202261534),(1715,132506721845420),(1717,1035926881885814886),(1719,8523413693231168536710),(1721,127008760971335),(1723,7932924197847889428614),(1732,56826413423925238221193367),(1745,1080950780377014302),(1749,9187577558973266985127),(1750,113809252556830),(1763,131957033476281),(1773,1080981022584717456),(1776,8080547694432385982598),(1783,136905372336297),(1794,13208386729564038815782),(1803,103916131229846),(1806,1035941172315086919),(1807,1040455772763971750),(1831,8043492070650799120522),(1834,968375087236792473),(1854,9150404784419448447030),(1857,9150548930945954291766),(1879,1040455773099507878),(1881,136905573728409),(1882,132506990280849),(1893,891425031574052344718489354278),(1902,1010267275345448851108805279782),(1903,487304290122605574901487157182466651111458),(1906,702628070175957020),(1908,1116992773615460380),(1911,6973711533059362496566),(1916,1121528813870096557),(1919,819738704729284624),(1922,7158160953350030549130),(1927,8855419025868774957083),(1933,1121528813870317752),(1934,8043744286519219970071),(1941,6973711525362110013470),(1943,1117005969499996217),(1945,810742502202245148),(1946,1080962878159519856),(1947,127008760193063),(1949,108203104088588605979025455),(1952,981883686357368922),(1953,131955220652110),(1957,72846304009446391815987376),(1970,1040455771018895529),(1981,7158178974346951868550),(1987,9150670554526656102568),(2010,104579684166843116713918490),(2011,968376736504135827),(2012,9150427321111833264248),(2015,74962293182698311858643142),(2022,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2578003 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18605c86910cf9 0x22f4012804101f2 0x940304041808e 0x1864e385ae808f) (w 0x472020c041104d 0x2e6001858b07b2 0x1a9c0b78a2f0f79 0x2d2425880cf06fe)) (q (w 0x1d9420d844705be 0x124c2698b811e36 0xdd402080b9004a 0x4743128b750006) (w 0x1041ba858b0172 0x17ec1d540f98006 0x1544384818b0ba6 0x139c22f858b00d2))) (q (q (w 0xc2ee84310112 0x139c45e804706ea 0x1774218808909a6 0xc020837501f2) (w 0x11e0be8041904e 0x5f45bc8b330c19 0x18da034c04102fe 0x52431b4089832a)) (q (w 0x10408e81df1bc2 0x64218868281f3 0x4bc269808b1412 0x10408e84ab0006) (w 0xfdc118411980d2 0x2e2c2a9850507ba 0xb7c1228a270a62 0xfc430680f70492)))) (q (q (q (w 0x9407c80710112 0x2de419981df0956 0x104034811d0006 0xe0208175008e) (w 0x22f445f80591189 0x2e408c80030376 0x3874262400380d2 0xfc2012c95312b6)) (q (w 0x11c0c08b79015e 0x18aa001c0030082 0xb7c3bc40478c1e 0xc08e8071008e) (w 0x93c0ae40038082 0x5f45bc800307e2 0x60404140038082 0xe45c80028083))) (q (q (w 0x2abc0a640478ca6 0x22b44ac895b091a 0xac202cc2fd0f02 0x12fc42040698266) (w 0x22613f80028107 0xa057c2850005 0xc6c00140b9865a 0x3e60a9800281ef)) (q (w 0xa08cc1510005 0x52c001411d829e 0x52618b8002825f 0xa0a5c3150005) (w 0x4ec00141418282 0x53618e80028277 0xa0a3c1470005 0xc7c001413d827a))))) (q (q (q (q (w 0x5461418002829f 0xa0a9c3130005 0x814001415d8512 0x6de104800282eb) (w 0xa0ddc3190005 0xc4400141c5850e 0x7b6197800283bf 0xa0faca2b0005)) (q (w 0x3484001420598ca 0x82e6c480028413 0xa107cd5b0005 0x148c001405380a6) (w 0x89e1fe80028443 0xa118c8450005 0x3cac00142558d12 0x9fe35c800284d3))) (q (q (w 0xa141c2a10005 0x29e400142858da2 0xa267dc8002850f 0xa145c3a30005) (w 0x3edc00142a18a02 0xac63ac8002855f 0xa15ec4810005 0x3bbc00142c58606)) (q (w 0x486090800285b3 0xa176c87d0005 0x166c00140938126 0x75e0eb800285df) (w 0xa017c02f0005 0xf2c00142f98e3e 0x4a609480028607 0xa0eec1dd0005)))) (q (q (q (w 0x98400143098a4a 0x72e0e5800284c3 0xa01dc03b0005 0x3dec00142a5854a) (w 0xe00280028623 0x16457860b0f69 0x26404d87b30bf9 0x149c4b3431381c2)) (q (w 0x5b4100431592b2 0x80607a89b100ce 0xc5e17f819b05d9 0x1ecc45a8e7d0bed) (w 0xc6e57a89508633 0x338418ec2e902d5 0xc7e12382490b22 0x1a603483b3115d))) (q (q (w 0x86610c89c11155 0xcb645584bf1169 0x2562197c24903a1 0xcce18a890d00ae) (w 0x22ac4528fcd1141 0x24ac7e689088687 0x1cbc4124375929a 0x23fc5d0892a86f7)) (q (w 0x78407480048703 0x9ae7a1826a8743 0xe8e13087011acd 0xf1e0a0813d0345) (w 0x9141cd82fb05d9 0xc221e5c31702ea 0x86a001c1750006 0x86e1e485390d6e)))))) (q (q (q (q (q (w 0x5a438243d380aa 0xf66038831082d3 0x53a143c2870c55 0x2c7c36743dd8eb6) (w 0x5bc2e48b3087ef 0x20e21fec0cb0d22 0x24a2041c8370106 0x10464938931097e)) (q (w 0x5bc2e484fd04e1 0x32c3488059065a 0x20c0fd80d90822 0x11c0fd830901b2) (w 0x8c32081ea865b 0x105639188b483d7 0x114a20bc07b0659 0x105e20b84350482))) (q (q (w 0x129a217cfcd10c5 0xc8405782b70186 0xe6c07d80c105be 0x91c290829f07e2) (w 0x1bbc0db81750492 0x1cec5c240c385fa 0x3ad40c486e518ee 0x16640948b55088e)) (q (w 0x10ce6b3805b0aea 0x8c5b28c930685 0x924061829f0c3a 0x7ec184832d0866) (w 0x1a4417e86ef02ea 0x105c1d784cf0196 0x1044495432d808e 0x48c21783748687)))) (q (q (q (w 0x7ec135834300b2 0x9ba1bac3af099e 0x32c348816f07fa 0x20b47e6883084df) (w 0x24c21fec8371072 0x3ba45f883511f9a 0xfc430e81851e5e 0xbf43778521053e)) (q (w 0x1c72208c3af099e 0x8c78e841b01d2 0x5bc0cf82090bd6 0x10441248029005a) (w 0xcb4006837507fa 0xebc3488715099e 0x11c0fd84170196 0x3ba41a888b48053))) (q (q (w 0x148414f872f030a 0x8640d981d10492 0xc840a782750dc2 0x1bbc181805900d2) (w 0x267c07a86e905fa 0xa41ca8777075e 0x2b0c39780dc80d3 0x67e21a83f915de)) (q (w 0x22941d585c91001 0xe8c124837b0e5e 0x11c014830300d2 0x22d4194834e8053) (w 0x20fa034c3ab1002 0x368c0bc421986f6 0x20e4420882d1062 0x3c74096872682f3))))) (q (q (q (q (w 0x8c0f0816d1926 0x2282196c0cb0d22 0x22b440088b517da 0x5421bac8a50756) (w 0x20c41d40298052 0xdee0a680288107 0x22b445a8133115d 0xfdc41f41339166)) (q (w 0x1244284838e87ef 0x15dc61d84a3061a 0x2a8c41d883114da 0x20cc41b88391082) (w 0x1e44348899f02da 0xbf406583af0f02 0x67a1c7c1dd080a 0xe3c1d18249048e))) (q (q (w 0xdec014812703ba 0x190c25a419f808e 0xe3e093816c86f7 0xfdc06586910052) (w 0xe3a1d1c2fd0f02 0x13021fbc0cb0d22 0x16cc0fb8b830836 0x3ed453685ab0a0e)) (q (w 0x20e441688310ace 0x133c1d183f7106e 0x67c06583af0e6a 0x5440148127008e) (w 0x67e0f280688053 0x20fc58f8b2d1081 0xe8e2e0895283cb 0x7de41b81f71059)))) (q (q (q (w 0x32c39a874b06e9 0x18a406786388823 0x105e19681e109a6 0xf8c3cb83cf169d) (w 0x20ec4208b9f14da 0x209441c88310106 0xe4c20b8833106e 0x1be410887570052)) (q (w 0x10da108c04701ea 0x187c05e83c5090e 0xeec2ed40bd89a6 0x163c5c083730c7a) (w 0x252a05ec4d3017a 0xd0c135878d0746 0x84405e832c8747 0x2f40fb80470052))) (q (q (w 0x84602380290422 0x2a40a782ab0249 0x121423787a50032 0xeee120854f096a) (w 0xeec27f8e4f1691 0x1ccc257803d0d46 0x18a45c0800b00f6 0x1d4130804709a6)) (q (w 0xa421a87090726 0xfcc1ef400b8422 0x2f5c56183350752 0x9644184335886a) (w 0x12ec273832d0c82 0xa403a8047066a 0x2e00580230422 0x2cf42f287110e7d))))))) (q (q (q (q (q (q (w 0xda422384870c8e 0x134c5eb858f080e 0x96419681f684b3 0x2c01480470422) (w 0xd6c1f2400b82a2 0x5f44c88059053a 0x1be403e80230302 0x2c02381cb01ea)) (q (w 0x1dbc5d688588053 0x18340de841280b3 0x14d2108c0cb0e2a 0x58420d824914aa) (w 0x5fc0be89910422 0x5860e5807d04c2 0x4a40bf8991046d 0xa40b084bb01be))) (q (q (w 0x72c023802300fa 0x181439c40298016 0x54206fc8590e0a 0x1f400540298052) (w 0x846148821682c3 0x1c403b80df0c11 0x58400581cb0046 0xd3c16f85d081bf)) (q (w 0x3d437c82910696 0x104c14689c8846f 0x8dc002425997e2 0x1e7414e817d04b2) (w 0x1c540c080df01b2 0x11c1d784cf0196 0x72c01181610052 0x83a06fc1510016)))) (q (q (q (w 0x1dc3308309066e 0x37c130800b02fa 0x104c14887e2846f 0x90405783dc84b3) (w 0x1c2435180190492 0x9644ec426184c2 0x8dc130841b037a 0x1c5406f817d02fe)) (q (w 0x72c0b080470196 0x21ea014c0290016 0x1b479a89e5051a 0x1e4a06fcf411ad6) (w 0x6f62b88af10792 0x24c44068ba906b5 0x1cd412c81bd046f 0x6f607a86f90196))) (q (q (w 0x49c011853b02fe 0x58406587350276 0x2c0e58029023a 0xc4416a400b82a2) (w 0x92428f80750336 0x7b430683f105be 0xa603d83210172 0x81208ec2450ae5)) (q (w 0x20c122816f019e 0x32c34881fb0612 0x4ee005807b02a2 0x53c0b0c0750621) (w 0x2c03d80290276 0xd0c2e480828053 0xa41f2804703f6 0x3954027402982a2))))) (q (q (q (q (w 0xc8430682df05ee 0x7143b4413b829e 0x3c40b788fc84b3 0xb5c03a8195019e) (w 0xc8430682df0b7a 0x32c348807b029e 0x2c03d802902c2 0x3c61e5800a8053)) (q (w 0x58616281ed04e5 0x5bc06786f10315 0xc845cf80cb0d22 0xe4c078814f02c2) (w 0x9640058029062e 0xc4408e40298016 0x3c6005807b036e 0x3c40ad82410bd9))) (q (q (w 0x3c621a8fbf00f6 0x2b0c12184ad05b9 0x17b4383822115de 0x3efc07886cb07f2) (w 0x3c621a800b008e 0x1d42578311171d 0x10d403d84d30c52 0x2c0a883d10726)) (q (w 0x90c32282ec823b 0x138c6398821193a 0x5441e88435066a 0x3c408e80750016) (w 0x1f12014c02901e3 0x2fc208ec7cd0a2a 0x4740c38a5d0436 0x6cc16f860d0732)))) (q (q (q (w 0x25415782830206 0x133c02a87110612 0xebc3488715133e 0xd0c041826b0196) (w 0x7ec02381210052 0x1efa081c1510016 0x1094303411d8b3a 0xb7c33882b082b7)) (q (w 0x32c34881f70c1a 0x19520b0c00b02a2 0x14ba0b7c2dd019e 0x175419585090c32) (w 0x323430385c90bce 0x1e440fb821d04b6 0xebc267817105fa 0x5441ca8777077e))) (q (q (w 0x246410d89168487 0xb7c15880cf02ca 0x5843528243053e 0x1be43948715012a) (w 0x1541d784cf01ea 0x5440fb80cb0d22 0x6520b0c2930016 0x37c0b081658392)) (q (w 0x6dc0ba816f0336 0x133c07a826b0686 0x40c0a881f7075e 0xa4090804703f6) (w 0x19c08e40df8016 0x56c06f82750622 0x54413583950eee 0xa40fd81b70206)))))) (q (q (q (q (q (w 0x19e023800b0242 0x13c05f80fd0e59 0x1cb205fc2df05ee 0x9240e881c905a2) (w 0x4ec0e280bf0afa 0xf9205fc1510606 0x66c12482c50b92 0x53c190816f07e2)) (q (w 0x248206fc15101ea 0x97c1104103804a 0x724188413b84c6 0x4ee09d86d903a2) (w 0x9d43d3815b023a 0x2fc0fb838101be 0xebc1ca899f0eee 0xa4023806702a2))) (q (q (w 0x245a033c00b0242 0xe8c1a1891907a6 0x1a4438a8729099e 0x32c1d780cf008e) (w 0x22c16b808304d6 0x88404a815105f6 0x7ec0ba80030736 0x1972041c00b062e)) (q (w 0x5bc16f8dab0566 0x53c19080f50c1a 0x1a3c176408b82a2 0xb2c197857c817f) (w 0x7dc04580bf05be 0x20c0a88047017a 0x19e014800b00ce 0x5d40cd823f00b5)))) (q (q (q (w 0x20e0b780f480b7 0x252c49480bb1231 0x17ac2d9812310d2 0x4a43d386070836) (w 0x172c188854d0e22 0x16c04182750112 0x7ec0db804707fa 0xe543bb83af099e)) (q (w 0xa4005806702a2 0xfc41248f8680b7 0x16c408140838642 0x1b941b985d70a0e) (w 0x16cc3d386070836 0xb442a081110e5a 0xbbc2e581b30392 0x53c13a8089038a))) (q (q (w 0xc0c36580470106 0xa41ca877700b6 0x16e005806702a2 0x17ac15b86270861) (w 0xbb416b823f0146 0x1340dd815305f6 0xc5c0ba80030736 0x179416240038016)) (q (w 0x111c243818b0c8e 0x88c2c7840706d2 0x54401484d3094a 0x53c0058047062e) (w 0x22e033805b0006 0xd2c16f867105ad 0x32c07a86910df2 0x53c190808b03ee))))) (q (q (q (q (w 0x2c02381510052 0xa6033805b0006 0x178422d871906c1 0x1840d080490b8e) (w 0x77c0e482cb144e 0x71417785cb0442 0xc5c00180290112 0xe005806700b6)) (q (w 0x5b45cf4029829a 0x12606586910726 0x65202dc1af05b9 0x167a030c07b00ea) (w 0x18411382df02da 0x49c024832100b6 0x32c34881210006 0xa400582fd0f02))) (q (q (w 0x15f40a288fc8093 0x1cb412480cf01fa 0xc093800b0b76 0x2ac08940618052) (w 0x7da030c00300c2 0x724030806782da 0x1a44001812700b6 0x2c02380490196)) (q (w 0x22e551846c8093 0x9d404583f70005 0xfd2024c1510092 0x20bc1bf8061170e) (w 0x20e45368491098a 0x20dc418883f1082 0x11c0d981c907d2 0x49c065869100b6)))) (q (q (q (w 0x2c02481510006 0x7142e585ba80c3 0xa402480610112 0x8ba024c0030016) (w 0x16c0ca822702da 0x1ec0a583930096 0x1a440148003024e 0x19a014c00b0196)) (q (w 0x1a440148047017a 0x12400181270196 0xa600180f702a2 0xb3c104406181e2) (w 0x101c1d380b30782 0x16c0e48067094a 0x54409380cb0d22 0xa403080f7008e))) (q (q (w 0xe00580030092 0x3c1418482450409 0xc0058077036e 0xd3c17b82168053) (w 0x4840a783210c1a 0x3d437c818102fe 0xa4181800b0006 0xc005807707b2)) (q (w 0x52478282dc8093 0x16e097814702ca 0x4bc144805913ad 0x267c03e8077028e) (w 0x16609081cb075e 0x1640ae83971389 0x124097814702ca 0x53a024c0030016)))))))) (q (q (q (q (q (q (q (w 0x12401486cb0106 0x2c03b83d90016 0xc02d80298006 0x120c4eb40598016) (w 0x164177839703ea 0x59403e80cb0e6a 0xa4093812f028e 0x72c005804902a2)) (q (w 0xb7c14340298006 0x53c190860d00e2 0xc00580290796 0xc1ec800a8053) (w 0xa600180770052 0x33c08281691a95 0xb7403b83108093 0x59406587290092))) (q (q (w 0xa4097814700fa 0x2c001804702a2 0x2f1c1d9892e8007 0x2f1c498400b8266) (w 0x7940058329116a 0x3cdc163400b87ca 0x6143208c7703d6 0x1be4374800b0756)) (q (w 0x32c07a86910e52 0x12cc00186a90046 0x1260a88029808e 0xc2598d410611) (w 0x2abc02b831480b3 0x1be430683b31e5e 0x15e1d784cf01ea 0x19ac3de86810f81)))) (q (q (q (w 0x15420f405b8f9e 0x21e44988947033a 0xf941ad83230daa 0xe6410e805b030e) (w 0x32c34882e90e5e 0xccc07a86f907c6 0x11c0bc837500ae 0x32c39a81fb01b2)) (q (w 0x25402483af099e 0xecc4af404980b2 0x1240a84057915e 0x183417481288093) (w 0x53c0a883210266 0x1660dd80498092 0x22943da825d0709 0x1d406d405b916a))) (q (q (w 0x3a435f40618006 0x12cc354802305a6 0xeac02d880080cf 0x1841c980d900ce) (w 0x11c3b585a30366 0x9d4001807b03ba 0x18625980590092 0x190c20880cf0675)) (q (w 0x36c36c82d303c2 0x19e25980031a82 0x12d406e83c30585 0x9d403380b5015a) (w 0x168c0d980f50dd2 0x2d92033c4b30006 0xeac16182c901d2 0x6cc03380230016))))) (q (q (q (q (w 0x12413a80030b46 0x32c34880470966 0x18407a86e90df2 0xa3c1318b548017) (w 0x18400581a70b0e 0x54402c80490006 0x1261228d168017 0x9042f582451c3d)) (q (w 0x2c2598059809a 0x91c27d40618006 0x22d439088a080cf 0xadc28e805c8107) (w 0x6142ac830b07c2 0x4c2051c0c5030e 0x5d417e80c30f02 0x12cc00181d50612))) (q (q (w 0xe6c0db80a2815b 0xf6c0a9817500ce 0x754184800b009a 0x24c2051c4b30006) (w 0x3b9420d8443025a 0x2b42f586131546 0xc2402682e90186 0x12cc02380a303aa)) (q (w 0x2b603080030016 0x228445285f11001 0x2d641288ad116a 0x243449785f11035) (w 0x2ee41f896712b2 0x18405180b5015a 0x78442040a3808e 0x10c402e80c6815b)))) (q (q (q (w 0x2b430980330876 0x156463b8641030e 0xcb40f2405d830a 0x1c2c02e80f50df2) (w 0x54c1ed80a30046 0x19c1cd8047009a 0x6dc0ba800b0006 0x1360dd80610966)) (q (w 0x1763d684351e95 0x202030c0030966 0x7b405c8187002a 0x543b680b4802b) (w 0x12cc00181d50642 0xc3b080610252 0x3a4124833c802b 0xc8416c82c504d2))) (q (q (w 0x19e383897c80c3 0x22944008e7d08f1 0x28e0238345116a 0x2a8c3fc850f08cd) (w 0x2b65b288311082 0x2b405181dd0e15 0xc8400a802300c2 0x2c3b0814f008e)) (q (w 0xa00ac04d0006 0x9c41b8405d80ba 0x2fe0c283ab18ee 0x18041b28529006d) (w 0x20c44208aa3105a 0x2fc5b2883f1072 0x54023805d04ea 0x74201bc00b0966)))))) (q (q (q (q (q (w 0x1ba412482c30366 0x2ec17480f50e5e 0x12cc02e8037016a 0x13400a804704ea) (w 0x31dc39540378016 0x7440d981850756 0x1da202ec0230b96 0x1e1202ec05d015e)) (q (w 0x20944188aa30d76 0x1760ee802300ba 0x2ee07482e90bb1 0x2b205fc0a3199e) (w 0x2b642087f90652 0x9d40ee805d017e 0x2ec041405d8046 0x20c455183fa8177))) (q (q (w 0x8c02e870b0176 0x5413a8047006e 0x2e0a8804d0016 0x20c4420850f0ae1) (w 0xde51982f2802b 0x12e2026c14d0015 0x36a02ec0ab0166 0x2ee001813d0282)) (q (w 0x32c348838f0015 0x75405d87f88187 0xe0c420802301a6 0x30c41c8831105a) (w 0x11c01480cb0e6a 0x2c09380030966 0x68c0d0831e8053 0x49c08c80f904aa)))) (q (q (q (w 0xdc40040bb80f6 0x1cac35588b5114a 0x1bbc034403782da 0x28c4bb834905d2) (w 0x8c0ee816d006e 0x6cc66080ad006f 0x49c0e885bb0542 0x77405d800300f6)) (q (w 0x28e005804d0052 0x31dc15d80dd0249 0x2fc01b816b05be 0x1fe201bc02303ba) (w 0xdc4188841070a 0xf40258155014a 0x1eb450a83c7185e 0x28c1248707063e))) (q (q (w 0x1ec0ee83930176 0xa43b0800b024e 0xde2598003009a 0x12d42b489c706f1) (w 0x2cc05581d100ba 0x6f201ec0030b76 0x2d401e80230312 0x49c2dd813d16aa)) (q (w 0xdc014804d0016 0x34c40d403d808e 0x259c4ac892f121a 0x20a026c0b50e5e) (w 0x7540118129063a 0x86402681410102 0x11c01e824904ce 0xc01484b3006e))))) (q (q (q (q (w 0x2e0a8800b024e 0x1a343c38f650d59 0xc005823103a6 0x15cc02c8d6e8053) (w 0x1a2c11081d70062 0x6dc2598b5f0ada 0x2c01481d302ea 0x178c01940318006)) (q (w 0x16e42b68aa30bca 0x57c06782df0462 0xbbc09482490eba 0xa40e9803103a2) (w 0x2e0a880030016 0xadc05b862708d1 0x2dac0874029815e 0x304014403183c2))) (q (q (w 0xc40678641013a 0x9141c9856d0aea 0xe6c0a980470092 0x5d400184b30dce) (w 0x2a415b40318016 0x2bc25b84b90c7e 0x1be423982368067 0x2d4320864b0e52)) (q (w 0x30415a80cb01ea 0x15ac0198029018a 0x5d425986e70736 0xc0058153008e) (w 0x2bf425480b68053 0x15a4324864d056a 0x1b9c1cd80af0052 0x5d4001800b0966)))) (q (q (q (w 0x7ec0f081788053 0xa40678031008e 0x2a3404140298062 0x12da019c17901ea) (w 0x16fa01bc56b1b8e 0x117401b8569000e 0x29ba003c621016e 0x125201bc56b1b8e)) (q (w 0x8c00380370ad2 0xb7c04e82ad0066 0x6dc0fd81b30052 0x1b9c1cd8047015e) (w 0x2c0ba80030966 0x9bc0bc40078062 0x234014c18703f6 0x1b9c1cd864b056a))) (q (q (w 0x2c02381750966 0x3ec01440338006 0xce02381b70066 0x1cdc019809d0051) (w 0x1c2b68d6f0102 0xc240db80470062 0xc00584b30dce 0xd443fc400782ea)) (q (w 0x12cc6a080028053 0x432003c14d000e 0x682018c0cd03f2 0x6a4799403380ea) (w 0x3cd4036887b1e82 0x83c19080610066 0x8c401880230ed6 0xce0018047000e))))))) (q (q (q (q (q (q (w 0xce01980750345 0x53c105881916ad 0xe74288801903da 0x7440d986be806f) (w 0x156432081630456 0x9d405381850756 0x314400c8061029e 0xdc01184b30ed6)) (q (w 0xcc00380030016 0xc2fa800a806f 0xc841d08b9e807b 0x21045b580288093) (w 0xe4c01e8029865a 0x12201bc047006e 0x53c01e80230726 0x1c0198037015e))) (q (q (w 0xc8432d82c48067 0x2d240054037841e 0x1263798082807b 0xb2402180eb026d) (w 0x207c41281790706 0x3d439a86e90092 0x8c6b781b30196 0x82c13a8819007a)) (q (w 0x25400c81ed029e 0x55c259876b006e 0xcc02380070006 0x190c5ff81e0806f) (w 0x6841f886d916d6 0xc8400584d3066e 0x29bc16f8b52807b 0x6411481d10696)))) (q (q (q (w 0x1dac190803d0026 0x3d437c80030966 0x2d2200cc00b09a6 0x640a7820b1032) (w 0xcc02380070016 0xcb43c74019806e 0x53c19080290522 0x11c01b8019016a)) (q (w 0x123a014c0070066 0x3ac0bc83830086 0xa3c1648049012a 0x3c109802904ea) (w 0x1ba40118d6f0366 0x32c07a80190e6a 0xdc259876b016a 0xcc02380070006))) (q (q (w 0x661eb800a801f 0x6cc16484e70c81 0x3d437480191ade 0xaa4151864b01ba) (w 0x2c05c814f04ea 0x1c00782310006 0x10c62f40198066 0x108c0bc838304ae)) (q (w 0x8c22483bf1926 0xfc41a582e509a6 0xc8415582b30c96 0x1cd434880b50526) (w 0x1ddc07a86f90196 0x19043614029872a 0x192c2698eb31ade 0x53c13a82a90546))))) (q (q (q (q (w 0x2d407a86e90052 0xcc00780190462 0x1c001800b008e 0x8c07481e0800f) (w 0xc44248703001f 0x12cc001813d0282 0xc200cc007008e 0x1dfc20a40299982)) (q (w 0xc400a87f88063 0x8c06586910e6a 0x12cc02380190052 0x5600381270006) (w 0x1dbc1e48d7309e5 0x4fc14581950e06 0x49c001813d0282 0x1fe42878fb48033))) (q (q (w 0xfa4014c8411062 0x12cc00c80cb0e6a 0x1c0238015024e 0x1c1188d40800f) (w 0x16ea003c1510006 0x171424d820b0156 0x3be438383bd0e62 0xfbc15e85d3045a)) (q (w 0x5600181510966 0x14c01384350201 0x2c00381510b16 0xdec1d240078006) (w 0xbe416e813b0ed2 0x191461e868b1a82 0x544259867b008e 0x2c0e982ed0796)))) (q (q (q (w 0x9a200cc0070006 0x24c0a78321067a 0x7441248019019e 0x2c0e983cb062e) (w 0x62a00cc0070006 0x16e406782dd0276 0xa7c37a8a7f0f52 0x12cc33d85750032)) (q (w 0x92418082df02a2 0x2c17683cb03a2 0x66003800303a6 0x4f40b582010e05) (w 0xf2c0e8824905be 0xbb400c804b024e 0xc00381d30016 0xbe40238154804f))) (q (q (w 0x12c013816b02ee 0x92416f8019024e 0x2c17683cb03a2 0x66001800703a6) (w 0x74400c87070ba5 0xc5c17682fb0796 0xc005800703a6 0x2e01d8150800f)) (q (w 0x66003800302ea 0xbf4377866900ad 0x4a4161805a804f 0x9d419c817f18ee) (w 0x6cc0138321029e 0x11c1ca86e30b46 0xf940d281810966 0x640e582a502fa)))))) (q (q (q (q (q (w 0x660a88003000e 0x51c09780770341 0x640058027800e 0x14d2005c0070006) (w 0x376c26e864b0c9e 0xb1c2398ba88033 0x18ec3be864b019e 0x6840bf83070032)) (q (w 0xc840ef800500e2 0x12cc6b781b3008e 0xe5437180cb0e52 0x2c03b807d02fa) (w 0x6ac0d2802700d6 0xc00381cb054a 0x1410883f08033 0x97416187b4800b))) (q (q (w 0x63c3c540318692 0x15f411b82e702e2 0x2974209803100d2 0x9d419c817f000a) (w 0x1b8c0be8019029e 0x6cc3778767099e 0x35bc17e83af072a 0x18bc2ab84b3008e)) (q (w 0x9c03e80770016 0x72c152806b02ea 0x160a88003000e 0x6c2005c3210c19) (w 0x144c16185751d06 0x31dc005814f04ea 0x3d43748c2f02fe 0x6cc094807d0966)))) (q (q (q (w 0xa940ba870703a2 0x6ac01380150396 0x1c0e58003054a 0x3aba002c151000a) (w 0x1c0e5807d0966 0x544001800503a6 0x1608d83568007 0x1e0f0821502d9)) (q (w 0x9440c684090a89 0x11c43b389f70017 0xc17e83af01ea 0x160018471000a) (w 0xbf43b3800b01e9 0x561d789f70017 0x6fc00cc2510475 0x27dc00a8837104a))) (q (q (w 0xb841614015875e 0x1ac4215402784ee 0x9c15389550b4e 0xe544fb899f0dc6) (w 0x25344b0852d075e 0x54436893b115e 0x16002862f0006 0x185c36d86970bf1)) (q (w 0x261ac800901da 0x7041f3843d0609 0x27dc11e81b90bd2 0x1c940034015875e) (w 0xebc4fb80cb0d22 0x13e41da81c2800f 0x1bbc3c083b30a36 0xb8c161402785d2))))) (q (q (q (q (w 0x15240ce403184ee 0x14e479d841f191e 0xc4c07281ff03fa 0x7843928117000e) (w 0x1ddc1d7899f13ee 0xe5437181bf0062 0x7fc2138edc8067 0x45c18980e503ce)) (q (w 0xe543bb81e10d36 0xebc4cf81bf0ac2 0x1c6c23d8456806f 0xed42c2874d0ea2) (w 0xd9428d860108ea 0x1e040da82bf0582 0xf6072861305fa 0xd6417581e70a35))) (q (q (w 0xf4018823b047a 0x1262a4851a807b 0x21d418d803712b1 0x9a019c5cf0066) (w 0x254c309872f049a 0xcc432893312a2 0xce00182fd0b9e 0x20b2025c1f1029d)) (q (w 0xd641c5869b07aa 0xc42ba8279022e 0x3cec6478ab70bf2 0x20fc41c8a6d037e) (w 0xcc41988371546 0x1ddc37183af133e 0x27a019c003072a 0xa5c1a3856307da)))) (q (q (q (w 0x1312026c0a10ca2 0x103402681c10042 0x32c34881e102da 0xe543bb85f90f22) (w 0x1e041d7899f061a 0x39f4456804d85fa 0xc6445a87b31166 0x211c45388ab104a)) (q (w 0xc1ca87770066 0x14e401b4053800a 0xebc4fb8725000e 0xc31780078b9e) (w 0x1f140c18bf0806f 0x192c16f86230c1a 0x1fb426d84b50f12 0x324c06780d70046))) (q (q (w 0xc065869103c2 0xde01b893310ca 0x45c0f381fd0b11 0xec464080578d36) (w 0x21045368f3b156e 0x207c41988371072 0xe544cf8777006e 0x18bc2e78003075e)) (q (w 0x34ba01bc00500a6 0x134414b857909de 0x84c24f861b0bf2 0x1ddc17e8791114e) (w 0x9242a24059872a 0x229c4238ce11bde 0x79c21389ce80b7 0x19d411d80210762))))))))) (q (q (q (q (q (q (q (q (w 0x16402d405d898a 0x5b4189840d00ba 0x211c31785cf03c2 0x32c34880f5116a) (w 0xe543bb83af13ee 0x209445687b31156 0x140018053006e 0xebc4fb8238806f)) (q (w 0x7fc0da811480a7 0x14c11d81e103fa 0xa4c00183af13ee 0x204a02cc93310ca) (w 0x142c3f6812b0306 0x1a440f0816d01ae 0x33543e288650196 0xdc14980590c46))) (q (q (w 0x20dc49988650006 0xc34d80599296 0x9341258ede80b7 0x1c40f883314da) (w 0xa4c019862f00b6 0x267c00285cf006e 0xc02c81bf075e 0x7f4189849e800f)) (q (w 0x14c11d81e103fe 0xe543bb83af13ee 0x174125849e8067 0x211c2e782930c5e) (w 0x39f40264053914e 0x103402988b30632 0x7840b680330626 0x32c3488293116a)))) (q (q (q (w 0xe543bb83af13ee 0x209445588a7108e 0x1400388ad0f66 0x9a002c0370006) (w 0x9e41ac40078c26 0x15c3098c8f0bf2 0xe543bb8c81022e 0x3cec0df84c50762)) (q (w 0x1552013c3af133e 0x8ea019c0031a82 0x1c4af40378bde 0x944126818d1276) (w 0xbf41aa86930d9a 0x1a029c29901ea 0x12617486130092 0x207c10c824d000d))) (q (q (w 0x1e41f82fd1066 0x15e4a386ed12c1 0x4e466a82e106b5 0x103c1e683c90a16) (w 0x1fc426d84b706fe 0xdc128893b12aa 0x35c07080cf0e4a 0x5b437c871501ca)) (q (w 0x1a44649802300ae 0x1a4c39281e10196 0x242202bc00301ea 0x1c9402b89010dda) (w 0x15e00180f50d26 0x15c001855700a5 0x113c1c84053800a 0x103c2058055075a))))) (q (q (q (q (w 0x11c02acb631262 0x1c9464987150aae 0x38407a86930006 0x32c34881e101ca) (w 0x1be41ad835280af 0xd6411e405981ea 0x16417082bf00b7 0x25644a187f50f9a)) (q (w 0x93c07280d701c2 0x1a4c0f08037049a 0x934024800301ea 0xbf43c08557006e) (w 0x1a4c001872503c2 0x13942e7805701ea 0x243201bc4b30006 0x241c4878593007a))) (q (q (w 0x38407280371202 0x784649816d0e4a 0x1a4c06586910aae 0xbf43c080f50dd2) (w 0xc25984e50b9e 0x1a7201bc00500a6 0xf62ab883b1b46 0x210440f8003000a)) (q (w 0x13940034049806e 0x155c02480078b9e 0x210400184b3000a 0xcc0074037806e) (w 0x3e00280370966 0x2104002881f0079 0x12cc0038003001e 0x155c001800f1082)))) (q (q (q (w 0x17c43934007800a 0x228445a8047114a 0x3e0038825115a 0x1be41d58a9b1001) (w 0x22d400188af01ea 0x154c3914033800e 0x32c39a8c2f1586 0x3c2f980230066)) (q (w 0x1c06e8825116a 0x73c1764005800a 0x112c350400785fe 0x8e128800f81ea) (w 0xbb40c381b30121 0x1d9c0c740338006 0xde17e852b0ef6 0x215c48786af120e))) (q (q (w 0x26c43388772807b 0xc01180048093 0x18bc0018557007a 0x3c0198448807b) (w 0x94439a869305be 0x2f406580f50a56 0xc002803d008e 0x1ef417b89888067)) (q (w 0x215c48686230a56 0xc00280231202 0x61c4ea40238066 0xf638b83e90067) (w 0xf2026c04d09a1 0xc011893b10da 0x18bc01b88408047 0xc0c3866c806f)))))) (q (q (q (q (q (w 0x1a4c3b3853f0f5e 0x3d417e87150df2 0x20b441d88390196 0x1b4a011c0030046) (w 0x53c11d81270e86 0xb2c24d8249044a 0x174c3d18ef9059e 0x223407781b30cc6)) (q (w 0x12cc2c58d4f000e 0xf60018023000a 0x103400a823500b9 0x1a4c39280970a72) (w 0x11c493405381ea 0x1b040e3805a80af 0x30aa02cc24d19aa 0x6cc24f82dd0c36))) (q (q (w 0x33c04b840d00ba 0x14e412581e102da 0x3d434980cb0d22 0x277a02dc3950eee) (w 0x78c35a82ed0e9e 0x15f4193832505be 0xe5456c862f07e2 0x204c2f8805680c3)) (q (w 0x254c4a587c5030e 0x12dc20d85cc80af 0x1ae25284d30b1e 0x61c02285c91029) (w 0x24643e3838701ce 0xfa404b80cb0e2a 0x3d434987250d42 0x19640dc40458006)))) (q (q (q (w 0x9d42fc82350c1a 0x6cc17682dd05be 0x14e4029840d00ba 0x1c9402b806b008a) (w 0x33c04b824b049e 0xfa400786930eee 0x18bc07a83950d42 0x182022c0030b9e)) (q (w 0x241c487853900b6 0x114482890110ae 0x14001862f007a 0x14f201ec0230b9e) (w 0x337c66a841f0d82 0x152022c725049a 0x1565b189310e8a 0x103c11e85a90bf1))) (q (q (w 0x1b5c010801f04f6 0x8f2010ccd500b2 0x400f80578406 0x25c66a80450d8e) (w 0x17240f940018496 0x7e01e892f0f9a 0x1f3c02a818902f5 0x32c38a86910aae)) (q (w 0x1c9435083e9012e 0x3c12780f50d26 0x1560028003008e 0x639289370001) (w 0x1ddc06587150041 0x3d43498725072a 0x1bc1a4851a8043 0x184c00080210a92))))) (q (q (q (q (w 0x93c00f80550912 0x1a4c3c08791012e 0x1a841f4800f0df2 0x155c15c80f505fa) (w 0x600280470006 0x3e04c809b0c01 0x16cc0c384130d91 0x19da00fc90f1d6a)) (q (w 0x1ef43c8801f0492 0x2434023862305fa 0xc000890110ae 0x14a000c03d0046) (w 0x25644a885450496 0x1c941f486a11286 0x2200fc0f50d26 0x8d426280250716))) (q (q (w 0x92c126840d002a 0x251c4ad85450a72 0x1c9404b801f12a6 0x173c15c86a107d2) (w 0x1ddc07a86930df2 0x144878003072a 0x2601e80010046 0xd9c23b85c30b61)) (q (w 0x1b5c13d8ab108ae 0x93466f8cd50dfe 0x1a4c39285450496 0x15a00ac6f90912) (w 0x92c66a849f0d8e 0x7e34987250a8a 0x17e424b855b0a19 0x5411e827b1562)))) (q (q (q (w 0x335409a80430dae 0x1a440b68545003e 0xbf43c086930196 0x1be424483950eee) (w 0x560f0800f01ea 0x1b742fc82950c19 0x127c20f861b064a 0x1034125805d0382)) (q (w 0x25644a8831b0a8a 0x1c941ca87771286 0xfa404b80f50d26 0x842a2401f8d42) (w 0x1a4c39289331296 0x1a841f4809701ea 0x5429c804c8043 0x184c07a86930e4a))) (q (q (w 0x10340e08650802b 0x151c49b854d1c0a 0x122401080150a92 0x1c9404b801f0c26) (w 0x1a4c37c86a107d2 0xe543bb8ad901ea 0x240400a890c803f 0x4004801f120a)) (q (w 0x1415c8003007a 0x2c2000c0230b9e 0x8b424d841b0492 0x198c3d18d5d059e) (w 0x22342b680ef06fe 0x20b42c580070462 0x1401180030002 0x14d402f856a800f))))))) (q (q (q (q (q (q (w 0x1304281841b06fe 0x20e402888310ace 0x1e0461780470966 0x1c41f8aa305fa) (w 0x1e000882d0046 0x11c41884ef0c61 0x20e44168833103e 0x11c0c380288013)) (q (w 0x32c39a84d10012 0x2104030824f0f5e 0x20dc419881f14da 0xc01185cf000e) (w 0x1832004c001000a 0xbb40dc82df0cb2 0x1d3c76581b3046a 0x2b64317861b0d6a))) (q (q (w 0x184126824b072a 0x29b44208009002b 0x207c01185cf1072 0x20dc00180051066) (w 0x2102004c001000e 0x1b5c387401f8002 0x22c26880a104f6 0x1be400f86130912)) (q (w 0x2441f80f514da 0x207c4198007106e 0x1415c80030002 0x253402989548003) (w 0x5b4024824b04a2 0x1a4407a862f03c2 0x150c49d40078196 0x2eea004c5490a96)))) (q (q (q (w 0x1a440b686ed0066 0x3d4349818d0196 0xc17e87670012 0xcfc165804a803f) (w 0x8f4093824903f6 0x162c349816d0092 0x7c2598d4f0366 0x32c34880f50006)) (q (w 0x54615401f800a 0x25544a682a70a32 0x78400386ed019e 0x1a4c0c683950eee) (w 0xbf43b3800901ea 0x254a003c6030006 0x1fba010c95b00a6 0x107c06a87ed00b6))) (q (q (w 0x1834010832519be 0xfc17682df0602 0x9d418881db0a9a 0x92412585191bde) (w 0x1c9402480cf012e 0x18bc00181e102da 0x3d434980cb0d22 0x1c2e783950eee)) (q (w 0x140008603003e 0x76c0d387a2800f 0x183200fc2ed0cae 0x11ec0ce82f1006a) (w 0x24ac125824d01ce 0x1bb433b895f1236 0x7840b68047077e 0xe543bb80cb0d22))))) (q (q (q (q (w 0xc07a8693031a 0x1c00084b30d52 0x1a4c00580028043 0x9d4370400b81ea) (w 0x3c3c0a280cf0a32 0x188c00587c9030e 0x1ddc17e87670012 0x11c001818d072a)) (q (w 0x1c01080f50d26 0xe7c1044009800a 0x24017810b001a 0x19da004c0050002) (w 0x38c073816d008a 0x1a4c065869103c2 0x2e07a86f90912 0xa0c3fb80fd0199))) (q (q (w 0x6c430982df05ee 0x12ec17e87810a1a 0x23c21c40218be6 0x8443a86230f9a) (w 0x319c25d85750d2a 0xc1ce85f3039a 0x8e17e87810966 0x11443e684df03e5)) (q (w 0x247c4b3892f0c46 0x32c39a800310ea 0x961ca8777077e 0x6440c9869f10b5) (w 0x1f3c1a680f28053 0x1f92019c4351242 0x19dc0c4805901aa 0x78448c87bf001e)))) (q (q (q (w 0xcc24486130016 0xefc01280290c46 0x1a4c3bb8023008e 0x3d417e83950df2) (w 0x142ab82b90006 0x2e0008009000e 0x77c03180c910a5 0x49c28c8a290112)) (q (w 0x2e140b684ad09aa 0x29341bb83ff0802 0x10d437586e51f7e 0xc13f8047035a) (w 0x2c06586910012 0x3e0028001000e 0xbc02384350661 0x14004800b001e))) (q (q (w 0xda003c0070002 0x10a2004c251103e 0x2f7c25185810a12 0x210455187a91876) (w 0x20c4004883f05ea 0x1dec3b38791008e 0x20ec12882fd0a56 0x1c41c8833103e)) (q (w 0x82004c5570006 0x734633883f0aea 0x1c259800106fa 0x3332005c0050012) (w 0x122c418837f0992 0x12cc6288047111a 0x32c394882f0012 0x3e00080070016)))))) (q (q (q (q (q (w 0x10d43fc834d0f09 0x20c422885a50a1e 0x3c41f8aa3008e 0x2c41782fd0502) (w 0x20e400080091082 0x16dc16d4009800e 0xb7c00c81b305da 0x2a8c6d582ec8017)) (q (w 0x20c422885f70c22 0xb7c005882f008e 0x1a4c536883b0a56 0x20dc1ca877701ea) (w 0x1400180070012 0x93c6d687ae8017 0x20dc419881f00c2 0x3e420827f0b9e))) (q (q (w 0x1bdc2be82070f5d 0x3c0458275170e 0x3e41c883714da 0x20cc40f80151081) (w 0x20c422885f71546 0x173c007882f008e 0x29b41ca87770016 0x1c41c8009106e)) (q (w 0x600180050002 0x1f42002c41b08a9 0xb9c3fb87f11536 0x6640a740078682) (w 0x34413f40098d0e 0x180c00180731aee 0x3e0ec8d6e8017 0x34083802d0d89)))) (q (q (q (w 0x385c0a7400d808e 0x24127875a802b 0x2004c003003a 0x6040004019801a) (w 0x67c37c8006803b 0xc010cacd01ea 0x183416687ce8047 0xa616f80258dee)) (q (w 0x163c573843b0b1a 0x8c0ec8d4f17ae 0x7400184b309a6 0x8c63b80248047) (w 0x40be8003003a 0x2b340038068803b 0x1a434d8798800f 0x1be40128eff049e))) (q (q (w 0x3c003402381ea 0x3d40c086f90046 0x12cc000801d02fa 0x4c020400f8006) (w 0xb60238642803b 0xb43b284a50109 0x19408484d31692 0x1dcc17b8402805b)) (q (w 0x19401680f5004a 0x13c084801d02fa 0x1efc22087e4803b 0x6cc11d402d923e) (w 0x15f434982df05da 0x7a017cacd01ea 0x5f4077801f8052 0xc2598001005e))))) (q (q (q (q (w 0x1eac17b87cc8053 0x131c0128351049e 0xce33f82fd0f02 0xa4016817d004a) (w 0x4007801d0302 0x1cc004400f8006 0x40078181080a 0xfc434d8bf08013)) (q (w 0x139477f824f00d2 0xc0be8007004a 0x1be400081810966 0x5f4012400781ea) (w 0xc0038c77003b 0x3d2a003c0010302 0x10b43548af304da 0x28a424e82850506))) (q (q (w 0xc084800b00e6 0x11c00081810966 0x2afc5af82648017 0x12cc017801f04fa) (w 0x40be80030302 0xc3c1068014803f 0xb5c3a481cf15e6 0x4c0e280ff040a)) (q (w 0x1c005801f0012 0x1e0008003001e 0xedc01140098032 0x1e4259817d0042) (w 0x400381810006 0x60400e40098012 0xc0048c770017 0xb7c00540098002)))) (q (q (q (w 0x2a007c02b05da 0x3c006802d0066 0x1c0c0800902fa 0x40bf80010006) (w 0x60a8800102e6 0xdac00040038022 0x261ae8000800f 0x2005c36f0001)) (q (w 0x6c000400d802e 0x461af8000801f 0x2009c8510001 0x3c0b3401591c2) (w 0xd8a00bc00d0006 0x8c4000868b097a 0x5437640198012 0xc41587390026))) (q (q (w 0x6e006800f0002 0x11341dc847d0941 0x108420e838903de 0x1e8455c840f026a) (w 0x1fc38a80e90792 0x5400980cb0d22 0x7e2e088fa803b 0x23ac44f801d11ad)) (q (w 0x236c00d868b0032 0x1ce4469882b008e 0x8c400480030002 0x2ae200cc00f001a) (w 0x1c540c08673084a 0x11c46d88eb0196 0x439c88d30032 0x66007800d0006)))))))) (q (q (q (q (w 0x236c0a8828d11f5 0x23ac1408757008e 0x64473873911a6 0xc006800f0002) (w 0x78406782088033 0x2400788d71056 0x7c0a8401b8002 0x236c00088eb11a6)) (q (w 0x4415801b008e 0x8c400185328037 0xfac3b1401d8012 0xc42bf80270b56) (w 0x1ba42e78e050a72 0x1d5c1ca8ad901ea 0xe2c1b68ab90502 0x11c46d83c9081e))) (q (q (w 0x6fc46980cb0e2a 0x74473811703fa 0x23ac00d811f1aee 0x400a80130032) (w 0x544001800f001a 0xee42838bc0803b 0x239c1c6815108a2 0x106c00e88d7032e)) (q (w 0x11c46d83c91572 0x23ac06587150036 0x2c003801911a6 0x49c10740078002) (w 0xec57881ab00ce 0x106c473868b02a2 0x236c1e48ab9032e 0x32c39a8715008e)))) (q (q (q (w 0x6c00381cb11ae 0x5c00c88d311d6 0x41188009001e 0x2005c405000f) (w 0x20aa00bc0070466 0x3c00b87390dda 0x4c00a8001001a 0x1420c400d8006)) (q (w 0x60433982530ade 0x1c0088685001a 0x2c00082310012 0x2dc401c40058006) (w 0x17fc16f82ed11ee 0x14473869b113e 0x1a4c37c823b0366 0x604339825301ea))) (q (w 0x1c0088685001a 0xc00580010012 0xc03e80068007 0x1c0048418800b) (w 0x20ac00040098022 0x23ac0004005800a 0x1c0018392801b 0x1e20d80088007))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,194),(1,145),(2,30),(3,81),(5,79),(6,106),(9,35),(10,101),(101,428),(161,287),(182,19193389082),(405,307039355139001662269479469084),(460,7583760401),(471,424),(504,491568),(720,1657386792259289136),(834,13087146062),(844,3514641),(1343,3481969),(1387,13577366650333239574576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2578003 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0xe00187bb0001 0x600586850001 0xeba004c6990195 0x974001400b94fe) (w 0x5b4002400f8002 0x1c04340058286 0x2004c0090006 0x46003800b0b42)) (q (w 0x340058ad70001 0x4c1954007800e 0xe64000400b802a 0x56400540018006) (w 0x240f4829b043e 0x41f88011000e 0x5001e 0x0))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h29 h32 h55 h59 h71 h80 h96 h112 h117 h125 h126
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2578003 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3944,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1044 u29 29),(R u98 Z1950 98),(R u125 Z2944 125)⟩,⟨⟨(R u71 Z348 71),Z4020,(R u71 Z348 71),(R u71 Z348 71)⟩,Z1264,(R u34 Z2137 34),Z3321⟩,⟨⟨Z551,Z4106,Z551,Z551⟩,Z1430,(R u125 Z2310 125),Z3635⟩,⟨(R u112 (R u80 Z812 80) 112),Z1751,Z2664,Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3962,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),Z2017,Z2989⟩,⟨⟨(R u1 Z426 1),Z4038,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1311,(R Z2193 u59 59),Z3439⟩,⟨⟨(R u80 Z608 80),(R Z4123 u126 126),(R u80 Z608 80),(R u80 Z608 80)⟩,Z1500,(R u63 Z2394 63),Z3716⟩,⟨(R u82 Z902 82),Z1791,Z2697,Z3882⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3980 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u71 Z1158 71),(R u112 Z2054 112),Z3112⟩,⟨⟨Z488,(R Z4057 u29 29),Z488,Z488⟩,Z1355,Z2231,Z3498⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,(R u63 Z1572 63),Z2538,Z3784⟩,⟨Z936,(R u98 Z1839 98),Z2768,Z3908⟩⟩,⟨⟨⟨(R u71 Z329 71),Z3998,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1212,Z2100,(R Z3199 u61 61)⟩,⟨⟨Z524,Z4089,Z524,Z524⟩,(R u32 Z1395 32),Z2265,Z3572⟩,⟨⟨(R u80 Z709 80),(R Z4164 u126 126),(R u80 Z709 80),(R u80 Z709 80)⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2616 u55 55) u59 59),Z3816⟩,⟨Z970,Z1905,Z2897,Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3949,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,(R Z1979 u55 55),(R u125 Z2956 125)⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z4024,(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,Z1274,(R u98 Z2152 98),Z3327⟩,⟨⟨Z557,Z4110,Z557,Z557⟩,(R Z1442 u96 96),Z2335,Z3644⟩,⟨(R u112 (R u80 Z821 80) 112),Z1764,Z2673,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3967,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u82 Z1113 82),Z2030,(R Z3012 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1323 82),Z2198,Z3460⟩,⟨⟨Z619,(R Z4128 u117 117),Z619,Z619⟩,(R u32 Z1516 32),(R u63 Z2401 63),Z3722⟩,⟨(R u82 Z909 82),Z1796,Z2719,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3984,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1182,Z2060,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4061 u29 29),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1367 u59 59),Z2243,Z3521⟩,⟨⟨Z657,(R Z4152 u126 126),Z657,Z657⟩,(R u32 Z1617 32),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨Z948,Z1866,(R (R Z2800 u117 117) u126 126),Z3914⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z4007 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1224,Z2111,(R u63 Z3236 63)⟩,⟨⟨Z531,(R Z4093 u117 117),Z531,Z531⟩,(R u32 Z1401 32),Z2273,Z3579⟩,⟨(R (R Z746 u7 7) u16 16),(R u34 (R Z1729 u2 2) 34),Z2630,Z3827⟩,⟨(R u18 Z985 18),(R u34 Z1912 34),(R (R Z2907 u119 119) u128 128),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3954,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1075 u117 117),Z1985,Z2965⟩,⟨⟨(R u80 (R u71 Z388 71) 80),(R Z4029 u117 117),(R u80 (R u71 Z388 71) 80),(R u80 (R u71 Z388 71) 80)⟩,Z1286,(R u98 Z2160 98),Z3337⟩,⟨⟨Z564,Z4114,Z564,Z564⟩,(R u125 Z1480 125),Z2348,Z3683⟩,⟨(R u18 (R u1 Z838 1) 18),Z1770,Z2681,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u112 Z2042 112),Z3085⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3465⟩,⟨⟨Z627,(R Z4132 u126 126),Z627,Z627⟩,(R (R Z1548 u96 96) u126 126),(R u112 (R u80 Z2476 80) 112),Z3737⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3990,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1191 32),Z2076,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,Z1381,(R u112 Z2254 112),Z3540⟩,⟨⟨Z663,Z4156,Z663,Z663⟩,(R u32 (R Z1632 u16 16) 32),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨Z960,Z1877,Z2871,Z3918⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4011,(R u71 Z340 71),(R u71 Z340 71)⟩,(R Z1233 u96 96),Z2116,(R u63 Z3266 63)⟩,⟨⟨Z541,Z4097,Z541,Z541⟩,(R u32 Z1407 32),Z2285,Z3615⟩,⟨(R u80 Z751 80),(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z2912,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1082 18),(R (R Z2005 u111 111) u119 119),Z2971⟩,⟨⟨(R u1 Z420 1),(R Z4033 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),Z2175,Z3397⟩,⟨⟨(R Z588 u16 16),(R Z4119 u117 117),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u125 Z1491 125),(R u112 Z2359 112),Z3690⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,Z2692,Z3877⟩⟩,⟨⟨⟨Z159,(R Z3976 u117 117),Z159,Z159⟩,(R (R Z1153 u7 7) u55 55),Z2047,(R Z3093 u59 59)⟩,⟨⟨Z460,(R Z4052 u29 29),Z460,Z460⟩,Z1341,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨⟨(R Z643 u29 29),(R Z4144 u117 117),(R Z643 u29 29),(R Z643 u29 29)⟩,(R u63 (R u32 Z1560 32) 63),Z2499,Z3756⟩,⟨Z925,(R u98 Z1827 98),Z2757,Z3904⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3994,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1199 32),Z2091,Z3195⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,(R Z1391 u123 123),Z2258,Z3555⟩,⟨⟨Z679,(R Z4160 u117 117),Z679,Z679⟩,(R u34 (R u1 Z1668 1) 34),Z2597,Z3805⟩,⟨Z964,Z1893,(R Z2880 u55 55),Z3922⟩⟩,⟨⟨⟨(R u71 Z344 71),(R Z4015 u126 126),(R u71 Z344 71),(R u71 Z344 71)⟩,Z1251,(R u34 Z2125 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z546,(R Z4101 u126 126),Z546,Z546⟩,Z1423,(R Z2302 u61 61),Z3619⟩,⟨(R u80 Z804 80),(R u98 Z1740 98),Z2653,Z3839⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3945 u29 29),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1048 u29 29),Z1955,(R u125 Z2945 125)⟩,⟨⟨(R u71 Z349 71),Z4021,(R u71 Z349 71),(R u71 Z349 71)⟩,Z1265,(R u98 Z2145 98),Z3323⟩,⟨⟨Z554,Z4107,Z554,Z554⟩,Z1436,(R u125 Z2319 125),Z3637⟩,⟨(R u80 Z814 80),Z1752,Z2665,Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1095 18),Z2018,Z2994⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),(R Z2194 u59 59),Z3445⟩,⟨⟨(R u80 Z610 80),Z4125,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u32 Z1512 32),(R u63 Z2396 63),Z3718⟩,⟨(R u82 Z903 82),Z1792,Z2699,Z3883⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3981,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u71 Z1161 71),(R u112 Z2055 112),Z3113⟩,⟨⟨Z489,(R Z4058 u29 29),Z489,Z489⟩,(R Z1363 u59 59),Z2232,Z3500⟩,⟨⟨Z653,Z4149,Z653,Z653⟩,(R u63 Z1573 63),(R Z2539 u117 117),Z3786⟩,⟨Z937,Z1850,Z2776,Z3911⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4003,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1214,Z2102,(R Z3200 u61 61)⟩,⟨⟨Z525,Z4090,Z525,Z525⟩,Z1398,(R u112 Z2266 112),Z3575⟩,⟨⟨Z722,Z4165,Z722,Z722⟩,(R u98 (R u65 Z1695 65) 98),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),Z2898,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1071 u117 117),(R (R Z1982 u7 7) u55 55),(R u125 Z2957 125)⟩,⟨⟨(R u71 Z383 71),Z4026,(R u71 Z383 71),(R u71 Z383 71)⟩,Z1277,(R u98 Z2154 98),Z3328⟩,⟨⟨Z558,Z4111,Z558,Z558⟩,(R Z1443 u96 96),Z2336,Z3665⟩,⟨(R (R u80 Z824 80) u96 96),Z1765,Z2678,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3968,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u82 Z1114 82),(R Z2032 u48 48),(R Z3016 u126 126)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1325 82),Z2200,Z3462⟩,⟨⟨Z620,Z4129,Z620,Z620⟩,(R Z1525 u29 29),(R u63 Z2402 63),Z3724⟩,⟨(R u82 Z910 82),Z1799,(R (R Z2721 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3985 u29 29),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u32 Z1184 32),Z2064,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4062 u29 29),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1369,(R u112 Z2250 112),Z3524⟩,⟨⟨Z658,(R Z4153 u117 117),Z658,Z658⟩,(R u32 (R Z1629 u16 16) 32),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨Z950,Z1867,(R (R Z2801 u117 117) u126 126),Z3915⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z4008 u117 117),(R u71 Z334 71),(R u71 Z334 71)⟩,Z1227,Z2112,(R u63 Z3246 63)⟩,⟨⟨Z532,(R Z4094 u117 117),Z532,Z532⟩,Z1403,Z2276,Z3602⟩,⟨(R Z747 u16 16),(R u98 Z1730 98),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨(R u18 Z986 18),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,(R u71 Z1988 71),Z2966⟩,⟨⟨(R u80 Z393 80),Z4030,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1288,Z2170,Z3339⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,(R u125 Z1482 125),Z2349,Z3684⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,Z2682,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3973,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2043,Z3087⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1332 82),(R Z2218 u111 111),Z3467⟩,⟨⟨Z631,Z4141,Z631,Z631⟩,(R (R Z1549 u96 96) u126 126),(R u112 (R u80 Z2479 80) 112),Z3738⟩,⟨Z917,(R u34 Z1811 34),Z2753,Z3900⟩⟩,⟨⟨⟨Z249,Z3991,Z249,Z249⟩,Z1192,Z2077,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z516,Z4080,Z516,Z516⟩,(R Z1388 u95 95),(R u112 Z2255 112),Z3542⟩,⟨⟨Z664,(R Z4157 u126 126),Z664,Z664⟩,Z1659,(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨Z961,Z1880,Z2872,Z3919⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4012,(R u71 Z341 71),(R u71 Z341 71)⟩,(R Z1234 u96 96),Z2117,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z542,Z4098,Z542,Z542⟩,(R u32 Z1411 32),(R Z2297 u61 61),Z3616⟩,⟨(R u80 (R u71 Z752 71) 80),(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z2920,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1083 18),Z2011,Z2972⟩,⟨⟨(R u1 Z421 1),(R Z4034 u29 29),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2179,Z3399⟩,⟨⟨(R Z590 u16 16),Z4120,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u125 Z1492 125),(R u112 Z2368 112),Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,Z2693,Z3879⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3977,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1154 u7 7) u55 55),(R u112 Z2051 112),(R Z3094 u59 59)⟩,⟨⟨Z471,(R Z4053 u29 29),Z471,Z471⟩,Z1343,Z2223,Z3493⟩,⟨⟨Z647,Z4145,Z647,Z647⟩,(R u63 (R u32 Z1562 32) 63),Z2511,Z3763⟩,⟨Z926,(R u98 Z1828 98),Z2761,Z3905⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3995,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1200 32),Z2093,Z3196⟩,⟨⟨Z520,Z4084,Z520,Z520⟩,(R (R Z1392 u95 95) u123 123),Z2259,Z3559⟩,⟨⟨Z689,(R (R Z4161 u117 117) u126 126),Z689,Z689⟩,(R u34 (R u1 Z1669 1) 34),Z2598,Z3806⟩,⟨Z966,(R Z1899 u117 117),(R Z2881 u55 55),Z3923⟩⟩,⟨⟨⟨(R u71 Z345 71),(R Z4016 u126 126),(R u71 Z345 71),(R u71 Z345 71)⟩,(R Z1256 u29 29),(R u34 Z2126 34),Z3317⟩,⟨⟨Z547,(R Z4102 u126 126),Z547,Z547⟩,Z1424,Z2307,Z3620⟩,⟨(R u80 Z805 80),(R u98 Z1742 98),Z2654,Z3840⟩,⟨Z1023,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3947,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1051,Z1958,Z2948⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,Z1267,(R u98 Z2148 98),Z3324⟩,⟨⟨Z555,Z4108,Z555,Z555⟩,Z1440,(R Z2324 u111 111),Z3639⟩,⟨(R u112 (R u80 Z816 80) 112),Z1753,Z2670,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3964,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u82 Z1103 82),Z2021,Z2995⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1319 82),(R Z2195 u59 59),Z3451⟩,⟨⟨Z615,Z4126,Z615,Z615⟩,(R u32 Z1513 32),(R u63 Z2398 63),Z3719⟩,⟨(R u82 Z906 82),Z1794,Z2706,Z3884⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3982,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u71 Z1167 71),Z2056,Z3117⟩,⟨⟨Z491,(R Z4059 u29 29),Z491,Z491⟩,(R Z1364 u59 59),Z2233,Z3506⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,(R u32 Z1607 32),Z2541,Z3787⟩,⟨Z938,Z1852,Z2779,Z3912⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4005,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1215,Z2103,(R Z3201 u61 61)⟩,⟨⟨Z529,Z4091,Z529,Z529⟩,(R u32 Z1399 32),(R u112 Z2267 112),Z3577⟩,⟨⟨Z724,(R Z4166 u126 126),Z724,Z724⟩,(R u34 Z1714 34),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),Z2904,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u117 117),(R (R Z1983 u7 7) u55 55),Z2958⟩,⟨⟨(R u80 (R u71 Z384 71) 80),Z4027,(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,Z1282,(R u98 Z2157 98),Z3333⟩,⟨⟨Z559,Z4112,Z559,Z559⟩,(R Z1445 u96 96),Z2337,Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),Z1766,Z2679,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3969,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u82 Z1115 82),(R u112 Z2039 112),(R Z3017 u126 126)⟩,⟨⟨(R u65 Z446 65),(R Z4045 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1328 82),Z2205,Z3463⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,Z1532,(R u112 Z2472 112),Z3733⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3986 u29 29),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u32 Z1187 32),Z2065,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z511 u66 66),(R Z4063 u29 29),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1370,Z2252,Z3525⟩,⟨⟨Z659,Z4154,Z659,Z659⟩,(R u32 (R Z1630 u16 16) 32),(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨Z951,Z1868,(R (R Z2804 u117 117) u126 126),Z3916⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4009,(R u71 Z335 71),(R u71 Z335 71)⟩,(R Z1229 u96 96),Z2114,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z536,Z4095,Z536,Z536⟩,Z1404,Z2281,Z3613⟩,⟨(R (R Z748 u7 7) u16 16),(R u98 Z1731 98),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3956 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),(R u71 Z1991 71),Z2968⟩,⟨⟨Z406,Z4031,Z406,Z406⟩,(R u18 Z1290 18),Z2171,Z3341⟩,⟨⟨Z575,Z4117,Z575,Z575⟩,(R u125 Z1483 125),(R u112 Z2356 112),Z3686⟩,⟨(R u82 (R u65 Z859 65) 82),Z1778,Z2690,Z3875⟩⟩,⟨⟨⟨Z146,Z3974,Z146,Z146⟩,Z1130,(R u112 Z2045 112),Z3091⟩,⟨⟨(R u65 Z452 65),(R Z4049 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,(R (R Z1550 u96 96) u126 126),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3739⟩,⟨Z922,(R u34 Z1813 34),Z2755,Z3901⟩⟩,⟨⟨⟨Z261,Z3992,Z261,Z261⟩,(R u32 Z1196 32),Z2083,(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨⟨Z517,Z4081,Z517,Z517⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2256 112),Z3543⟩,⟨⟨Z666,(R Z4158 u117 117),Z666,Z666⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3801⟩,⟨Z962,Z1882,Z2875,Z3920⟩⟩,⟨⟨⟨(R u71 Z342 71),Z4013,(R u71 Z342 71),(R u71 Z342 71)⟩,Z1235,(R u34 Z2119 34),(R u63 Z3269 63)⟩,⟨⟨Z544,Z4099,Z544,Z544⟩,(R u32 Z1412 32),(R Z2299 u61 61),Z3617⟩,⟨(R u80 (R u71 Z755 71) 80),(R u98 Z1737 98),Z2647,Z3835⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z2922,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3960 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1087 18),Z2014,Z2977⟩,⟨⟨(R u1 Z423 1),Z4036,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2181,Z3424⟩,⟨⟨(R u80 Z597 80),Z4121,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u125 Z1493 125),(R u112 Z2370 112),Z3703⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,Z2695,Z3880⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3978,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1155 u7 7) u55 55),(R u112 Z2052 112),(R Z3096 u59 59)⟩,⟨⟨Z472,(R Z4054 u29 29),Z472,Z472⟩,Z1344,Z2226,Z3495⟩,⟨⟨Z650,Z4146,Z650,Z650⟩,(R u63 (R u32 Z1563 32) 63),Z2512,Z3765⟩,⟨Z934,(R u98 Z1836 98),Z2762,Z3906⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3996,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1202 32),Z2094,Z3197⟩,⟨⟨Z521,Z4087,Z521,Z521⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2261 112),Z3560⟩,⟨⟨(R Z694 u16 16),Z4162,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u98 (R u65 Z1689 65) 98),Z2604,Z3810⟩,⟨Z967,(R Z1901 u117 117),(R Z2883 u55 55),(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4017,(R u71 Z346 71),(R u71 Z346 71)⟩,(R Z1260 u29 29),(R u34 Z2128 34),Z3318⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,Z1428,(R u125 Z2308 125),Z3632⟩,⟨(R u112 (R u80 Z807 80) 112),(R u98 (R Z1745 u66 66) 98),Z2655,Z3849⟩,⟨Z1027,(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3948,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1057,Z1969,(R u125 Z2955 125)⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z4023,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,Z1273,(R u98 Z2151 98),Z3325⟩,⟨⟨Z556,(R Z4109 u117 117),Z556,Z556⟩,(R Z1441 u96 96),Z2329,Z3641⟩,⟨(R u112 (R u80 Z818 80) 112),Z1763,Z2671,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3965 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2027,Z3007⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),(R Z2196 u59 59),Z3458⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,(R u32 Z1515 32),(R u63 Z2399 63),Z3721⟩,⟨(R u82 Z907 82),Z1795,Z2710,Z3885⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3983,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),(R u112 Z2057 112),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z504,(R (R Z4060 u29 29) u117 117),Z504,Z504⟩,(R Z1366 u59 59),Z2239,Z3517⟩,⟨⟨Z656,(R Z4151 u126 126),Z656,Z656⟩,(R u32 Z1611 32),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z941,Z1854,Z2795,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4006,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1218,Z2106,(R u63 Z3235 63)⟩,⟨⟨Z530,Z4092,Z530,Z530⟩,(R u32 Z1400 32),(R u112 Z2268 112),Z3578⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R Z4167 u126 126),(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,(R u34 Z1723 34),Z2623,Z3826⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1074 u117 117),(R (R Z1984 u7 7) u55 55),(R Z2962 u123 123)⟩,⟨⟨(R u80 (R u71 Z387 71) 80),Z4028,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,Z1285,(R u98 Z2158 98),Z3335⟩,⟨⟨Z560,(R Z4113 u126 126),Z560,Z560⟩,(R Z1446 u96 96),Z2339,Z3682⟩,⟨(R u18 (R u1 Z836 1) 18),Z1768,Z2680,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2040,Z3071⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1329 82),Z2211,Z3464⟩,⟨⟨Z625,Z4131,Z625,Z625⟩,Z1534,(R u112 (R u80 Z2474 80) 112),Z3735⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3989,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u32 Z1190 32),Z2070,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z512,(R (R Z4064 u29 29) u126 126),Z512,Z512⟩,Z1375,Z2253,Z3536⟩,⟨⟨Z660,Z4155,Z660,Z660⟩,(R u32 (R Z1631 u16 16) 32),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨Z952,Z1872,Z2859,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4010,(R u71 Z336 71),(R u71 Z336 71)⟩,(R Z1232 u96 96),Z2115,(R u63 Z3265 63)⟩,⟨⟨Z539,Z4096,Z539,Z539⟩,(R u32 Z1406 32),Z2283,Z3614⟩,⟨(R (R Z749 u7 7) u16 16),(R u98 Z1732 98),(R Z2643 u119 119),Z3830⟩,⟨(R u82 Z998 82),(R u34 Z1924 34),(R Z2911 u128 128),(R Z3935 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3957,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1081 18),(R u71 Z1997 71),Z2969⟩,⟨⟨(R u1 Z417 1),Z4032,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),Z2174,Z3395⟩,⟨⟨Z585,Z4118,Z585,Z585⟩,Z1490,(R u112 Z2357 112),Z3688⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,Z2691,Z3876⟩⟩,⟨⟨⟨Z158,Z3975,Z158,Z158⟩,(R Z1151 u55 55),(R u112 Z2046 112),(R Z3092 u59 59)⟩,⟨⟨Z455,(R Z4051 u29 29),Z455,Z455⟩,Z1337,(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨⟨(R Z639 u29 29),(R Z4143 u117 117),(R Z639 u29 29),(R Z639 u29 29)⟩,(R (R Z1552 u96 96) u126 126),Z2488,Z3741⟩,⟨Z924,(R u98 Z1826 98),Z2756,(R Z3902 u29 29)⟩⟩,⟨⟨⟨Z282,Z3993,Z282,Z282⟩,(R u32 Z1197 32),Z2086,Z3194⟩,⟨⟨Z518,Z4082,Z518,Z518⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3553⟩,⟨⟨Z671,(R Z4159 u117 117),Z671,Z671⟩,(R u34 (R u1 Z1666 1) 34),Z2594,Z3803⟩,⟨Z963,Z1887,Z2878,Z3921⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4014,(R u71 Z343 71),(R u71 Z343 71)⟩,Z1239,(R u34 Z2122 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z545,Z4100,Z545,Z545⟩,(R u32 Z1413 32),(R Z2300 u61 61),Z3618⟩,⟨(R u71 Z761 71),(R u98 Z1739 98),Z2652,Z3837⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z2933 u59 59) u61 61),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1093 18),Z2015,Z2978⟩,⟨⟨(R u1 Z424 1),Z4037,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),(R Z2191 u59 59),Z3434⟩,⟨⟨(R u80 Z604 80),Z4122,(R u80 Z604 80),(R u80 Z604 80)⟩,(R Z1494 u95 95),(R Z2380 u126 126),Z3704⟩,⟨(R u82 Z901 82),Z1790,Z2696,Z3881⟩⟩,⟨⟨⟨Z194,Z3979,Z194,Z194⟩,Z1156,Z2053,Z3111⟩,⟨⟨Z486,(R Z4055 u29 29),Z486,Z486⟩,Z1349,Z2227,Z3496⟩,⟨⟨Z651,Z4147,Z651,Z651⟩,(R u63 Z1571 63),(R Z2537 u117 117),Z3774⟩,⟨Z935,(R u98 Z1837 98),Z2767,Z3907⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3997,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1211,Z2097,(R Z3198 u61 61)⟩,⟨⟨Z522,Z4088,Z522,Z522⟩,Z1394,(R u112 Z2262 112),Z3564⟩,⟨⟨(R Z695 u16 16),Z4163,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2615 u55 55) u59 59),Z3813⟩,⟨Z969,(R Z1903 u117 117),(R Z2884 u55 55),Z3926⟩⟩,⟨⟨⟨(R u71 Z347 71),(R Z4018 u29 29),(R u71 Z347 71),(R u71 Z347 71)⟩,Z1262,(R u34 Z2134 34),Z3319⟩,⟨⟨Z550,Z4104,Z550,Z550⟩,Z1429,Z2309,Z3633⟩,⟨(R u112 (R u80 Z810 80) 112),Z1746,Z2656,Z3854⟩,⟨Z1039,(R u98 Z1948 98),(R u125 Z2943 125),Z3943⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
