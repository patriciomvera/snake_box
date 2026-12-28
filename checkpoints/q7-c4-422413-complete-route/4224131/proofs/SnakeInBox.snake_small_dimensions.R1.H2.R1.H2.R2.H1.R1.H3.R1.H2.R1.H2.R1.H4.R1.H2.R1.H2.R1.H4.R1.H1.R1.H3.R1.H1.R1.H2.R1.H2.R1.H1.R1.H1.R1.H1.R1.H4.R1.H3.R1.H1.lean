import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107957927) (lf 132507057856689) (lf 138553095848026)) (node (lf 87421443301523) (lf 175926223011896) (lf 3350935) (lf 87421443301523)) (node (lf 157232243359766) (lf 133605361344659) (lf 3440993) (lf 157232243359766)) (node (lf 102816082649227) (lf 68725987057755) (lf 14362632278) (lf 102816082649227))) (node (node (lf 11208417415) (lf 136902151184565) (lf 112434676543674628493180980) (lf 16107044970)) (node (lf 48932092846103) (lf 1728707) (lf 3440927) (lf 48932092846103)) (node (lf 106113677910169) (lf 1540279456911474710) (lf 3187075) (lf 106113677910169)) (node (lf 97318524510375) (lf 139103322218653) (lf 131953073193006) (lf 97318524510375))) (node (node (lf 11745222795) (lf 103366643826842) (lf 1990839) (lf 11745222795)) (node (lf 50029859659787) (lf 14430036103) (lf 3391803) (lf 50029859659787)) (node (lf 1466531) (lf 119311441764505) (lf 123155503644696) (lf 1466531)) (node (lf 864788446912544936) (lf 1908965) (lf 12483117114) (lf 864788446912544936))) (node (node (lf 1220629) (lf 106115557187741) (lf 1711436585663037532) (lf 1220629)) (node (lf 6862900449933387776138) (lf 13758980237) (lf 3293511) (lf 6862900449933387776138)) (node (lf 100617059360903) (lf 9150593986187843141784) (lf 10940039198) (lf 100617059360903)) (node (lf 3825639445) (lf 7181459499) (lf 868419) (lf 3825639445)))) (node (node (node (lf 1597575) (lf 828762948696850582) (lf 16175169712) (lf 138553498501216)) (node (lf 100615985504407) (lf 106115557171377) (lf 3383707) (lf 100615985504407)) (node (lf 19193389078) (lf 7852499029) (lf 3309929) (lf 19193389078)) (node (lf 4094009387) (lf 68725987057741) (lf 1335398) (lf 4094009387))) (node (node (lf 5033385995) (lf 136902151184537) (lf 134706483601589) (lf 133057014022256)) (node (lf 972878684850667668) (lf 1745091) (lf 3309861) (lf 972878684850667668)) (node (lf 123705863938201) (lf 118211661586583) (lf 3416479) (lf 123705863938201)) (node (lf 792729753094504590) (lf 1843297) (lf 123157516910646) (lf 792729753094504590))) (node (node (lf 11745353871) (lf 1548349) (lf 1693419988130267224) (lf 11745353871)) (node (lf 102815008792731) (lf 15638143177) (lf 3375425) (lf 102815008792731)) (node (lf 1417379) (lf 136903762043081) (lf 136349643374616) (lf 1417379)) (node (lf 63225878470707) (lf 7047274535) (lf 15369502784) (lf 63225878470707))) (node (node (lf 99516339658901) (lf 139100906021037) (lf 139104664527069) (lf 99516339658901)) (node (lf 1286173) (lf 1654982) (lf 3359063) (lf 1286173)) (node (lf 3825541159) (lf 1558296054712582170) (lf 117658348077086) (lf 3825541159)) (node (lf 12148170901) (lf 139104396091597) (lf 16241942642) (lf 12148170901)))) (node (node (node (lf 1335443) (lf 66524279136281) (lf 1666395641519816786) (lf 1876074)) (node (lf 118208171532435) (lf 106115490054320) (lf 3277079) (lf 118208171532435)) (node (lf 88521357582479) (lf 14295916693) (lf 3391859) (lf 88521357582479)) (node (lf 12684992683) (lf 139103322218715) (lf 16241680498) (lf 12684992683))) (node (node (lf 11476787339) (lf 1414163272303001626) (lf 9298276040563618513076) (lf 11476787339)) (node (lf 17044376608779) (lf 1745101) (lf 3359031) (lf 17044376608779)) (node (lf 1008894837821505688) (lf 53332287348821) (lf 10200834072) (lf 1008894837821505688)) (node (lf 96218677297294) (lf 15101296800) (lf 131953610063926) (lf 96218677297294))) (node (node (lf 12013707411) (lf 68723570860085) (lf 1693419987324829752) (lf 12013707411)) (node (lf 120407060603019) (lf 14698520779) (lf 3522881) (lf 120407060603019)) (node (lf 1482925) (lf 123709622493337) (lf 13087506460) (lf 1482925)) (node (lf 102816485367955) (lf 13282160193960349040680) (lf 136352327729216) (lf 102816485367955))) (node (node (lf 30238650343447) (lf 106115557073053) (lf 139104597409980) (lf 30238650343447)) (node (lf 1279072875734867988) (lf 794701) (lf 3211609) (lf 1279072875734867988)) (node (lf 12416524455) (lf 120410684874907) (lf 10604068894) (lf 12416524455)) (node (lf 12685058197) (lf 1135037413527748780) (lf 14362132566) (lf 12685058197)))) (node (node (node (lf 4764917767) (lf 101717107974297) (lf 1099011914909499570) (lf 16107044966)) (node (lf 7895918115861830975622) (lf 581699) (lf 3490077) (lf 7895918115861830975622)) (node (lf 87421510402190) (lf 16443416725) (lf 3424633) (lf 87421510402190)) (node (lf 15906349229) (lf 139103322218709) (lf 123156980039726) (lf 15906349229))) (node (node (lf 13624500363) (lf 103916399583387) (lf 2040051) (lf 13624500363)) (node (lf 50029725442059) (lf 1630279) (lf 3211577) (lf 50029725442059)) (node (lf 319523) (lf 66526963769369) (lf 105563317338136) (lf 319523)) (node (lf 132503030849705) (lf 860261) (lf 13087752250) (lf 132503030849705))) (node (node (lf 14161207443) (lf 68723839311901) (lf 16712016089) (lf 14161207443)) (node (lf 102815008776331) (lf 761933) (lf 3260741) (lf 102815008776331)) (node (lf 56628540137479) (lf 136904298930329) (lf 10469851164) (lf 56628540137479)) (node (lf 6863008549520194945170) (lf 1117024664621449384) (lf 15033983072) (lf 6863008549520194945170))) (node (node (lf 30238650327047) (lf 9298010295745849426076) (lf 3162371) (lf 30238650327047)) (node (lf 8117414157133615939732) (lf 120410953392339) (lf 3539291) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 120410617757850) (lf 12215148598) (lf 15637881001)) (node (lf 1396146674501828646) (lf 876647) (lf 123159932829786) (lf 1396146674501828646))))) (node (node (node (node (lf 1138823) (lf 12416639155) (lf 16175169768) (lf 15033221216)) (node (lf 100615582834835) (lf 175926223011896) (lf 3449251) (lf 100615582834835)) (node (lf 157232243359766) (lf 8043744303020015894674) (lf 3490145) (lf 157232243359766)) (node (lf 837765199746654370) (lf 53332555816989) (lf 14631067738) (lf 837765199746654370))) (node (node (lf 13355901063) (lf 136901614280857) (lf 139104933028083) (lf 16241279082)) (node (lf 10330573028832560988180) (lf 1859779) (lf 3490079) (lf 10330573028832560988180)) (node (lf 123705863954585) (lf 1540279456911376406) (lf 3219847) (lf 123705863954585)) (node (lf 97318524510351) (lf 139103053717661) (lf 105565330604086) (lf 97318524510351))) (node (node (lf 96217938911367) (lf 103366643761306) (lf 1761463) (lf 96217938911367)) (node (lf 50031738740763) (lf 963880284776317062) (lf 3506491) (lf 50031738740763)) (node (lf 1859747) (lf 123709622509769) (lf 10201374744) (lf 1859747)) (node (lf 1466419) (lf 1941733) (lf 138550948364346) (lf 1466419))) (node (node (lf 10182981059645284720658) (lf 139101174472891) (lf 1711436585663037500) (lf 10182981059645284720658)) (node (lf 8043492070650799079562) (lf 15906611405) (lf 3342663) (lf 8043492070650799079562)) (node (lf 783718705347707014) (lf 1794139) (lf 100066161770526) (lf 783718705347707014)) (node (lf 7852204085) (lf 1941613) (lf 1597546) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 1515577) (lf 16175136944) (lf 835685)) (node (lf 118208171548823) (lf 106115557171361) (lf 3178773) (lf 118208171548823)) (node (lf 157232243359766) (lf 7852433429) (lf 3309933) (lf 157232243359766)) (node (lf 7315234859) (lf 68725987057693) (lf 868387) (lf 7315234859))) (node (node (lf 9597722763) (lf 9150418326558640242840) (lf 139104933028053) (lf 136355548954736)) (node (lf 972878685320454292) (lf 1679561) (lf 3326245) (lf 972878685320454292)) (node (lf 123708011454621) (lf 14430134423) (lf 3539325) (lf 123708011454621)) (node (lf 96768768688294) (lf 193520556802136) (lf 15369420854) (lf 96768768688294))) (node (node (lf 3422724115) (lf 35738222026781) (lf 1693419988130267192) (lf 3422724115)) (node (lf 102814874558611) (lf 127557845983430) (lf 3408193) (lf 102814874558611)) (node (lf 1482915) (lf 119311441666201) (lf 86871887822876) (lf 1482915)) (node (lf 63225610002451) (lf 57731273252903) (lf 12885737536) (lf 63225610002451))) (node (node (lf 117108525703317) (lf 139100906021021) (lf 139104664395965) (lf 117108525703317)) (node (lf 1279072873654468628) (lf 1654926) (lf 3408215) (lf 1279072873654468628)) (node (lf 7046897705) (lf 1558295504352788506) (lf 123155906297886) (lf 7046897705)) (node (lf 16443154611) (lf 139104396091565) (lf 16644595832) (lf 16443154611)))) (node (node (node (lf 1597587) (lf 66524816023577) (lf 1666395641519816754) (lf 16108003440)) (node (lf 100615985488007) (lf 106115490054304) (lf 3375385) (lf 100615985488007)) (node (lf 87971601793174) (lf 14832836821) (lf 3309941) (lf 87971601793174)) (node (lf 15906218155) (lf 139103053766869) (lf 16644333688) (lf 15906218155))) (node (node (lf 13624270987) (lf 1414163272302936090) (lf 9150688575524852891828) (lf 13624270987)) (node (lf 32437673631771) (lf 1876173) (lf 3424567) (lf 32437673631771)) (node (lf 1008911880453079196) (lf 66526963769431) (lf 10939990040) (lf 1008911880453079196)) (node (lf 106114751783085) (lf 15101264032) (lf 136351656640566) (lf 106114751783085))) (node (node (lf 14161191059) (lf 33539064438813) (lf 16712114409) (lf 14161191059)) (node (lf 120409073885339) (lf 14698504331) (lf 3547567) (lf 120409073885339)) (node (lf 1026919682631073954) (lf 136903762026649) (lf 119857237147676) (lf 1026919682631073954)) (node (lf 133603213615283) (lf 136905372803273) (lf 14362001475) (lf 133603213615283))) (node (node (lf 47830836387863) (lf 139101174472877) (lf 139104597278908) (lf 47830836387863)) (node (lf 121506572230805) (lf 925793) (lf 3359067) (lf 121506572230805)) (node (lf 15637749927) (lf 120960977617098) (lf 131951999451166) (lf 15637749927)) (node (lf 16443220149) (lf 925803) (lf 14362165334) (lf 16443220149)))) (node (node (node (lf 10134610055) (lf 106115288719529) (lf 2007157) (lf 16241279078)) (node (lf 7896026202252887867526) (lf 614467) (lf 3522845) (lf 7896026202252887867526)) (node (lf 88521357631641) (lf 9003002018649834406036) (lf 3449251) (lf 88521357631641)) (node (lf 15906218125) (lf 123709890928797) (lf 15369355310) (lf 15906218125))) (node (node (lf 112161729912970) (lf 102816351084699) (lf 2040023) (lf 112161729912970)) (node (lf 50031738724379) (lf 1468229558381068294) (lf 3277113) (lf 50031738724379)) (node (lf 417827) (lf 12691900403601495457816) (lf 10201096216) (lf 417827)) (node (lf 132504104607919) (lf 893029) (lf 117660227125306) (lf 132504104607919))) (node (node (lf 12013756563) (lf 68723570745373) (lf 16712016057) (lf 12013756563)) (node (lf 120409073901723) (lf 893005) (lf 3293509) (lf 120409073901723)) (node (lf 88859811084653856798556166) (lf 136903761928345) (lf 131951865233436) (lf 88859811084653856798556166)) (node (lf 8929043885775664726162) (lf 1117020815994978472) (lf 1876163) (lf 8929043885775664726162))) (node (node (lf 47830836371463) (lf 9298023808193998979228) (lf 3187075) (lf 47830836371463)) (node (lf 8117414157133615939724) (lf 133605361361107) (lf 3318163) (lf 8117414157133615939724)) (node (lf 1044936280432255142) (lf 1810525) (lf 12483584058) (lf 1044936280432255142)) (node (lf 1396146674501828630) (lf 876591) (lf 14630568026) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 12416639143) (lf 132506990739632) (lf 15033253984)) (node (lf 118207768879251) (lf 21475369020) (lf 3514795) (lf 118207768879251)) (node (lf 157232243359766) (lf 8929188018558074372242) (lf 3514795) (lf 157232243359766)) (node (lf 783720904639398026) (lf 68725718605853) (lf 15033720928) (lf 783720904639398026))) (node (node (lf 13356032135) (lf 106115288604825) (lf 139104664576213) (lf 16643981418)) (node (lf 828750302635278484) (lf 1459221260487196738) (lf 3522847) (lf 828750302635278484)) (node (lf 123708011454623) (lf 1540278906820018198) (lf 3375485) (lf 123708011454623)) (node (lf 97318524477583) (lf 139103053652125) (lf 13087719478) (lf 97318524477583))) (node (node (lf 10671480967) (lf 846779546229620890) (lf 136355683942582) (lf 10671480967)) (node (lf 87421711769747) (lf 14564270279) (lf 3522875) (lf 87421711769747)) (node (lf 10773348927599370633250) (lf 136904298930391) (lf 10201382936) (lf 10773348927599370633250)) (node (lf 63225610018867) (lf 2007269) (lf 13087801408) (lf 63225610018867))) (node (node (lf 10182981059645553156114) (lf 103916399665309) (lf 1711436585662906428) (lf 10182981059645553156114)) (node (lf 8043618171440365453450) (lf 15906480269) (lf 3293515) (lf 8043618171440365453450)) (node (lf 819747502366670982) (lf 1558296054712647754) (lf 102265185058846) (lf 819747502366670982)) (node (lf 12416622771) (lf 68726792233005) (lf 16107724912) (lf 12416622771)))) (node (node (node (lf 1335435) (lf 35737953558553) (lf 1990771) (lf 1876070)) (node (lf 100615582834823) (lf 106115557105825) (lf 3277077) (lf 100615582834823)) (node (lf 88521357615255) (lf 14564368595) (lf 3285391) (lf 88521357615255)) (node (lf 7315365933) (lf 123709890978005) (lf 1335402) (lf 7315365933))) (node (node (lf 13624254603) (lf 1531963) (lf 139104933028021) (lf 13624254603)) (node (lf 1269787) (lf 1745097) (lf 3162407) (lf 1269787)) (node (lf 123708011454617) (lf 972895731106496662) (lf 3383707) (lf 123708011454617)) (node (lf 96768768688270) (lf 123709890961569) (lf 12214648886) (lf 96768768688270))) (node (node (lf 1812127763) (lf 68723839311931) (lf 1693419988130136120) (lf 1812127763)) (node (lf 120407060603027) (lf 1663051) (lf 3440961) (lf 120407060603027)) (node (lf 1417385) (lf 136903762043033) (lf 10940022812) (lf 1417385)) (node (lf 92487031319405306755432466) (lf 6913024071) (lf 12885770304) (lf 92487031319405306755432466))) (node (node (lf 954862087519248530) (lf 106115557138589) (lf 139104127525053) (lf 954862087519248530)) (node (lf 10478164998020038606868) (lf 1622158) (lf 3424599) (lf 10478164998020038606868)) (node (lf 860201) (lf 121510733439131) (lf 15369224222) (lf 860201)) (node (lf 12685090997) (lf 139104127393965) (lf 16913031292) (lf 12685090997)))) (node (node (node (lf 873787397950750854) (lf 94300641436780481642561560) (lf 16443662547) (lf 16913309820)) (node (lf 118208171532423) (lf 106115489988768) (lf 3391773) (lf 118208171532423)) (node (lf 87971601793166) (lf 16443482325) (lf 3375481) (lf 87971601793166)) (node (lf 12685025453) (lf 139103053766861) (lf 16912769148) (lf 12685025453))) (node (node (lf 11476885643) (lf 1414162721943142426) (lf 9298262528114529304756) (lf 11476885643)) (node (lf 50029859676187) (lf 1876181) (lf 3506487) (lf 50029859676187)) (node (lf 1008911880453079192) (lf 53332287348761) (lf 100065759117336) (lf 1008911880453079192)) (node (lf 132503030849709) (lf 125359560868002) (lf 138550679928886) (lf 132503030849709))) (node (node (lf 10403111059) (lf 68723570860077) (lf 16712114393) (lf 10403111059)) (node (lf 102815008776339) (lf 981896882577490058) (lf 3178821) (lf 102815008776339)) (node (lf 1368103) (lf 136904298930377) (lf 123155772080156) (lf 1368103)) (node (lf 102816619585683) (lf 136905372803241) (lf 14362894422) (lf 102816619585683))) (node (node (lf 47832447000599) (lf 139101174472861) (lf 139104060407996) (lf 47832447000599)) (node (lf 121508719763613) (lf 1728595) (lf 3391835) (lf 121508719763613)) (node (lf 12416589993) (lf 120960977617050) (lf 136350046027806) (lf 12416589993)) (node (lf 1499191) (lf 925799) (lf 131955757547606) (lf 1499191)))) (node (node (node (lf 11208351879) (lf 106115288719513) (lf 68727597867123) (lf 16643981414)) (node (lf 7896026205551422750854) (lf 1630403) (lf 3359007) (lf 7896026205551422750854)) (node (lf 106113677910173) (lf 1761367) (lf 3506553) (lf 106113677910173)) (node (lf 1433647) (lf 139103322218701) (lf 11677777966) (lf 1433647))) (node (node (lf 96217938911371) (lf 846779546229620890) (lf 2039991) (lf 96217938911371)) (node (lf 32437673615379) (lf 14430052551) (lf 3326265) (lf 32437673615379)) (node (lf 1368227) (lf 123709622509781) (lf 13087473688) (lf 1368227)) (node (lf 132504104607917) (lf 958565) (lf 119859250413626) (lf 132504104607917))) (node (node (lf 14161240211) (lf 106115557187765) (lf 1121530463204868280) (lf 14161240211)) (node (lf 120409073868947) (lf 14832738507) (lf 3342661) (lf 120409073868947)) (node (lf 100617059377319) (lf 9150593986187843240136) (lf 138548935098396) (lf 100617059377319)) (node (lf 7852171315) (lf 7315742763) (lf 835651) (lf 7852171315))) (node (node (lf 47832447049751) (lf 1581121) (lf 3260675) (lf 47832447049751)) (node (lf 8117414155484147122316) (lf 120410819158163) (lf 3375457) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 53332555817045) (lf 12886237248) (lf 58827831894059)) (node (lf 1396146674501730326) (lf 843823) (lf 14630600794) (lf 1396146674501730326))))) (node (node (node (node (lf 1335431) (lf 12282290327) (lf 132506990739632) (lf 136354475212896)) (node (lf 87421443301511) (lf 21475369016) (lf 3547567) (lf 87421443301511)) (node (lf 19193389082) (lf 8929206034056095482002) (lf 3539297) (lf 19193389082)) (node (lf 837764100167843978) (lf 68725987057749) (lf 835619) (lf 837764100167843978))) (node (node (lf 1138699) (lf 136902151184553) (lf 139104664576181) (lf 16912449642)) (node (lf 972865490711134356) (lf 1679555) (lf 3195173) (lf 972865490711134356)) (node (lf 106113677893785) (lf 14564384967) (lf 3391869) (lf 106113677893785)) (node (lf 96218744414351) (lf 8265136760400524181660) (lf 117659958689846) (lf 96218744414351))) (node (node (lf 11745222791) (lf 102816283967642) (lf 2039929) (lf 11745222791)) (node (lf 87421711769739) (lf 15638012103) (lf 3350935) (lf 87421711769739)) (node (lf 1384611) (lf 123709622509721) (lf 10201415704) (lf 1384611)) (node (lf 63225878454323) (lf 7047274567) (lf 119859653066816) (lf 63225878454323))) (node (node (lf 99516339626131) (lf 139100906021045) (lf 1711436585126035516) (lf 99516339626131)) (node (lf 8043618172539877081226) (lf 13624729743) (lf 3342667) (lf 8043618172539877081226)) (node (lf 1384489) (lf 1558296054712647706) (lf 13087522846) (lf 1384489)) (node (lf 12685058227) (lf 110016382146554406048989228) (lf 16241279043) (lf 12685058227)))) (node (node (node (lf 1597579) (lf 66524816023607) (lf 64329148424243) (lf 868453)) (node (lf 100615985488019) (lf 106115288670369) (lf 3326229) (lf 100615985488019)) (node (lf 88521357615247) (lf 14832804051) (lf 3359091) (lf 88521357615247)) (node (lf 11879686315) (lf 123709890977997) (lf 16107462768) (lf 11879686315))) (node (node (lf 10403045515) (lf 1414163272303001642) (lf 136905641074869) (lf 10403045515)) (node (lf 17044376608787) (lf 1876169) (lf 3162419) (lf 17044376608787)) (node (lf 864779649745649816) (lf 1777753) (lf 86871619387416) (lf 864779649745649816)) (node (lf 96768768655502) (lf 15101296856) (lf 12214681654) (lf 96768768655502))) (node (node (lf 10403094675) (lf 33539064504349) (lf 13872496542763149099064) (lf 10403094675)) (node (lf 102814874558603) (lf 12175328511995280900106) (lf 3506497) (lf 102814874558603)) (node (lf 1482921) (lf 136904298930389) (lf 102265050841116) (lf 1482921)) (node (lf 102816619602099) (lf 1908841) (lf 131954281152576) (lf 102816619602099))) (node (node (lf 1237015) (lf 139101174472885) (lf 139104597410012) (lf 1237015)) (node (lf 1279072875734867994) (lf 13557612686) (lf 3539287) (lf 1279072875734867994)) (node (lf 11879653543) (lf 121510733373595) (lf 10604036126) (lf 11879653543)) (node (lf 16443187381) (lf 1080994217999302828) (lf 123159664394326) (lf 16443187381)))) (node (node (node (lf 319495) (lf 106115288719541) (lf 16443662515) (lf 868454)) (node (lf 118209782210711) (lf 106115221553312) (lf 3440925) (lf 118209782210711)) (node (lf 87971601760398) (lf 14832803989) (lf 3408249) (lf 87971601760398)) (node (lf 15906250925) (lf 139103053766813) (lf 13087653934) (lf 15906250925))) (node (node (lf 13624369291) (lf 103916399648939) (lf 9298276040562678857908) (lf 13624369291)) (node (lf 50029725442067) (lf 1026937276964864194) (lf 3522871) (lf 50029725442067)) (node (lf 1008911880453062808) (lf 66526426882073) (lf 102264782405656) (lf 1008911880453062808)) (node (lf 106114751783081) (lf 1089996469384528034) (lf 105565599039546) (lf 106114751783081))) (node (node (lf 12013723795) (lf 68723570860061) (lf 16712114361) (lf 12013723795)) (node (lf 120407194820755) (lf 7315497035) (lf 3195205) (lf 120407194820755)) (node (lf 56628540203047) (lf 123709622395033) (lf 10469818396) (lf 56628540203047)) (node (lf 133603213598867) (lf 132506789159081) (lf 14631329882) (lf 133603213598867))) (node (node (lf 47830836371475) (lf 139100905971869) (lf 1139544861982818492) (lf 47830836371475)) (node (lf 6936696433977169445004) (lf 63228026216531) (lf 3440987) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 120960977551514) (lf 11678277678) (lf 15637815465)) (node (lf 31339772698647) (lf 925743) (lf 136353804124246) (lf 31339772698647)))) (node (node (node (lf 13355835527) (lf 106115288703129) (lf 68727329415253) (lf 16912449638)) (node (lf 1253401) (lf 1663171) (lf 3408159) (lf 1253401)) (node (lf 123705863954589) (lf 1540279456911474758) (lf 3539321) (lf 123705863954589)) (node (lf 3154468903) (lf 123709890863261) (lf 11677810734) (lf 3154468903))) (node (node (lf 10671480971) (lf 103366643826858) (lf 1990871) (lf 10671480971)) (node (lf 32437673615371) (lf 13490512007) (lf 3359035) (lf 32437673615371)) (node (lf 1400995) (lf 136903762043093) (lf 117657945423896) (lf 1400995)) (node (lf 132504104607913) (lf 1876195) (lf 12483084346) (lf 132504104607913))) (node (node (lf 14161436819) (lf 106115557187757) (lf 2072701) (lf 14161436819)) (node (lf 120409073868939) (lf 15906480331) (lf 3211591) (lf 120409073868939)) (node (lf 96218610196615) (lf 9150593986187843240088) (lf 10603487262) (lf 96218610196615)) (node (lf 4094107701) (lf 59930565173323) (lf 1597542) (lf 4094107701))) (node (node (lf 84022336846697872777953286) (lf 175926223011896) (lf 3326211) (lf 84022336846697872777953286)) (node (lf 1302559) (lf 120410953375891) (lf 3408225) (lf 1302559)) (node (lf 102816082665643) (lf 53332555817037) (lf 1597603) (lf 102816082665643)) (node (lf 1396146124410372118) (lf 1974385) (lf 131956025983066) (lf 1396146124410372118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfde30c83f70b39 0xfdc1fa83fd0b41 0x1276296849c87ef 0x18b608285a18992) (w 0x1512317c03105d5 0x14b426446318672 0x18d62d082848c67 0x134231bc0c30209)) (q (w 0x18e614384d1890e 0x18c630e86310c05 0x128c1438485099d 0x18f628d85188c77) (w 0xa1c225863f899a 0xd2e1a582b68c83 0x1464280c51b0a01 0x190e24e84fc8a33))) (q (q (w 0x186225fc52d097d 0xbcc2b9464585e6 0x192617986208c8f 0xddc325c02f05d5) (w 0x121c252464d85a6 0x193e03e8636894b 0x45a328c2b905d9 0xfe430c4653810e)) (q (w 0x30c08343f387e6 0x5040eb80148c33 0x12be29084ae8cab 0x7e232bc0970231) (w 0xb1c1ed4659841e 0xa0612682808cb7 0x11c232ec0710211 0x132232fc1910326)))) (q (q (q (w 0x12840844661897e 0xa142d081088cc7 0x199610f81528b43 0x13fa333c3570765) (w 0x45a334c5270a52 0x12408a466b8116 0x17542c080148cdb 0x140e28285028b03)) (q (w 0x6fc14b45d5899e 0x120e24184b28cdf 0x19c629385290995 0x34400a4673850a) (w 0x14b42794675819a 0x130233cc4fd0cef 0x19ee24f84c18a52 0x16e42bd86750b79))) (q (q (w 0x175c2c180148af7 0x15ec06980cb019e 0x16542f680148af7 0x17142be80148b07) (w 0x16142ec80148afb 0xadc1ce83b08b0b 0x16e61d9835706a2 0x17161ce8399056d)) (q (w 0x9cc23a81970529 0x176611286648baf 0x17b61ca82d106ed 0xec21a0c3410695) (w 0x4c070434b8722 0xa841b940e1801e 0x14b42584665853e 0x19f631f844c8ceb))))) (q (q (q (q (w 0x12d233fc6750991 0x1a0625181fd090a 0x1a0e1e183c508dd 0x1284342c51b09d9) (w 0x13a2344c3230d0f 0x120c25044e98a5a 0x16942bc80148d17 0x1a360d982948af3)) (q (w 0xe5415b468f84e6 0x1a462948526872b 0x129a242c4850945 0x128e0a284b90a46) (w 0x364253c03f0229 0x18542ca85d88973 0x40a349c25f04c6 0x135415246958d12))) (q (q (w 0x4fc0a0823e89ab 0xf0c1e284708d2f 0x176634b85d90d33 0x176430a859502a5) (w 0x12aa2cac21f044a 0xdd2240c1450902 0xf408a44ab80b2 0x1a5e04081128c2b)) (q (w 0x63c11f469b81aa 0x90234ec25f0522 0x1754142469f84c6 0x16640c085848bab) (w 0x1a8e01e81188d43 0x12408c46a581b2 0x1aa60dd82908d4f 0x13ac355c52909e9)))) (q (q (q (w 0x406345810089d7 0x198a356c3e90811 0xb0a259c4b30a36 0xfd42f24663853a) (w 0xb0c17646af8bbe 0xbdc2fd46b18082 0x92c2ae46b38c36 0x92c2ab46b5849a)) (q (w 0x64c0d546b78b7e 0x18ec08446b98812 0x15dc2cb80148c77 0xc5c079806c8aef) (w 0x6040d6406d809e 0x58e09e816281e7 0x1aee1fc83f50c41 0x1af60ae81b7035d))) (q (q (w 0x16fc2b780b30aad 0x9740e7823e8d7f 0x1b0e164840a8d83 0x16662cc83fb0c09) (w 0x155430483850bf1 0x5340a8822a8aab 0x182626482868bf3 0x14b428744898912)) (q (w 0x14b60bc840a8a1f 0xba2362c2c105d9 0xa0a363c29d053e 0xcb2338c4650ce2) (w 0xde416882e70682 0x1142042c2ff010a 0xf0c1f843418a2a 0x1b2e01182ec8d93)))))) (q (q (q (q (q (w 0x7960f281ed0481 0x1442366c3390899 0x132414245118a52 0x11ec23c80008d9f) (w 0x11ee16982ea88f3 0xbb2368c1bb0815 0x12ac08c46d3804a 0x63c0c344ab81ae)) (q (w 0x1b5e12682848dab 0x6ba339c67308c9 0x12c236ac1b10daa 0x4fc0d844898912) (w 0x1b5636a84b1827a 0x1b66106820f0a91 0x53c0df82790521 0x36c1ba4279829a))) (q (q (w 0x121e24384c48db7 0x1192262c3e308cd 0x84436646dd883a 0x1b7e02482ea8d9b) (w 0x11ca370c20f050d 0xeda371c41b0492 0xe4c1ca43b78882 0xe5615e82e88727)) (q (w 0xdd2080c10103f5 0x6540d646e581ba 0x5bc0d641958322 0x5bc01081648dcf) (w 0x6c2374c1ad0362 0x8c2375c6d5006a 0x86c14846ed8392 0x1bc618a84748ddf)))) (q (q (q (w 0x1bce14f82a106f1 0x15da37ac41b0899 0x194a37bc0450092 0x98c2394653808a) (w 0x5ee163817a8df3 0x4622e8c2110ba1 0xe3c15b437186e2 0x1bf618982b68df7)) (q (w 0x100c204817707b5 0xcf41a182b68dff 0xd561aa82b68e03 0xeba37dc38d0df5) (w 0x12417747018e02 0x14f429980148e07 0xa5c0f682948a67 0x11ac0f984368e0b))) (q (q (w 0x51e0a38014886f 0xb0a383c25f0485 0xefc1da417b82f6 0x17562ea83aa876b) (w 0x412321c6430755 0x14a424f470980e6 0x12ce25981fa8e17 0xfc233ec67d0505)) (q (w 0x49c14943f185c6 0x1c2e38584f48e1b 0xd461ab8351056d 0xd521abc213050d) (w 0x65c1f8434f869e 0x8fa1aac40b0806 0x412387c1eb03e6 0xcd434447118166))))) (q (q (q (q (w 0xda2344c70900e6 0x1b9c0d847138702 0x192e01b864a8dcf 0x19e61b386790755) (w 0xb3c23f84c709cd 0x70c0fd44e78002 0x1a2e34581fa8e2b 0x140627685010755)) (q (w 0xc84343c6870211 0x1a5603e86948e2f 0xa4a26ec4dd0549 0x13fc1d5471984ea) (w 0x1c32293c5270a52 0xfc08c470d84ea 0x1c7609685b88e37 0xba225bc4d3096d))) (q (q (w 0x29a38fc2eb003e 0x128408240a7810e 0xeba276c4ed0a36 0x6fc148451b865e) (w 0xba438f82c28e43 0x1c8e03e81048587 0x144a392c2e3075d 0xa9421084db09f6)) (q (w 0x136e26d82a48843 0xde2289c2130505 0x18cc279472781be 0x18ce03e81fa89e7) (w 0x41a394c2610481 0x13d627a8529093e 0x2d4083472b86ce 0xed60a183b48e5b)))) (q (q (q (w 0x10ca181c2a10605 0xf1421a4433878a 0x76e0a081da886b 0x61a0c1c13f0305) (w 0x4fc0c24187827e 0xc161508304830b 0x592183c2a1060d 0xf0432d4165827a)) (q (w 0x10c61e284308cb7 0xb520ecc14103b1 0xf0c1f742d5853e 0xf661e083d887df) (w 0x1bda1edc3c107b5 0x50c1db46f7807e 0xede18a84368287 0xb3a1e8c3b907a1))) (q (q (w 0x4ec0e642cf8536 0x7361dd83e68277 0xaea09cc13902b5 0x1a4c2ca415b8532) (w 0xf9e25886e88577 0x5ea21bc03f08f5 0xa6c273417b853a 0x12c600786b08537)) (q (w 0x2042c6f30109 0x11f4000447f88fe 0x51625481448003 0xa9223ec4d70549) (w 0x14a424a42a589b2 0x12662828498892b 0x12b224dc4d30935 0x148c23e44a98a42))))))) (q (q (q (q (q (q (w 0x6286800088fb 0x1382152c50d0549 0x13ec27244ad89f6 0x135e27d84da89a7) (w 0x12f2247c4c7091d 0x131c23f44bd898e 0x4f609e801488ff 0x520a5c14b0029)) (q (w 0x50400a413f827e 0x5260a480148283 0x52263c5610029 0x164400a44d98b12) (w 0x13862c7801489b7 0x52272c54d0029 0x163400a44e78b26 0x1e0038152802b))) (q (q (w 0x54a006c00d02a5 0x15fc0a940118022 0x13ee15183b482a7 0x50a282c1730cb5) (w 0xf141db41438546 0x54e2ed8152876f 0x13621e2c567098d 0x17a426d44c78bbe)) (q (w 0x136e2f284e089b3 0x139a270c55109c9 0x178c00a44e58bd6 0x139e13185d8802b) (w 0xa12258c0030961 0xf6c205450d89a2 0x14863648197029a 0x1c0a045238dfe)))) (q (q (q (w 0xfe42ce4529801a 0xb8c204454d8b3e 0x158603884b28aa3 0xb0a2bfc0730211) (w 0x18f4228458985a2 0x163e05a87228b1b 0x12ca2c8c3e90dfd 0xcc16a44b380fa)) (q (w 0x1b222c9c2ed05d2 0x1656201840b032e 0x1676264849d020d 0x3400880070aed) (w 0x39600280e48aef 0x11d22ecc26308e9 0x89c2bb45db85be 0x118232dc59b0442))) (q (q (w 0x1a441b2841107be 0xc33182ec87bf 0x1ac616a86938066 0x96433946e98586) (w 0x4f2339c41d070a 0x1b8c226472f803a 0x13a426885150506 0x13241ab46e389de)) (q (w 0xa52399c49d0e63 0x56a39ac1bd04be 0x11ba39bc47f09c6 0x7cc21947398856) (w 0x15da39dc46f08ea 0x5ac1e845778b36 0xe8c1d282b682d7 0xf461668364874b))))) (q (q (q (q (w 0x11322cdc2c70805 0x11920b5c44902d6 0x98c12145278a4e 0x1cfe03e81088e7b) (w 0xeaa3a0c24b0ba9 0x79c0ed47438716 0x90a3a2c2470486 0x1741824747819e)) (q (w 0xfa439d474986ee 0x1d2e1f4846e8e77 0xcfe1a4833f056d 0xd261ad8353056d) (w 0xdd21a9c74906e5 0x99c2394749819a 0x16c0ed474d885a 0xeba3a7c23f0486))) (q (q (w 0x5d420547518722 0x7ce0f984348ea7 0x141a21ac19908e5 0x1c408247558c72) (w 0xb8c16f83728eaf 0x1d661f5847086e7 0xb0a3adc25f0521 0xd4a3aec2e9058a)) (q (w 0x13439b435385a2 0xd941b380190052 0x1972026c321063e 0xb4c1744737893a) (w 0xe4c39c82b68ebf 0xc7c00c815a8e73 0xbdc026415b8642 0x146628c83aa809b)))) (q (q (q (w 0x8fa3b0c2ad074d 0xb7437e476384c6 0x1d9616f84028dfb 0x1d9e15b83d30b29) (w 0x1da617780370229 0xa52290c2df0a41 0x1dae0de84090332 0x1bfa3b2c7650b29)) (q (w 0x75c12345218a42 0x42e385810a8edb 0x1323b7c1f10155 0xeac27e84e90cee) (w 0x1bd610586f4809b 0x1d223b8c2fd06e9 0xac439d47498602 0x1dce15883ee8e77))) (q (q (w 0xc823bac2bf05d9 0xbdc18f477785ee 0x19f620e867c8ef3 0x1c5a3bdc6550481) (w 0xc9238bc07305ee 0x1bfa3bec36509d6 0xe3c1a9477f85be 0xaac162859286a7)) (q (w 0x1e062138472871f 0x1e0e15b82e30805 0xea3c2c38b0a4d 0xe0c3a042e185c2) (w 0x1e260c082428f0f 0x1e2e12c838b0ba9 0x119a3c6c2130b65 0x2fc23f478f84ae)))))) (q (q (q (q (q (w 0x78c2324791817a 0xe7c1cd82b683c7 0x90c0f382468737 0x1b3e12586ce83cf) (w 0x16ac008800d0af1 0x16bc1fc85ac8af3 0x16c41fa85ac8f27 0x1e5e0dd81aa8f2b)) (q (w 0x100a2bcc0070af1 0xe04026479988b2 0x1e760da81ac8f37 0x1e7e06b80810231) (w 0xc0a3d0c04105dd 0x5940d847a3861a 0xe041d547a58dce 0xf761ee84628f4f))) (q (q (w 0xdd23d4c27708e5 0xbb2186c313061a 0x106422247ab8092 0x13ac18f47ad876a) (w 0x74c11f44eb86d6 0xd7c15683608f5f 0xd862d5857886bf 0xa4a2bcc225052d)) (q (w 0x1ec613685ab843e 0xf6a3d9c1d70481 0x1ed616382c30876 0x8fa3dbc17302c9) (w 0xdd23dcc24300b6 0x6d420447bb8726 0x1efe02b81408f7b 0x1e940b2814d030d)))) (q (q (q (w 0xd63d280350daa 0x1f0609f813d0361 0x1c0e14e829f0e05 0x4da3e1c0490d89) (w 0xe43d247c58376 0xfc3b447c785d6 0x130c24c80ee8ed3 0x7240fc47c98462)) (q (w 0x1d6e0de875a83f3 0x136a0f9c46b03e5 0xc3c1bb446b85e6 0x26a182c727060a) (w 0xfba26dc0030016 0xb1c1764727832e 0xfb423a47cb8b2a 0x1f36163866287db))) (q (q (w 0x100a3e7c2c50cc5 0x1f419047d187a6 0x191632286028fa7 0x1a3eac4b30ad5) (w 0x45a3ebc1b70366 0x1a5a3ecc0870086 0x4f40d547db81ae 0x54c0068007027e)) (q (w 0x1f7e19986788fbb 0x6b40d5802f0e5d 0x1f723f0c7b90e5f 0x1f8412147dd8022) (w 0x1c00683c48fc3 0x15b62b680110ada 0x11d423883150865 0x34008857c8fc7))))) (q (q (q (q (w 0x10223f2c5c9000e 0x146422647e78326 0x7402481628a33 0xde602f837882c7) (w 0x1fa60ba81710355 0x1d3a3efc2f70fbd 0xc3c18147eb84d2 0x1bc63788432861f)) (q (w 0x1ef221ac43508dd 0x65412147bd87d6 0x1bc4218419582fe 0xe041c1855c8863) (w 0x1bc632486048abb 0x15742a9838b0c01 0x45401882428abb 0x14043bb47ed81b2))) (q (q (w 0x131634884c48a03 0xfba3f7c25d0525 0x1fc6239847105c6 0x15523f9c267047d) (w 0xed420c45558aba 0xed600987b300ba 0x106421f836d061d 0x6c01081ae86db)) (q (w 0x6e40da856c8abb 0x1ece1fc856e8adb 0x1fd60d78031030d 0x11c23fbc2630521) (w 0x15c23fcc42d04ce 0xf543a947b38f66 0x1fee11387f68ea7 0x102a3fec3d50815)))) (q (q (q (w 0xbdc3be47ff8372 0x14cc19b84e48efb 0x20060cc84088a67 0x200e19983370a81) (w 0x200c2a483350c0d 0x17bc19c853e8a93 0x151a2a4c5490bee 0xa422f7c605066a)) (q (w 0x6aa2fbc1b304e6 0x1043e340318062 0xc601881ae8c0f 0x6ba3e3c3510765) (w 0x1f2a401c17702e6 0xb5417547cb8556 0xba2403c2ab100b 0xff430b46fd8dfa))) (q (q (w 0x1bc420581bb0b3e 0x178c30886fd0592 0x1241fb459f875a 0x1bc42bf85708de3) (w 0x129409b83970ece 0xd7c2cf83ab0a0e 0xcbc2a3837b0be6 0x164c18982ed0c0a)) (q (w 0x18441d686fd0556 0x69c123435f8bc6 0x15fe04781d50232 0x1efa079c03d01e5) (w 0x167e12082430302 0x1bc611482610525 0x2ae1ed82c90155 0x7ca0a1c3bf0285)))))))) (q (q (q (q (q (q (q (w 0xb417041f3862a 0xc561e183f085c3 0x1bc21dfc1270f61 0x4429443f1824e) (w 0x1bc614e87b48a53 0x1622303c0030c0d 0x54c29445898556 0xed60eb83b48a53)) (q (w 0xb5237ec19307dd 0x45a1b7c03706de 0xc07240218042 0x1ec62fc829081cb) (w 0xa42012c0250f6d 0xa423dac21704de 0x202e3ee8809842e 0x1012406c2ab0d91))) (q (q (w 0xf6a407c3c10786 0x201c331480d901a 0x204e01c82ea9023 0x44a40ac41d0f09) (w 0x47438c48178112 0xa2614484708e33 0x1f0240cc0450ee9 0xf1240dc08f0126)) (q (w 0x1b2a1e2c0470082 0x443e0481d808e 0x54c3eb800d103f 0x8223ebc1b3036e) (w 0x14b41154821846e 0x6bc28282ec9047 0x97c12e87dc8a0b 0x209e02a8240904b)))) (q (q (q (w 0x11d2377c1bf0ddd 0xf5c205482987d6 0xfac21887589057 0x51612d81448863) (w 0x6a60d48201047d 0xa4212dc1cf0a51 0x20b612e86c10342 0x1d763ae829d05d1)) (q (w 0x902417c1a305d5 0x11fa1bcc0dd06f2 0x3ba058c0b1015e 0x73c11e40298052) (w 0x32c11e40ef84ca 0x1dcc219483184c2 0x3ba3b9c7f10fc6 0x65c3f140ef819e))) (q (q (w 0x203420548338ee6 0xeac33486dc901b 0x1b7606e872e8cd3 0x7ce0f983ad08b9) (w 0x9020fdc1c903f5 0x124282483584ce 0x3400380148a0b 0x1ee241bc6110022)) (q (w 0x1c09f483982fe 0xfec2f1483b8022 0xfec30b45978b2e 0x2cc2a9483d87fa) (w 0x21061fd8836907f 0xb142a683fb06bd 0xd242398313056e 0xfa4200845d0876))))) (q (q (q (q (w 0xa4c2cb84710786 0x15da1afc2910d52 0x1aa41af842d1082 0xd7e14881bd0e42) (w 0x9cc26383f9106d 0xf0c201457784de 0x9bc00385978782 0x32390c35f04e6)) (q (w 0x9bc2bb88418b2e 0x15de390835f04e6 0x9cc2bb85970021 0x1ff21afc35f04de) (w 0x20fa1afc35f037e 0xfec32d45778186 0x54c09e813f0f2e 0x340088007106e))) (q (q (w 0x89c11083c307d6 0xa24202413d86be 0xd7c22d8457027a 0xa2640787dc827b) (w 0xd7e03e80710a7d 0xc00e81870359 0x2ec061854a8787 0x14fe05a854e88af)) (q (w 0x14dc2b280730b75 0x14d403985a68a6f 0x1c263435f86be 0x152e306800d0022) (w 0x55e2d981570c39 0x6ba2b2c07d03f9 0x49408a45a782be 0xe241c384dc8b77)))) (q (q (q (w 0xe260658580870f 0x4e2062c0c50d2d 0x1e4408341398952 0x17cc1fc85f08953) (w 0x5be0b781648cb7 0x131620484c5093d 0x41a34bc12d0f8d 0xac41a94721894a)) (q (w 0x19660aa865886a7 0x95c059838b0f91 0x1f1e23684088f2f 0x2960f681f10149) (w 0x9fa3e4c01d0f6d 0x9fe12580b30c5a 0x104a316c82b056d 0xf4c20543e187c2))) (q (q (w 0x20fe061859c8827 0xf0e20583c30f6d 0xada3fac7f50355 0x210e20486c305c6) (w 0xec41cf834f0765 0x21161c98472873f 0x15a2423c42508e5 0xc4c421456986be)) (q (w 0x106402e836c9087 0x11f4278833a86db 0x14ac26886d68677 0xfcc35d861689e3) (w 0x14ae107828287e7 0x212639f83810c85 0x52425c4a50e7d 0x1d1a426c4c707f2)))))) (q (q (q (q (q (w 0x11c0d847478302 0x21461fc8624909f 0x1324429c49d0e7d 0x215e02381ae90ab) (w 0x15322cec59d050d 0x1a2c39143fb87f6 0xe04232468b80fa 0x6560ca854c90b3)) (q (w 0x1cfa3e9c4e90fa5 0x212c283485b8c86 0x217619983aa9097 0x14d636c878d0a69) (w 0x14e636c85d10a71 0xc741af80750a5d 0x54c006883a8a5f 0x163c1c186428ba3))) (q (q (w 0xadc1f484748b1f 0xccc2c74643874a 0x1e3613488288db3 0x38a414c8510c39) (w 0x2d42ff483b805e 0x83c31d48518ab6 0x137619884dc90bf 0xee61de83b90891)) (q (w 0xe2241fc83f0dc1 0x140714389819e 0x9dc07c40058006 0x1e441c3406980d2) (w 0x189c1c085fc90c3 0x128e251821490c7 0x14a2432c18f0ba1 0x98c34c8773037e)))) (q (q (q (w 0x9ce13984308ee7 0x16aa218c4e70fed 0x17443b145ab84de 0x219e03987108ec7) (w 0x1512434c21b0cdd 0x5441394335866a 0x17743cd861a84e7 0x1e6e2fd861f0b0e)) (q (w 0x170e2e180c30c01 0x154a300c2df0811 0x17ca435c7110c6e 0x31c253486d8bde) (w 0xdbe16e836e894f 0x14ba1e2c0490789 0x4f4139452f83ea 0x1626153858884e7))) (q (q (w 0x15fa02bc057104d 0x484335457f81aa 0x209e10b882c8cd7 0x160a416c80f1085) (w 0x136427084e5102a 0x179c3bc85d289b3 0xfd42ff44e18532 0x64c2e845838bf6)) (q (w 0x80e101823e8ba7 0x1d8a2f3c7e30ba6 0x14441ef47638a52 0x86c3fb43df8d56) (w 0x9042e981930ee6 0x98c3f186990e7a 0xd4c39385d88ee7 0x85c3f743538722))))) (q (q (q (q (w 0x1fbe0ea88308e4f 0x20562ab80bb0bf5 0x1604272833309b1 0x502041c0830b0a) (w 0x15410444d983aa 0x9040d0818101c6 0xcdc2a244e5847e 0x43c11e45818be2)) (q (w 0x64c0d581ad0402 0x85c204880f0fba 0x153437786a90376 0xfcc41e81310b0b) (w 0x210e354854c9063 0x1c5c2b3421d843a 0x15ec1c485e90a7a 0x8043f7823d0e5e))) (q (q (w 0x64c0d5883102c2 0x85c204880f0fba 0x16142a686a90376 0x8742a486ef045a) (w 0x187a100c83d07e6 0x218211ec62707f2 0x15042a185310a76 0x118429b807300f6)) (q (w 0x12943488109020e 0xe26226851f0a2e 0x145e31183f90c35 0x8f432d841d0711) (w 0x58c41487b30a2e 0xf8c0c981ab035a 0x85c204880f0fba 0x153435481bb0416)))) (q (q (q (w 0x8742a486ef0402 0x20820b1c83d07e6 0x57435e81ab0222 0xa34145880f104a) (w 0xfcc41e854d0262 0x20a088c16304c2 0xc411b82090aba 0x203c412815d0356)) (q (w 0xa3414582490a9a 0xfcc41e811104c2 0x2034204408382c6 0x80620481990223) (w 0xa2c0418279051a 0x1fd210bc3f302c6 0x9c43ee821d82ba 0xa34407821704da))) (q (q (w 0x58c41e80830a9a 0x9e4100408387e6 0x1f740bf820282c7 0x203c37786a91012) (w 0x148417442018376 0x8dc104855d02f6 0x57420581ab07ae 0x203c100828b104a)) (q (w 0x81435c417b8376 0x1bbc35488090fba 0x20f42a681bb101e 0xa2c0b1420187e6) (w 0x15340dd817b0402 0x20f41f980830256 0x58e41e854c8107 0x15340dd87050511))))))) (q (q (q (q (q (q (w 0x20c1f9876b10d2 0x219c2b74083907a 0x17c42df85450aae 0x20e220808282f7) (w 0x16fa100c2710d19 0x1562101c5c107f2 0x17f2102c55707f2 0x20a10bc5fb07f2)) (q (w 0x4ac32240838886 0x174c08781a884db 0x202410d87e30ee6 0x6a613186990fee) (w 0x20d4413810d0411 0x6cc0db883304b6 0x98c34c81a9051e 0x4c435d826c821b))) (q (q (w 0x23423586a08353 0x604086819d0352 0x209c10480550d82 0x96c4198835051e) (w 0x1a640b181b70366 0x13920d4c08304c6 0x96c0d4812b06a6 0x1a6414781b3036e)) (q (w 0x20c0b1810d04c6 0x202410d85e6821b 0x98c34c810d0fee 0x1c9c419410d8106) (w 0x98c221810d052a 0x1ef4405410d8106 0x432095c6ef0376 0x1a640b1812b0882)))) (q (q (q (w 0x872086c08304c6 0x6dc14b412b836e 0x1ed409587dc8353 0x58c0dd87bd101e) (w 0x20e041810d07e6 0xc2086c17f0ba1 0xf1c2c6412b82ba 0xfd42e7421b8942)) (q (w 0x15fc104421d8b96 0x196a136c1d5011e 0x1f02138c3330886 0x17b415b42798e06) (w 0x75409f4289857a 0x13aa145c2430482 0xbac166828f8ca2 0xe261cb837486a7))) (q (q (w 0x1a9a235c26b0515 0x86c344408f811e 0xf432b421b8e12 0x13ae1bd85d489cb) (w 0x45408c8089026d 0x2261d48083007e 0x205a08ac3830409 0x6d442045318236)) (q (w 0xf407980ef0dce 0xfcc04481630302 0xfe42e640898f66 0x1f7c32d40ef8b96) (w 0x145c1028383016a 0xb343d040f38882 0x19dc3bc83650572 0xbdc1d584fd09d2))))) (q (q (q (q (w 0x8f413587468a6f 0x196c19985370702 0x3cc22081630a2e 0x18ba044c2170112) (w 0x110c04440f38072 0x11ac1c185568113 0x4c199879b009a 0x177426385f10c36)) (q (w 0x153422183fd0b0e 0x684088404d8112 0x10441e686168a77 0x13a428783df0ef2) (w 0xbdc1d584fd09fe 0x8f428b8381083a 0xccc32d43df8cb6 0x21efc3df0a83))) (q (q (w 0x82c248826d0abe 0x924289828300fe 0x6442680130516 0x1de405c80b5016e) (w 0x1344274867909c2 0x141c27e850105ee 0xeac32d8517040a 0x224077811503ea)) (q (w 0x2132000c083009a 0xf7c000846b0026 0x110422185410112 0x14c42a34001842e) (w 0x14c42a2404d8ae2 0xd5c02683f90ade 0x13bc26884a50c6e 0xa3a026c3330eee)))) (q (q (q (w 0x1dc06180410536 0xfe42c5857100f6 0x1041a94027804e 0x1a8c013856f0186) (w 0xdfc102804d00de 0x145c29b82f70706 0x196c199820301de 0x58c00080830886)) (q (w 0x1362c882b6804f 0x9a03bc3f90a8d 0x6e409540278882 0xaac159877e80f7) (w 0xae403fc59305d2 0x186425086850ef2 0xfe404785710113 0x80c19983f302c6))) (q (q (w 0x432d8027109a 0x23c044856e816f 0x80c28b884d016e 0xccc1f98163004e) (w 0x622180010cb6 0x2013c2130435 0x5740d540018882 0x410b40898372)) (q (w 0x2de3c4828a8003 0xc1205cc08301dd 0x14ea08ac00b05a6 0x82c0bf820902ba) (w 0x75402c867d048e 0x2e41ba884d0a2e 0x1bcc05b824907e6 0x107428b40b98002)))))) (q (q (q (q (q (w 0x92405c837b0a4e 0x8f400086f3016e 0x2e60008163022a 0x4ae28b86690479) (w 0x2e613884430171 0xdd439d82fd0c59 0x6e403d857d0f8e 0x1ee37985c90fca)) (q (w 0x20aa0aec24909d5 0xbf400882b70372 0xdd439d8683109a 0x110c03d811502ba) (w 0x1ef437980b704ce 0x404180b902c6 0x1ee221854107e6 0xadc2ca82c90151))) (q (q (w 0x2e602c82fd00a6 0x151c16882d3002a 0x213208ac3f90c22 0x151416882d30172) (w 0xdd41bb81150c1a 0x19f41bd820b0426 0x1bcc101824d0256 0x1ec077823d0a2e)) (q (w 0x9c404183f30002 0x56c25484e28173 0x161c2df81158ade 0xc8418f80190532) (w 0x4cc052412b85ea 0x11cc044883704ee 0xb4c20d8547030e 0xf342b8841100e6)))) (q (q (q (w 0xbd4221865b07f2 0x161c08a40a580de 0xa6400c86a7014a 0x143c190831f00de) (w 0x141c27e84a509d2 0xbd41bb84430cb6 0xc7a00cc20306ea 0x110c32d8321014a)) (q (w 0xb1405440a585ea 0x69436180a8822b 0x151c0aec11505da 0x86e10582130412) (w 0x2941e3850f0681 0xadc10d86e3063e 0x16417e8053011e 0xfe4169884d00be))) (q (q (w 0xddc221865b0de6 0x3bc1ba82f50d06 0x18f4184816a814b 0x12b4250847d0a12) (w 0xbd40ad812b09be 0x1512095c60b0bba 0x82c109820902ba 0x23c15b812b0dc6)) (q (w 0x17c02c82fd00a6 0xb6405282d3109a 0x3bc28b80190756 0xccc37983ff0752) (w 0xddc1ba84430cb6 0x1ec041873b0d06 0xfcc0b180b90f7a 0x1d0410240198002))))) (q (q (q (q (w 0xdec1cb80ef0406 0x23e125823280a7 0x196c19980530031 0x20c03d80b90886) (w 0x85a000c4410002 0x81200cc44307be 0x37c42640538ce6 0x1e2c102407b81ba)) (q (w 0x296068823d01de 0x81420e86b50f09 0x145c11e820301de 0x1ec052884d019a) (w 0x4041801904e2 0x110c29b865a8033 0x145c102854d0706 0x21340678217107a))) (q (q (w 0xbdc32d40a58002 0x8141c184430cf2 0x29406582170a2e 0x2961388001015a) (w 0x29205cc20b0411 0x81203dc00100f6 0x3bc10b82030f0e 0x2132052c07b0106)) (q (w 0x29600080a5018e 0x4052864b01cd 0xa1a052c27100f6 0x13bc0d284d10172) (w 0xae43e6831f0816 0x153417b835300fe 0x85c41e851701de 0x20c13880ad0cb6)))) (q (q (q (w 0x4052805b00aa 0x198a052c44307e6 0x2ac20540b9822a 0x2e417681a50266) (w 0x151a055c2190412 0x5ea013c3f9004e 0x2ac01385450e66 0x15402d865b0752)) (q (w 0xdec3418011009e 0x3bc06682050e82 0x22405682030106 0x153400c87bd030e) (w 0x1ecc1f9807b107a 0x4325884d01ae 0x11041388443014a 0x66168834e8003))) (q (q (w 0x9e0b080470da9 0x6bc0d881750219 0x1ee0248278809f 0xc12052c181048d) (w 0x1dc2005c00b01be 0xd0c02640ab81ae 0xf043b2404d867a 0xf0429140b98a42)) (q (w 0xd1402640cd8b2a 0x6614f8018809b 0x1bb2068c2ff0dc9 0xb4c0054115815a) (w 0x4ae29785688017 0x4620adc00305a9 0x165c3b3415d89b6 0x5ee0c087a482d7))))))))) (q (q (q (q (q (q (q (q (w 0xada0d2c4390e9d 0x168a109c6130bca 0x30c1b3421b8a72 0xa02136c6370e16) (w 0x8940d44271841e 0x9e629a82868353 0x1d82141c6810209 0x2d43ab428b8556)) (q (w 0x74c0bf8528851f 0xa6e3a3877a8533 0xa6612182990481 0x33c065813f0e5d) (w 0x32c09f823e819f 0xa6e3a3829b0caa 0x1ac2159c181027d 0xb1620482c305be))) (q (q (w 0x4ae1af812b0ac5 0xd143ae85970031 0xb260dd854c8033 0xb2a16cc6870649) (w 0x38437942cb803e 0xc1637d83ae81c3 0x1f7200ec01d02c9 0x6b2113c2270442)) (q (w 0x14fa184c1ab0f92 0x1d3a18fc1050c6e 0xcf63fb82630442 0xcf411086990219) (w 0x4363fb82630ff6 0x88642780410281 0x1a2a19ec3f90c05 0xdaa1a0c1c90166)))) (q (q (q (w 0x6e42a6434385ee 0xd5e385836a86a7 0xd7e0068007103d 0x3cc16a882f0309) (w 0x1044094185831e 0x1ba20c1c183030e 0x102420583e907a6 0x72425943c18d8e)) (q (w 0xf543a9845c878f 0xb2e1658774879b 0x1d721efc2c70b25 0x164c19f87cf02b6) (w 0x50c3d6415b8d8e 0x62c11941438832 0x14d410d418b831a 0x86e1ce873a831b))) (q (q (w 0xbd405684ed0641 0x8ce16f837306ee 0x58a19fc2f706cd 0xb7416a43738612) (w 0xb0c23784118d26 0xf041e984530802 0x18ec07744538876 0x82c3d9812b8256)) (q (w 0x117421d843d0446 0xb52235c42d08a6 0x576175836f02ba 0x11ac0ae80490381) (w 0x11740f6822308e6 0xf0421e814f085a 0x100c1f483eb0876 0x1240b1414f88a6))))) (q (q (q (q (w 0x706008884c82bb 0x20f42a681b90082 0xf041f58597003e 0x11ae1f485930876) (w 0xc237c7a502c5 0x10f423582eb05aa 0x10ec1e083e9030a 0x53e2298403029e)) (q (w 0x4425584690799 0x10ac1e643c18b2e 0x165c3ba8007056e 0xbac16983c1109a) (w 0x53c0ae843b0b12 0xadc1c980aa8783 0x61c0ae846e8157 0x2ac1e9845d03ca))) (q (q (w 0x10f42cb814b01ae 0x10b421d814f0b12 0xdc418d40ab8782 0x211417681f10046) (w 0x1c7c02282b70726 0xf0421680ab1032 0x10dc21d85890b2e 0x1f4439c40ab829e)) (q (w 0x1174200837282bb 0x1c3a681ed030e 0x10ac1e684730b2e 0xbf418d41ed87d6) (w 0x7b40e081f10296 0xb4c2158473079a 0x10f416182b70726 0x10ec2c4815d07d6)))) (q (q (q (w 0x6e40b141ed8b2e 0x165c326884d0022 0x70218dc40b07d6 0xc6c23483cd001a) (w 0x4aa0e0c3eb0b2e 0x10b422e820b0446 0x7b41e982cb0382 0x5741f580ab0f66)) (q (w 0x10f421d814f0b12 0x16f2055c6c70b2e 0xf62095c86b063e 0x9a41f6414f82ee) (w 0x5de2bc882482bb 0x706333839b0761 0x5fc12f81b30fc1 0x6b400e81aa83db))) (q (q (w 0xb2e09185b8803b 0x117218dc38306d1 0x4a40e0431f8692 0x100c1e786408253) (w 0xb8c200831e8383 0xc7e3a6842d0ff2 0x6fe0df852d0521 0x1aa21b8c0470b4d)) (q (w 0xaac1ef4373843e 0xe6e37882e88727 0xb0a193c32700fd 0x5340b243c18822) (w 0xa4c0ba8864879b 0x6c3654175852a 0xf9e0c083e687bf 0xda218dc0bb0635)))))) (q (q (q (q (q (w 0xdec1c885ff10a2 0x9041db837487db 0xede21c8417082a 0x10060cc846d0629) (w 0x8ba041c43d0105 0x8be260869107ba 0xa0219ec33d0c09 0x5d21eec1fb0cfe)) (q (w 0x90c08e871903ca 0x20ea208c0c904d6 0x6d4294405b80b6 0x114e0dc83f2882b) (w 0x15ba0aec39d02b9 0xfca235c5cb0b42 0xccc3a1447d8812 0x5c40f285d08923))) (q (q (w 0x12ae03a83228953 0x1243368055022d 0x12b6012840a80ab 0xdbc2ec82df0df9) (w 0x1f5c0f5824105d6 0x98c0f687f1035e 0xa7414f82ee83d7 0xec41c785c48967)) (q (w 0xd2e2cb83b30696 0x2aa1d8c3d50ffd 0x5443f543b3827a 0x136e1c8870087ab) (w 0x10ae156842b1089 0x1eea022c0450231 0x46217cc2ad05f2 0x137e06d80430126)))) (q (q (q (w 0x138624e820f0c11 0x312271c2f50fa5 0xad421544eb8236 0x69621e81a48857) (w 0xd5215ac2b505f1 0x165c37f42f98b2e 0xb0e36382c286ab 0xa7414444ed8d26)) (q (w 0x54e0a9835e8513 0x8ca193c43b064d 0xaa4215423385c6 0x622380008553) (w 0x1b22111c223063d 0xedc20c41998332 0x50c151841885c7 0xa8e37183208287))) (q (q (w 0x90437c84fb06d9 0xccc28c431f84c6 0x29606f80a486bf 0x1d8a137c26f0f01) (w 0x8021dbc2630d32 0x9ac14d4201824e 0x10ae242865c8537 0x1ea2073c02f01cd)) (q (w 0x39c07e4485884e 0x6e420a402b8056 0x88611081b081cf 0x51220ac0470d89) (w 0x1f42b7414583be 0xc4c3c145098b5a 0xc1600c83048627 0xc92287c43b0cb5))))) (q (q (q (q (w 0x28617b87790142 0x171410983f50c19 0x84e357839d0732 0xe8442884f507d9) (w 0x9e407743258722 0xecc163840b0376 0xd2c2cb83ad0b8a 0x2841434279853a)) (q (w 0x20c22080ef0a2e 0x13e426882b904f2 0xe4410b84f70d0a 0x9e603b85448143) (w 0x2ec353859f0405 0x2840dd8369025e 0x85c102836f0a9a 0x166c205846d107a))) (q (q (w 0x165c2e282bf058e 0xe441d0837b0696 0xfcc04f82cd053a 0xc9416585728143) (w 0x80a15fc29d0c26 0x1344142824b0486 0x3bc05a836909f2 0x61410b820506de)) (q (w 0x166c205846d0f66 0x4b409185c5058e 0x9e415f834b0b2e 0xe741d0837b0142) (w 0x286166829d0722 0x165c2e282bd0cb5 0xffc0508123853a 0x138410e40a187e6)))) (q (q (q (w 0x1a5419b82790e3a 0x10e4220862b0b62 0x1cb439582f70c52 0x17fc2fa857310a2) (w 0xe441d0837b0ab6 0xbac02482bd0572 0x84c15783f70142 0x217c10e424b853a)) (q (w 0x142434a85810e3a 0x10e4220861d0b5a 0x15bc05a872b0d66 0xfd42fd85570be2) (w 0xabc15e80490496 0xdec1fb821305d6 0xa7415c83910742 0x1b3c10142138142))) (q (q (w 0x3bc39687b9093a 0x1040dd87b3109a 0x85c102854d0dbe 0x102c2368185107a) (w 0xc742e287cd0b36 0x1c7c09182eb0b2e 0xa741c8839d0742 0xda2050c2130142)) (q (w 0x2ee05d828509e6 0x2841c8839d0b25 0x16bc37086248143 0x16c11f41238b9a) (w 0x115c2a7405b8486 0x6162bb85bd016a 0xfca085c10b06cd 0x284134847507d6))))))) (q (q (q (q (q (q (w 0x90c0e981748427 0x104c15b421d8482 0x92e1d188468487 0xabe2d4868b0ad5) (w 0x1240d886d30f49 0xb2e0d1854c857f 0x192c38d43258812 0xda6023854c86cf)) (q (w 0x3ba1b7c25d0f5d 0x1c2413c43998106 0xa1c3d984c9093a 0x13c0f28219015a) (w 0x2074104404f8416 0x54a104c161039e 0x213c0bf820908a6 0x13c0b08047035e))) (q (q (w 0x13e023816109be 0x58630683f90c21 0x58c0b0804f0cb5 0xdc41fb404f8732) (w 0x53e21e83d9029e 0x201c1ed880302c5 0x8260278003087a 0x10f4104801f00fd)) (q (w 0xb5200fc04f029e 0xc38f840305be 0x7e1f9801f009e 0x5ea013c003004d) (w 0xc2027c0030082 0x61c20580030f6e 0x6ec3fe801d0322 0xcd430140038d52)))) (q (q (q (w 0x53e14688248063 0x45c08c811d01c9 0x1bc08c4095812a 0x53c1b987dc8233) (w 0x5dc14a411d901e 0x97c02d879c82ef 0x5dc093812102fe 0x131202dc363101e)) (q (w 0x5ee1b1845f0aaa 0x5ec104c72d0409 0x5e435482490f66 0x484093805b023a) (w 0x16e205880f02ee 0x20c02d85f90221 0x102c13086a902f2 0x141402d813108be))) (q (q (w 0x5fc113405b8816 0x1ff40a7801d0d52 0x16e407808300b6 0x1c1439a81790fb9) (w 0x16c0a7c80f052e 0x1f9c184405b8816 0x31e063861482ef 0x16a0bdc7c5035d)) (q (w 0x8440fe405b8376 0x6bc25682ec8433 0xa3619b84aa84bf 0x1fd214bc3a508ed) (w 0x6a20b9c14d02e6 0x12740844335824e 0xd561f48354866f 0xe1405d43638556))))) (q (q (q (q (w 0x10fc28b40bb849a 0xdf41bf84d486e7 0xe8e21c85168733 0x20c18f81ef1045) (w 0xa4434c81ed044e 0xfcc13187e10476 0x1a7c42b865483df 0x1f840c081a703de)) (q (w 0x109c18f41a784c6 0x12a40b8823b076e 0x6ba0b8c2630d32 0x7b43f08171034e) (w 0x7b415d82630522 0x69e131829108be 0x12841e5863d089d 0x159c08186950506))) (q (q (w 0xc7c08785df0836 0x82c0b8823b035e 0x3c29985eb052a 0x1d400984390012) (w 0xa4422f82bb0a7a 0x69c2d2865b04c6 0x14a2004c0ad0106 0x40e11f87e906de)) (q (w 0x1a7c0e185610789 0x40c0b88009035e 0x1a6422f82bb0a7a 0x4c13182910416) (w 0x260d380830b4a 0x2b40e1868b0acd 0x17e414c823f0242 0x1694105814d02fe)))) (q (q (q (w 0x69c21c80090106 0x1a6432d8291052a 0x109c3f8400984c6 0x6ec0db81b3076e) (w 0x1fc2004c2630012 0x7aa009c1bb04c6 0x68413186990966 0xedc009870f0346)) (q (w 0x1112009c1bb036e 0x240098083021a 0x4c0bf83d48027 0xfda004c0830012) (w 0x1ec2009c00904e6 0x20c32f818f0846 0x241fb410384c6 0x38c0078696821b))) (q (q (w 0x5d41d083910f72 0x1a64096821d0bae 0x574009815104c6 0x4f42fc875a801f) (w 0x3e041800f021a 0x8fc087c41708e1 0x49414a8175032e 0x5441318699001e)) (q (w 0x29c32a400f8026 0x10941ae83a7054e 0x36c11f84710516 0x5d4114819700da) (w 0xa4c14a87ed043a 0x1a6409084110bae 0x3c009815104c6 0x16cc345857480db)))))) (q (q (q (q (q (w 0x147a053c2af06be 0x11343c686470e42 0xabc053833306f6 0xdec1af8598814f) (w 0x70c11f81930bb2 0x24131865b014e 0x8a4105806d001e 0x1f542d440a78106)) (q (w 0x70c2ec837b06be 0x2b439e869f0326 0x1b4007865b014e 0x191a053c0830416) (w 0x217428384a5020e 0x70c38380ad055e 0x1d6418f865f06f6 0x196c053841b0df2))) (q (q (w 0x20c007801304c6 0x1592007c20b00da 0x424250848302ae 0x3c2d9857500fa) (w 0x153432d820b0452 0x3e03680090106 0x1b63fb8197021d 0x4c131800f0d3a)) (q (w 0x40c036823e801f 0x1b61318013001e 0x5340a884390455 0x20c009800f00da) (w 0x2409e83f6801f 0x109c0e9831e8013 0x4c0df83b68027 0x3c1318083088a)))) (q (q (q (w 0x9e2004c009021a 0xfa423b400f80e2 0xe441ba4013873a 0xf6c163807e80db) (w 0x40e1c88664814f 0x42612781c70461 0x145a086c14f0815 0xec42a6410f8eda)) (q (w 0x4360dd810c824b 0x4b6061824d0461 0x145a0a7c4410a2d 0x10a428b415183a6) (w 0x57620c851682af 0x145a0b8c40d0865 0x10340ed41758caa 0x65e17d8516831f))) (q (q (w 0x145a0d0c40d060d 0x103422241a38602 0x6ce0eb8516834f 0x145a0dfc7490a2d) (w 0xed428b41c786da 0x75e20681f283a7 0x145a005c40d0015 0x103410d41db8532)) (q (w 0x50e0a1851683d7 0x145a0f7c40d0e89 0xa6c28b41f385c6 0x87613785168437) (w 0x145a115c4850a2d 0x10c04a42318496 0x1f0c06a807a8087 0x1f0c03d409581b2))))) (q (q (q (q (w 0x92c04886a68497 0xf41f34091812a 0x25404884e50d4a 0x19e03380fc807b) (w 0x72048c7bd02c5 0x119a04ac14d02fe 0x1164205414d87ca 0xd408c424b8766)) (q (w 0x196c2b787c30092 0xd60fa807500e2 0xfec01a81fb0745 0x16b201ac5bf0c2e) (w 0x1d3401a8119887a 0x19d428183ab06f6 0xcbc14384c9099e 0x6d40dc854b0766))) (q (q (w 0xfec09e85cb0496 0x83408c40358c2e 0x4661f9813d0b96 0x16fc13b88150685) (w 0x17ec2f883a3059a 0xd143ae874d0026 0x19dc050834f0032 0xa1c01a84c90c06)) (q (w 0xecc2ef860d0232 0x6d40dc854b085a 0xfcc09e85cb0496 0xa5a009c61707f6) (w 0x17ec3c3855704ee 0x180c1f485890b7e 0xd6c1a4834d0446 0x10b4009854506b2)))) (q (q (q (w 0x92c0dc81b50a96 0x4f41d985cb065e 0xfec1f985df0c1a 0x1440c740138c2e) (w 0xd612080f903d2 0x2028c385067d 0xff437b4119804e 0x5240a581470a96)) (q (w 0x164150801b007e 0x53c00581a08037 0x2661ef80988017 0x16dc31b80c306ad) (w 0x16404c41498b8e 0x23442640998656 0x53a046c0590132 0xab425840998342))) (q (q (w 0x23402c832b0606 0x154c0be808e831f 0xdac2e385fd0b7a 0x61424f84c10d56) (w 0x16840a4408f8256 0x153404780fd0492 0xb340168037031e 0x1ecc04182f500de)) (q (w 0x2c1818311061e 0xb602c832b011a 0xac12483fd08d5 0x1e842a6808305de) (w 0x172c35b846a8057 0xac3d0854d07fa 0xc0c188800b005a 0x234041806f061e)))))))) (q (q (q (q (q (q (q (w 0x2343af80590656 0xae417a82d88017 0xca43d9806f0cb6 0x1e8c1d7400b8016) (w 0x1641ef809c8057 0x262005c32b0016 0x1ec0b1402d886e 0x1640058093006f)) (q (w 0x1640058097005a 0x2361ef809a805b 0x2c19487ab02c5 0x2360168059011a) (w 0x23e15882d10605 0xb5401c803f08dd 0x22c047802d010e 0xb602c800b011a))) (q (q (w 0x21c01682d3006d 0xbac005808d00b2 0x31a005c00b0036 0x894337401b8236) (w 0x58410087dc805b 0x16622d8404806f 0x212045c161056d 0x5841a7408582c2)) (q (w 0x23e0b08350811b 0x32008c1610021 0x584003400d82c2 0x24e0b08348800f) (w 0x96a04bc1610a51 0x584412409982c2 0x2760b0839e8137 0x132095c1610ba1)))) (q (q (q (w 0x584144404d82c2 0x5f60b081da8293 0x54a0c2c1610df5 0x584113415382c2) (w 0x56e0b0815a831f 0x2192094c1610251 0x58431641a182c2 0x76e0b084da8373)) (q (w 0x90a100c1610609 0x584321422382c2 0x89e0b08312844b 0x1c02073c16101cd) (w 0x1d410c416182c2 0x20c3fe81648433 0x90e296811082cb 0x9fa125c8550a55))) (q (q (w 0xefc01b424f80fa 0x178201bc1bb066a 0xeba12dc5dd07f2 0xdf4210426388d2) (w 0xc2137c25b06fe 0x2643f9403187f2 0x3c31d4273800e 0x1e9c0ee826e801f)) (q (w 0x18f427e844d0756 0x1a2c137c4a1093a 0x9bc08042778e46 0x96c23f4101820a) (w 0x9be12d82a4820b 0x11e213fc25b09ad 0x96c3c8428384b6 0x2c612d80b08513))))) (q (q (q (q (w 0xcea145c25b070d 0x96c26e429784b6 0x96e12d83988533 0x76a021c03d0085) (w 0x20c00141038206 0x11ec02081628007 0x41e2e181068083 0x62e12a818b08cd)) (q (w 0x3041bf840f0cf1 0x12bc141826f0276 0xc2c032848b091a 0x77405180170096) (w 0x12c39b84928097 0x147425a86cd03fa 0xce403885610856 0x86010807a8097))) (q (q (w 0x129c329805500f5 0x28e363813e80cb 0x3060c383cd0da9 0x386332839701c1) (w 0x4ee37686610a55 0x153208ec11d0265 0x5a425141338daa 0x16ac0488836827f)) (q (w 0x520edc121005a 0x77609086530082 0xae403783230be5 0xfc3b481170cd6) (w 0x13f42748653002a 0x4840ee85fd0f4e 0x734269850a807f 0x62c01482d7059e)))) (q (q (q (w 0x2b412b878f0636 0x20427581130ab2 0x1a4409087db0bfa 0x13fc24d84870cee) (w 0x218c3d3850709fa 0xffc01f87db0bfa 0x19240ed86270242 0xa5440088368053)) (q (w 0xfe090802d0e0a 0x20dc10f876f0525 0x484016803f037a 0xa63248029065e) (w 0x52016c1210ca5 0x1704016869b0972 0x1532014c1210052 0x21400a402d80b6))) (q (q (w 0xdc440182910472 0x47412183090bfa 0x4340f686d100b6 0x6ec04185e3009e) (w 0x1e5a00ac627006e 0x189c00a85c10392 0x15c404185af0752 0xdc2ac843b0052)) (q (w 0x6ec1e187f4802b 0x20f42a680150122 0x244218808307e6 0xfcc2a681bb002a) (w 0x189a00ac373107a 0x17cc2fe80091092 0x15c404185af002a 0xe8c312403f8052)))))) (q (q (q (q (q (w 0x17cc01f805b8666 0x8a4001403f802a 0x15642c783330c4a 0x20f41f9854d006e) (w 0x16bc00a85f3007e 0x17f401485710106 0x18941f885588007 0x14040858333016a)) (q (w 0x16bc03e800910c6 0xbdc01485710106 0x542f985fd0006 0x82c3868558807f) (w 0x9b434588630706 0xfc2e081c90186 0x1f42fe800305ee 0x20c2d780150be6))) (q (q (w 0xfba001c0290ae2 0x17dc35483330466 0x5a423a854d0946 0x9240ef8189033e) (w 0x120c376823503fe 0x127c250820b0982 0x183c2c587230d16 0x17cc03e809f04fa)) (q (w 0x7240148571002a 0xc04185af0b82 0x5c409e83ee807f 0x11cc035819b05ca) (w 0x1a407c80fb08ea 0x2cc2ac812704ea 0xa42b8803f015a 0x94c09f403f8b82)))) (q (q (q (w 0x1bb408481ff10ba 0x1274260848309fa 0x1c441a0849f0942 0xdec1cb85590166) (w 0x9f4307858b007e 0x542f9807d013e 0x72400180290ae2 0xfe04185af0b82)) (q (w 0x12ec12a814d04dd 0x78a034c2150946 0x5a4198806903be 0x7ec0ff885d0756) (w 0x1274348848309fa 0x1cfc0e4849f0942 0x27c13e860f0b16 0x1f42e0803f0c4e))) (q (q (w 0xa42b880830b5e 0x1702034c0150be6 0x15c404185af078e 0x1ae00a85f30052) (w 0x20c2d781590c2d 0x954128848081f3 0xa2c07c82890dda 0x130424181ff02d2)) (q (w 0x1ac39f849f0942 0x72401f862700d2 0x1f4307858b0b82 0x20c2d780150be6) (w 0x217201fc0290ae2 0x34c312803506f6 0x20c09383f104c2 0xc01f80150be6))))) (q (q (q (q (w 0x7840ef80ec8007 0x1a2c0ff8169042a 0x120c24f849500fa 0x3aa034c7230942) (w 0x1a40e581c500c6 0x27c13e848f097a 0x16bc391849f092a 0xcc417882990106)) (q (w 0x15643a184910716 0x1c8c24e84fd0006 0x20c2d785f30c1e 0x2431380290ae2) (w 0x125a001c015007e 0x56407885650906 0x20dc0b382150c2e 0x904031824904ba))) (q (q (w 0x9f40e181c50d3a 0x123c04f80830b5e 0x18941f88559097a 0x8540a281e280c7) (w 0x1f431981ff02d2 0x1284178848304fe 0x18c42985250e7e 0xfc42ac80af0162)) (q (w 0x162c19883330c4a 0x20c2d7827d0c1e 0x17cc0148571013e 0x5401f80090c4e) (w 0x18e25e8003015a 0xccc03182290c49 0x15c404185af10b6 0x18e00a85f30052)))) (q (q (q (w 0x17cc041885b0b5d 0x1a60148571002a 0x18c03482f10531 0x18e00a85f30c1e) (w 0x156409382610069 0x2b4031837b0716 0xfc00486270006 0xfca001c0150106)) (q (w 0xe2c2ac8163006e 0x1a3c0d48836806b 0xc10e812702c6 0xde1bd80350c4e) (w 0x17dc21a83330de9 0x8741d188370c4a 0x128431e837b0006 0x170401b85590e22))) (q (q (w 0x1f401a86270012 0x20c2d780150be6 0x192201bc0290ae2 0xdc0db81730ffe) (w 0x5401a86270012 0x16c2f9403582c6 0x17cc42d8003002a 0x15c404185af002a)) (q (w 0x21b2001c0350052 0xce431283a90876 0x192200ac0030a8e 0x63c14840298376) (w 0x1aa201ac1ed0136 0x61c0c8819300b2 0xfcc3fe8035003a 0x10404185e30052))))))) (q (q (q (q (q (q (w 0xfd43688620803b 0x19742b840358c2e 0x147c2528505006f 0xa401a83cf08a2) (w 0xc2a386250422 0x5400e80830b5e 0x12dc38a8142802b 0xeac1af85070836)) (q (w 0xc240bb8182803b 0x218c28083a2806b 0x1d400a85fd027a 0x20c2d780030a8e) (w 0xfe2f986490c4a 0x5b412d83c90271 0x86442e8451002e 0x13a425b84fd0a2a))) (q (q (w 0x5e108828d09de 0x12d40fd80c304ed 0x15c42c7842b0096 0x84400b82b90f56) (w 0x674307858b007e 0x17cc03a80150bfa 0x20c2d780030a8e 0x1aa40bc80a6802f)) (q (w 0x18840dd813d0816 0x54431827505e6 0x16bc0248036807f 0xde00185470106) (w 0xb54014860107e5 0x141c252803705d6 0x20c303803f0756 0x1edc368403f802a)))) (q (q (q (w 0x10c01483f3035e 0x129414780370ae2 0x15641c183ab0a0e 0x151c04185af007e) (w 0x5c00a85fd0006 0xce421d8624802b 0x151c1d4801510da 0x48a001c1630006)) (q (w 0x7d40fd86750992 0x7fa00ac003088e 0x6d42a640178392 0xde0bf854c8053) (w 0x1284080863d0771 0x1e9a01fc6370186 0x1f400b40438eaa 0x1f41fc85ae802f))) (q (q (w 0x25202cc7b30a12 0x138c27e405b836a 0x6b42a6401d803a 0x1a6126813a80c7) (w 0xf3c36b863f0891 0x118a035c41d0806 0x93403583e309e2 0x92c32d406b883a)) (q (w 0x162c082828a80eb 0x1f400a40958c1e 0x217200ac6050b5e 0x7603e8333003a) (w 0x27e000802702c5 0x2be19e87931052 0x85a058c20f0b39 0x80c0578829107e))))) (q (q (q (q (w 0xbfc023884c815f 0x8140a4838905da 0x10405680b3056a 0x11e0b180ff01c2) (w 0x83c00a865b0b3a 0xf8411a40158f26 0xa1a059c4c10a22 0x11cc20d80b30996)) (q (w 0x4ec12486b7072e 0x2ce1fc820f0392 0xbd403e83330545 0x1afc1c4865b072e) (w 0xfe405980ad008e 0x4643c9820f002a 0x2bc41480ff02c6 0x5611e833d0406))) (q (q (w 0x2f403c822f0129 0xf7433884cb017e 0x724107827100d2 0x20a420e809f0f26) (w 0xcf41018015049a 0x155c0948544802b 0x1b2023c6c700ee 0x30c190821705ea)) (q (w 0x1c2403984e9015a 0xebc19787310e66 0x196c13c80698142 0x1b1c1b1804d011e) (w 0x5410180a1075e 0x1ce1f9823d1052 0x11941bd851b00d5 0x107436b84cb0d22)))) (q (q (q (w 0x544148203049a 0x5607783f300e6 0x1532035c4150a99 0x2e41754027804e) (w 0xeec23140738f96 0x541b94077877a 0xccc107803e80f3 0xcf410b879300b2)) (q (w 0x53c07f80790cb6 0x1d7201fc0150406 0xd8c02684ed05aa 0x2841d7838f0d8e) (w 0x20fc3ca403f807e 0xfc2c182031052 0xfe00a8829029e 0x53c2da84e1020d))) (q (q (w 0xfe00a803f1052 0x76417a841b0285 0x6fc11582a3089a 0x18e41bd82050a3e) (w 0x164199801d049e 0x1e4c1b9820f0cb6 0x11a00ec0ff013e 0x1624034824f011e)) (q (w 0xdcc3a8820f0cb6 0x740a7833d0f26 0xfc07082031052 0x7611e80ff002a) (w 0x53c1b980750f25 0x7412680151052 0x181200ac0ef0406 0xd436840038006)))))) (q (q (q (q (q (w 0xfcc0b181bb0106 0x15401086ea803b 0x1532010c66d0092 0x1240bd40358dbe) (w 0xf4c17c403f8a9a 0x11e00c8201075e 0x1532026c15f0a99 0x6c42a640558356)) (q (w 0x1d60c0854c80d3 0x1532024c0490a99 0x1e942a640798dce 0x27e3d5854c812b) (w 0x1532057c7c10a99 0x1f642a640b38e06 0x2f63f0854c8173 0x153205fc56d0a99))) (q (q (w 0x167c2a640c38e5e 0x3ae353854c81c3 0x1532078c81b0a99 0x200c2a640f9903a) (w 0x26e04d854c81f7 0x153207fc8390a99 0x2242a641018dba 0x2de05b854c8113)) (q (w 0x1532067c0cf0a99 0xc242a6410582fa 0x4260a9854c820f 0x1532089c18f0a99) (w 0x2942a641178cda 0x4661b8854c814b 0x153208ec2210a99 0xafc2a640e781ce)))) (q (q (q (w 0x13e027854c8243 0x1532063c0c70a99 0x97c2a6412390ae 0x4a610d854c824f) (w 0x153209cc2b30a99 0x16c2a6401b8036 0x1ee03d854c80b7 0x153201ec03d0a99)) (q (w 0x4342a6413b8dd6 0x4fe3ff854c821b 0x1532060c0c10a99 0x842a6406580ca) (w 0x19608d80648043 0x1bc25f811501d5 0x93414083dd0992 0x27608f809c822b))) (q (q (w 0x4b20a2c2cb0815 0x112096c64f0cf6 0x131a022c3df01ca 0x2e608d80b9018a) (w 0x82062c0d701d5 0x3aa010c11f018e 0x1eca063c0490276 0x48206bc01d002a)) (q (w 0xfcc04881f50306 0x2e2048c83d01ae 0xd342a3401b8036 0x7ec31980710cb6) (w 0x7407784890392 0xfe41d183b30406 0x1c61f980910026 0x7ec0aa806f018d))))) (q (q (q (q (w 0x1c43d9848903f2 0x80c41e801d01de 0x1e62037c0910746 0x8342a3809307d2) (w 0xfe41d985e300de 0xfcc00e80ef0026 0x89c3a540138122 0x83c08a406f8556)) (q (w 0x8f400a88290f66 0x20f400e80ef0026 0x16428740718406 0x20f40fa83dd022a) (w 0x740778013047a 0x143a02cc0710406 0x1b5c2648675002e 0x13240fb8336802f))) (q (q (w 0x85a00bc6d7002e 0x9405d8133086e 0xd404f82cd0eca 0x8342a38065040a) (w 0x16400b87b30092 0x80c03883f303ea 0x4c11e801d01de 0x1840764025907a)) (q (w 0xcbc26180a90932 0x3ac05685d50dda 0x25401c84c680c3 0x1840438081006a) (w 0x151400d82050716 0x1ecc024802507f2 0x164105820d002e 0x20f4101824d00e2)))) (q (q (q (w 0x7411e833d01de 0x143a00bc01303ea 0xe4060401b825a 0x12401a8121008a) (w 0x85c00d87b30042 0x8f40fa8071008e 0x7407786c70026 0x5c10181c9107a)) (q (w 0x16240b5401787e6 0xfcc02480728037 0x7441e80150f66 0x4e00b83a30026) (w 0x10407880c5015d 0xbb200ac0b30092 0x4c3c940179022 0x4c21e80d68027))) (q (q (w 0xd9c1038068803b 0xbac1b182d501e6 0x4c1f98027002a 0xfcc039801d0092) (w 0x4c21e801d0092 0x561168013907a 0x2600983730011 0x4a00ec1cf0025)) (q (w 0x544009402183a2 0x9e1338012804b 0x4a01cc2650025 0x37c009404582ea) (w 0x18606e801280b3 0x4a032c0d30025 0x364009406981b6 0x20611d801280e3)))))))))) (q (q (q (w 0x4a043c0c90025 0x32c009409181aa 0x25611f80128127 0x4a057c2450025) (w 0x9ac00940b38482 0x2ee12380128173 0x4a01bc0370025 0x6cc009407580ea)) (q (w 0x3160ea80128183 0x4a063c2370025 0x8e400940c984d2 0x34e27380128197) (w 0x4a06ac1e50025 0x1b9400940d78e1e 0x36e087801281b3 0x4a06ec7b90025))) (q (q (w 0x2f400940df8fee 0x3960e98012817b 0x4a076c1950025 0x26400940e181c2) (w 0x15e02b80128133 0x4a04dc09b0025 0x20d400940f186f2 0x3fe07f801281e7)) (w 0x4a080c1010025 0x33c00940b7816e 0x4160828012819f 0x87c6db0025))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,100614307520609),(1,15033966698),(2,981871590655615111),(3,98967590600839),(4,16980123762),(5,1728663),(6,98967590600843),(7,684582881246765087),(8,98967590600851),(9,186),(10,59),(11,981902376041529478),(12,1121528813467689177),(13,76171514199758266445758658),(14,12282405043),(15,117660295028871),(16,12148170899),(18,12148170866),(19,16980091061),(20,132503030833198),(21,8302025744948450189458),(22,72846045642423970464227374),(24,1008889886596079703),(26,13557293102),(27,11611234350),(28,12685058205),(30,118210050646062),(31,596754804906495911168383844398),(32,1794187),(33,4612122917624928018488),(34,873796743262683250),(35,9298280541963081703618),(36,10671480878),(37,164713282907300581937537245383196120678425),(38,92919940833326),(39,102816552149038),(40,104576695600647841765367834),(41,5755947167478973161537),(42,96768433111086),(43,12617703571),(44,14698111115),(45,1085470326748717102),(48,14698111123),(49,96768432914478),(50,14698127515),(51,66497856869814173953056908),(52,14698143899),(53,14429511726),(54,1139534415481421978),(55,76473561187228333670768834),(56,10671579275),(57,138555110072462),(58,11476754478),(59,208915598712892),(60,93469830922286),(61,716152614362857518),(63,136355616866502),(64,12013887643),(65,1581239),(66,8080642262877332463759),(67,10671595675),(68,1085468126920122414),(69,116561924391106),(70,1121520016837673154),(71,1013429226861772953),(72,10671579283),(73,10537361555),(74,12617924778),(75,98968060395688),(76,100617327837352),(77,869298643743866926),(78,1121520015293800605),(79,13288857646),(80,16980386013),(81,94018043199622),(82,986391134677852206),(83,1117025214377181352),(85,1139547611097399488),(87,103366039781530),(88,544971292730974234),(89,12617924762),(91,7158183477944901484590),(92,16980091037),(93,11946770586),(94,873801693615439918),(95,8892141388778313203742),(96,12013690994),(97,7158129427602614665262),(98,12282388627),(99,12685041835),(100,16980091053),(101,12684976283),(102,1135043461714116808),(103,7158129420455788986414),(104,990912328974688403),(105,1139516821013364889),(106,12416622746),(107,16443154602),(108,120960977617043),(109,93468824330354),(110,12617859219),(111,139101174431920),(112,7158183462001781555246),(114,134153036259442),(115,1085466478256726062),(117,87421510402094),(118,95118091730990),(119,1572928),(120,120410080772243),(121,139100369076378),(124,10134544430),(125,128104447197230),(127,103365704048686),(128,8080547699380926505006),(129,1139534415481462988),(130,846769099258085422),(131,1049438780548005934),(132,810742502202130478),(133,3394610782210705539094),(134,1085473625619038254),(135,120960977617055),(136,9298276038360165613736),(137,9187347845152077348910),(139,87971601793070),(140,96768365748270),(142,7158142938402234974254),(144,100066967937070),(145,96768164421678),(146,136905372278830),(147,1085467577566740526),(148,76471716269585345580777518),(149,98967590625448),(156,7158178967747667476526),(158,139104932995265),(159,132506721787950),(160,873796743799586950),(161,9150684056530854494322),(162,1085495065021898798),(163,873791246241448070),(165,873797843311214726),(167,1499250),(171,134704470073458),(173,136903829168332),(174,1099002567986659442),(176,1013430876867494082),(178,9187564022332237602950),(183,100067437764742),(194,1013431426891710658),(198,1116998272919207993),(203,120410819158130),(204,138554371571901),(208,98967926169768),(209,120410684416114),(210,1121499673859096746),(211,136353804632179),(220,8892285518812213018793),(224,8892393559568301957176),(227,9003029042994028437618),(235,616564265563687257995042103411),(243,102816485294234),(245,9335169526510873321587),(247,6899902032168378056819),(249,68312389427989571186147442),(258,1277980),(260,157240632500255),(265,139103321940141),(267,1785946),(273,9187564032779477336240),(274,76473450376141908490027165),(280,1139527816330846322),(286,2064508),(305,1139545411805782232),(313,76471457997162163891142791),(331,36271464338121268625244184),(340,1139547609620979900),(353,14362951880),(354,8892312545907938181296),(356,132504104607790),(357,97318255845422),(362,119860459298954),(368,13624508557),(380,138554640236765),(390,120411087610010),(394,138554371711148),(402,1085497264045154350),(403,132505782657239),(414,1835104),(421,1139543211976966304),(425,132503030800430),(426,1139547061341495496),(432,819754099772031030),(433,139104865886413),(436,9597673518),(441,1761394),(457,15638151369),(458,14430060745),(461,15638020264),(465,2039922),(473,139104932995288),(480,995415378779242690),(488,1558357077675171922),(505,240),(512,15906611389),(574,1933488),(590,3383583),(620,7158178974346951868550),(637,227),(641,3514721),(646,29058670652),(680,132505983885488),(708,14698594509),(717,132506990485703),(733,1013416029702013070),(749,1139531665762771132),(758,139102919434394),(759,1008889886528970839),(792,1117015863091576921),(793,11437373169657520209951),(794,19260776508),(798,3449209),(812,11437733493362508881970),(813,1753174),(814,157233854013465),(817,117661167575174),(824,4612208486566060326968),(826,3383607),(827,3383643),(830,37783396492985339442855992),(840,3416445),(842,3247018808627060531226),(854,139104395829424),(866,14429569159),(868,138554371571884),(873,11208343687),(876,36573585121568230725640221),(880,175929981149239),(905,12765709902292852490266),(913,1288077325875011610),(914,130307229155533),(916,869297544366366874),(936,139103322202328),(942,14564376778),(946,138554640236747),(954,13490045063),(958,34760011924705551143452694),(965,563003285641371677),(969,1490998),(975,986375739837407374),(979,1585335794821455960),(985,1294366),(991,873796744135131270),(995,1139543211708489904),(998,128107467563142),(999,119311374540934),(1000,136905372827849),(1010,864790096045736000),(1022,136905372336297),(1026,119860458799242),(1027,119860257472650),(1044,2031736),(1046,1085489020795371696),(1054,47),(1057,1085473625686343726),(1061,194069641224223),(1062,9799024774),(1068,14020088509750865256508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x4a08ac7290025 0x344009411b834a 0x296052801281a3 0x4a08fc1ef0025) (w 0x84c009412d83e6 0xb601680128267 0x4a027c04f0025 0x79c009401f803e)) (q (w 0x4a609480128277 0x4a09cc1390025 0xf4009405b80b6 0x4360868012807b) (w 0x4a0a4c4d90025 0x54025401384e6 0x3b403c8108802b 0x1140d1812c8097))) (q (q (w 0x1ac00f40798272 0x4c404280fa803f 0x45404d840b034e 0x21605982c9021a) (w 0x4406883530f8d 0x3ee02d8027034e 0xccc1bd80d10cb5 0x83c20e867d0ce2)) (q (w 0x1e4c0778829047a 0xfcc09c808501f6 0x462042c0b30492 0x1b140d340fb86a6) (w 0xcf4042811586d2 0x18408a80a2810b 0x22a042c075010a 0x4661b487750b12)))) (q (q (q (w 0x4b40d181970146 0x13ec042837300ea 0x65c0ab815c829b 0xdcc07d8119000e) (w 0x53403080a3000f 0x1d41f9805b010a 0xb9c093408589f6 0x39c0d3882d065a)) (q (w 0x17c01080f101b2 0x1d41f981390f7e 0x8608a8085018e 0x8402280fb0209) (w 0x1d40428081018e 0x41c09f402187e6 0x4ec05d80e70022 0xd8202fc05b023e))) (q (q (w 0xb2405f87e50162 0x4540a5408586a6 0x2b402d8829010a 0x17c080806100b2) (w 0x2132058c3f30042 0x2ec0528061000e 0x101a052c4fb00b6 0x51c01983770802)) (q (w 0x2f40318107009a 0x39c04b80550186 0x2c405280250182 0x861f9805b0042) (w 0x46416587cf05d9 0x17b4055830d0446 0x17ba019c43b027a 0x81411e878b0062))))) (q (q (q (q (w 0x2a419e803181de 0xc2026c03903e2 0xcf4054813501ee 0x8c02680b303d2) (w 0x10bc22e82ed0f9a 0xd4c16581a101aa 0x1b2401d84090592 0xcc00d82b1061a)) (q (w 0x10ec32d805b00be 0xfcc01080410746 0x1c8c12c86348037 0x1e4c0778205047a) (w 0x102416480318f66 0x46415882a90d92 0x196c02d80cb0146 0x10401083f30876))) (q (q (w 0x6c0308065015a 0x21341b482ec8067 0xcbc3c986950572 0xb2401887b30156) (w 0x19403080330202 0x10ec32d801b015a 0x6e020802107e6 0x7c41480010679)) (q (w 0x6e00d843d0003 0x861b486d30245 0x2ec0a083690095 0x102a018c0db0276) (w 0x12e1648033820e 0x182c2fd80150a89 0x16b42b7861d0b0e 0x34c09883f901d2)))) (q (q (q (w 0x4f400180df0416 0x6c164833d021a 0x18c2001c3f300b6 0xc5c054854707f2) (w 0x5e4225841b08e6 0xce420583cf014e 0x3f200ac3ab065e 0x11cc1028319019e)) (q (w 0x5600a837b0706 0x22a026c0b90411 0xec02b8395002a 0x84356813905aa) (w 0x201c1aa8804802b 0x140c02680150596 0x1334267849d0c7a 0x3bc10786e10992))) (q (q (w 0x85c0d3805b009e 0x196408e40159052 0x13404a80dd0386 0xa1c264849d0cea) (w 0x5441480ef041e 0x6c3d98793042e 0x892001c3f30006 0x4a411883690eea)) (q (w 0x1b6410240158172 0x1ecc00a82171052 0xc1b9865b0f26 0x56a001c3f30036) (w 0xecc22a845900de 0xec001833c8077 0x2132001c3f30036 0xf8c0e0403b8582)))))) (q (q (q (q (q (w 0xa1c265869108c2 0x10741c080ef041e 0x20a410b823d005a 0x1e4c00d800307e6) (w 0xccc1b9865a809b 0x85a02bc82900ab 0x3bc02a820f0086 0x20a410b823d005a)) (q (w 0x13400183f30036 0x26c421402d8f26 0x10e16487fd0226 0x102436482df0735) (w 0x136092805b0816 0x196c01c80670075 0x2b405a82f7040a 0xb84389836505ba))) (q (q (w 0xbb417582cd05aa 0x85c1c0812b0596 0x111c32e82968073 0xf44161403b8f26) (w 0x1f4401d831d05ee 0x1dc20f83e305b6 0xe041d1885908ce 0x2b40e180ae8077)) (q (w 0x10ec32d87230c66 0x1a4401c803b0492 0x132c24e86750cee 0x1341a982870992) (w 0x3bc3c983a3009e 0x85c11e805b0086 0x117406b811a8073 0x10ec425865a80ab)))) (q (q (q (w 0x1f43be40638f26 0xae4166843b0cb6 0x1e4c16582ed05d6 0xea032c2170702) (w 0x132c24e86770d22 0x39a01dc2850992 0x2b405780fd03d2 0xb54170810b05ba)) (q (w 0x196c161807d05ee 0x15410283d30876 0x19401d824904b2 0xcbc01c820b009a) (w 0x3bc3c983a3009e 0x8f41c0805b0086 0x18c3d34039842e 0x1ecc10b823d0072))) (q (q (w 0x6c00183f3005a 0x10f40008003867a 0x32407f40038006 0xf40d3401b8022) (w 0x3ec1f9402d8006 0x4b401280450212 0x10407580ed0016 0xb403484fb0092)) (q (w 0x176c16a40398006 0x201c01e80350782 0x1e2c07740358092 0x81402b823d0592) (w 0xd4043802107e6 0x5c01180eb0196 0x48404f803d0092 0xc0168039009e))))) (q (q (q (q (w 0x592000c001067a 0xfcc01f813702de 0x38403d80f50f3e 0x12408b80410002) (w 0x1a4075800b06ea 0x1a407580f90006 0x8c00b402d8006 0x12402780eb013e)) (q (w 0xb40018023807a 0xc03880348073 0x13e412c850c8077 0x814164805101de) (w 0x196c1f98217047a 0x32c01d83a3007a 0xb400081210042 0x24403d8087015a))) (q (q (w 0xe001803900e2 0x6001843d0001 0xaf417682cb08f9 0x3440368185062a) (w 0x69c01b800105fe 0x17c1f940038272 0xdd2001c1150006 0x1e2010c38d032e)) (q (w 0xc427d83730232 0xc00080210082 0x8607380328007 0xb60f580a102c1) (w 0xc600081a707e6 0x1f3436483270e49 0xda4165840b0812 0xc1f9807300fe)))) (q (q (q (w 0xc601880370002 0xe6000802d034d 0x6343d9800f01dd 0xebc3c9875d068e) (w 0xd4c05382f90eca 0xfcc02580390066 0xc0008031001f 0xe601280f28063)) (q (w 0xee20583d70589 0xc01c812b06a6 0xc41f98373006e 0xee01d81108073) (w 0xee01d82cb00e5 0xdc1f983730072 0xfca018c0310006 0xc409d80bb0042))) (q (q (w 0xb2c2a880cc8043 0xc9c03982bd075e 0x4e4030802d00fe 0x41f981a700d6) (w 0x40c0d3402d8042 0xc600083f303d6 0x1cc04283690295 0x20a408083f300b6)) (q (w 0xb40308059015a 0x2018c0310042 0x3e018802d001e 0xdc03080070271) (w 0x98c2cd40078102 0x38c047866301ca 0x541b1812f000a 0x41b980090696))))))) (q (q (q (q (w 0xdcc003807f0076 0x8401b80cb07e6 0x1627d804f001e 0x50c0e3805d0055) (w 0x21401280d7014a 0xfcc02d803306e6 0x427d80051052 0x160078021015a)) (q (w 0xfcc02380190ea1 0x1ba003c001000a 0xecc046845908aa 0x261f98001000a) (w 0xbe2007c43b0009 0x1d9200ac3c10726 0x541d7875d08b2 0x140048007002b))) (q (q (w 0x1600783f30002 0xe00280690005 0x32c01a807307e5 0x12402780230242) (w 0x75a001c003000a 0xb1c070827b01aa 0x1b40c2809f01f2 0x16ec00580ed021e)) (q (w 0x45c01180eb0746 0x14000809d0092 0x541f940078006 0xf409080cb006a) (w 0x1403480710002 0x6e2001c0070006 0x9c00d82fd06a6 0x664192400580da)))) (q (q (q (w 0x162409c800500e6 0x2dc0a484430176 0x4001801f0082 0x1e2218002800b) (w 0x1c00b87cd0289 0x1fc001801f00ea 0xa404c80ba800f 0x1c04480a70816)) (q (w 0xa002c003000a 0xfcc0028009887a 0x18400f8138800b 0xfcc0038003000a) (w 0x44006884c800f 0x4cc0098095004e 0x24c02982168017 0x1cc017884d00c2))) (q (q (w 0x20a4077823d003e 0x22404180050016 0x41f9814f000e 0x39c06140018006) (w 0xfcc000801d018a 0x240028003000e 0xe14e8001907a 0xba2000c29f0001)) (q (w 0x10006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h103 h115 h117 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1369,Z2898,Z4132⟩,⟨Z539,(R (R (R Z1628 u24 24) u31 31) u64 64),Z3328,Z539⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z2109,Z3760,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨Z1063,Z2332,Z3996,Z1063⟩⟩,⟨⟨(R u65 Z128 65),Z1433,Z2990,(R Z4158 u117 117)⟩,⟨Z575,(R u98 (R u65 Z1694 65) 98),Z3463,Z575⟩,⟨Z809,(R (R Z2193 u47 47) u59 59),Z3866,Z809⟩,⟨Z1156,Z2371,Z4030,Z1156⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1496 u95 95) u125 125),(R u127 (R u123 Z3057 123) 127),(R u103 Z342 103)⟩,⟨Z633,(R u103 Z1790 103),Z3591,Z633⟩,⟨(R u82 (R u65 Z864 65) 82),Z2253,Z3931,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1229 u72 72),(R u98 (R u82 Z2583 82) 98),(R Z4060 u117 117),(R Z1229 u72 72)⟩⟩,⟨⟨Z459,Z1529,(R (R Z3198 u61 61) u64 64),Z459⟩,⟨Z665,(R u98 Z1938 98),Z3649,Z665⟩,⟨Z960,Z2274,Z3962,Z960⟩,⟨(R u18 Z1302 18),(R u55 Z2713 55),(R Z4093 u117 117),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1388 u95 95),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4140⟩,⟨Z544,Z1643,Z3341,Z544⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 Z2134 34),Z3799,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),Z2343,(R Z4006 u115 115),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1439,Z3001,Z4162⟩,⟨(R Z615 u68 68),(R u98 Z1732 98),Z3495,(R Z615 u68 68)⟩,⟨Z816,Z2211,Z3875,Z816⟩,⟨(R Z1176 u95 95),Z2435,Z4041,(R Z1176 u95 95)⟩⟩,⟨⟨(R u103 Z346 103),Z1500,(R (R Z3092 u59 59) u64 64),(R u103 Z346 103)⟩,⟨Z647,(R u98 Z1839 98),Z3614,Z647⟩,⟨(R u82 Z902 82),Z2257,Z3938,(R u82 Z902 82)⟩,⟨Z1248,(R u55 Z2601 55),Z4072,Z1248⟩⟩,⟨⟨Z497,Z1535,Z3220,Z497⟩,⟨Z671,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3716,Z671⟩,⟨(R u18 Z972 18),(R (R Z2300 u47 47) u61 61),Z3970,(R u18 Z972 18)⟩,⟨(R u82 Z1322 82),Z2793,Z4098,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1404,(R (R Z2933 u59 59) u61 61),(R Z4144 u117 117)⟩,⟨Z551,(R (R Z1654 u95 95) u128 128),Z3427,Z551⟩,⟨Z755,(R u98 Z2152 98),Z3835,Z755⟩,⟨(R u82 Z1107 82),Z2358,Z4012,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1470 u31 31) u61 61),Z3013,(R u65 Z232 65)⟩,⟨Z620,(R u98 Z1739 98),Z3572,Z620⟩,⟨(R Z825 u72 72),Z2224,Z3920,(R Z825 u72 72)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4046,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z440 65),Z1507,(R (R Z3096 u59 59) u64 64),(R u65 Z440 65)⟩,⟨Z653,(R u103 Z1880 103),Z3619,Z653⟩,⟨(R u82 Z910 82),Z2262,Z3948,(R u82 Z910 82)⟩,⟨Z1267,(R Z2670 u36 36),Z4077,Z1267⟩⟩,⟨⟨Z518,Z1540,(R (R Z3225 u125 125) u128 128),Z518⟩,⟨(R (R Z697 u6 6) u16 16),(R u40 (R u8 Z2026 8) 40),Z3726,(R (R Z697 u6 6) u16 16)⟩,⟨(R u82 Z998 82),Z2320,(R Z3976 u117 117),(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),(R Z2804 u117 117),(R Z4118 u115 115),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1423,(R Z2963 u125 125),(R Z4154 u115 115)⟩,⟨Z560,(R u34 (R u1 Z1663 1) 34),Z3456,Z560⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2163 98),Z3860,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1120 82),Z2367,Z4025,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,(R u127 (R u123 Z3045 123) 127),(R u65 Z239 65)⟩,⟨Z627,Z1746,Z3582,Z627⟩,⟨(R u18 (R u1 Z833 1) 18),Z2242,Z3925,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1215,(R u34 (R u18 Z2557 18) 34),Z4052,Z1215⟩⟩,⟨⟨(R u65 Z447 65),Z1516,(R u123 Z3105 123),(R u65 Z447 65)⟩,⟨Z658,(R u40 (R u34 Z1916 34) 40),Z3637,Z658⟩,⟨Z937,Z2268,(R Z3956 u117 117),Z937⟩,⟨Z1282,(R Z2695 u115 115),Z4086,Z1282⟩⟩,⟨⟨Z529,Z1551,Z3317,Z529⟩,⟨Z720,Z2091,Z3741,Z720⟩,⟨(R u82 Z1011 82),(R (R Z2328 u111 111) u125 125),Z3984,(R u82 Z1011 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u55 Z2817 55) 63),Z4124,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u123 Z1371 123),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4135 u115 115)⟩,⟨Z541,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3333,Z541⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z2112,Z3762,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨(R Z1071 u117 117),Z2333,Z3998,(R Z1071 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1436,Z2992,(R Z4159 u117 117)⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1695 65) 98),Z3465,(R Z588 u16 16)⟩,⟨Z810,(R (R Z2195 u47 47) u59 59),Z3868,Z810⟩,⟨Z1158,Z2374,Z4035,Z1158⟩⟩,⟨⟨Z343,(R (R Z1497 u95 95) u125 125),(R u127 (R u123 Z3063 123) 127),Z343⟩,⟨Z634,(R Z1796 u115 115),Z3595,Z634⟩,⟨(R u82 (R u65 Z866 65) 82),Z2254,Z3932,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1235,(R u98 (R u82 Z2586 82) 98),Z4064,Z1235⟩⟩,⟨⟨(R Z483 u2 2),Z1530,(R (R Z3199 u61 61) u64 64),(R Z483 u2 2)⟩,⟨Z666,(R u98 Z1948 98),Z3651,Z666⟩,⟨(R Z966 u115 115),Z2276,Z3964,(R Z966 u115 115)⟩,⟨(R u18 Z1303 18),Z2753,(R Z4094 u117 117),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1394,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4141 u115 115)⟩,⟨Z545,Z1644,Z3412,Z545⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u34 Z2137 34),Z3816,(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),Z2345,(R Z4007 u117 117),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z221 65),Z1444,Z3003,Z4163⟩,⟨(R Z617 u68 68),(R u98 Z1735 98),Z3496,(R Z617 u68 68)⟩,⟨Z819,(R u123 Z2212 123),Z3879,Z819⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4043,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z414 1),Z1503,(R (R Z3093 u59 59) u64 64),(R u1 Z414 1)⟩,⟨Z650,(R (R Z1850 u68 68) u104 104),Z3615,Z650⟩,⟨(R u82 Z903 82),Z2258,Z3940,(R u82 Z903 82)⟩,⟨Z1251,Z2604,(R Z4073 u115 115),Z1251⟩⟩,⟨⟨Z498,Z1536,Z3222,Z498⟩,⟨(R (R Z693 u6 6) u16 16),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3718,(R (R Z693 u6 6) u16 16)⟩,⟨(R u18 Z985 18),(R (R Z2302 u47 47) u61 61),Z3972,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),Z2794,Z4100,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1413,(R (R Z2934 u59 59) u61 61),Z4146⟩,⟨Z555,(R (R Z1655 u95 95) u128 128),Z3432,Z555⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2154 98),Z3848,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2361,Z4014,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1471 u31 31) u61 61),Z3015,(R u65 Z233 65)⟩,⟨Z621,(R u98 Z1740 98),Z3575,Z621⟩,⟨(R Z827 u72 72),Z2229,Z3921,(R Z827 u72 72)⟩,⟨Z1210,(R (R (R Z2486 u104 104) u111 111) u128 128),Z4048,Z1210⟩⟩,⟨⟨(R u65 Z441 65),Z1508,(R u123 Z3099 123),(R u65 Z441 65)⟩,⟨Z654,(R u103 Z1893 103),Z3620,Z654⟩,⟨(R u82 (R Z916 u66 66) 82),Z2265,Z3951,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1268,Z2690,Z4081,Z1268⟩⟩,⟨⟨Z519,Z1541,(R (R Z3226 u125 125) u128 128),Z519⟩,⟨Z704,(R u40 (R u8 Z2031 8) 40),Z3733,Z704⟩,⟨(R u82 Z1000 82),(R (R Z2323 u111 111) u125 125),Z3977,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R u63 (R u55 Z2808 55) 63),(R Z4119 u117 117),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1425,Z2965,(R Z4155 u115 115)⟩,⟨Z562,(R u34 (R u1 Z1666 1) 34),Z3458,Z562⟩,⟨Z804,Z2166,Z3861,Z804⟩,⟨(R u82 Z1121 82),Z2368,Z4027,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1490,(R u127 (R u123 Z3050 123) 127),(R (R Z296 u66 66) u72 72)⟩,⟨Z628,(R (R Z1769 u36 36) u39 39),Z3585,Z628⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2247 u36 36),Z3926,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1217,(R u34 (R u18 Z2560 18) 34),Z4054,Z1217⟩⟩,⟨⟨(R u65 Z449 65),Z1520,(R u123 Z3106 123),(R u65 Z449 65)⟩,⟨Z660,(R u40 (R u34 Z1917 34) 40),Z3639,Z660⟩,⟨Z940,Z2269,Z3957,Z940⟩,⟨Z1285,(R Z2697 u115 115),Z4090,Z1285⟩⟩,⟨⟨Z530,Z1552,Z3318,Z530⟩,⟨Z721,Z2096,Z3756,Z721⟩,⟨(R Z1021 u68 68),Z2329,Z3986,(R Z1021 u68 68)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u55 Z2821 55) 63),(R Z4127 u115 115),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z1376 123),(R (R Z2907 u119 119) u128 128),(R Z4136 u117 117)⟩,⟨Z542,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3337,Z542⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2114,Z3763,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1072 u117 117),Z2339,Z4000,(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1437,Z2997,(R Z4160 u117 117)⟩,⟨(R Z612 u68 68),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3467,(R Z612 u68 68)⟩,⟨Z813,(R (R Z2196 u47 47) u59 59),Z3873,Z813⟩,⟨Z1161,Z2375,Z4037,Z1161⟩⟩,⟨⟨(R u103 Z344 103),(R Z1498 u125 125),(R u123 (R Z3068 u115 115) 123),(R u103 Z344 103)⟩,⟨Z645,(R u98 Z1827 98),Z3596,Z645⟩,⟨(R u18 (R Z900 u2 2) 18),Z2255,(R Z3934 u115 115),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1239,(R u98 (R u82 Z2587 82) 98),Z4066,Z1239⟩⟩,⟨⟨(R Z484 u2 2),Z1532,(R (R Z3200 u61 61) u64 64),(R Z484 u2 2)⟩,⟨Z669,(R u98 Z1950 98),Z3668,Z669⟩,⟨(R Z967 u115 115),(R (R Z2297 u47 47) u61 61),Z3965,(R Z967 u115 115)⟩,⟨(R u82 Z1316 82),Z2773,Z4096,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1400,Z2912,(R Z4142 u115 115)⟩,⟨Z546,Z1646,Z3417,Z546⟩,⟨Z751,(R u98 Z2145 98),Z3823,Z751⟩,⟨(R u18 Z1094 18),Z2356,(R Z4008 u117 117),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1447,Z3004,(R u65 Z227 65)⟩,⟨Z618,(R u98 Z1736 98),Z3498,Z618⟩,⟨Z822,(R Z2218 u111 111),Z3881,Z822⟩,⟨(R (R Z1179 u95 95) u119 119),Z2474,(R Z4044 u115 115),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1504,(R (R Z3094 u59 59) u64 64),(R u1 Z417 1)⟩,⟨Z651,Z1852,Z3616,Z651⟩,⟨(R u82 Z906 82),Z2259,Z3942,(R u82 Z906 82)⟩,⟨Z1260,(R u55 Z2606 55),(R Z4074 u117 117),Z1260⟩⟩,⟨⟨(R Z510 u66 66),Z1538,Z3223,(R Z510 u66 66)⟩,⟨(R Z694 u16 16),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3719,(R Z694 u16 16)⟩,⟨(R u18 (R u4 Z986 4) 18),Z2309,Z3974,(R u18 (R u4 Z986 4) 18)⟩,⟨(R u82 Z1325 82),Z2799,Z4102,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1420,(R u123 Z2941 123),Z4152⟩,⟨Z556,(R (R Z1656 u95 95) u128 128),Z3452,Z556⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2160 98),Z3858,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2363,Z4016,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1473 u31 31) u61 61),Z3016,(R u65 Z237 65)⟩,⟨Z622,(R u98 Z1742 98),Z3578,Z622⟩,⟨(R Z828 u72 72),Z2230,Z3923,(R Z828 u72 72)⟩,⟨Z1212,(R (R Z2537 u115 115) u117 117),Z4049,Z1212⟩⟩,⟨⟨(R u65 Z443 65),Z1509,(R u123 Z3100 123),(R u65 Z443 65)⟩,⟨Z656,(R Z1903 u117 117),Z3632,Z656⟩,⟨Z917,Z2266,Z3952,Z917⟩,⟨Z1273,Z2691,Z4082,Z1273⟩⟩,⟨⟨Z522,Z1542,(R (R Z3227 u125 125) u128 128),Z522⟩,⟨Z713,Z2064,Z3735,Z713⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),Z3979,(R u82 Z1007 82)⟩,⟨Z1341,(R u63 (R u55 Z2811 55) 63),Z4120,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1426,Z2966,(R Z4156 u115 115)⟩,⟨Z564,(R u98 (R u65 Z1689 65) 98),Z3460,Z564⟩,⟨Z806,Z2170,Z3863,Z806⟩,⟨Z1129,Z2369,(R Z4028 u115 115),Z1129⟩⟩,⟨⟨Z340,(R Z1494 u95 95),(R u127 (R u123 Z3051 123) 127),Z340⟩,⟨Z630,(R u103 Z1777 103),Z3587,Z630⟩,⟨(R u82 (R u65 Z859 65) 82),Z2250,Z3927,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1223,(R u34 (R u18 Z2561 18) 34),Z4055,Z1223⟩⟩,⟨⟨(R u65 Z450 65),Z1527,(R Z3123 u128 128),(R u65 Z450 65)⟩,⟨Z663,(R u98 Z1936 98),Z3641,Z663⟩,⟨Z948,Z2270,Z3960,Z948⟩,⟨(R u18 Z1297 18),(R u55 Z2704 55),(R Z4091 u115 115),(R u18 Z1297 18)⟩⟩,⟨⟨Z531,Z1606,Z3323,Z531⟩,⟨Z722,Z2097,Z3758,Z722⟩,⟨Z1038,Z2330,Z3988,Z1038⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 (R u55 Z2824 55) 63),(R Z4128 u117 117),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 Z1387 123),(R (R Z2908 u104 104) u119 119),Z4139⟩,⟨Z543,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3339,Z543⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z2116,Z3764,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R Z1074 u117 117),Z2341,(R Z4005 u115 115),(R Z1074 u117 117)⟩⟩,⟨⟨Z194,Z1438,Z2998,(R Z4161 u117 117)⟩,⟨(R Z613 u68 68),(R u98 Z1731 98),Z3489,(R Z613 u68 68)⟩,⟨Z815,(R u123 Z2204 123),Z3874,Z815⟩,⟨Z1167,Z2377,Z4039,Z1167⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1499 u95 95) u125 125),Z3071,(R u103 Z345 103)⟩,⟨Z646,(R u98 Z1828 98),Z3613,Z646⟩,⟨(R u82 Z901 82),Z2256,(R Z3935 u117 117),(R u82 Z901 82)⟩,⟨Z1242,(R u55 Z2600 55),Z4069,Z1242⟩⟩,⟨⟨Z491,Z1533,(R (R Z3201 u61 61) u64 64),Z491⟩,⟨Z670,(R u103 Z1997 103),Z3670,Z670⟩,⟨Z970,(R (R Z2299 u47 47) u61 61),Z3968,Z970⟩,⟨(R u82 Z1319 82),Z2776,Z4097,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1401,Z2922,(R Z4143 u117 117)⟩,⟨Z550,Z1649,Z3420,Z550⟩,⟨Z752,(R u98 Z2148 98),Z3833,Z752⟩,⟨(R u82 Z1103 82),Z2357,Z4010,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1469 u31 31) u61 61),Z3007,(R u65 Z231 65)⟩,⟨Z619,(R u98 Z1737 98),Z3553,Z619⟩,⟨(R Z824 u72 72),Z2223,Z3919,(R Z824 u72 72)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z4045 u117 117),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z437 65),Z1506,(R Z3095 u59 59),(R u65 Z437 65)⟩,⟨Z652,(R Z1875 u39 39),Z3618,Z652⟩,⟨(R u82 Z907 82),Z2261,Z3945,(R u82 Z907 82)⟩,⟨Z1262,Z2647,Z4075,Z1262⟩⟩,⟨⟨Z512,Z1539,(R (R Z3224 u125 125) u128 128),Z512⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3724,(R (R Z695 u6 6) u16 16)⟩,⟨(R u82 Z997 82),Z2311,(R Z3975 u115 115),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R Z2802 u117 117),Z4115,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1421,(R u123 Z2942 123),(R (R Z4153 u115 115) u117 117)⟩,⟨Z557,(R (R Z1657 u95 95) u128 128),Z3454,Z557⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z2161 98),Z3859,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2365,Z4021,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1478,Z3017,(R u65 Z238 65)⟩,⟨Z625,(R u98 (R Z1745 u66 66) 98),Z3579,Z625⟩,⟨(R Z829 u72 72),Z2233,Z3924,(R Z829 u72 72)⟩,⟨Z1213,(R Z2538 u115 115),Z4050,Z1213⟩⟩,⟨⟨(R u65 Z446 65),Z1510,(R u123 Z3101 123),(R u65 Z446 65)⟩,⟨Z657,(R u34 Z1911 34),Z3633,Z657⟩,⟨Z935,Z2267,(R Z3955 u115 115),Z935⟩,⟨Z1280,Z2692,Z4084,Z1280⟩⟩,⟨⟨Z525,Z1545,(R Z3229 u128 128),Z525⟩,⟨Z718,Z2076,Z3737,Z718⟩,⟨(R u82 Z1009 82),(R (R Z2326 u111 111) u125 125),Z3982,(R u82 Z1009 82)⟩,⟨Z1349,(R u63 (R u55 Z2815 55) 63),Z4122,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1432,Z2971,(R Z4157 u115 115)⟩,⟨Z565,(R u98 (R u65 Z1692 65) 98),Z3462,Z565⟩,⟨Z807,(R (R Z2191 u47 47) u59 59),Z3864,Z807⟩,⟨(R u55 Z1142 55),Z2370,(R Z4029 u117 117),(R u55 Z1142 55)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z1495 u95 95) u125 125),(R u127 (R u123 Z3056 123) 127),(R u103 Z341 103)⟩,⟨Z632,(R u103 Z1779 103),Z3589,Z632⟩,⟨(R u82 (R u65 Z862 65) 82),Z2252,Z3929,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1226,(R u98 (R u82 Z2577 82) 98),(R Z4059 u115 115),Z1226⟩⟩,⟨⟨(R u65 Z452 65),Z1528,Z3177,(R u65 Z452 65)⟩,⟨Z664,(R u98 Z1937 98),Z3644,Z664⟩,⟨Z949,Z2272,Z3961,Z949⟩,⟨(R u18 Z1299 18),Z2706,(R Z4092 u115 115),(R u18 Z1299 18)⟩⟩,⟨⟨Z533,(R (R (R Z1627 u16 16) u24 24) u31 31),Z3327,Z533⟩,⟨Z724,Z2103,Z3759,Z724⟩,⟨Z1051,Z2331,Z3992,Z1051⟩,⟨(R (R Z1367 u31 31) u59 59),Z2859,Z4129,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
