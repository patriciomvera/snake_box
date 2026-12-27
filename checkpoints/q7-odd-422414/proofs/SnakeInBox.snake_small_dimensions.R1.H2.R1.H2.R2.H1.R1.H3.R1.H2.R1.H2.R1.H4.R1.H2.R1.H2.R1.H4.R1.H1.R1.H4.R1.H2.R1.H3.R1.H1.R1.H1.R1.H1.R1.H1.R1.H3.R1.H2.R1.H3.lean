import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1777541 : Store4 := (node (node (node (node (node (lf 1138823) (lf 16779141322) (lf 133056342933606) (lf 1138823)) (node (lf 16174817457) (lf 16980598971) (lf 16174817457) (lf 16174817457)) (node (lf 96718788228421268288176160) (lf 3547567) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136904298930391) (lf 105563317338136) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1761463) (lf 111225898279995991999184944) (lf 1761463) (lf 1761463)) (node (lf 11437260579666835947558) (lf 16980590780) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14698504331) (lf 3408225) (lf 14698504331) (lf 14698504331)) (node (lf 68725718605901) (lf 126454307012636) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 35736342732817) (lf 68727597867123) (lf 35736342732817) (lf 35736342732817)) (node (lf 136902151184567) (lf 8658034801) (lf 136902151184567) (lf 136902151184567)) (node (lf 62128917192721) (lf 3539313) (lf 62128917192721) (lf 62128917192721)) (node (lf 53332555800657) (lf 1572928) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1342104577746755594) (lf 66528306077785) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 68723570860061) (lf 3162419) (lf 68723570860061) (lf 68723570860061)) (node (lf 12617996333166656897094) (lf 3416479) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 13208364209916567142438) (lf 131956025983066) (lf 13208364209916567142438) (lf 13208364209916567142438)))) (node (node (node (lf 1630343) (lf 68727060930667) (lf 133057014022256) (lf 1630343)) (node (lf 63225610018867) (lf 16846250203) (lf 63225610018867) (lf 63225610018867)) (node (lf 12953551024) (lf 3342661) (lf 12953551024) (lf 12953551024)) (node (lf 136354006220952) (lf 1245208) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 1286283) (lf 1974448) (lf 1286283) (lf 1286283)) (node (lf 1107986675685277862) (lf 1056863) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6241755211) (lf 3539297) (lf 6241755211) (lf 6241755211)) (node (lf 68725987057693) (lf 1490998) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 53328528744465) (lf 13724936101522781667380) (lf 53328528744465) (lf 53328528744465)) (node (lf 136351858475160) (lf 8657969217) (lf 136351858475160) (lf 136351858475160)) (node (lf 132506252353681) (lf 3539315) (lf 132506252353681) (lf 132506252353681)) (node (lf 106390194929471083827036192) (lf 133053792796736) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 128655344099466) (lf 13872528070710125199448) (lf 128655344099466) (lf 128655344099466)) (node (lf 68723570810909) (lf 3506487) (lf 68723570810909) (lf 68723570810909)) (node (lf 14564384967) (lf 3383707) (lf 14564384967) (lf 14564384967)) (node (lf 66528037642343) (lf 126458870415456) (lf 66528037642343) (lf 66528037642343)))) (node (node (node (lf 13624500363) (lf 7584211051) (lf 138555109113976) (lf 13624500363)) (node (lf 12483739827) (lf 2072701) (lf 12483739827) (lf 12483739827)) (node (lf 56630687899719) (lf 3408215) (lf 56630687899719) (lf 56630687899719)) (node (lf 1558297154224275530) (lf 133051108442136) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1532043) (lf 1666395641519816786) (lf 1532043) (lf 1532043)) (node (lf 35737953558553) (lf 778303) (lf 35737953558553) (lf 35737953558553)) (node (lf 13960298694) (lf 3391851) (lf 13960298694) (lf 13960298694)) (node (lf 139103322218653) (lf 1523770) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 1368103) (lf 16712130743) (lf 1368103) (lf 1368103)) (node (lf 1414164371881812010) (lf 3482023) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 63228026216531) (lf 3424633) (lf 63228026216531) (lf 63228026216531)) (node (lf 15101264080) (lf 123159664394326) (lf 15101264080) (lf 15101264080))) (node (node (lf 1441962) (lf 136905775325369) (lf 1441962) (lf 1441962)) (node (lf 139100906021021) (lf 3440955) (lf 139100906021021) (lf 139100906021021)) (node (lf 66526426882133) (lf 3506559) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528037642313) (lf 1884262) (lf 66528037642313) (lf 66528037642313)))) (node (node (node (lf 1761433) (lf 62129856946257) (lf 1761433) (lf 1761433)) (node (lf 4094107701) (lf 14020102025498824900668) (lf 4094107701) (lf 4094107701)) (node (lf 126458200121478) (lf 3391835) (lf 126458200121478) (lf 126458200121478)) (node (lf 53332555817037) (lf 105563585773596) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 1286173) (lf 137455464243410) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 8658067577) (lf 66524816023605) (lf 66524816023605)) (node (lf 1654982) (lf 3408241) (lf 1654982) (lf 1654982)) (node (lf 6510338139) (lf 136351925076026) (lf 6510338139) (lf 6510338139))) (node (node (lf 15503515783) (lf 16577781975) (lf 15503515783) (lf 15503515783)) (node (lf 1548349) (lf 3178789) (lf 1548349) (lf 1548349)) (node (lf 16242131155) (lf 3187075) (lf 16242131155) (lf 16242131155)) (node (lf 1892455) (lf 136353804124246) (lf 1892455) (lf 1892455))) (node (node (lf 62126769446957) (lf 16711876792) (lf 62126769446957) (lf 62126769446957)) (node (lf 4362592315) (lf 3408193) (lf 4362592315) (lf 4362592315)) (node (lf 66526426882073) (lf 1179664) (lf 66526426882073) (lf 66526426882073)) (node (lf 59930564976683) (lf 2031736) (lf 59930564976683) (lf 59930564976683))))) (node (node (node (node (lf 1130630) (lf 16779141290) (lf 136354877866086) (lf 1130630)) (node (lf 16174686353) (lf 16846315755) (lf 16174686353) (lf 16174686353)) (node (lf 96718788228421268019740704) (lf 3195205) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 123709622509721) (lf 117657945423896) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 14429905031) (lf 111225898279995991998988336) (lf 14429905031) (lf 14429905031)) (node (lf 1396149973103861810) (lf 139104999932092) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 15772246155) (lf 3440993) (lf 15772246155) (lf 15772246155)) (node (lf 68725718605853) (lf 131951865233436) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 53328528777233) (lf 66528306159701) (lf 53328528777233) (lf 53328528777233)) (node (lf 136901614297241) (lf 8658034785) (lf 136901614297241) (lf 136901614297241)) (node (lf 16175079633) (lf 3359091) (lf 16175079633) (lf 16175079633)) (node (lf 106390194929471084095537232) (lf 126456722931776) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 12550758539) (lf 66528306077753) (lf 12550758539) (lf 12550758539)) (node (lf 68723839311925) (lf 3359031) (lf 68723839311925) (lf 68723839311925)) (node (lf 1540282755513507922) (lf 3441021) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 16510673094) (lf 136354072559706) (lf 16510673094) (lf 16510673094)))) (node (node (node (lf 5033517067) (lf 68726792478765) (lf 136355548954736) (lf 5033517067)) (node (lf 63225878454323) (lf 16846250171) (lf 63225878454323) (lf 63225878454323)) (node (lf 12953518256) (lf 3211591) (lf 12953518256) (lf 12953518256)) (node (lf 12765570287955625001034) (lf 126454038577176) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 1532061) (lf 16174940336) (lf 1532061) (lf 1532061)) (node (lf 1515577) (lf 1056831) (lf 1515577) (lf 1515577)) (node (lf 6241787981) (lf 3342691) (lf 6241787981) (lf 6241787981)) (node (lf 139103322218715) (lf 105565599039546) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 53330676293657) (lf 16712130803) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 8657838145) (lf 1531963) (lf 1531963)) (node (lf 1728595) (lf 3309941) (lf 1728595) (lf 1728595)) (node (lf 123709890961617) (lf 136352327729216) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3288703019) (lf 13872528070710125199416) (lf 3288703019) (lf 3288703019)) (node (lf 68723570745373) (lf 3522871) (lf 68723570745373) (lf 68723570745373)) (node (lf 14430134471) (lf 3408255) (lf 14430134471) (lf 14430134471)) (node (lf 62129454243913) (lf 131956428636256) (lf 62129454243913) (lf 62129454243913)))) (node (node (node (lf 5570453523) (lf 7584211047) (lf 5570453523) (lf 5570453523)) (node (lf 16241836211) (lf 68727329366077) (lf 16241836211) (lf 16241836211)) (node (lf 1468220762355195910) (lf 3424599) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 14832853195) (lf 136349643374616) (lf 14832853195) (lf 14832853195))) (node (node (lf 1794187) (lf 1666395641519816754) (lf 1794187) (lf 1794187)) (node (lf 66524816023607) (lf 1720445433782452286) (lf 66524816023607) (lf 66524816023607)) (node (lf 13960298694) (lf 3457387) (lf 13960298694) (lf 13960298694)) (node (lf 123160135155868) (lf 126456320278586) (lf 123160135155868) (lf 123160135155868))) (node (node (lf 56628540153895) (lf 16577880295) (lf 56628540153895) (lf 56628540153895)) (node (lf 1414164371814629418) (lf 3514795) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12470404365078758055954) (lf 3449251) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 63229100089443) (lf 1753174) (lf 63229100089443) (lf 63229100089443))) (node (node (lf 1441958) (lf 16712122584) (lf 1441958) (lf 1441958)) (node (lf 139101174472861) (lf 3506491) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526963769431) (lf 3539327) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528037642281) (lf 1917034) (lf 66528037642281) (lf 66528037642281)))) (node (node (node (lf 14429905049) (lf 62129856913489) (lf 14429905049) (lf 14429905049)) (node (lf 7852204085) (lf 14020102025498824769596) (lf 7852204085) (lf 7852204085)) (node (lf 5973352521) (lf 3490139) (lf 5973352521) (lf 5973352521)) (node (lf 68725987057755) (lf 119857237147676) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 14832607389) (lf 137455464243378) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023593) (lf 8658067569) (lf 66524816023593) (lf 66524816023593)) (node (lf 1712209) (lf 3441009) (lf 1712209) (lf 1712209)) (node (lf 6510338135) (lf 138550948364346) (lf 6510338135) (lf 6510338135))) (node (node (lf 126456052375686) (lf 16577781943) (lf 126456052375686) (lf 126456052375686)) (node (lf 35738222026781) (lf 3309861) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973385299) (lf 3219847) (lf 5973385299) (lf 5973385299)) (node (lf 57731273482311) (lf 123159932829786) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 62126769446953) (lf 16980599027) (lf 62126769446953) (lf 62126769446953)) (node (lf 4228341815) (lf 3473729) (lf 4228341815) (lf 4228341815)) (node (lf 66526963769429) (lf 128652524994576) (lf 66526963769429) (lf 66526963769429)) (node (lf 13355938164705535475786) (lf 2064508) (lf 13355938164705535475786) (lf 13355938164705535475786))))) (node (node (node (node (lf 4765048839) (lf 15772237994) (lf 138553901154406) (lf 4765048839)) (node (lf 132504104607889) (lf 16846315739) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115557171377) (lf 3260741) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904298930329) (lf 119856968712216) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 117659959230598) (lf 111225898279995991730552880) (lf 117659959230598) (lf 117659959230598)) (node (lf 1396149973103861798) (lf 16980345020) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 128657491845258) (lf 3490145) (lf 128657491845258) (lf 128657491845258)) (node (lf 68725987057749) (lf 136349911810076) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 53330676293661) (lf 68727597867093) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184537) (lf 8658034753) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101206673) (lf 3391859) (lf 15101206673) (lf 15101206673)) (node (lf 106390194929471084095537184) (lf 128655746220096) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 15772115115) (lf 66528305946681) (lf 15772115115) (lf 15772115115)) (node (lf 68723839311917) (lf 3408183) (lf 68723839311917) (lf 68723839311917)) (node (lf 1540282755513507910) (lf 3473789) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 16510673062) (lf 138553095848026) (lf 16510673062) (lf 16510673062)))) (node (node (node (lf 1400971) (lf 68727060930637) (lf 138554572243056) (lf 1400971)) (node (lf 63225878470707) (lf 16846119099) (lf 63225878470707) (lf 63225878470707)) (node (lf 178126521466952) (lf 3277139) (lf 178126521466952) (lf 178126521466952)) (node (lf 1558297154291458130) (lf 128653061865496) (lf 1558297154291458130) (lf 1558297154291458130))) (node (node (lf 1794205) (lf 1990771) (lf 1794205) (lf 1794205)) (node (lf 35737953558581) (lf 909407) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315628109) (lf 3359079) (lf 7315628109) (lf 7315628109)) (node (lf 123709890977949) (lf 119859250413626) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 53330676293649) (lf 16712130791) (lf 53330676293649) (lf 53330676293649)) (node (lf 11584834534455804051498) (lf 3350935) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 63227757764691) (lf 3375481) (lf 63227757764691) (lf 63227757764691)) (node (lf 15101296856) (lf 138551351017536) (lf 15101296856) (lf 15101296856))) (node (node (lf 4094042157) (lf 13872528070710125068344) (lf 4094042157) (lf 4094042157)) (node (lf 106115557187741) (lf 3359035) (lf 106115557187741) (lf 106115557187741)) (node (lf 1108004270019068102) (lf 3441023) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 66527500755017) (lf 136354475212896) (lf 66527500755017) (lf 66527500755017)))) (node (node (node (lf 1253511) (lf 7449960551) (lf 1253511) (lf 1253511)) (node (lf 16241868979) (lf 68727329235005) (lf 16241868979) (lf 16241868979)) (node (lf 15503909063) (lf 3490135) (lf 15503909063) (lf 15503909063)) (node (lf 1126020867820241098) (lf 138548666662936) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 1794235) (lf 1666395641519685682) (lf 1794235) (lf 1794235)) (node (lf 66524279136297) (lf 2056439) (lf 66524279136297) (lf 66524279136297)) (node (lf 1704138) (lf 3285391) (lf 1704138) (lf 1704138)) (node (lf 138553297944732) (lf 131953878499386) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 12282290311) (lf 16577880279) (lf 12282290311) (lf 12282290311)) (node (lf 12685107371) (lf 3547567) (lf 12685107371) (lf 12685107371)) (node (lf 14631485651) (lf 3473785) (lf 14631485651) (lf 14631485651)) (node (lf 194620672491619) (lf 128657222615126) (lf 194620672491619) (lf 194620672491619))) (node (node (lf 1392806) (lf 16712122552) (lf 1392806) (lf 1392806)) (node (lf 105565801365660) (lf 3522875) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332287348761) (lf 102264245534736) (lf 53332287348761) (lf 53332287348761)) (node (lf 1925227) (lf 1966192) (lf 1925227) (lf 1925227)))) (node (node (node (lf 1499271) (lf 62129722499121) (lf 1499271) (lf 1499271)) (node (lf 1499191) (lf 14020102025498287898684) (lf 1499191) (lf 1499191)) (node (lf 1663051) (lf 3318163) (lf 1663051) (lf 1663051)) (node (lf 53332555816989) (lf 123155772080156) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 35736342732825) (lf 135256239390898) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023577) (lf 8658067553) (lf 66524816023577) (lf 66524816023577)) (node (lf 62128917192781) (lf 3457393) (lf 62128917192781) (lf 62128917192781)) (node (lf 6376087639) (lf 117660629778496) (lf 6376087639) (lf 6376087639))) (node (node (lf 3825606697) (lf 16577650871) (lf 3825606697) (lf 3825606697)) (node (lf 68723839311931) (lf 3326245) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852499029) (lf 3375485) (lf 7852499029) (lf 7852499029)) (node (lf 13208364209916567371846) (lf 1785946) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 62126769446929) (lf 16980599019) (lf 62126769446929) (lf 62126769446929)) (node (lf 96718788228421268288241712) (lf 3506497) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66526963769417) (lf 85772107743256) (lf 66526963769417) (lf 66526963769417)) (node (lf 13355938164705535475754) (lf 128658296356966) (lf 13355938164705535475754) (lf 13355938164705535475754))))) (node (node (node (node (lf 1368199) (lf 137454725709994) (lf 131957099724906) (lf 1368199)) (node (lf 1466419) (lf 16846315707) (lf 1466419) (lf 1466419)) (node (lf 12953551032) (lf 3293509) (lf 12953551032) (lf 12953551032)) (node (lf 123159866687640) (lf 123155503644696) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 1253401) (lf 1974480) (lf 1253401) (lf 1253401)) (node (lf 1396149973036711974) (lf 1056879) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 5436448843) (lf 3514795) (lf 5436448843) (lf 5436448843)) (node (lf 68725987057741) (lf 138548935098396) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 35736342700049) (lf 68727597867061) (lf 35736342700049) (lf 35736342700049)) (node (lf 105565532897432) (lf 8657969249) (lf 105565532897432) (lf 105565532897432)) (node (lf 16174948497) (lf 3424627) (lf 16174948497) (lf 16174948497)) (node (lf 106390194929471084095471648) (lf 131954281152576) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 15771984011) (lf 66527500640313) (lf 15771984011) (lf 15771984011)) (node (lf 68723839311901) (lf 3424567) (lf 68723839311901) (lf 68723839311901)) (node (lf 1540282755446358086) (lf 3359103) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 15503769766) (lf 1835104) (lf 15503769766) (lf 15503769766)))) (node (node (node (lf 1663115) (lf 68727060930605) (lf 136355683172466) (lf 1663115)) (node (lf 11289668611578937106450) (lf 9298289549712696230074) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1630279) (lf 3359063) (lf 1630279) (lf 1630279)) (node (lf 1558297154291458122) (lf 131951596797976) (lf 1558297154291458122) (lf 1558297154291458122))) (node (node (lf 14698373277) (lf 64329148424243) (lf 14698373277) (lf 14698373277)) (node (lf 66524279136309) (lf 909375) (lf 66524279136309) (lf 66524279136309)) (node (lf 14027415751) (lf 3424615) (lf 14027415751) (lf 14027415751)) (node (lf 139103053766813) (lf 123157785346106) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 160532187676712) (lf 16712130775) (lf 160532187676712) (lf 160532187676712)) (node (lf 1414164371881812018) (lf 3449251) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 63227623530515) (lf 3408249) (lf 63227623530515) (lf 63227623530515)) (node (lf 15101296848) (lf 119861129461846) (lf 15101296848) (lf 15101296848))) (node (node (lf 11879669927) (lf 13872528070709319761976) (lf 11879669927) (lf 11879669927)) (node (lf 139101174472891) (lf 3391803) (lf 139101174472891) (lf 139101174472891)) (node (lf 1777753) (lf 3473791) (lf 1777753) (lf 1777753)) (node (lf 66527500754985) (lf 138553498501216) (lf 66527500754985) (lf 66527500754985)))) (node (node (node (lf 1499289) (lf 62129856946281) (lf 1499289) (lf 1499289)) (node (lf 3825639475) (lf 14020102025498824900700) (lf 3825639475) (lf 3825639475)) (node (lf 15503777927) (lf 3359067) (lf 15503777927) (lf 15503777927)) (node (lf 1810525) (lf 102265050841116) (lf 1810525) (lf 1810525))) (node (node (lf 119859250954378) (lf 1666395090623021106) (lf 119859250954378) (lf 119859250954378)) (node (lf 66524279136281) (lf 2048246) (lf 66524279136281) (lf 66524279136281)) (node (lf 1704134) (lf 3375473) (lf 1704134) (lf 1704134)) (node (lf 138553499295900) (lf 133053390143546) (lf 138553499295900) (lf 138553499295900))) (node (node (lf 15503646887) (lf 16577880247) (lf 15503646887) (lf 15503646887)) (node (lf 1126003273486450858) (lf 3383707) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16242098387) (lf 3539321) (lf 16242098387) (lf 16242098387)) (node (lf 194621209395299) (lf 131955757547606) (lf 194621209395299) (lf 194621209395299))) (node (node (lf 1450033) (lf 136905708208312) (lf 1450033) (lf 1450033)) (node (lf 138551150198940) (lf 3375425) (lf 138551150198940) (lf 138551150198940)) (node (lf 66526426882121) (lf 119856431841296) (lf 66526426882121) (lf 66526426882121)) (node (lf 59930565173323) (lf 1982578) (lf 59930565173323) (lf 59930565173323)))) (node (node (node (lf 1761415) (lf 111225898279995991999184976) (lf 1761415) (lf 1761415)) (node (lf 34638441930803) (lf 16980590812) (lf 34638441930803) (lf 34638441930803)) (node (lf 15772377291) (lf 3375457) (lf 15772377291) (lf 15772377291)) (node (lf 68725718605909) (lf 1277980) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 53328528777241) (lf 137455262646450) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288719513) (lf 8658067521) (lf 106115288719513) (lf 106115288719513)) (node (lf 62128917192777) (lf 3482023) (lf 62128917192777) (lf 62128917192777)) (node (lf 1843297) (lf 119859653066816) (lf 1843297) (lf 1843297))) (node (node (lf 1400875) (lf 9150697582724241866934) (lf 1400875) (lf 1400875)) (node (lf 68723570860077) (lf 3162411) (lf 68723570860077) (lf 68723570860077)) (node (lf 1761367) (lf 3391869) (lf 1761367) (lf 1761367)) (node (lf 13208364209916567371814) (lf 126458467762266) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 12953460881) (lf 16980599003) (lf 12953460881) (lf 12953460881)) (node (lf 96718788228421268288241696) (lf 3522881) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66526963769369) (lf 102264782405656) (lf 66526963769369) (lf 66526963769369)) (node (lf 13355938164705535279146) (lf 131956831289446) (lf 13355938164705535279146) (lf 13355938164705535279146))))))
set_option maxRecDepth 65536 in
private def p1777541 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a196c3690659 0xda417b441382fe 0xfac0bf838e882b 0xb5417f44178816) (w 0x100c20983e885ff 0x104e1a9835087d3 0xcee1a883530675 0xc8a20cc07d0205)) (q (w 0x7241a8c35106a6 0x9a220ec26d0837 0xd9c159441f83d2 0xda41b3442185ae) (w 0x1096159831f0847 0xcb41a644278392 0xbb61b482ec8853 0x13c183831d05b5))) (q (q (w 0x108c1a642db821a 0x84c215c2b30847 0xda419b442d883e 0x6741d1442f86ce) (w 0xdc4159443187c2 0xacc16a837286e3 0x50402481c88867 0x84410a83fe886b)) (q (w 0x6e40dd83ce886f 0xf440de83da8377 0xd6417041bb8376 0xf3e06e80fc85c3) (w 0x7a4137833b0441 0x10e610a82b90412 0x74221dc143044d 0xb5c1ae443d8286)))) (q (q (q (w 0x10fe07c810085af 0xbf4192c3270649 0xb9a221c1c70883 0xda418b42cf859e) (w 0xbca18bc31f05cf 0xd8417742f385a6 0xbce179831a85df 0x41a222c0290005)) (q (w 0xdb4159444781ee 0x10ce21982ea86db 0xf4c224c1bd07b9 0x113601980028897) (w 0xba2171c36905c5 0xd4c18942d385a6 0xc3e1b4830e8627 0xa82227c36106bd))) (q (q (w 0xb3416e44518502 0xc400142cd809e 0x114e14082b685bb 0x81a22ac4410201) (w 0xada103c28b00ca 0xbbc172445784fe 0x11661b0831885df 0x4840ca445b8622)) (q (w 0x15e02b807488bb 0xacc080841506cd 0xd9e0f481e08203 0x101e10a8213080d) (w 0xf6a20ac2d10679 0xe761ce83ef0346 0x117e10f833b04dd 0x1d2230c0150899))))) (q (q (q (q (w 0xd4c1a3406980d2 0x4e2178c2f1068f 0xda41a14463824a 0xb961b082e486d3) (w 0xa16bc2d70685 0x7a422f4343803e 0x117e15682a90412 0xb721a7c44f069d)) (q (w 0x2041144465803e 0x11a60bf826c88cf 0xa1a2c3610689 0x113c19c446b803a) (w 0x11b606c81068673 0xbd2237c1190271 0x90414d42d585aa 0x11c61a181ba85eb))) (q (q (w 0xfda234c0b708d1 0x6a414b447384aa 0x11de08f81ba88eb 0xb4619e82d105f5) (w 0xcca177c2ef0141 0x2340674333867e 0xcc61b08330867b 0x1ca066c2d50199)) (q (w 0xaa420c407380ee 0x82414e433f8562 0x11e610482228833 0xc62197c353065d) (w 0xa3415b42e585ca 0xd4e0bc826c8633 0x8aa23dc0770215 0x11540e2422b80ee)))) (q (q (q (w 0xa8e0d582a288ab 0x108e159842304d9 0x10940e2447d8482 0x120622c836a88ff) (w 0xaf40cd82b30316 0xb9405144838372 0x3ec0a8808d031a 0xafc07380fe85cb)) (q (w 0x84410481fa890b 0x12261268274890f 0x7a40bf841b04dd 0x122e14382b68837) (w 0xc5e0c683170389 0x7ae0f5813f043d 0xc52219c4330145 0x123605182d385a6))) (q (q (w 0x41a1b7c36f0565 0xdac159448f81e6 0x124e0cd847e8923 0xdaa24ac0ed020d) (w 0xd7e159835f06c2 0xc240864361852e 0xdae14182b68613 0xc9c18a449784aa)) (q (w 0x126616a8372862b 0xcee20f833b043d 0x732175c30105d5 0x10bc159430182de) (w 0x126e0f481dc885f 0x127610f8339052d 0x43224fc11d0269 0xc9c18d4307860e)))))) (q (q (q (q (q (w 0x33c24c82b28637 0x71e21281c6864f 0x109615984810319 0x11a220fc2c1083d) (w 0x9fc15144698586 0x120612b848a8547 0xf3a21ac2c70869 0xb2c22a43cf81f2)) (q (w 0x122e0dc849288ab 0x106a18bc1b9062d 0xb64027441b8586 0xb66181810c809f) (w 0xaca086c3050219 0xd6416f42b386e6 0xb661ad82d885bf 0xc1a086c3350219))) (q (q (w 0xafc1e74303863a 0xc1e15e848a860b 0x4c2172c1bd05c9 0x9ec15b4131821e) (w 0xcd614282b6863b 0xb6a1acc0db01fd 0x7bc16d411b8236 0x39416641ed83da)) (q (w 0xd6e217821e81cb 0x10fa1b9c3390531 0x36408443cf85ee 0x24c06b442f80ee) (w 0x35e12782b68127 0x62c11881f7052d 0x8bc14d418b889e 0x83c10682da83ef)))) (q (q (q (w 0x42c03b8224841b 0xd3413780ab04c6 0x8be1a68269066e 0x40216dc11f0401) (w 0xb44112448b81ba 0x2fc08342d18206 0x126610482968927 0x5b2250c0f30211)) (q (w 0x26c12444a382b2 0x8aa124c26904de 0x4c0a9422b8276 0x42a009c2330462) (w 0x4a40fd4153810a 0x95419a4129825a 0x3fc22081c4825b 0x12661208498894b))) (q (q (w 0xc12081c2f70205 0xc72182c07b0176 0x55c0ca44a784aa 0x10fe06e843e8953) (w 0x18602782df00c1 0xb7e1b683470461 0x8e2255c27d056d 0x92c18e44ad82aa)) (q (w 0x12c608a81e2895f 0x12ce08781d303b9 0x9041348217052d 0x12d60a88162842f) (w 0x85a25bc1230269 0xc8c210844f0826 0x85e0e1831f0642 0xc2a1a8c3510389))))) (q (q (q (q (w 0x1ec16642d985b2 0xd3c134407980f2 0x85c10c821b052e 0x85421042178482) (w 0x86e00781388433 0x9ba092c00f0249 0xc0c1a5430b8856 0x5860a881608607)) (q (w 0xb6a1a5c2f301a1 0x254054434f8512 0x53c04f808e812b 0xb840ea82310466) (w 0x834166804f0656 0x91c122820c809f 0x7cc0f8804e811f 0x107c07580e901c2))) (q (q (w 0x126414b826d04d2 0xda415582410536 0x104c190844f063e 0x95c1b5404f8646) (w 0x2a61288276813f 0x3a607381a908a9 0x53e0cd8443087d 0x8320eac0e10539)) (q (w 0x11e20f9c1f103e6 0x2f425242778422 0x36c1e742e182fe 0x49409c43218842) (w 0xc8e02d8074824b 0x118a1e7c0810941 0x1c004807500ca 0x92618182488857)))) (q (q (q (w 0x7a4137842903c1 0x107a0f0c213017a 0xc423843038826 0x1a2214c3af006a) (w 0x24003813908ee 0x1a2003c001003e 0x1c226400980b6 0x113621480cb0887)) (q (w 0x26191800d0011 0xc8a105c20b0531 0x3c0068139022a 0x1c01081158006) (w 0x10a4065844d0376 0xf7401a8442800f 0xe12003c0070372 0x11c19f40cb8096))) (q (q (w 0x6ee17780ce8273 0xfe2177c08d0469 0xb64089432384ea 0x8d61a282348227) (w 0xfc216cc08d0141 0x904135433f8962 0x10a60008024870b 0x3421480570231)) (q (w 0xaca08cc0010436 0xc5a066c0dd019a 0x3ec1d4421b82a2 0x10a600a82dc862f) (w 0xe9a031c0630005 0xec2221c19b033a 0x6741cb444d862e 0x7c08a4455875e))))))) (q (q (q (q (q (q (w 0x6a41f241158042 0x7321cdc4430736 0xd421543e5836a 0xe72215c2dd0002) (w 0x65c180439d8736 0x118e19884868887 0x17404c812b0235 0xa6414b821f00da)) (q (w 0x88202ec2bb0442 0x8241ad406d83d2 0x47c09a411b8576 0xa5e0a281348257) (w 0x8400e81190005 0x5e41c34119862e 0x5d41f6431782e6 0xe0a18bc3170726))) (q (q (w 0xc5c1ec83d102fe 0x3ec00b83a8862f 0x61c13940fb8232 0xd6e06284948233) (w 0x10fa1c1c2590961 0xaec13b4387857e 0xbd615c82f484ef 0x12d21c9c2bb0831)) (q (w 0x84c0f543d9837a 0x3a602280e883d7 0x11f220cc2c10859 0xaec24e442d8572) (w 0x53e0dc814e887f 0x122a170c2c305c1 0x3e4066447181f2 0x3e616281e0819b)))) (q (q (q (w 0x85a08dc2110235 0xb0411741e1855a 0x7ae16381ea842f 0x53a0b0c1bd02c1) (w 0x12c170414f8596 0x8be15f8470837b 0x782066c2bf0199 0x47c14b41e1854e)) (q (w 0xa9e0e981de852f 0x9d2162c2570639 0x7a420842e184a2 0x2ac2364471880a) (w 0x11de007846a88db 0x103a23cc06708d5 0xfe2207c40103d2 0x11dc237447d8182))) (q (q (w 0x11be23580010042 0x11ac02bc00d00ad 0xf6c1ec83d088ef 0x122e0f483f087a3) (w 0x9ba24ac08107e9 0x9041fd426f86a2 0x80a1a8c3f907ee 0x1022032c28b00ca)) (q (w 0x9aa24cc40d0482 0xce413b449d83d2 0x105413b43398726 0x13e02781c48943) (w 0xbd2252c0790611 0x5e420c42d785ae 0xae41af82f48963 0x7cc0bb826886bf))))) (q (q (q (q (w 0x28a25ac2b9041a 0x3bc22840a3811a 0x12ee16181c68973 0xb6225ec2c3084d) (w 0xaec1b742d981f6 0x3ec19344bf81f6 0x33e07d80ce864f 0x9ca177c15105dd)) (q (w 0x1fc08444c1856a 0xd2e1a5818e8987 0x1112071c0e301c9 0x69418440e5802a) (w 0x17c10144c5834e 0x13261168094898f 0xb3605a80af0599 0x98e11082630531))) (q (q (w 0x7420fec33303f9 0x7e40c74333828a 0x3ec21041f9853a 0x133609e84a48997) (w 0xcf2267c19d0319 0xb0424e433d81f6 0x3ec0ce81c6893b 0x6ee07d81ba89a3)) (q (w 0x8da068c0fb01a1 0x110c20c44d383a6 0x95c19a44d586be 0x86607d821889af) (w 0xff217dc4a105f5 0xa6a1fec437080e 0x8e41fb44078336 0x1164093818e8473)))) (q (q (q (w 0x49e0cc8491038e 0x120a0c7c08d064d 0x2cc1fc419982a2 0x11419044378752) (w 0xbc406943218596 0x10fa11bc2ab046e 0x74c11b42f18412 0xe3c02583c6846f)) (q (w 0x120e0bf83b8887f 0x12861ca817f0821 0xe7a241c48306fd 0x92226cc389007e) (w 0x66c10d424982ba 0x86e1ef84050802 0x102c206842d0811 0x10060f4830a87bf))) (q (q (w 0x92222ac4550759 0x10641a6813d027e 0x7a421084bd08fe 0x136e10483608493) (w 0xf5e1c7817507ad 0x106226ec02908d5 0x3ec06944df8482 0x6e60dc84ce81a7)) (q (w 0x1b223ac2bd08e9 0x3ec1a5406d8582 0x78615781e08697 0x126a20ec2c30839) (w 0x3ec051449b8426 0x1b6109806c8147 0x11d2203c2bd080d 0xfec1a8839f0412)))))) (q (q (q (q (q (w 0xdea23ac3f307ea 0x89411081410412 0xdd4024837e8443 0x11641a2818a8093) (w 0x9a40ed82308317 0xc3c1b4841302c2 0x76e0a8835d06c6 0x11c2118c1ab0959)) (q (w 0xb821a2c30b085a 0x82403640c18182 0xf540bc838c85c3 0x9ec118829e86eb) (w 0x86e109821a8463 0x103a170c2e107e1 0xfc21a2c30b068a 0xa641b18413083e))) (q (q (w 0xfd41c4820902f2 0xfcc1e9835107f6 0x1941fc837b81b2 0xd8c0b98302871b) (w 0x11d41fc835107e2 0x1941e983f507ce 0xfd421c83f28607 0xfc418b83fb00ca)) (q (w 0x124c055847d00ee 0xc0c07681070212 0x5cc20c40ed88ee 0xfe41a883f101f6) (w 0xf4c1fa83b107ce 0x84c1f8430388ee 0xfd41eac47706c7 0x3b60768302881f)))) (q (q (q (w 0xfd41e981790871 0xfc41f983fb0712 0x41c03280ab08fa 0xc0e23b838d00ee) (w 0xfcc104837300d9 0x36403b83f100ca 0xfe41a8847707ea 0xc0c05f810707f6)) (q (w 0x11dc032837a80db 0x42408580bf07f2 0x3ec258406d80da 0xe241fa83f906a2) (w 0x11dc1e983b107e2 0x3ec26a430380da 0xfc41a883f70426 0x3b41fa83fb0762))) (q (q (w 0x41c06c806d08ee 0x1b61fc8303017e 0xfd2076c34507bd 0x119c036430386c6) (w 0xd16109840080db 0xec21b1c09f07f9 0x1b4240837381f6 0xfc40f4822086f7)) (q (w 0x42c03b807f07ce 0x2ac1a283f080ff 0xc5c210833700fe 0xc1c26b83e280ff) (w 0x1b404f807f07da 0x1012110c31706f6 0x88420883ef0492 0xc5c1bd806d045a))))) (q (q (q (q (w 0xc1c26b83e08443 0x1b4110840d07d6 0xfe2110c31706f6 0x13741d3407f80fe) (w 0x1fc1f78395007e 0x8841bd806d013e 0xb841f9407f87ea 0x46a110c10b00ee)) (q (w 0x5bc1ba81d10276 0x2ac1f881e9068a 0xfec21083370442 0xdec036809f07f2) (w 0x88203fc3f500fe 0xfe41d884bf082a 0x1fc05f83fb07ea 0x120404f847706c6))) (q (q (w 0xeba036c46700da 0x44a03fc3b904de 0x1624d81df000a 0x9aa036c02100d9) (w 0x27e1fa83510916 0x172005c00b00c1 0x12e4036405d841a 0x126c087813680c3)) (q (w 0xdb4112832f0276 0x86407d81e9066e 0xec41fa83f903a6 0xfc403b83f707e6) (w 0x44e03083fd0216 0x44c13e84790405 0x44e03682c500da 0xfc40bc80fb0689)))) (q (q (q (w 0xf4c1d883f507f2 0x44c05580bf0712 0x5cc1f340bf80c2 0x12089c3d307f2) (w 0x7a420f81d30486 0xb141f883f707e6 0xcbc10b813f027a 0x7a41b684210826)) (q (w 0xfc41fc83f501f6 0x57c03083b107ce 0x2fc12e84ab07fa 0x6c1c4400580da) (w 0x141f383f902fe 0x1441534005817e 0x6e04a83f307ee 0x5b40e681ab02b1))) (q (q (w 0x126c185810f02de 0xfdc00d81d30156 0xcbc0f483f304ba 0xb141d880fb06da) (w 0xff403083f107f2 0x1b405f825d0956 0x11dc23383f5000a 0x6e0d4804e800b)) (q (w 0xed41d984df076d 0x76c203404f8776 0xe440f4838480c3 0xfa42508417069a) (w 0x1b6076842102fe 0xf1c1e684df0791 0x90420f40958786 0xe3c1ca838b0722)))))))) (q (q (q (q (q (q (q (w 0x11141cb40bf869a 0xeec1da83b70036 0xb740df831701f6 0x108405e80be8037) (w 0x1b60df831700da 0x10241f080dd00c1 0x86c20683ff0932 0x25403683fd069e)) (q (w 0x6fc18b801b009e 0x6e16e800507a6 0x13e1d5804b06fd 0x12c03682130715) (w 0x10fc02780fb012a 0xc5c00282dd0036 0x186240801b837e 0x1fc0cd84d70759))) (q (q (w 0xecc1bf80bd03d2 0x3ec1d583bb076a 0xe72036c005037e 0xc0df847f0052) (w 0x184036836309ae 0x18600d81bf062e 0x70c0b2813b0261 0xc54014839b001e)) (q (w 0xc5c2108371063e 0x3ec0018033037e 0xd8c16e83d3009e 0x6e002801b00c2) (w 0x18603381230409 0x6e00b80210035 0xa030c0610005 0x3e402880750022)))) (q (q (q (w 0x4ec09b8135021e 0xecc1bf80bd0836 0xb741d5801701f6 0x120a033c00501f6) (w 0x13a036c0fb002e 0xb740368067002e 0xed2027c0fb000a 0x13e07d804f05ba)) (q (w 0x12dc09984b30789 0x7a425e82490276 0xe02033c36d065e 0xa41cc8017007e) (w 0xa400b837c807f 0xd9c19083a080db 0x1d4038805100ee 0x4d409b8011021e))) (q (q (w 0xdb419781bf08aa 0x4625e813b08fe 0x1400880670785 0x5cc01083d28023) (w 0xc401480330022 0x13c00d8291001e 0x3c10283fc8023 0x360018011001a)) (q (w 0xa4022804b06f9 0x340018017007e 0x5c1c7400d800a 0xe8c21880db037a) (w 0xc40148033076a 0x13c0028003078e 0x25c252400d801a 0x49c193813f02b6))))) (q (q (q (q (w 0x13440dc80ff08fe 0xbdc06d819d0642 0x3ec1b8831b0842 0x3c01483a4801f) (w 0x84c01983b907c6 0x141e580310806 0x3e001800d0816 0x3c02284450749)) (q (w 0x36002800d0796 0x1a2007c15109a5 0xadc000828d0512 0x154034401180aa) (w 0x7a405e82d0802f 0x6e15682b10552 0xfec1a882090675 0x7a415682a907e6))) (q (q (w 0xce0d5829e8063 0x13e003803f84fe 0x11ba02ac1cd000d 0x15e00e800300ae) (w 0xfd2033c0ab0145 0xfe2018c3f10062 0x7a417840698302 0xfe41a883f107e6)) (q (w 0x1fe15683f507f6 0x1c0e88169026d 0x64c09a40958896 0x25604a8007039e) (w 0x6a04bc07d0671 0x31c13a401b80fa 0x25409d801a817b 0x1f417d81388037)))) (q (q (q (w 0x73205fc0950276 0x6d2076c0070306 0xe2207cc01f088a 0x1cc11241278032) (w 0x43c24d832d066e 0xc741fb84a303a6 0xfd41c181e900b6 0x3e41fc833f07e6)) (q (w 0xab415481cb003e 0x1c0a1813b00ae 0xc0422f405b812a 0xfcc1fd83f5016e) (w 0x15c1fc83a9067e 0x25400381430276 0x3b41c440f980b6 0x1a207cc05b01f2))) (q (q (w 0xe0c09d816f0062 0xc604a80070286 0x6a098c27b053d 0xfd41bc8389008e) (w 0x50c0e68069067e 0x1c0768095028a 0xbb4067401b80b6 0x7a410b808d01b2)) (q (w 0xfd41fb83b1054a 0x5bc03483a9067e 0x6c1e0845300aa 0xab402d80f90262) (w 0x1c0a1813b00ae 0xfd200dc44b012a 0x11e04a80070286 0xc40e6819700fd)))))) (q (q (q (q (q (w 0x25400381430276 0xc600d825904aa 0x7a403e804105a1 0xde40d88437073e) (w 0xaa40e683f907e2 0x4ec02b82ad0562 0x16e04a8007028a 0x25402d81cb053d)) (q (w 0xad40238031000e 0x2202dc01b04b2 0xc425c801f00ae 0x6c12c805b0782) (w 0x93c139401b8896 0x6c02dc1810063 0xec200dc44b000e 0x7c004407f806a))) (q (q (w 0x6c02b8383006a 0x25e07380968013 0x82415481d500fd 0x42401a80f681db) (w 0xd9420a827700ee 0xe7c04b83c101da 0xfd41f9837907f6 0x6ac0d68143028a)) (q (w 0x4ec0038097832e 0x152076c01b012a 0x2607680090312 0x2600484610035) (w 0x9e202ac0b1017d 0x1541c440b1818e 0xea41f9837907f6 0x25402b8145008e)))) (q (q (q (w 0x1dc19c4055800e 0xe7c07b80e10212 0x6b41f983fb0762 0x6c04a813b032e) (w 0x3da05fc007008e 0x31e03b8109005a 0xa1413a806707ed 0xb42234067856a)) (q (w 0xbac03382b704e2 0xec406382770682 0x7341d483f307f6 0x1541e08047017e) (w 0x6c04a813b00ae 0x6c01a80070012 0x11c027801a808f 0x61404b81cc808f))) (q (q (w 0x1c00d8009008e 0x125c004c0950276 0x11e1a784488037 0x6e004801b07a6) (w 0x72c00f844507c9 0x11241e98095000e 0x89423d83c0803f 0xd5417f84150272)) (q (w 0xe0c064809f06ae 0xe241bc80b703d2 0x1a41fa83a9067e 0xaa415a801f039a) (w 0x5140a1813b055a 0xf4c00d8095000e 0xd0a00dc0570892 0x2400d82010246))))) (q (q (q (q (w 0xf4c02d844907a6 0x241a780070892 0x2402383d30032 0x48c06a80368037) (w 0x6c415082010406 0x2400d827d000e 0x6c004827d053e 0x2400d827d0066)) (q (w 0x10bc1c94007800e 0x82419b835d0446 0x6e06583be8013 0x29200fc007045d) (w 0x132a01bc0b500a6 0x1c0e34047800e 0x15603b8228809f 0x109202bc0070841))) (q (q (w 0x1c0e44067800e 0x25600381c480d3 0x63204bc0070869 0x1c0e1409f800e) (w 0x2fe0038166816f 0x642063c00702c5 0x1c23f40c9800e 0x356003842c8197)) (q (w 0x108a076c0070865 0x1c15940f7800e 0x48e003836c81f3 0xdc2098c0070921) (w 0x1c1b74133800e 0x4f600384268273 0x3a2066c0070199 0x1c08d40e9800e)))) (q (q (q (w 0x51600382de8237 0x10620acc0070839 0x1c1b0415b800e 0x596003835e82c7) (w 0xd2a0b3c007064d 0x1c25e4169800e 0x5e600384ba82db 0x7e20bfc007097d)) (q (w 0x1c10c4183800e 0x4060038100831b 0xd120c7c007031d 0x1c26d4191800e) (w 0x676003830a8327 0x120c5c0070315 0x1c0064005800e 0xaac24680c6800f))) (q (q (w 0xfd415d83fa801b 0x4cc19280b6837b 0x4c2099c2c302e6 0xbfc07c41bf889e) (w 0x7161ec83be8387 0x19a0e3c24106a5 0x54406441c982a2 0xf0416583e683ab)) (q (w 0xf0416483f483b7 0x89c0a181da83bf 0x544006414383be 0x6ee04681ba801b) (w 0x40a0edc1b10399 0x54404f410380ae 0x70e0e180fe83bf 0x4460eb811103b9))))))) (q (q (q (q (q (q (w 0x4c20ebc1bf0531 0xaec0eb41dd846a 0x16403a41d78412 0x8160cd804e83f3) (w 0x6fe06e81bf0539 0xb6210cc0dd02d1 0x5bc13c421b8156 0x7160e283bc8443)) (q (w 0x46a111c3d707d5 0x30c08c411b8276 0x2a208cc25104ea 0xdca054c0c3030a) (w 0x9ec15040c38856 0xfd416083f8845f 0x90e0b98094846b 0x71a036c06d08d5))) (q (q (w 0x3ec1ac41c78572 0x6fe07d81be8493 0x220c9c2bb0325 0xb040c840098576) (w 0x6fe15f81be8323 0x64a0ebc21103ad 0x84400441938422 0x37e06f820a8013)) (q (w 0x30423382350009 0x32417980d2800b 0x2fa060c151011a 0x79a053c0a705a6) (w 0x10ec181406f80de 0x3260e9849a817f 0xfda069c1b1073d 0x116c04f420b8462)))) (q (q (q (w 0x58a118c15107b2 0x5cc09e4163857a 0x9be12082ee84ab 0x5a099c19b0265) (w 0xc1425a40018002 0x13c10e81be802f 0x99c02e401f803e 0xa10ec0b90176)) (q (w 0xbac01b41f983f2 0x81201bc2c101f2 0x4fc2624205857a 0x79a0b6c0cb02da) (w 0x70a133c11700b2 0x1e407181d70136 0x38c05981c28137 0x9c6070816481c7))) (q (q (w 0xfda13bc24103ad 0x66c10c429186d6 0xa601483428433 0x50a143c28707ed) (w 0x11441d842a98212 0xfd416383e68557 0xac601981bc855b 0x50c15480810469)) (q (w 0xace23382ac8553 0x65c11842b98286 0xf4c15182a507ba 0xf4a118c16f0302) (w 0x6ac1ee82e50062 0xec411881cd032e 0x2ac1fb84b90752 0x1415c8107045e))))) (q (q (q (q (w 0xf4a018c1430552 0xf7406b83f705ca 0xac425783a90762 0x3bc0028467055a) (w 0x2ac13e8031032e 0x8a411a81430216 0x752085c27d053e 0x4741e9833d05e6)) (q (w 0x80406b83dd07ee 0xec415682b1095e 0x42c04082350752 0x3bc06c800504fa) (w 0xf72085c1430062 0xf4c1f8800f0066 0xfcc15b80d7049a 0x8d425783f70216))) (q (q (w 0x7560a18081055a 0x8d408282b504e9 0x4160a180310102 0xd24117c2d50679) (w 0xfdc046810503aa 0x20411a80d9095e 0x8da082c1430062 0xf741f8805f02a2)) (q (w 0xac4126807107a6 0xfcc23382b701ae 0x50c25783f70216 0x2ac00683d280e3) (w 0x9d41ee816f0302 0x1c415a827f0982 0x41425783f7011a 0x341148234801b)))) (q (q (q (w 0xea40a182b3020a 0x3bc1d88143000a 0x50a006c1430062 0x3600681bd08ce) (w 0x59c033835d03ed 0x98a018c00d00ae 0x3f405c80bb041a 0x2d41064067801a)) (q (w 0xc2403c806680e3 0x1e612b83f680cf 0xfda05cc28507ed 0x8fc1fb40bb8496) (w 0x3be11e83f681af 0x3f2082c28307ed 0x3403440fd801a 0x256006809480d3))) (q (q (w 0x9b2085c27b07ed 0x341344143801a 0x6f6006826a8303 0x87a0abc22d02ad) (w 0x3414e41d5801a 0x87e006829883ef 0xa6a05bc00d016d 0x8b41474231801a)) (q (w 0x8de12983f6846b 0x3fa11ec22d04bd 0x3411240ff801a 0x32e00680ca844b) (w 0x128a076c00d01d9 0x3402b423f845a 0x3de00680f680af 0x48a07cc00d01f1)))))) (q (q (q (q (q (w 0x340984123801a 0x4e600681388263 0xfda125c22d0951 0x340234253895a) (w 0x4f6006813c808f 0xfda0a2c00d0289 0xcd41fb4257894e 0x4b609683f684bf)) (q (w 0xd42027c00d009d 0x12041fb4269845a 0x59e006816684d7 0x6320c1c00d0305) (w 0x34080418d801a 0x63e006818e8203 0x62a0cec00d0339 0x34003418b801a))) (q (q (w 0x72600681c8800f 0x40a049c22d0125 0x341244103801a 0x90e0068242845b) (w 0xfda0eec00d03b9 0x3406f423b8476 0x70e00681c281bf 0x5b200fc00d003d)) (q (w 0x3404d416d801a 0x38e00680e28137 0x98a124c00d04a9 0x15c1ae400d801a) (w 0x3840c180d084ab 0xf41cf40d18346 0x4e40e981fc807b 0x68e13f83dc8307)))) (q (q (q (w 0x13320fec1e9054d 0x12c1c44263827e 0x48a136c3c107ce 0xbda13dc3d90626) (w 0xa92141c0fd00ae 0x5cc0c840d381a6 0xe133800282e7 0x3b413d808d0759)) (q (w 0xf64055848c84cf 0xf84111848f011a 0xdda111c4b9076a 0xc941e883d9012e) (w 0x1241d74097862a 0xa160ba83e68093 0x12405182e9012e 0x88c26181070156))) (q (q (w 0xea425c80f3055e 0x12204bc3d3000a 0x123a024c0fb0986 0x5d41d740fb8156) (w 0xbac07d82670146 0xf3c04b804901f2 0x1407984b90752 0x6c40d783d30712)) (q (w 0x71402583d08093 0xf4c1428388812f 0x77c1ed40fb8362 0x6a0e2c31108b2) (w 0xc4422c81c503be 0xf4c1c480fb012e 0x6c40248197035e 0x841d4401b8052))))) (q (q (q (q (w 0xf601e83888093 0xe7a00dc01b0782 0xe7a021c3790086 0x1061e083790082) (w 0x25e0a6815d0289 0xb7207dc2d704dd 0x2cc07f414d80b2 0x18c08b81e6835f)) (q (w 0x182031c14d00ea 0x9c0364015802a 0x84412a8392804f 0x3b421e830280c3) (w 0x2c0c1406d811a 0x184104848701d6 0x2e0e981310662 0x2c03ac46707e9))) (q (q (w 0x294029806507e6 0x3e407682eb0112 0xe7c03683b1017e 0x65c1fd83f1035a) (w 0x23401783b08017 0x6dc233830301da 0x2ec055824d0016 0x74c231400b84f2)) (q (w 0xfd418183f30262 0x9341f88467023e 0x92c08e80bb07f6 0x2ec260815f0016) (w 0x14e01a81b48017 0x6b4036c1c907b9 0xbac05183b100a6 0xf4c0e6819701f2)))) (q (q (q (w 0x2ac12883a9049e 0x2ec12680bf04f2 0x226215844c80a7 0xa7c0cb81ab00d9) (w 0x93405f80bb00a6 0x22412783d3056a 0x9ec1ee405384a2 0x6540e58134814b)) (q (w 0x8240e981fb023a 0xd3c0a583f507e6 0xc4c19880c70876 0xcc1fd81230262) (w 0x224029816f014a 0x9441f880bf07a6 0xad405d824d049e 0xe7c138807e80a7))) (q (q (w 0x65c02983f9035a 0x1b60cb83fb00da 0x12740b7843d07e9 0xf0408380ab0286) (w 0x36402983f901ba 0x3ac01583b081d7 0x1b411b83f1036a 0x3ae1fd81230826)) (q (w 0x6b41cf80e100fd 0xfd203fc3fb01d6 0x4ec0ea80e18876 0xfe40b7826103a2) (w 0xa4c09c841500a6 0x45e015839e81d7 0xf040df80e70762 0x2ac0c884948287))))))))) (q (q (q (q (q (q (q (q (w 0x14c1fc81070212 0xa4c075814307e2 0x65c1fd80d900fe 0xfd203fc06d046e) (w 0x64407e80eb80aa 0xfc403c83f9086e 0xcac08840fd846e 0xdc10782cd041a)) (q (w 0xfd40c8820903e6 0xfc407e83c108ce 0xbfc03c83a9046e 0x7dc091832f01f2) (w 0x65c1188245048e 0x14c1fc8131089e 0x23e01b808e8223 0x1dc23382830781))) (q (q (w 0x99404783f50452 0x7dc118811102ee 0xfe4098844f00fe 0xfc40cb83fb00a6) (w 0x1b403c83a9046e 0x1fe03283f280db 0x2ac05981070781 0x14c1fc849d011f)) (q (w 0x37423283b08223 0xfd411480810782 0x48c06c84130222 0xea41f8826902ca) (w 0xf4c12e825908e6 0xfec02983f900da 0x4bc037406d832e 0x8441f982030402)))) (q (q (q (w 0x2fc084808107ea 0xa037c2b500da 0xfd410883f3096e 0x1b405f806f044e) (w 0xec417783dc8007 0x9dc1f98065069e 0xd741b4807507f6 0xfe400180d905ea)) (q (w 0x8dc134819707f6 0x9641e983a900a6 0xe03680bf04b6 0xf741d880dd01f5) (w 0x8441f9834f00ca 0xc1e0843b07ea 0x96c12c83a907a6 0x65c03680bf046e))) (q (q (w 0xe1fd805307f2 0x17c08e80c10761 0x80c100806507ba 0xfcc1d483d3069e) (w 0x84411b825b04b2 0xec2036c2b5017e 0x8f4177806f80c6 0x30604e805302be)) (q (w 0x8240ff805f03f1 0xfec1a783f30242 0x92c08e81310662 0x30407dc3dd056a) (w 0x48c1a382690006 0x14c0af823d00da 0xc040ad40c1813a 0x3041e9825907e2))))) (q (q (q (q (w 0xc02983f904d2 0x5dc057805c8183 0x7a40ad849d02e2 0x1054098844f0826) (w 0xde09180370272 0xc040e7813b042d 0x15c02983f903d2 0x10dc180819080bb)) (q (w 0x14c1fc805d0782 0x30411b83f1013a 0x1272001c06d0006 0x10540b88177043a) (w 0x4e40ad8413089e 0xfc41e981230262 0x96c12e83c104d2 0xc1d4800500f2))) (q (q (w 0xfec02983f900da 0x892001c0c301c2 0x43c09b813b00e6 0x7a40fe849b00a2) (w 0xfe412c83f103a6 0x1054091832f00a6 0x10ec1fa82110272 0xf4a02ec0c307e6)) (q (w 0x84402e806d8392 0x65c1f9843b07ea 0xcc06183dd053e 0xec202ec2b50006) (w 0x47402f816900ca 0x36402e82010406 0xf7414f81970542 0x17615a80030066)))) (q (q (q (w 0x6bc0b783330081 0x14c1fc83c101fa 0xa8406c829f0362 0x3e417f80790752) (w 0x17411b80bf0006 0x35a029c0c3056a 0x27c0a58167010e 0x116402984b90762)) (q (w 0x17411b80bf0262 0x3640cb83dd0186 0xc150829f0066 0x118426c4003856a) (w 0x3cc0d983e700a7 0xad414f80030542 0x1ce233830280bb 0x44c04a831f00ae))) (q (q (w 0xf9c11b80bb08e6 0x3640c7409f8006 0x141d482b50542 0x90c11783288183) (w 0x93412c83f907a6 0x17404f80c100e6 0xc1f380050752 0xa7c0cb82a101b2)) (q (w 0x3d202ec3b1056a 0xa7c150805d0076 0x1104121403b856a 0x2ac110405d835e) (w 0x8540e180cb013f 0x65c06c824d07e2 0x3c41cf8045053e 0xc1f382b50542)))))) (q (q (q (q (q (w 0x30601d84b90782 0xf4c10a825907e1 0xea421b805d0386 0x11414f819701b2) (w 0xad415080f1073e 0x12e41e0800307ce 0x17606083f90076 0xfc408982150195)) (q (w 0x30402e825b04ba 0xe7c022829f032e 0xf9c15a82a101e2 0xec25c83c10006) (w 0x98a01dc03b00fe 0xfd404a813d034a 0x1dc13c822902de 0x40418f80ab015a))) (q (q (w 0xc1f380570386 0x9441d4803b07f6 0xf740a783b080bb 0x47c09d807700ca) (w 0xfcc11382290402 0xf9c15a82150606 0xfc401d83fb0006 0x4f404f8102812b)) (q (w 0x89c114813b00ee 0x93404a800307ce 0x1fc1048182813f 0x24c02f809f07ea) (w 0x17406c80dd0762 0x2ec1fd82b5012a 0x94412683f10076 0xd3c0cc83dc80bb)))) (q (q (q (w 0xf9c15a8201023a 0x24e01d83fb0006 0x8140b7800b07b9 0xfec00183e7027a) (w 0xea412783d30076 0x1741e0807304a2 0x127c243409f849a 0xfd404983f303a6)) (q (w 0xcc41e983f107f6 0x24e09d803b0262 0x1cc04f813b044e 0x934127805d0782) (w 0x264038405d8176 0x5ec24e82f502c6 0x56c209844f0382 0xfec13481230262))) (q (q (w 0xfd409f83f90076 0xc1f3813b044e 0x7fc035800c80e3 0x113c20a8295059a) (w 0x5cc065816d0662 0x8240988139006e 0x4741ee812b07e6 0xf4c0898135060e)) (q (w 0xfec1f8807108e6 0xfd402e83f90076 0xc1f3813b044e 0xc1c0cb80fa801b) (w 0x8dc12c81130196 0x4ec11383f5001a 0xec1fd800307ce 0x1ae00283a900ba))))) (q (q (q (q (w 0x964038c24907a5 0x1741fc800307ce 0x74c16d83f28133 0x5f4086830d0026) (w 0x4f40d281a7068e 0x9a40bc81230492 0xf7402e83f9056a 0xfec00183e7040a)) (q (w 0x1ac04c83f10076 0x1c623980708027 0xc1f3806b0026 0xf9a009c05d07f2) (w 0x1741fc800300e2 0x38c0f781bc80d7 0xc2412e83a9086e 0x69c20983d302fa))) (q (q (w 0x48c124813d034a 0xfc4035826902f2 0xfec00183e70132 0xf0402e83f90076) (w 0x341d4406b8026 0x1ac12e8259001b 0x35412d843680e3 0xfe401d83fb0126)) (q (w 0xc089813b044e 0x8dc03c800c8133 0xf0403580710132 0xf72006c05d0026) (w 0x44c1a781e10336 0x84411b825907e6 0xc1f383f50606 0xf02009c3f907f6)))) (q (q (q (w 0x9a40ac84370102 0x44c114823704b6 0xfe400982270276 0xf02035c00307ce) (w 0x1c60068073012a 0x34038825900d5 0xe22006c03b00ba 0x12e025839f01ca)) (q (w 0x1dc23383c101d2 0xf9c00981130452 0x3401d83fb0006 0x1340a383788027) (w 0x1cc18183c1044e 0x176006800307ce 0x17412682590025 0x6940f980748027))) (q (q (w 0xf0406c82f5043e 0x10dc057808f0302 0x4c407b8413089e 0x9a41d481130246) (w 0xf9c11b825b04b2 0x4c01d83fb0006 0xb41ee405d87f2 0x4ec021813300d7)) (q (w 0xf9c1138229010a 0x3401d83fb0006 0x3640fb40718026 0x91405a808f041a) (w 0x67409f844f048e 0x66c0998131006e 0x4c01d83fb07ce 0x141d480030226))))))) (q (q (q (q (q (q (w 0xf4c03883f503d2 0x1761fc805d07e2 0x1741ee805300d6 0x14e006800307ce) (w 0x14c1e080450095 0x12e006800307ce 0x48c2098469024d 0xfe412e83a90026)) (q (w 0x11cc134800307ce 0x2da025c04b0076 0x10c0d481530126 0xfec00183e7073e) (w 0xc7c127824d001a 0x4c01d80bb00ae 0x12c062827902de 0xd6c0c783b08087))) (q (q (w 0x31408380d90086 0x12c05d82510752 0x3941cf40438026 0xf9c02183c1008a) (w 0x292006c00d0006 0x61c0ba80b10016 0xf4c1d4800d0712 0x12c05d824f04a2)) (q (w 0xc1f3803b0026 0x2e22980038186 0x9a4139816f0149 0x54410a81450016) (w 0xfcc1e983f103a6 0xc032846508ee 0x36061826b07ba 0xf2009c0c30149)))) (q (q (q (w 0x84c070403b888a 0x43c0f180be8087 0x3fc17b830f02c2 0xf04009801d0076) (w 0x2a41e983dd0186 0x9d4055827302de 0x34c1fd40138006 0x7606c80dd01b6)) (q (w 0xbb4173844f01a1 0xf424282f705f2 0x137406183c1073e 0x94c1fd810507e6) (w 0x9d405580130416 0x741ee80030152 0x4e1e0800d0762 0x19c0e781f10235))) (q (q (w 0x15c20a844f05ee 0x5740d082470262 0x75c108817f032e 0xfcc21d83f500c2) (w 0x82c12983fb020a 0x741ee80c30006 0x9c0c4404b8782 0xa92013c03903b6)) (q (w 0x9c07a81c9032e 0x10ec11a83f50422 0xf740618003056e 0x4c1fc804b07a6) (w 0x9e0fa800d0762 0x67c0458017043d 0x774209844f05ee 0x48c098805702ca))))) (q (q (q (q (w 0xf540a880c30782 0x9f41fd826901c2 0xc01383f3056e 0xfe402583c1003a) (w 0xf4c00683b10026 0x1fa006c02107ba 0x9d421b4013842a 0x8600180178156)) (q (w 0xc05e818504e5 0x10c0f283f0804f 0xa1c1d840398006 0xfe400182530096) (w 0x63a025c00d004e 0xea41e08053803a 0x110c0c5405d801a 0xfec13483f301aa))) (q (q (w 0x1741d882810516 0xfe409883c10042 0x544061800d004e 0x1761ee83d30096) (w 0x19e0e384290711 0xfec14f81970391 0x104c1e0802100ce 0x3401383f90246)) (q (w 0xf741e9804b0186 0x14c1d8405d80ba 0xea41e0804b00ba 0xa1c0484053801a) (w 0x17600180ef0472 0xfea014c02900a5 0x121411680d90556 0xbfc1e080210386)))) (q (q (q (w 0xe7c061800d01f2 0x6401e40678052 0xf04029802900ce 0xa4021833e8053) (w 0x740dd403d8006 0xf402580630762 0x1441d483c10042 0x3402183f10072)) (q (w 0xb8c16c400d8052 0x6bc01c82f700a2 0x30c1d8801d0386 0xfe4059800d025a) (w 0x12423283c100b6 0xf610883f48053 0x8ea024c0030631 0xb6405080b9010e))) (q (q (w 0x740d782f705c6 0xe402880490762 0x8400680c30006 0x27401383f90782) (w 0xec400e81c28097 0xf0404e80210186 0x70c1e040538096 0x39c08b405b8186)) (q (w 0xa3401983fb00b6 0x274010804b00a6 0x11aa025c00d0782 0x9ac0ab828d08ba) (w 0x184075810080a7 0x1941f883f30086 0x39c029819708ee 0xcc1fd802f073e)))))) (q (q (q (q (q (w 0x3406183c1051a 0xa602583a90052 0xfca017c0030645 0xde401781fd052e) (w 0x13241fa805100fa 0x404055832f00aa 0xfc402181c30246 0x34061800308ee)) (q (w 0xec400e804b0752 0x59a017c0290782 0x21c23b83f10086 0x7401780b90476) (w 0x12c1d480290762 0xa600683c10006 0x602017c003056d 0x22c0e681ed02de))) (q (q (w 0x8cc0cb8129012e 0xfe413482f501be 0x74c00e803b0152 0x441f983b107f6) (w 0xa24146827f0172 0x341e08003005e 0x48c1a384130052 0x30c098844f0662)) (q (w 0x524020401187a6 0xfd40e681d1035a 0x90406a803702de 0x76014800d0186) (w 0x2e411d808701d9 0x74014c3a90006 0xea4010802707f2 0xfec06183c10022)))) (q (q (q (w 0x461e9800d007e 0xa402882d900dd 0x11dc1d4802103ca 0xf04001801107e2) (w 0x30c09182cf001a 0xd3c1f94011822a 0x861fa8211003b 0x36008800d0876)) (q (w 0xfc2008c11f040d 0x134081801300c6 0xf0403b808306f2 0x8a400683e70186) (w 0xf04001809d002e 0x8140268378802f 0x89c114813b0106 0xea423b83f10026))) (q (q (w 0xf9c06183c1002e 0x1241ee83fb001a 0x47c10c83dc8027 0x80c100805f023a) (w 0x341f3821507e6 0x24411d40178782 0xa241f940278006 0xcfc023818d002e)) (q (w 0x1a40b782730226 0xbdc17e83dd064a 0xde40268387029e 0x8a409d80770106) (w 0xf9c1e08003044e 0x4c1d883fb001a 0xde402681008027 0xf0411480770106))))) (q (q (q (q (w 0x5e00683e70186 0x4ec02780e50035 0xa941cf8197044e 0xf0400b80d901b6) (w 0x4c00683e70186 0x5c08582b6802f 0x13a00bc0130006 0x36406181010456)) (q (w 0x114140829f032e 0xec415580f1073e 0x341f38013002e 0x12ac1f940178782) (w 0xc23b83f1042a 0x12aa00dc013002e 0x54405340298006 0x43c22b83dd0067))) (q (q (w 0x7940f183d300a2 0xfcc10a83f1067e 0xc1d8808d0052 0xea400980170186) (w 0x2c00940178036 0x5c08580268017 0x2e009801b0016 0x95c08c4013881e)) (q (w 0x6e0118006802f 0x341f3800304a6 0x8e01384770016 0x4b41e98113018d) (w 0x5c09183130046 0x8e4013814b0026 0x3406180030216 0x8e016839e802f)))) (q (q (q (w 0x11dc00d4029808a 0x6e005800d07ce 0x66006801904d9 0xcfc1fc810f0191) (w 0x32c0b78273047e 0x341f380030032 0xfd41088123065e 0x65c03680c30016)) (q (w 0x2c1fa82110186 0x4640008006806f 0x2c00683e708ee 0xea2000c02f04fa) (w 0xfd41088001031e 0xfcc01b82a501b2 0x57c1d8827f04fa 0x2c01781a3002e))) (q (q (w 0x9d400d84368003 0xf4c00c80ff0156 0xdc15280d90002 0xf04001804705ee) (w 0x9fc00b83b10186 0x9f41f982110346 0x600583f5005e 0x82404d81eb0989)) (q (w 0x84c00683e70186 0x2c1fa83c100f6 0xe1c0cd83dd003a 0x341f383c1003e) (w 0x2c1fa82130762 0x1e061800107f6 0xb41ee819b0061 0x41fd80dd0186)))))))) (q (q (q (q (q (w 0xcdc0038045073e 0x84c1d8804705ee 0xf9c1f8800b07ea 0x10da003c3c1001a) (w 0xbac05080ab0912 0x14406183c101f2 0x5e1d4800303ca 0xf7419f803307a5)) (q (w 0xea404680170042 0x78c028810f08ee 0x2c061800303ca 0x1e00381d90762) (w 0x66c0d4802307b9 0x341f380c300c2 0xfec06e800b07ea 0x5e1d883c10002))) (q (q (w 0x4c04384c70199 0xfcc08280270476 0xfec0018007002e 0x61d883c10002) (w 0xa0414f400788ca 0xd41ee40138002 0x65c00983fb0336 0x5e000800d07ce)) (q (w 0xc0b782730225 0xfca003c007001a 0x1c06582110022 0xfd400683e70186) (w 0xa400b80010016 0x1e00683e70782 0xfec073806100fd 0xf041cf81b30026)))) (q (q (q (w 0x2c1fa800d0186 0xac00380170002 0x119c01e40018002 0xc25583f3000f) (w 0x86c083400b8002 0xe7c0f280f300a2 0x116400781b907e2 0x54404682eb068e)) (q (w 0x3e4091813107e6 0xbc13e81a30216 0xea400183d30016 0x1425c844d0762) (w 0x22005c1150002 0x36426183790282 0xf7402b819b00c2 0x113408283f30172))) (q (q (w 0x2c1fd8001000a 0xfcc003800100ea 0x2003c001020a 0x43c019400988ce) (w 0x7940f183d300a2 0x84c1ee83f10706 0xc00483f50042 0xea4003808d089a)) (q (w 0x361d88001000a 0x2ac08380d9019d 0x1c1d883a9011a 0x113400680f905aa) (w 0xea40518001000a 0x1c00680f905d6 0x41d88005089a 0xc1c01584d8800f))))) (q (q (w 0x9cc13a80c502de 0xfd4108819304d2 0xfcc061819b0012 0xa34143828b07ba) (w 0xfec0008003000e 0x28a003c02f0016 0x3e4175818f08da 0x400280890752)) (q (w 0x92004c42b0762 0xcfc02c83f3002a 0x10c01c821107e2 0xfd400280030012) (w 0x1c1f380010876 0x5540b58124800f 0xa44002825f00ba 0x18001000e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1777541 : (runProg 5 (evenMask 217) (s1777541,get4 s1777541 0) p1777541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h79 h80 h95 h97 h103 h111 h114 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u39 := (R u103 Z1958 103)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u87 := (R u114 (R Z4027 u23 23) 114)
  have u33 := (R u114 Z4088 114)
  have u71 := (R u103 (R u87 (R u79 Z346 79) 87) 103)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s1777541 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2747 u113 113) u118 118) u119 119),Z4155,(R u65 Z24 65)⟩,⟨(R u87 Z1217 87),(R u127 Z3154 127),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1630,Z3620,Z1630,Z1630⟩,⟨Z2255,Z3925,Z2255,Z2255⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z2881,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R Z1363 u59 59),(R (R (R Z3225 u118 118) u122 122) u128 128),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u103 Z1893 103),Z3759,(R u103 Z1893 103),(R u103 Z1893 103)⟩,⟨Z2337,Z3955,Z2337,Z2337⟩⟩,⟨⟨Z791,Z2966,Z791,Z791⟩,⟨Z1427,(R u63 Z3269 63),Z1427,Z1427⟩,⟨Z2031,Z3832,Z2031,Z2031⟩,⟨Z2446,(R u114 Z4072 114),Z2446,Z2446⟩⟩,⟨⟨(R (R Z1044 u17 17) u23 23),Z3085,(R (R Z1044 u17 17) u23 23),(R (R Z1044 u17 17) u23 23)⟩,⟨Z1510,Z3553,Z1510,Z1510⟩,⟨(R Z2191 u59 59),Z3875,(R Z2191 u59 59),(R Z2191 u59 59)⟩,⟨(R Z2619 u59 59),Z4129,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z2755,Z4162,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1239,(R u127 Z3164 127),Z1239,Z1239⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3641,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R (R Z2273 u100 100) u106 106),(R u114 Z3933 114),(R (R Z2273 u100 100) u106 106),(R (R Z2273 u100 100) u106 106)⟩⟩,⟨⟨(R u79 (R u77 Z646 77) 79),(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128),(R u79 (R u77 Z646 77) 79),(R u79 (R u77 Z646 77) 79)⟩,⟨(R Z1389 u95 95),(R u63 Z3235 63),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u34 Z1910 34),Z3764,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨Z2345,(R u114 Z4043 114),Z2345,Z2345⟩⟩,⟨⟨Z795,(R Z2990 u50 50),Z795,Z795⟩,⟨(R (R Z1444 u84 84) u90 90),(R u63 Z3273 63),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2057,Z3841,Z2057,Z2057⟩,⟨Z2460,Z4076,Z2460,Z2460⟩⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z3092 u59 59),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1519,Z3578,Z1519,Z1519⟩,⟨(R u75 Z2205 75),Z3881,(R u75 Z2205 75),(R u75 Z2205 75)⟩,⟨Z2652,Z4135,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u63 Z2808 63),Z4167,(R u65 Z239 65)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z3177,(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨Z1754,Z3718,Z1754,Z1754⟩,⟨(R (R Z2302 u13 13) u61 61),Z3937,(R (R Z2302 u13 13) u61 61),(R (R Z2302 u13 13) u61 61)⟩⟩,⟨⟨(R u79 (R u77 Z658 77) 79),(R (R Z2933 u59 59) u61 61),(R u79 (R u77 Z658 77) 79),(R u79 (R u77 Z658 77) 79)⟩,⟨Z1400,(R u63 Z3246 63),Z1400,Z1400⟩,⟨(R (R (R u103 Z2005 103) u111 111) u119 119),Z3803,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119)⟩,⟨Z2371,(R u114 Z4058 114),Z2371,Z2371⟩⟩,⟨⟨Z917,(R u127 Z3051 127),Z917,Z917⟩,⟨(R (R Z1471 u13 13) u61 61),Z3335,(R (R Z1471 u13 13) u61 61),(R (R Z1471 u13 13) u61 61)⟩,⟨Z2076,Z3860,Z2076,Z2076⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z4115,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),Z3107,(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1179 u71 71) 87) u95 95) u119 119)⟩,⟨Z1536,Z3593,Z1536,Z1536⟩,⟨Z2226,Z3885,Z2226,Z2226⟩,⟨Z2664,(R u114 Z4142 114),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u79 (R u75 Z545 75) 79),Z2862,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R u18 Z1299 18),(R Z3199 u61 61),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z1796 u97 97) u100 100),Z3735,(R (R Z1796 u97 97) u100 100),(R (R Z1796 u97 97) u100 100)⟩,⟨Z2331,Z3946,Z2331,Z2331⟩⟩,⟨⟨Z671,(R (R Z2959 u113 113) u122 122),Z671,Z671⟩,⟨Z1407,(R u63 Z3265 63),Z1407,Z1407⟩,⟨(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),Z3827,(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2010 u71 71) 103) u111 111) u119 119)⟩,⟨(R u63 Z2385 63),Z4063,(R u63 Z2385 63),(R u63 Z2385 63)⟩⟩,⟨⟨(R u87 Z962 87),(R u127 Z3061 127),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1500,Z3488,Z1500,Z1500⟩,⟨(R (R (R Z2115 u73 73) u97 97) u106 106),Z3866,(R (R (R Z2115 u73 73) u97 97) u106 106),(R (R (R Z2115 u73 73) u97 97) u106 106)⟩,⟨Z2594,Z4122,Z2594,Z2594⟩⟩,⟨⟨Z1197,(R (R (R Z3123 u116 116) u122 122) u128 128),Z1197,Z1197⟩,⟨(R u63 Z1557 63),Z3615,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2233,(R u114 Z3911 114),Z2233,Z2233⟩,⟨Z2710,(R u114 Z4150 114),Z2710,Z2710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R Z2748 u113 113) u118 118) u119 119),Z4156,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u87 Z1218 87),(R u127 Z3161 127),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1631,Z3633,Z1631,Z1631⟩,⟨Z2256,Z3929,Z2256,Z2256⟩⟩,⟨⟨(R u75 Z558 75),Z2883,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R (R Z1364 u11 11) u59 59),(R (R Z3226 u122 122) u128 128),(R (R Z1364 u11 11) u59 59),(R (R Z1364 u11 11) u59 59)⟩,⟨(R u103 Z1894 103),Z3760,(R u103 Z1894 103),(R u103 Z1894 103)⟩,⟨Z2339,Z3957,Z2339,Z2339⟩⟩,⟨⟨Z792,Z2968,Z792,Z792⟩,⟨Z1430,(R u63 Z3270 63),Z1430,Z1430⟩,⟨(R u103 Z2045 103),Z3833,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨Z2456,Z4073,Z2456,Z2456⟩⟩,⟨⟨(R u87 Z1063 87),Z3086,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1513,Z3572,Z1513,Z1513⟩,⟨(R (R Z2193 u11 11) u59 59),Z3876,(R (R Z2193 u11 11) u59 59),(R (R Z2193 u11 11) u59 59)⟩,⟨(R (R (R Z2641 u113 113) u116 116) u119 119),Z4131,(R (R (R Z2641 u113 113) u116 116) u119 119),(R (R (R Z2641 u113 113) u116 116) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2762,Z4163,(R u1 Z213 1)⟩,⟨Z1242,(R u127 Z3165 127),Z1242,Z1242⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3644,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨(R Z2297 u61 61),Z3934,(R Z2297 u61 61),(R Z2297 u61 61)⟩⟩,⟨⟨(R u79 (R u77 Z647 77) 79),(R (R (R Z2911 u116 116) u118 118) u128 128),(R u79 (R u77 Z647 77) 79),(R u79 (R u77 Z647 77) 79)⟩,⟨Z1394,(R u63 Z3236 63),Z1394,Z1394⟩,⟨(R u34 Z1916 34),Z3774,(R u34 Z1916 34),(R u34 Z1916 34)⟩,⟨Z2358,Z4050,Z2358,Z2358⟩⟩,⟨⟨Z796,(R u127 Z3045 127),Z796,Z796⟩,⟨Z1447,(R u63 Z3274 63),Z1447,Z1447⟩,⟨Z2064,Z3848,Z2064,Z2064⟩,⟨Z2472,Z4077,Z2472,Z2472⟩⟩,⟨⟨(R u18 Z1077 18),(R Z3093 u59 59),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1520,Z3579,Z1520,Z1520⟩,⟨(R u75 Z2211 75),Z3882,(R u75 Z2211 75),(R u75 Z2211 75)⟩,⟨Z2653,Z4137,Z2653,Z2653⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R u63 Z2811 63),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),Z3195,(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,⟨(R (R Z1768 u33 33) u39 39),Z3719,(R (R Z1768 u33 33) u39 39),(R (R Z1768 u33 33) u39 39)⟩,⟨(R u77 Z2311 77),Z3938,(R u77 Z2311 77),(R u77 Z2311 77)⟩⟩,⟨⟨(R u79 (R u77 Z659 77) 79),(R (R Z2934 u59 59) u61 61),(R u79 (R u77 Z659 77) 79),(R u79 (R u77 Z659 77) 79)⟩,⟨Z1401,(R u63 (R (R Z3247 u59 59) u61 61) 63),Z1401,Z1401⟩,⟨(R (R u103 (R Z2007 u71 71) 103) u119 119),Z3806,(R (R u103 (R Z2007 u71 71) 103) u119 119),(R (R u103 (R Z2007 u71 71) 103) u119 119)⟩,⟨(R (R Z2377 u102 102) u106 106),Z4059,(R (R Z2377 u102 102) u106 106),(R (R Z2377 u102 102) u106 106)⟩⟩,⟨⟨Z926,(R u127 Z3055 127),Z926,Z926⟩,⟨(R (R Z1473 u13 13) u61 61),Z3337,(R (R Z1473 u13 13) u61 61),(R (R Z1473 u13 13) u61 61)⟩,⟨(R Z2086 u33 33),Z3861,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2499,(R u114 Z4117 114),Z2499,Z2499⟩⟩,⟨⟨(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1180 u71 71) 87) u95 95) u119 119)⟩,⟨Z1542,Z3595,Z1542,Z1542⟩,⟨Z2229,Z3886,Z2229,Z2229⟩,⟨Z2665,(R u114 Z4144 114),Z2665,Z2665⟩⟩⟩,⟨⟨⟨(R u75 Z548 75),Z2865,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u18 Z1303 18),(R Z3200 u61 61),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 Z1810 34),Z3739,(R u34 Z1810 34),(R u34 Z1810 34)⟩,⟨Z2332,Z3951,Z2332,Z2332⟩⟩,⟨⟨(R u77 Z707 77),(R (R Z2960 u113 113) u122 122),(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1412,(R u63 Z3266 63),Z1412,Z1412⟩,⟨Z2011,Z3828,Z2011,Z2011⟩,⟨(R u63 Z2388 63),Z4064,(R u63 Z2388 63),(R u63 Z2388 63)⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R u127 Z3062 127),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1503,Z3495,Z1503,Z1503⟩,⟨(R u34 Z2119 34),Z3868,(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨Z2597,Z4124,Z2597,Z2597⟩⟩,⟨⟨Z1200,(R u127 Z3151 127),Z1200,Z1200⟩,⟨(R u63 Z1566 63),Z3617,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2235,Z3913,Z2235,Z2235⟩,⟨(R Z2721 u61 61),(R u114 Z4152 114),(R Z2721 u61 61),(R Z2721 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R (R Z2749 u113 113) u118 118) u119 119),Z4157,(R u1 Z104 1)⟩,⟨Z1228,(R u127 Z3162 127),Z1228,Z1228⟩,⟨Z1643,Z3637,Z1643,Z1643⟩,⟨Z2268,Z3930,Z2268,Z2268⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z2884,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R (R Z1366 u11 11) u59 59),(R (R (R Z3229 u118 118) u122 122) u128 128),(R (R Z1366 u11 11) u59 59),(R (R Z1366 u11 11) u59 59)⟩,⟨(R (R Z1903 u97 97) u102 102),Z3762,(R (R Z1903 u97 97) u102 102),(R (R Z1903 u97 97) u102 102)⟩,⟨Z2341,Z3959,Z2341,Z2341⟩⟩,⟨⟨Z793,Z2977,Z793,Z793⟩,⟨Z1439,(R u63 Z3271 63),Z1439,Z1439⟩,⟨(R u103 Z2046 103),Z3835,(R u103 Z2046 103),(R u103 Z2046 103)⟩,⟨Z2458,Z4074,Z2458,Z2458⟩⟩,⟨⟨(R u87 Z1064 87),Z3087,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1515,Z3574,Z1515,Z1515⟩,⟨(R (R Z2195 u11 11) u59 59),Z3877,(R (R Z2195 u11 11) u59 59),(R (R Z2195 u11 11) u59 59)⟩,⟨(R (R (R Z2642 u113 113) u116 116) u119 119),Z4132,(R (R (R Z2642 u113 113) u116 116) u119 119),(R (R (R Z2642 u113 113) u116 116) u119 119)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z2767,Z4164,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1248,(R u127 Z3166 127),Z1248,Z1248⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3703,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R Z2299 u13 13) u61 61),Z3935,(R (R Z2299 u13 13) u61 61),(R (R Z2299 u13 13) u61 61)⟩⟩,⟨⟨(R u79 (R u77 Z648 77) 79),Z2912,(R u79 (R u77 Z648 77) 79),(R u79 (R u77 Z648 77) 79)⟩,⟨Z1395,(R u63 Z3244 63),Z1395,Z1395⟩,⟨(R u34 Z1922 34),Z3784,(R u34 Z1922 34),(R u34 Z1922 34)⟩,⟨Z2359,Z4055,Z2359,Z2359⟩⟩,⟨⟨Z797,(R u127 Z3049 127),Z797,Z797⟩,⟨(R Z1469 u61 61),Z3328,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2067,Z3858,Z2067,Z2067⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z4078,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u18 Z1087 18),(R Z3094 u59 59),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1529,Z3589,Z1529,Z1529⟩,⟨(R Z2217 u111 111),Z3883,(R Z2217 u111 111),(R Z2217 u111 111)⟩,⟨Z2655,Z4139,Z2655,Z2655⟩⟩⟩,⟨⟨⟨(R u79 (R u75 Z543 75) 79),(R u63 Z2817 63),(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),Z3196,(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,⟨(R u103 Z1789 103),Z3722,(R u103 Z1789 103),(R u103 Z1789 103)⟩,⟨(R Z2323 u111 111),Z3939,(R Z2323 u111 111),(R Z2323 u111 111)⟩⟩,⟨⟨(R u79 (R u77 Z660 77) 79),(R (R Z2935 u59 59) u61 61),(R u79 (R u77 Z660 77) 79),(R u79 (R u77 Z660 77) 79)⟩,⟨Z1403,(R u127 Z3253 127),Z1403,Z1403⟩,⟨(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),Z3823,(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2008 u71 71) 103) u111 111) u119 119)⟩,⟨(R (R Z2380 u102 102) u106 106),Z4061,(R (R Z2380 u102 102) u106 106),(R (R Z2380 u102 102) u106 106)⟩⟩,⟨⟨(R u87 Z960 87),(R u127 Z3056 127),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u77 Z1481 77),Z3339,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R (R (R Z2112 u73 73) u97 97) u106 106),Z3862,(R (R (R Z2112 u73 73) u97 97) u106 106),(R (R (R Z2112 u73 73) u97 97) u106 106)⟩,⟨(R (R (R Z2511 u17 17) u33 33) u50 50),Z4119,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩⟩,⟨⟨(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119),(R (R (R u87 (R Z1181 u71 71) 87) u95 95) u119 119)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3596,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2230,Z3902,Z2230,Z2230⟩,⟨Z2700,(R u114 Z4146 114),Z2700,Z2700⟩⟩⟩,⟨⟨⟨(R u79 (R u75 Z555 75) 79),Z2875,(R u79 (R u75 Z555 75) 79),(R u79 (R u75 Z555 75) 79)⟩,⟨Z1341,(R Z3201 u61 61),Z1341,Z1341⟩,⟨Z1852,Z3756,Z1852,Z1852⟩,⟨Z2333,Z3952,Z2333,Z2333⟩⟩,⟨⟨Z789,(R (R Z2962 u113 113) u122 122),Z789,Z789⟩,⟨Z1413,(R u63 Z3267 63),Z1413,Z1413⟩,⟨Z2025,Z3829,Z2025,Z2025⟩,⟨(R u63 Z2394 63),Z4068,(R u63 Z2394 63),(R u63 Z2394 63)⟩⟩,⟨⟨(R u18 Z981 18),(R u127 Z3063 127),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1504,Z3496,Z1504,Z1504⟩,⟨(R u34 Z2134 34),Z3873,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R Z2615 u59 59),(R u114 Z4126 114),(R Z2615 u59 59),(R Z2615 u59 59)⟩⟩,⟨⟨Z1202,(R u127 Z3152 127),Z1202,Z1202⟩,⟨Z1628,Z3618,Z1628,Z1628⟩,⟨Z2240,Z3918,Z2240,Z2240⟩,⟨(R Z2722 u61 61),Z4153,(R Z2722 u61 61),(R Z2722 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z2750 u118 118) u119 119),Z4158,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1235,(R u127 Z3163 127),Z1235,Z1235⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3639,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R (R Z2271 u100 100) u106 106),Z3931,(R (R Z2271 u100 100) u106 106),(R (R Z2271 u100 100) u106 106)⟩⟩,⟨⟨Z565,(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128),Z565,Z565⟩,⟨(R (R Z1367 u11 11) u59 59),(R u63 Z3234 63),(R (R Z1367 u11 11) u59 59),(R (R Z1367 u11 11) u59 59)⟩,⟨(R u34 Z1906 34),Z3763,(R u34 Z1906 34),(R u34 Z1906 34)⟩,⟨Z2343,Z3960,Z2343,Z2343⟩⟩,⟨⟨Z794,Z2978,Z794,Z794⟩,⟨(R (R Z1441 u84 84) u90 90),(R u63 Z3272 63),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u103 Z2047 103),Z3837,(R u103 Z2047 103),(R u103 Z2047 103)⟩,⟨Z2459,Z4075,Z2459,Z2459⟩⟩,⟨⟨(R u87 Z1065 87),Z3091,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1516,Z3575,Z1516,Z1516⟩,⟨(R (R Z2196 u11 11) u59 59),Z3880,(R (R Z2196 u11 11) u59 59),(R (R Z2196 u11 11) u59 59)⟩,⟨(R (R (R Z2643 u113 113) u116 116) u119 119),(R u114 Z4134 114),(R (R (R Z2643 u113 113) u116 116) u119 119),(R (R (R Z2643 u113 113) u116 116) u119 119)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z2768,Z4165,(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1256 u17 17),Z3175,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1746,Z3716,Z1746,Z1746⟩,⟨(R (R Z2300 u13 13) u61 61),Z3936,(R (R Z2300 u13 13) u61 61),(R (R Z2300 u13 13) u61 61)⟩⟩,⟨⟨(R u77 Z654 77),Z2922,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1398,(R u63 Z3245 63),Z1398,Z1398⟩,⟨(R u103 Z1985 103),Z3787,(R u103 Z1985 103),(R u103 Z1985 103)⟩,⟨Z2365,Z4056,Z2365,Z2365⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u127 Z3050 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1470 u13 13) u61 61),Z3333,(R (R Z1470 u13 13) u61 61),(R (R Z1470 u13 13) u61 61)⟩,⟨Z2074,Z3859,Z2074,Z2074⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z4114,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u87 Z1156 87),(R Z3096 u59 59),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1530,Z3591,Z1530,Z1530⟩,⟨Z2223,Z3884,Z2223,Z2223⟩,⟨Z2656,Z4140,Z2656,Z2656⟩⟩⟩,⟨⟨⟨(R u79 (R u75 Z544 75) 79),Z2860,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u18 Z1290 18),(R Z3198 u61 61),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u103 Z1791 103),Z3733,(R u103 Z1791 103),(R u103 Z1791 103)⟩,⟨Z2329,Z3945,Z2329,Z2329⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),(R (R Z2938 u59 59) u61 61),(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1404,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z1404,Z1404⟩,⟨(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),Z3826,(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119),(R (R (R u103 (R Z2009 u71 71) 103) u111 111) u119 119)⟩,⟨(R (R Z2381 u102 102) u106 106),Z4062,(R (R Z2381 u102 102) u106 106),(R (R Z2381 u102 102) u106 106)⟩⟩,⟨⟨(R u87 Z961 87),(R u127 Z3057 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1495 u95 95),Z3341,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2114 u73 73) u97 97) u106 106),Z3864,(R (R (R Z2114 u73 73) u97 97) u106 106),(R (R (R Z2114 u73 73) u97 97) u106 106)⟩,⟨(R (R (R Z2513 u17 17) u33 33) u50 50),Z4120,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩⟩,⟨⟨Z1182,(R (R Z3122 u116 116) u128 128),Z1182,Z1182⟩,⟨(R (R Z1551 u86 86) u90 90),Z3614,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2231,Z3908,Z2231,Z2231⟩,⟨Z2706,(R u114 Z4148 114),Z2706,Z2706⟩⟩⟩,⟨⟨⟨(R u79 (R u75 Z556 75) 79),Z2880,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,⟨Z1342,(R (R (R Z3224 u118 118) u122 122) u128 128),Z1342,Z1342⟩,⟨(R u103 Z1892 103),Z3758,(R u103 Z1892 103),(R u103 Z1892 103)⟩,⟨Z2335,(R u114 Z3954 114),Z2335,Z2335⟩⟩,⟨⟨Z790,(R (R Z2963 u113 113) u122 122),Z790,Z790⟩,⟨Z1426,(R u63 Z3268 63),Z1426,Z1426⟩,⟨Z2028,Z3830,Z2028,Z2028⟩,⟨Z2435,Z4069,Z2435,Z2435⟩⟩,⟨⟨Z1023,Z3068,Z1023,Z1023⟩,⟨Z1509,Z3517,Z1509,Z1509⟩,⟨Z2170,Z3874,Z2170,Z2170⟩,⟨(R Z2616 u59 59),Z4127,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u87 Z1216 87),(R u127 Z3153 127),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1629,Z3619,Z1629,Z1629⟩,⟨Z2242,Z3924,Z2242,Z2242⟩,⟨(R Z2724 u61 61),Z4154,(R Z2724 u61 61),(R Z2724 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1777541 ok1777541)
