import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2561603 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136349643374616) (lf 90119) (lf 90119)) (lf 3825541159) (lf 126457260597382) (lf 1080994218402152652)) (node (node (lf 25840603766799) (lf 100067235512366) (lf 25840603766799) (lf 25840603766799)) (lf 26941189316623) (lf 132505178546321) (lf 3187075)) (node (node (lf 47832447049751) (lf 16107880534) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 53332287234073) (lf 3522871)) (node (lf 18144022470681) (lf 846779546229620890) (lf 1876195) (lf 3391851))) (node (node (node (lf 4764917767) (lf 16107405340) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 14564270217) (lf 134706483716275)) (node (node (lf 1187857) (lf 12214452278) (lf 1187857) (lf 1187857)) (lf 3288719401) (lf 133605092909203) (lf 3211543)) (node (node (lf 84628054252200188107210760) (lf 1966181) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146674501730326) (lf 14832787611) (lf 3195205)) (node (lf 10805805200) (lf 4094074909) (lf 127008828350631) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 15704342558) (lf 110512261177481) (lf 110512261177481)) (lf 129205167038635) (lf 6241787981) (lf 112434676543674628493180980)) (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 63225878454323) (lf 14295916693) (lf 3490079)) (node (node (lf 10404098780955983101962) (lf 15704490090) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 3825655833) (lf 12839492372788570325020) (lf 3211601)) (node (lf 1482921) (lf 175925618933792) (lf 136904835670185) (lf 3539327))) (node (node (node (lf 11476787339) (lf 786467) (lf 11476787339) (lf 11476787339)) (lf 7315267629) (lf 44535523139599) (lf 16712016089)) (node (node (lf 117108257235091) (lf 1015875) (lf 117108257235091) (lf 117108257235091)) (lf 133602945163411) (lf 118761685926086) (lf 3440943)) (node (lf 121508719730837) (lf 1116994424628740264) (lf 12986944728738600452128) (lf 3440993)) (node (lf 88859811120682653817520134) (lf 125358554317000) (lf 129207851638955) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 7047028807) (lf 132507057856689)) (node (node (lf 43432789794827) (lf 117659421818926) (lf 43432789794827) (lf 43432789794827)) (lf 1360112928808026126) (lf 1728595) (lf 3285391)) (node (node (lf 100615582834835) (lf 827488) (lf 100615582834835) (lf 100615582834835)) (lf 12416622741) (lf 136903762043093) (lf 3440955)) (node (lf 53328528793625) (lf 846779546229620890) (lf 1892455) (lf 3309933))) (node (node (node (lf 11208302727) (lf 286750) (lf 11208302727) (lf 11208302727)) (lf 58827026571307) (lf 58829174317131) (lf 134156727763122)) (node (node (lf 88520417992841) (lf 15369420854) (lf 88520417992841) (lf 88520417992841)) (lf 11215841098488869093392) (lf 5973385299) (lf 3522841)) (node (node (lf 6789122479188201341064) (lf 16643981413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 120960373571738) (lf 3342661)) (node (lf 417827) (lf 8389107741) (lf 127008761233574) (lf 3219847))) (node (node (node (lf 1138699) (lf 1015838) (lf 1138699) (lf 1138699)) (lf 129204361715851) (lf 7315496973) (lf 134706483601589)) (node (node (lf 12013707411) (lf 133053390143546) (lf 12013707411) (lf 12013707411)) (lf 63225878437907) (lf 14832803989) (lf 3227941)) (node (node (lf 102814874558603) (lf 136355683172466) (lf 102814874558603) (lf 102814874558603)) (lf 8120639541) (lf 6510338135) (lf 3277139)) (node (lf 1876149) (lf 811075) (lf 1925227) (lf 95667175669776))) (node (node (node (lf 13624500363) (lf 1876131) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 12322848423588720623630) (lf 68727329366109)) (node (node (lf 954862087519248530) (lf 1876046) (lf 954862087519248530) (lf 954862087519248530)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3178801)) (node (lf 8117414157133615939732) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 100616656707719) (lf 56630687899719) (lf 1062978719843958954) (lf 95667712540696)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 99135754527527676485877768) (lf 1990771)) (node (node (lf 43433863536647) (lf 126455514972206) (lf 43433863536647) (lf 43433863536647)) (lf 792729753094504590) (lf 12470512450370236071954) (lf 3449251)) (node (node (lf 118209782161559) (lf 1966176) (lf 118209782161559) (lf 118209782161559)) (lf 9002857885867424759956) (lf 136903762043033) (lf 3375425)) (node (lf 2214830105) (lf 4094124077) (lf 56631493189671) (lf 3359091))) (node (node (node (lf 13355835527) (lf 12482723870) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 13758980235) (lf 68727597867123)) (node (node (lf 7674638256168252850316) (lf 133053121708086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 6241853525) (lf 3326235)) (node (node (lf 7969822190145161576584) (lf 128658296356966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352135830) (lf 14094516378) (lf 3424585)) (node (lf 1466531) (lf 103915929829532) (lf 13282128667113555558440) (lf 3506557))) (node (node (node (lf 5033287691) (lf 12215148598) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 13758980237) (lf 66528306077785)) (node (node (lf 14161207443) (lf 14362001475) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 48934106488855) (lf 3162407)) (node (lf 12550627467) (lf 94300641405253634983526424) (lf 6376054815) (lf 3424599)) (node (lf 56628003282983) (lf 827477) (lf 58830516477995) (lf 9664315408))) (node (node (node (lf 86321394720907) (lf 1966115) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 53331750412365) (lf 1711436585663037532)) (node (node (lf 30238650343447) (lf 16241279054) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 53332287348809) (lf 3277107)) (node (lf 18144022454287) (lf 1414163272303001626) (lf 1053968771944571042) (lf 3424615)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 68726792478765) (lf 10201186328)))) (node (node (node (node (lf 1543626759) (lf 10469810204) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 13490512009) (lf 1666395641519816786)) (node (node (lf 79174434898054) (lf 136351119769646) (lf 79174434898054) (lf 79174434898054)) (lf 96768768655502) (lf 16309199059) (lf 3383707)) (node (node (lf 963853893275631750) (lf 15435874405) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339772698647) (lf 1117012018962530456) (lf 3506497)) (node (lf 6509830169) (lf 68723570860085) (lf 1612345298024710182) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 786462) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 1679437) (lf 68727329415221)) (node (node (lf 1543675923) (lf 12482887738) (lf 1543675923) (lf 1543675923)) (lf 1080961228892078224) (lf 7852433429) (lf 3359007)) (node (node (lf 17044376608779) (lf 15436054630) (lf 17044376608779) (lf 17044376608779)) (lf 1515577) (lf 68725987057741) (lf 3359055)) (node (lf 1384611) (lf 3825606689) (lf 132506789404841) (lf 3408255))) (node (node (node (lf 9597722763) (lf 639011) (lf 9597722763) (lf 9597722763)) (lf 3020251149) (lf 14832738445) (lf 1693419988130267224)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 12617996333166656798742) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 136901614297257) (lf 53332555735073) (lf 3244381)) (node (lf 56628003266567) (lf 1876169) (lf 13355929156955920744490) (lf 16107307024))) (node (node (node (lf 112711552966797) (lf 16643981347) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 53331750363153) (lf 3129438)) (node (node (lf 47830836371475) (lf 14362124374) (lf 47830836371475) (lf 47830836371475)) (lf 7852204085) (lf 66526426882073) (lf 3408183)) (node (lf 10551960966121102983182) (lf 103916399648939) (lf 827491) (lf 3211625)) (node (lf 8486285992611741450374) (lf 118210990497927) (lf 132507057873101) (lf 126454038577176))))) (node (node (node (node (node (lf 155655) (lf 10201563160) (lf 155655) (lf 155655)) (lf 2751782921) (lf 1646665) (lf 1080994218402152620)) (node (node (lf 43432789811215) (lf 102266258800686) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899417126) (lf 131955422757064) (lf 3195139)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 12148170901) (lf 66526963769369) (lf 3211577)) (node (lf 2214846493) (lf 103366643826858) (lf 1908965) (lf 3457387))) (node (node (node (lf 4765048839) (lf 133051376877596) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 15638012041) (lf 133605898215603)) (node (node (lf 44532435656719) (lf 117659958689846) (lf 44532435656719) (lf 44532435656719)) (lf 3288719377) (lf 16309182611) (lf 3277079)) (node (node (lf 88520954929289) (lf 1966309) (lf 88520954929289) (lf 88520954929289)) (lf 1396146124410372118) (lf 14832722075) (lf 3227973)) (node (lf 1335331) (lf 8389107765) (lf 127558852821190) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 1966110) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498123) (lf 7315529805) (lf 112434676557187076642734132)) (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 32439284424723) (lf 14832836821) (lf 3522847)) (node (node (lf 10404224881745549475850) (lf 16242311282) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 8120639543) (lf 14832803997) (lf 3260753)) (node (lf 1876137) (lf 581699) (lf 8855486620552901755048) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 1335392) (lf 13624270987) (lf 13624270987)) (lf 7315365933) (lf 44535523106831) (lf 16712016057)) (node (node (lf 99516339658901) (lf 14362001486) (lf 99516339658901) (lf 99516339658901)) (lf 133603213598867) (lf 118761685926038) (lf 3457327)) (node (lf 121508719730829) (lf 1116994424494424216) (lf 12986944728738332016672) (lf 3490145)) (node (lf 100617059377319) (lf 1630279) (lf 129758144512202) (lf 10200793112)))) (node (node (node (node (lf 1335431) (lf 95667980976156) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 5973352521) (lf 16175177905)) (node (node (lf 43433863536651) (lf 11677728814) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510375) (lf 63227757764691) (lf 3293443)) (node (node (lf 118207768879251) (lf 1876064) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 119311441764505) (lf 3506491)) (node (lf 2214846481) (lf 102816283967642) (lf 57731273482311) (lf 3342701))) (node (node (node (lf 13355786375) (lf 1335326) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 58829174300683) (lf 1099011914909499570)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524526737) (lf 6241820755) (lf 3244315)) (node (node (lf 7969714099905612644488) (lf 16644874360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100617327796375) (lf 14765670554) (lf 3162439)) (node (lf 811043) (lf 103916399665309) (lf 1908841) (lf 3375485))) (node (node (node (lf 1006739467) (lf 11677319203) (lf 1006739467) (lf 1006739467)) (lf 129205167022219) (lf 14027432139) (lf 1103514964915290292)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3260709)) (node (node (lf 10537361547) (lf 16241361010) (lf 10537361547) (lf 10537361547)) (lf 3825541145) (lf 6510338127) (lf 3293523)) (node (lf 1026919682631073954) (lf 630857) (lf 59930565173323) (lf 100065222246416))) (node (node (node (lf 7453250302387237781643) (lf 15435874339) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 12322848423588720590862) (lf 68727329366077)) (node (node (lf 1237015) (lf 15435874382) (lf 1237015) (lf 1237015)) (lf 8929061900174174208146) (lf 1777753) (lf 3211569)) (node (lf 8117414157133615939724) (lf 33539064422427) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 127005875314855) (lf 56630687948871) (lf 129207784521898) (lf 100065759117336)))) (node (node (node (node (lf 89070240874630) (lf 10469621788) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 14027399367) (lf 64329148555347)) (node (node (lf 43433863667727) (lf 128654538260526) (lf 43433863667727) (lf 43433863667727)) (lf 96768768688294) (lf 14430150867) (lf 3482023)) (node (node (lf 118209782145171) (lf 16241279072) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 136903762026649) (lf 3408193)) (node (lf 2214830097) (lf 4094124061) (lf 1612345848116297798) (lf 3391859))) (node (node (node (lf 11208417415) (lf 548894) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 129206375243915) (lf 66528306159701)) (node (node (lf 7674638256168252850312) (lf 136351656640566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 7852466261) (lf 3391773)) (node (node (lf 7969822190145161560200) (lf 16108011622) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 1810525) (lf 3244363)) (node (lf 1859747) (lf 4094107697) (lf 13282196222757233557544) (lf 3539325))) (node (node (node (lf 2885902347) (lf 12482723875) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 14832771277) (lf 66528306077753)) (node (node (lf 12013756563) (lf 786499) (lf 12013756563) (lf 12013756563)) (lf 100617462112403) (lf 47834326425623) (lf 3211559)) (node (lf 837755303000948874) (lf 101717107974297) (lf 6375989279) (lf 3490135)) (node (lf 56628540153895) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 117657408552976))) (node (node (node (lf 112711552835723) (lf 1966243) (lf 112711552835723) (lf 112711552835723)) (lf 12684992653) (lf 53331750412361) (lf 1711436585663037500)) (node (node (lf 47830836387863) (lf 16643981390) (lf 47830836387863) (lf 47830836387863)) (lf 7852171315) (lf 66526963769431) (lf 3309875)) (node (lf 18144022421519) (lf 1414163272302936090) (lf 1089997568963535010) (lf 3457383)) (node (lf 127005338427527) (lf 98531217785703672605851654) (lf 68726792233005) (lf 117657945423896)))) (node (node (node (node (lf 2617368583) (lf 15369207836) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 14564335817) (lf 1666395641519816754)) (node (node (lf 95667176464522) (lf 11677958190) (lf 95667176464522) (lf 95667176464522)) (lf 96218677297294) (lf 14295916691) (lf 3178765)) (node (node (lf 963870385950048390) (lf 15436914790) (lf 963870385950048390) (lf 963870385950048390)) (lf 30239992635415) (lf 1117012018962432152) (lf 3522881)) (node (lf 6509830161) (lf 33539064438813) (lf 128108608643271) (lf 3342709))) (node (node (node (lf 92919001325703) (lf 827422) (lf 92919001325703) (lf 92919001325703)) (lf 96218878664843) (lf 5436448843) (lf 68727597867093)) (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 14564368595) (lf 3408159)) (node (node (lf 32437673631771) (lf 16108044394) (lf 32437673631771) (lf 32437673631771)) (lf 3825655861) (lf 53332555702301) (lf 3457359)) (node (lf 1417379) (lf 175925887434800) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 11476770955) (lf 1335374) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 15906480269) (lf 1693419988130267192)) (node (node (lf 46732801187861) (lf 1966147) (lf 46732801187861) (lf 46732801187861)) (lf 133602810945683) (lf 12617996332616565440534) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 136901614297241) (lf 53332287299617) (lf 3318163)) (node (lf 56628540137479) (lf 1745101) (lf 1630361895557480490) (lf 133050571571216))) (node (node (node (lf 774704907479523466) (lf 16644333688) (lf 774704907479523466) (lf 774704907479523466)) (lf 1433647) (lf 12396576851988690042896) (lf 2040049)) (node (node (lf 47832446984211) (lf 15369683030) (lf 47832446984211) (lf 47832446984211)) (lf 4094074901) (lf 66526963769429) (lf 3424567)) (node (lf 10551960966121102950414) (lf 103916399648923) (lf 860261) (lf 3309929)) (node (lf 8486322021408760414342) (lf 127007083520135) (lf 132507057873069) (lf 128653061865496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469228572) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 5436416071) (lf 1067481769849749676)) (node (node (lf 43433863553039) (lf 11677491246) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899417102) (lf 131955422757008) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 136353804124246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16443154611) (lf 66526426767385) (lf 3359035)) (node (lf 53328528793629) (lf 103366643826842) (lf 1941733) (lf 3178861))) (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 8560262142083443769480) (lf 134156727894226)) (node (node (lf 82209907429036952849072140) (lf 12214599734) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288702993) (lf 1089988771796639890) (lf 3424537)) (node (node (lf 101715094462601) (lf 16241279077) (lf 101715094462601) (lf 101715094462601)) (lf 101717107957927) (lf 14161633435) (lf 3260741)) (node (lf 319523) (lf 4094009373) (lf 127558852821158) (lf 3539321))) (node (node (node (lf 900812294115631238) (lf 16241279006) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 5436448781) (lf 136905641320661)) (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 63225878470707) (lf 16443449557) (lf 3178789)) (node (node (lf 102814874558611) (lf 16644964472) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 14832738461) (lf 3342673)) (node (lf 1482925) (lf 614467) (lf 9150634525732254580904) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 1876003) (lf 11476885643) (lf 11476885643)) (lf 11879686315) (lf 43435743043599) (lf 136904835801273)) (node (node (lf 117108525703317) (lf 786510) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3506479)) (node (lf 6936696433977169445004) (lf 1531963) (lf 1859683) (lf 3514795)) (node (lf 96218610196615) (lf 47834058006599) (lf 129758144512170) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 7047094345) (lf 16175145137)) (node (node (lf 25840603750407) (lf 11677769774) (lf 25840603750407) (lf 25840603750407)) (lf 97318524477583) (lf 63227757748243) (lf 3326211)) (node (node (lf 100615582834823) (lf 15435874400) (lf 100615582834823) (lf 100615582834823)) (lf 12685058197) (lf 136903762043081) (lf 3522875)) (node (lf 53328528793617) (lf 1548349) (lf 57731273482279) (lf 3285391))) (node (node (node (lf 10134610055) (lf 11677319198) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 12175328511995280900106) (lf 133605831098546)) (node (node (lf 7674566190327676371080) (lf 128655075131446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849709) (lf 7852433491) (lf 3277083)) (node (node (lf 7969822190145161576596) (lf 1015909) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 14765605018) (lf 3211591)) (node (lf 1368227) (lf 103916399599773) (lf 66527500755017) (lf 3391869))) (node (node (node (lf 1812062219) (lf 11678277678) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 14832738507) (lf 1117027413064843444)) (node (node (lf 10403111059) (lf 12483264570) (lf 10403111059) (lf 10403111059)) (lf 92487031301390908245950482) (lf 1761367) (lf 3309861)) (node (node (lf 12550643867) (lf 16644014200) (lf 12550643867) (lf 12550643867)) (lf 8120639529) (lf 6510338079) (lf 3342675)) (node (lf 1368103) (lf 696393) (lf 59930565173291) (lf 102264245534736))) (node (node (node (lf 9887797121270329483274) (lf 15436374118) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12685025453) (lf 12322848423038629232654) (lf 68727329235005)) (node (node (lf 17044108140563) (lf 15704342606) (lf 17044108140563) (lf 17044108140563)) (lf 1482805) (lf 53332287348821) (lf 3244337)) (node (lf 8117414155484147122316) (lf 32439015923739) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 127004935774343) (lf 47834057990151) (lf 1941613) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 14564270279) (lf 64329148555315)) (node (node (lf 96216999387275) (lf 16107552814) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 133605092925651) (lf 3514795)) (node (node (lf 118209782145159) (lf 16643981408) (lf 118209782145159) (lf 118209782145159)) (lf 31339772796967) (lf 136903761928345) (lf 3440961)) (node (lf 6509830173) (lf 8389107771) (lf 1612345848116297766) (lf 3424627))) (node (node (node (lf 13355901063) (lf 639006) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 15772246155) (lf 66528306159669)) (node (node (lf 7674638256168252833928) (lf 12214829110) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 5973385237) (lf 3490077)) (node (node (lf 1269787) (lf 133056342933606) (lf 1269787) (lf 1269787)) (lf 101167352037526) (lf 68725987057749) (lf 3293515)) (node (lf 434217) (lf 4094107681) (lf 136905372803303) (lf 3359103))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 15906513101) (lf 66528305946681)) (node (node (lf 14161240211) (lf 1876035) (lf 14161240211) (lf 14161240211)) (lf 133602945179827) (lf 12617996333166656897094) (lf 3260711)) (node (lf 1286173) (lf 136901614297269) (lf 53332555800657) (lf 3539287)) (node (lf 30239724199943) (lf 1679561) (lf 1630362445917470762) (lf 9664462864))) (node (node (node (lf 95118293082253) (lf 16241279011) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 53331750412305) (lf 1711436585662906428)) (node (node (lf 47832447000599) (lf 1015886) (lf 47832447000599) (lf 47832447000599)) (lf 4094107701) (lf 53332287348761) (lf 3326259)) (node (lf 17044242358287) (lf 11584825526706189451290) (lf 1089999767986790562) (lf 3506535)) (node (lf 127005875298439) (lf 98531217821732469624815622) (lf 13429720636300764741676) (lf 10201333784)))) (node (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 12416524425) (lf 15638077641) (lf 1666395641519685682)) (node (node (lf 95667176464518) (lf 102266795671606) (lf 95667176464518) (lf 95667176464518)) (lf 1450033) (lf 16309215443) (lf 3457297)) (node (node (lf 1253401) (lf 15704342629) (lf 1253401) (lf 1253401)) (lf 1396146674501828646) (lf 1117012018828214424) (lf 3547567)) (node (lf 88521223381137) (lf 68723570860077) (lf 128108608643239) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 1875998) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 6241755211) (lf 68727597867061)) (node (node (lf 1812127763) (lf 12483035194) (lf 1812127763) (lf 1812127763)) (lf 32439284441139) (lf 14832804051) (lf 3440927)) (node (node (lf 32437673615379) (lf 133056611369066) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136309) (lf 68725987057693) (lf 3490127)) (node (lf 1482915) (lf 175925887434784) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 13624254603) (lf 14362001443) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 8707854109071898132620) (lf 1693419988130136120)) (node (node (lf 10182981059645284720658) (lf 16241279043) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816619585683) (lf 119311441748119) (lf 3309867)) (node (lf 85837127663781805736230924) (lf 136901614280857) (lf 12986944728738600517712) (lf 3375457)) (node (lf 88858040197222780681601030) (lf 1876173) (lf 130307900334283) (lf 136349106503696))) (node (node (node (lf 1171471) (lf 1015843) (lf 1171471) (lf 1171471)) (lf 26941189349415) (lf 12396644407632368042000) (lf 2031856)) (node (node (lf 30238650327047) (lf 126458199326806) (lf 30238650327047) (lf 30238650327047)) (lf 7852236853) (lf 53332287332377) (lf 3473719)) (node (lf 10551960965571011592206) (lf 103916399583387) (lf 893029) (lf 3342697)) (node (lf 1384489) (lf 127008023044231) (lf 130307900154029) (lf 16107372568))))) (node (node (node (node (node (lf 1138823) (lf 10469269532) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 5973286983) (lf 1080994217999302828)) (node (node (lf 25840603750411) (lf 11677581358) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899384334) (lf 131955422724240) (lf 3260675)) (node (node (lf 84023517546404981246148614) (lf 14362312790) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3391803)) (node (lf 2214846489) (lf 103366643761306) (lf 2007269) (lf 3244397))) (node (node (node (lf 10134560903) (lf 10469998620) (lf 10134560903) (lf 10134560903)) (lf 32438747504683) (lf 1663051) (lf 134156727894194)) (node (node (lf 114908697059469) (lf 12214640694) (lf 114908697059469) (lf 114908697059469)) (lf 3288670225) (lf 1744981) (lf 3490073)) (node (node (lf 119307280490633) (lf 16242221170) (lf 119307280490633) (lf 119307280490633)) (lf 101717107957911) (lf 14765670602) (lf 3293509)) (node (lf 352291) (lf 8389107757) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 900812294652502150) (lf 16643981342) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167055019) (lf 7315628109) (lf 136905641320629)) (node (node (lf 5570453523) (lf 16107651130) (lf 5570453523) (lf 5570453523)) (lf 63225610002451) (lf 16443482325) (lf 3195173)) (node (node (lf 10537361555) (lf 1966204) (lf 10537361555) (lf 10537361555)) (lf 3825639449) (lf 121510263619740) (lf 3162451)) (node (lf 1876141) (lf 680003) (lf 9150666052578913616040) (lf 9663922192))) (node (node (node (lf 13624369291) (lf 1335397) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 12322848423588720623686) (lf 1121530463204868280)) (node (node (lf 954862087250813074) (lf 827470) (lf 954862087250813074) (lf 954862087250813074)) (lf 8929061901273753084066) (lf 118761685827734) (lf 3522863)) (node (lf 8117288054694580748428) (lf 33539064487979) (lf 63229100089443) (lf 3539297)) (node (lf 127005338443943) (lf 56630151028807) (lf 129758144315562) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 102265050841116) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 7047159881) (lf 1085497268139327664)) (node (node (lf 43432789794823) (lf 15369355310) (lf 43432789794823) (lf 43432789794823)) (lf 96218744414351) (lf 12470386349580669698066) (lf 3350935)) (node (node (lf 118207768879239) (lf 15704342624) (lf 118207768879239) (lf 118207768879239)) (lf 16443220149) (lf 119311441666201) (lf 3350935)) (node (lf 6509830175) (lf 4094124085) (lf 57731273252903) (lf 3482023))) (node (node (node (lf 11208351879) (lf 12214255646) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 15772262603) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 16107618358) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 5704933397) (lf 3293467)) (node (node (lf 7969822186296669536392) (lf 1876092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167352135846) (lf 120960373571738) (lf 3342663)) (node (lf 1400995) (lf 103916332548268) (lf 66527500754985) (lf 3416479))) (node (node (node (lf 2885804043) (lf 12214255651) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 15906480331) (lf 2039929)) (node (node (lf 12013723795) (lf 639043) (lf 12013723795) (lf 12013723795)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 3326245)) (node (lf 12550627475) (lf 8120639513) (lf 6376054863) (lf 3359063)) (node (lf 30239724216359) (lf 696397) (lf 59930564976683) (lf 9664225296))) (node (node (node (lf 9887797121271134789642) (lf 15704342563) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879686285) (lf 1712209) (lf 68726792364093)) (node (node (lf 17044108140551) (lf 1966158) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 66526426882133) (lf 3162419)) (node (lf 18144022454295) (lf 1414163272303001642) (lf 133606435250403) (lf 3359079)) (node (lf 100617059360903) (lf 56630151012359) (lf 68726792478797) (lf 10201096216)))) (node (node (node (node (lf 1006706695) (lf 10469769244) (lf 1006706695) (lf 1006706695)) (lf 12416589993) (lf 15638012103) (lf 64329148424243)) (node (node (lf 96216999387271) (lf 133052584837166) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 118211795902611) (lf 3547567)) (node (node (lf 819738705199775878) (lf 1015904) (lf 819738705199775878) (lf 819738705199775878)) (lf 31339772796951) (lf 1117012018962530504) (lf 3473729)) (node (lf 53328528744465) (lf 33539064504349) (lf 1612345848116068390) (lf 3506547))) (node (node (node (lf 13356032135) (lf 14362001438) (lf 13356032135) (lf 13356032135)) (lf 90068884532266470469812234) (lf 128656552321162) (lf 68727329415253)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 7852499029) (lf 3522845)) (node (node (lf 17044376608787) (lf 136354877866086) (lf 17044376608787) (lf 17044376608787)) (lf 100617260679318) (lf 53332555767837) (lf 3342667)) (node (lf 10773348927599370633250) (lf 4094042145) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 5033517067) (lf 1335363) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 15906611405) (lf 66527500640313)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 102816485367955) (lf 12617996333166656897046) (lf 3309863)) (node (lf 51131384569877) (lf 101717107875993) (lf 53332555800609) (lf 3211609)) (node (lf 56628540203047) (lf 1745097) (lf 1630362445917274154) (lf 9664503824))) (node (node (node (lf 112710479126669) (lf 16241680498) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 53331750395921) (lf 1711436585126035516)) (node (node (lf 30238650327059) (lf 14362083414) (lf 30238650327059) (lf 30238650327059)) (lf 3825639445) (lf 66526426882121) (lf 3359031)) (node (lf 10551960966121102983190) (lf 1414162721943142426) (lf 1876069) (lf 3178857)) (node (lf 6715398561535624495238) (lf 127008023060679) (lf 13429788191944442740780) (lf 15369175064)))) (node (node (node (node (lf 2617434119) (lf 128653330300956) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 15638143177) (lf 1666395090623021106)) (node (node (lf 95667109314694) (lf 12214362166) (lf 95667109314694) (lf 95667109314694)) (lf 3288719405) (lf 14430134419) (lf 3277077)) (node (node (lf 84628054252200188107210772) (lf 15705350250) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501828630) (lf 14832787659) (lf 3178821)) (node (lf 10805805208) (lf 68723570860061) (lf 128108608413863) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 15435874334) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 7315497035) (lf 112434528969722038816768052)) (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 63225610018867) (lf 16443416787) (lf 3473695)) (node (node (lf 32437673615371) (lf 136355146301546) (lf 32437673615371) (lf 32437673615371)) (lf 3825655849) (lf 12839366271999003951132) (lf 3539279)) (node (lf 1417385) (lf 175925887369248) (lf 132506789159081) (lf 3506559))) (node (node (node (lf 10403045515) (lf 14362632278) (lf 10403045515) (lf 10403045515)) (lf 3288702989) (lf 44535523139655) (lf 1693419987324829752)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 133603213631667) (lf 118211661586583) (lf 3359023)) (node (lf 121508719763613) (lf 136901614182553) (lf 12986944728738600517664) (lf 3408225)) (node (lf 88859811084653856798556166) (lf 1876181) (lf 130307900137643) (lf 9664692240))) (node (node (node (lf 17043571204103) (lf 1335420) (lf 17043571204103) (lf 17043571204103)) (lf 26941189349391) (lf 132505178579089) (lf 3162371)) (node (node (lf 47830836371463) (lf 128657222615126) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 66526963769417) (lf 3506487)) (node (lf 1318945) (lf 102816351084699) (lf 958565) (lf 3359083)) (node (lf 3288670247) (lf 117661167575174) (lf 132507057627309) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dba4a7c41b07c1 0x1edc35c476f8f6e 0x5dc4a9c71112a3 0x255e3d186e092ab) (w 0x1c424acc5030ff1 0x254c1df495b8f6e 0x244428187fc92bb 0x1a5c38d495f928a)) (q (w 0x1dc43d186bc8e37 0x24dc4ac890c92c3 0xf0434a871892b3 0x1e8c3d049638d82) (w 0x168a4b3c71512cb 0x143c1f049698ade 0x25b63db86de92d7 0x25be3d087a30ec1))) (q (q (w 0x158a4b8c65d0ac6 0x1d724b9c18f0a9a 0x1ed433c497592a2 0x1edc3cf49778d32) (w 0x25ee3db87b492f3 0x158c4bec6790eba 0x1c163db870492ff 0x16643b9c6930ee5)) (q (w 0x25ee4bd879e9303 0x1bda36fc95b0dbd 0xce4198497992f2 0x261610a85c69307) (w 0xcc24c3c44b129d 0xcda4c4c10905c2 0x262e170862d0b42 0xa6a4c6c6970d85)))) (q (q (q (w 0x75c141498f848e 0x264e16f83309323 0xe0a4cac135070d 0x1efc33c499785be) (w 0x19e434b87c09333 0x1e3c35f46c38d86 0xe4c410499b8dc6 0x20b41238830933b)) (q (w 0x26860758330933f 0x268e2cc81cd066d 0xcba4d2c10f09cd 0x269e0f585a7043e) (w 0x20c44d4c22f0509 0x63c0c587d49357 0x26be0f985a6935b 0x26c60d882e30025))) (q (q (w 0x1b14377c7a70ddd 0xc724d9c1b7059a 0xe541dd49b58686 0x26e6185864c936f) (w 0x26ee209841b09cd 0x5ea4dec99b02f1 0xb924dfc18901e2 0x1c1438849c185fe)) (q (w 0xe541de836f1387 0x1e7439149c5831e 0x14fe29f83d30eb2 0x5ea4e3c1f10b49) (w 0x1d7a4e4c3bf12a6 0x4a3afc7ad0f5e 0x1a643d549cb90be 0x27361ab81288d33))))) (q (q (q (q (w 0x1c644e7c7650ec5 0x274e3c7873a93a3 0x1b9439ec7650e79 0x1a4634886fa8dcb) (w 0x158235cc6990d71 0x1ebc38949d592ea 0x52c00949d78f5a 0x1ebc38349d9828e)) (q (w 0x27624edc6bb0e0f 0x4a4eec14d10aa 0x218c00949df90fe 0x215642a801290c7) (w 0x1b3c1e9868f0e51 0x278e3dd867893c3 0x13824b5c50b12d5 0x1a4c37149e5893a))) (q (q (w 0x279e38b82870d27 0x27a62a5854f11ed 0x27ae44485491115 0x27a441a855111c5) (w 0xf84434801293d3 0x1bde3db86f690d3 0x1c424f6c9670cb9 0xaec1b849ef8dee)) (q (w 0x27ce34a86fe93e3 0x1d424fac6c10642 0x27e635e89f78f46 0x1af24fdc7b70e9d) (w 0x27cc19149fd8d22 0x214400949f38d82 0x1b8c3c787bc90a3 0x27fe14386e38cf2)))) (q (q (q (w 0xa5a373c6970dcd 0xd0c482423b8476 0x7c419b4a019146 0x228c27988b29407) (w 0x27ec3ae4a05914a 0x28263d787ac940f 0x2452360c6950d81 0x1b1a505c8a50686)) (q (w 0x1c0e0db87030f52 0x1a5634a87630ac1 0x1b2c16786890de1 0x23ec42f81ca8d13) (w 0x217e38f83d28d97 0x21fe497887f0395 0x1a3e0db868f0d9d 0xbde1e982f70e52))) (q (q (w 0x189a367c151070d 0x28362c088fb8b0e 0x283e1c280650705 0xefa508c4f31211) (w 0x127c2714a1393a2 0x6b40d88336942b 0x28660698012942f 0xefa50dc56f0bc9)) (q (w 0x1edc39c49e793ce 0x18b250ec75d0e73 0x16d44a34a1f8ade 0x274c35f4a219272) (w 0x79c2dc85a69447 0x1bee4ab86fa944b 0xc34264816101d1 0x221c2a9882c861b)))))) (q (q (q (q (q (w 0x255e0f885a68993 0x209a513c1f10535 0x1ed2514c3950726 0x256e33c83bf12b6) (w 0xea444d4a2b8752 0x258c0bd4a2d9016 0x24a43818350945f 0x1c0e426801286a3)) (q (w 0x4a50bca170025 0x159c420485b90b6 0x243a519c8451463 0xc0c0744a358ace) (w 0x28e62a28166946f 0x28ee2c085870c49 0x5ea51ec245052d 0x7e251fc2871336))) (q (q (w 0x1d943df41f9835a 0x1b0e361817a8f7f 0x290608482dd0661 0x290e44484f31131) (w 0x179a522c5b70849 0x181a523c26704ea 0x1dfa524c58508aa 0x8bc1b9477f8f6e)) (q (w 0xa8c1e04a4b873e 0x293e2448530949b 0x294641c855311c9 0x2aa3cac7a30f29) (w 0x1e42529c05b00c2 0x152c41a4a558f6e 0xd82528ca510a9a 0xef252bc1bf038a)))) (q (q (q (w 0x124c1f049d793ae 0x1e4c3d786f894b3 0x1a6634c879094b7 0x197a3c8c21f0849) (w 0x16143024a5d8f3e 0xbfc183838494bf 0xef44e1837094c3 0x1bee37d828894c7)) (q (w 0x1b14532c7a70cfd 0x8c4533c1b7000a 0x16ac32d4a698452 0x29b6319865c94d7) (w 0x1e4a537c631108d 0x8bc14447938f5e 0x29ce210804494e3 0xefa537ca6f1091))) (q (q (w 0xcb236fc2850dbe 0x19fc0024a758576 0x18c430e467f8d02 0xc844bc865e8d03) (w 0x29de132825092f3 0x200253cc4bd0a8d 0x226253dc3410686 0x220253ec8cb045e)) (q (w 0x1a5c3864a7f8686 0x1c360eb85988d2f 0x15ce0d985810ae5 0xdc4540c7050f55) (w 0x19403385ea9507 0x2a0e5418674950b 0x2a1e03080630bd5 0x6dc3a387a70d89))))) (q (q (q (q (w 0x2a2e0a7852a9513 0xa5a3c1c78f0f05 0xdc2546c26704da 0x1ebc3c04a8f858a) (w 0x2a4615782988f03 0xdba549c5670bb5 0x1e9c3a34a958d2e 0x23d254bc71f0e8f)) (q (w 0x105c1114a998c62 0xa8c3ec4a9b8832 0x2a7e112838a953b 0x1dc2550c49d0a61) (w 0xdc2744aa38f46 0x130c1f04aa58066 0x2aa60e282b8954f 0xcda555c067086d))) (q (q (w 0x6fc1b14aad8576 0x2ac610881f8955f 0x4a559c3370662 0x299438f47e78fce) (w 0x299a532c3d3000a 0x193255ac2bd0586 0x6e40094ab7861e 0x2ae616f83368373)) (q (w 0x6da55dc2df0715 0x16042b849e193c2 0x70c02083e08ae3 0x2af620a83fe8083) (w 0x138a509ca130abd 0x25ac4d24abf893a 0x2b0e26386249583 0x138a562c4990a56)))) (q (q (q (w 0x6da563c4e9082a 0x113429546898d12 0xb7c3164ac98a62 0x2b3616983309597) (w 0x62c1b889db02f1 0x25ec32e4acf872a 0x2b46318897b8cf2 0x149a4bec97d0abd)) (q (w 0x5ea555c52b1556 0xef2569c31f13fa 0x27b41de4ad58752 0x181622b860495af) (w 0x18942d5862f0cb1 0x10640234ad98b46 0x281c2b14adb8056 0xc3c1c14a0789b2))) (q (q (w 0x25d42b14add860a 0x2b7e041847502f2 0x11a570c13b02ed 0x2b8e05a80b1004a) (w 0x171a572c2df0c4d 0x192432281cb0bf6 0x2ba621a85ea95cf 0x2bae2b18a1d08cd)) (q (w 0x1aa576c9fd063d 0x92c55d4aef80e2 0x2bce2dc85a495e3 0x11cc2b14af583d6) (w 0x2be610781f895ef 0x1efe33c87bf0ea5 0x1ee433c4afb89b2 0x2bfe29e897c95fb))))))) (q (q (q (q (q (q (w 0x2c060f483570669 0x19e43d687af0f71 0xf4a3dcc6710f5b 0x7a40e547298e52) (w 0x225407583350bf6 0x1d4432e84d90672 0x1eec3db87a30f3e 0x18bc32486790f6a)) (q (w 0x2bca581c88f109a 0x2bce0e5860703da 0x2b9c2d180370b49 0x18943248af3037e) (w 0x220a573c3db0ade 0x1d943a94b05872a 0x2bee0808afa8ea7 0x1f02583c24b1361))) (q (q (w 0x19e41bb8b098d2e 0x2c3620084e09617 0xdc4540ca810ced 0x4c0a88883073e) (w 0x202c09a82bb01a6 0x226c314884d13b2 0x14c42938533098e 0x286429549d98bda)) (q (w 0x189431684c7086a 0x27664ec85dd109a 0x2c3e3b3871b15a9 0x1f04380c71d0e01) (w 0x138a588c679063e 0x19da589c4e1006a 0x157c3b187650f62 0x202c2f68a2d032a)))) (q (q (q (w 0x1ec644585491136 0x290c58ac67b1129 0x222c58988890f62 0x149c29985430986) (w 0x63c56b47b193b2 0xb940a6882d145a 0x290c581884d14fe 0x191444483eb1132)) (q (w 0x2431786491122 0x131458989eb1116 0x18943168ac5110e 0x1ec64ec87b10bba) (w 0x2b1429380671431 0x2b9c312862d098e 0x223c42687b10ade 0x27665898b0c8f63))) (q (q (w 0xcc450cc03303f1 0x70450c4a2d865e 0x149a50cc32f0662 0xf84573c457089e) (w 0xdba3d8c88f0f62 0x5da540c3951502 0x17e444a4b038202 0x1ec4447849907c2)) (q (w 0x1da43d3871e8f63 0x27dc26b471f87a6 0x3441984b0d8ec2 0x2c660f585a4962f) (w 0xb543134b1b8b7a 0x1c8c1e94b1d8c8e 0x169401b83fe8e47 0x16a2590c5a3163f))))) (q (q (q (q (w 0x170a4c2c5a3130a 0xb5431445c3842a 0x1c9c1e94b238c8e 0x2c9621785268e4f) (w 0x189431683050c99 0x166410285b2964f 0x42c3f44b298b26 0x2cae275850309c6)) (q (w 0x25f4596c18f1059 0x222c4ec84eb165f 0x2cce50e85609663 0x2cc259ac08308d2) (w 0xf8421785270a66 0xf4a598c4c9111e 0x2cde2488a97952e 0x13642d680b9095e))) (q (q (w 0x1d3c2c9815909aa 0x1c743db87750d6e 0x1d8c3b3875d0eca 0x290c443855f07d6) (w 0x654598888913d6 0x226c405888b0752 0x149c09a85330a8a 0x184444688851592)) (q (w 0x10bc2f185650872 0xf8444a867b1132 0x12be44887b1111e 0x19e235bc1510a61) (w 0x2c2c441474f9612 0x89409a876386fe 0x1dd615d85e70a62 0x157a4f5c101063d)))) (q (q (q (w 0x1d3c1b84b09961e 0x259e4b383bc8e9f 0x3042d68471166d 0x136426a859308ce) (w 0x1e3c3a887710e76 0xfac3dd87bd0f46 0x1dd4213873b8cf2 0x129c308888d110a)) (q (w 0x15944458a43110e 0x12bc3d886250c52 0x22244488b151132 0x2234442873a8ea3) (w 0x226425784a70c22 0x1cee4488427162a 0x179415d82250ec5 0x290c39d85650c5a))) (q (q (w 0x14ac09a88871116 0x1ec43a884c70a4e 0x1cee4448b15095e 0x1c440a68b050779) (w 0x1ed429e87b71016 0xd3c0cc867912fa 0x130c4b5852b0fd2 0xf6c44789d909d6)) (q (w 0x222c58a88991136 0x12be26484af0e76 0x290c39dc5ab0cb1 0xdd23a8c8991642) (w 0x1e843d18709072a 0x4c4418b130ea2 0x2b1409a80d306fe 0xaec3178225109a)))))) (q (q (q (q (q (w 0x226c32284c50c5a 0x286c44580690c4a 0x12bc3d8856f0bc6 0x1c2621783e086eb) (w 0x15bc2f1888f06ea 0x5e21bac7b1095e 0x32451b44af8106 0x15c60d985708ea3)) (q (w 0x7da175c1b105d5 0x161c32541f7835a 0x15d60d985748c97 0x932174c1b105d1) (w 0x6bc128424d835e 0x93e0d7824e84a3 0xb9a0fdc1ad03f5 0x6c417242e78362))) (q (q (w 0x1d8e2c389b885cb 0x171a326c5870c99 0x161430345c78b06 0x18062c286008c0f) (w 0x1712301c5850c05 0x6c44e045c58b06 0x1dd60d78a768ee3 0x8d23d0c4c7156d)) (q (w 0x15ec2d84235834e 0x19062bf86408b63 0x10b21fac3c307e9 0x69c11b442d878a) (w 0x16ce2bd85b2846f 0x18fa321c57f0c85 0x6a4167463f8afe 0xb360d482cc859f)))) (q (q (q (w 0x772165c1a90595 0x15f42fb41dd834a 0x17d62be85f48bef 0x123a248c3c70921) (w 0x69c119448f878e 0x7860d281e08467 0xfca0efc1a503bd 0xf0c1f843f38786)) (q (w 0x15ae0d5856a87e3 0x15b22b4c1ab0ad1 0x15344df456d8356 0x1ede0868b008f6b) (w 0xd423ddc1a91365 0x69c534435190f2 0x26ce2a48a06909b 0x2b7a4dcc54b15d5))) (q (q (w 0x2c57949bf8aa6 0x1a2e34580049383 0x12346c68d0009 0x1a1400246838d06) (w 0x1634380048d0b 0x6da343c6c5036d 0x1b240db46c58d8e 0x6de36681b68d8f)) (q (w 0xf4a364c72107a5 0x1cc420843d38e4a 0x1b363e086788823 0x1aca33cc7bd0cf1) (w 0x1e8c35246b38f5e 0x10463d184108d4b 0x1a9a34ec78f0d39 0x1d9435a46a78eca))))) (q (q (q (q (w 0x1aa638e86a88d6b 0x1caa38ec7a70ed1 0x1e9c36847218f4e 0x1b663d386d88da3) (w 0x1b12341c7a90d05 0x1ea436446c58f52 0x1a163ce86848d93 0x1c8a363c79d0d8d)) (q (w 0x1e3436a47238f3a 0x1c963c687428dab 0xf4a002c78d0009 0x1d6c35743d38f1a) (w 0x1cae3ad87348d5f 0x1a2a398c75b0e95 0x1d6c393468b8eb6 0x1ac638786b08e4f))) (q (q (w 0x1a3237ac70f0de9 0x6b4009468d8e1e 0x6f60de8012835b 0x4a0d9c1b30025) (w 0x6bc00941a38346 0x6c60d88012835f 0x4a0ddc1bb0025 0x219c009470f90ae)) (q (w 0x1d0e41580128e6b 0x4a3a5c86d0025 0x21cc009475b90ee 0x1da640480128ecb) (w 0x72a009c87b0025 0x3c0e5400b8016 0x4600881ca801f 0x15a20e5c3c90ad5)))) (q (q (q (w 0xf242b645698792 0x72e2bc81ca8ad7 0x15aa2b4c5790ad1 0x16042ba456b8af2) (w 0x15d62c387a08adb 0x26fa3c6c5511605 0x154457d478f831a 0x1e862c289c08f3b)) (q (w 0x1dc23d1c1f505c9 0xa40fc4771864e 0x3c00581b08f4f 0x1ebe1c983bc8f53) (w 0x27823dec40b13c1 0x2aca3e0c5ad0b5e 0x93a404c00901a2 0x20ae1c5838504ce))) (q (q (w 0x1c4242bc00d01aa 0x1a2c379486792ee 0x21ce25e8ac290db 0x21de31384bf0c59) (w 0x21ee2368a2302f1 0x5ec07f80f90d19 0x27061d3868e937f 0x281e1f683e514c9)) (q (w 0x1d3251bc8670781 0x2c3814a698d1a 0x260a53bc00f0022 0x5344414ab78576) (w 0x2b541de880b072a 0x2b7e244852a9587 0xff42744aeb826a 0x2664360817695e7)))))))) (q (q (q (q (q (q (q (w 0x2c0638d83bc95f7 0xef2581c8670779 0x5dc4164b0f92a6 0x2cde13586069663) (w 0x3ac2734b398bd6 0x2cf607a84d69677 0x268259fc02f0359 0x1c9c3c449a18576)) (q (w 0x2d0e1318b418bea 0x2d1636287790b61 0x138c58980cd0e05 0x3ac57d882c968f) (w 0x2b0c19c8a7f0662 0x2b0e09a89770e22 0x14ac06680670e05 0x2d262718b130a4e))) (q (q (w 0x109c5a5c1350a59 0x202606b8808969b 0x2d3e09a82bb0709 0x29da5a8c03109d1) (w 0x741fa4a77911e 0x2d4e10685b087eb 0x1e2a5aac97b0cb2 0x1cb41fa478b8d1e)) (q (w 0x1554364846908ce 0x6641de4b5789fe 0x2d6e31887b896b3 0x19c433a82630be9) (w 0x17d63c385f496bb 0x1e1e1fb85b70b45 0xe9c0db4b5f8ade 0x2d8e398876a96c3)))) (q (q (q (w 0xfd623483f508cd 0x2c9a4d2c3fd1349 0x15bc2f14b658ade 0x197c17c864096cf) (w 0x4442734b698cb2 0x2db61fb85a696d7 0x80c00b831903b9 0x104423585970cbe)) (q (w 0x1b541e984730b5a 0x25945518885111a 0xbd43938b6083bb 0x1964339820d0b5a) (w 0x1d24248863115a2 0x17b444d853903ba 0x25944258885111a 0x266439e8afd1412))) (q (q (w 0x135426c80c10956 0x80e1f589e313ee 0x1046220843d08cd 0x119c02880190d19) (w 0x2d841df46d588d6 0x1564307829d0692 0x1c9c39486d508de 0x196410685ab0b5a)) (q (w 0x124444d863115a2 0x80c20881dd0e92 0x135426c84ab0182 0x1c6c4fb89650e7a) (w 0xfac36689e31332 0x22644258885111a 0x25ea0eeca431112 0x16c40da820d0c82))))) (q (q (q (q (w 0x1c9c3bc879916d2 0x80e4f189650d92 0x135426c80c10921 0x2d8607c882c841b) (w 0x1d325b4c1731059 0x136406084910daa 0x5f441646d589aa 0x15bc44985d308ca)) (q (w 0x134c2488ad9018a 0x2594366898d0912 0x225c57e878113c6 0x16dc4b44ad987c6) (w 0x174c44947b18f62 0x8341f1845f0f62 0x217c3b587470396 0x221444684730e4e))) (q (q (w 0x1ec644b85ed1122 0x1ec63d889731059 0x158c0db84730e4d 0xd341a483b5074e) (w 0x1ec43188ad10ce6 0x17b444d85390a6a 0x22644258885111a 0x27dc0ee8a431112)) (q (w 0x2bf4504878113c6 0x1b523d8c999139e 0x20b25b7c47307ca 0x2d52269c4d30d86) (w 0x29da5aac9e312ca 0xcc42dc825305aa 0xce453f860f036e 0xefc1de829d040e)))) (q (q (q (w 0x3ac5aa863d0cda 0x156423184d309ae 0x1c6c425888d08de 0x22444f189f70d9a) (w 0x10ac5b0868c89a7 0x11a42138b671126 0x19a456c84d716d2 0xfb4269856316aa)) (q (w 0x1dac3a381cb041a 0x1ca442f82030ef2 0x224444686c90e4e 0x1cf45b78897139e) (w 0x212c4f189f71332 0x14e444d4203910a 0x1de45aa42038406 0x2da423543ed8d92))) (q (q (w 0x11cc1f2856309b2 0x226c29c863107da 0x2264442888d0406 0x27dc0ee8a431112) (w 0x26644e7873d13c6 0x14d444d41dd8f62 0x2d4c32e41dd83ba 0xc5c16542038cb2)) (q (w 0x1c8c3ac854089a7 0x7760ee88948a83 0x186c30c80c7091d 0x12745af83748eb3) (w 0x10bc4b58b468ef3 0x223c293852b086a 0x17e421785e28f63 0x127c0a5870294ef)))))) (q (q (q (q (q (w 0x158a53fc5270a5a 0x18c41f68473165a 0x26644e78885111a 0x43c27443ed8b12) (w 0x1c0c28e83fd15b3 0xf6c2188147168e 0x2aac293852b07aa 0xfb444b849d0ef2)) (q (w 0x14e40ee85331132 0xfb629e880b0a6a 0xe9c3398261077d 0x22342ac8349036e) (w 0x14421647799096 0x159c5a9c46b08ce 0x1d1c3bc87590b16 0x1c8c393885f0e66))) (q (q (w 0x18c432c85af0b5a 0x1c6c442888d15a2 0x278c4b287950d9a 0x266439e8afd1412) (w 0x2b23bcc5350a72 0x6744b58b5588a2 0x13a4076802b0fd2 0x1f404480eb0d1a)) (q (w 0x1564394817902ee 0x2234447846f08e6 0x14d429c884b110a 0x2d8600a853d1016) (w 0x6241f18ad90fd1 0x1f245b0856308ce 0x20b43818b470f1e 0x109c09a8067028e)))) (q (q (q (w 0x14cc24e85270a56 0x224256cc53d1016 0x133444c83ed0ef2 0x1cf44e78ad9112e) (w 0x774366898d1332 0x2bca1f6c89b112a 0x269453f4779822a 0x22344488b57084e)) (q (w 0x1fa427d84cd110a 0x2b6629984eb0a06 0x1ec4560849f0e05 0x1ec621a842f111e) (w 0x139c3d8810f14fd 0x159c4498b5307c6 0x1c8c399855515b2 0x13fc27d8885111a))) (q (q (w 0x14cc27585030fd2 0x1d6429e880b0a72 0x278c4cc87950e7a 0x14e4318885f0e8e) (w 0x13fc2668885111a 0x3ac598472389f6 0xfb4391889a94ff 0x139a391c1dd1132)) (q (w 0x2bce2c98ad987c6 0x2cc6223843d0ba5 0x225a5a3c49d1691 0xfb42758b470e46) (w 0x1df20eec53303ba 0x52c2a343ed8d1e 0x77459747239542 0x19d43af855e965f))))) (q (q (q (q (w 0xef44e8855e8ebf 0xe7c1628a829693 0x52c0a8880b1106 0x10d44408531026a) (w 0x138c58987030222 0x140c3f484eb1656 0x1a643ac48838c62 0x1e243a3856916ba)) (q (w 0x1a66393885f0ed6 0x20b4240818d0f91 0x10c4e784250ac2 0x186408881f70f2e) (w 0x159456084e70b4e 0xf843c383f70b6e 0x124c34c843908e2 0x223c2e488830912))) (q (q (w 0x13fc2758885111a 0x140c3f484fb09e6 0x202a021c5890c62 0xf8433f8543026e) (w 0x1242958ac9011e 0x1c0c416813508da 0x13845898a7f07c6 0x22144478b2b09c6)) (q (w 0x2c1234cc4eb1096 0x187415d8ac3070a 0x263431886990912 0x1cf44f187950d9a) (w 0xfd42ad838d1332 0x1cb43a387590b96 0x19d42f786c910be 0x1e54504873d0ce2)))) (q (q (q (w 0x1e1c4f18afd1332 0x162402188930ada 0x13cc27f8885111a 0x10e44b863109f6) (w 0x296438183f90f61 0x223c441849f0a3e 0x10d421785030fd2 0x18c433885ed0bc6)) (q (w 0x17bc54b875887eb 0x19c41fa88930ace 0x278c57e87951412 0x18c402188910ae6) (w 0x13fc442888d112e 0x1c8a021c4fb09e6 0xdd421a83d507ae 0x118434c4375893a))) (q (q (w 0x138c075856102f6 0x217c59684eb105a 0x221444686710bde 0x1b344c684fb09fe) (w 0x273c39e8afd1412 0x13ac27083f71332 0x18a415d8b1087eb 0x2c9a2adc62f0caa)) (q (w 0x156c1fa857110e6 0x1c0c44083751126 0x138c58980eb0222 0x10c24e8b471656) (w 0x290c27581dd111e 0x226459785030fd2 0x52c55040439136 0x10e021889483bb))))))) (q (q (q (q (q (q (w 0xdd60a884350a59 0x14ba1fac03d0445 0x16922adc151086a 0x157a34cc5a9082e) (w 0xc3c3264703961a 0x1e261fe84e68e47 0xe1c3cbc30105d1 0xfe427347b18716)) (q (w 0x1fa603483868f93 0xe1a425c7110781 0x223612588838292 0x1292447c0df01b1) (w 0x27c2448c52d01aa 0x224e2958629026a 0x135244ac39512b5 0x195433a48998912))) (q (q (w 0x215e06b88569137 0x3544f8c4370a59 0x290e55584a5001a 0x222a53fc2df065d) (w 0x14e439440438086 0x15142a183e09117 0x17ac22b8b369507 0x1b6c11a4a978bc6)) (q (w 0x1a544cc46db8d8e 0x2b0e33485d28d2b 0x16942d1803703ed 0xcd417f82ea960b) (w 0x14342734b0d866e 0xce41e04b2b87ee 0x123407c84da965b 0x143428483e0965f)))) (q (q (q (w 0x17f4032824c966f 0x1e225a3c5e30bd6 0x10545904b57822a 0x144c1f04b5d8b46) (w 0x114c4a74b618a2a 0x2244293494f8986 0x2da61ca83bc9123 0xefa5b7c1470a55)) (q (w 0x2b0c3ac4b71872a 0x2b0e59483eb08be 0xe0c1c380d305d1 0x278c3ca86189653) (w 0x2dd616e833696e7 0x4c25bbc30f0c95 0x275c33a4b79807a 0xb7c120838293af))) (q (q (w 0x2df6251862c96f7 0xcd25bfc0f102ed 0xf825c0c10d03ea 0x14cc5a54b8388a6) (w 0x2e1616f83849697 0x2e1e32382d90c51 0x2aa5c4c71f0ad5 0x2c540214b8b80ea)) (q (w 0x2c5616f8a2c8087 0x15ac5c6c71d0d0d 0x2e46135824c971f 0x1baa5c9c1ff13c1) (w 0x2cf25cac2a90d8a 0xc3c1c24b3d89ea 0x2e66541852c972f 0x2e6e31c82bf0c35))))) (q (q (q (q (w 0x135c26a802107e5 0x38607080d8973b 0x157a5cfc6310ce9 0x74c2ca4ba192de) (w 0x4040bd4ba38b5e 0x2e9e17787ba974b 0x18fa5d4c3e30b25 0x2a9a31fc7270f32)) (q (w 0x5445784799889a 0x128c0a785309757 0x2ebe25084e2975b 0x145a5d8c4990c49) (w 0x183a5d9c3d507b6 0x107c28b4bb58bda 0x2ee6171838a976f 0x158a5ddc6f10595))) (q (q (w 0x128c5b74bbd89e6 0x168c20f898496df 0x2efe10781f6930b 0xcba5e0c63115ad) (w 0x10c4434bc38576 0x221e34b83728087 0x2f1620f821b0b8d 0x2f1e01980d10359)) (q (w 0x91c14c81f30ae1 0x179c30582969793 0x2f3612283869797 0x97c22284b505ed) (w 0xbde0ad8159040e 0x14b225ac18f105d 0x14f45844bcf8a66 0xea429e8a129613)))) (q (q (q (w 0x2f461a788b29427 0x17aa5e9c2470715 0x219c4db4bd58ade 0x2f661cf867697af) (w 0x25f25edc0931141 0x30c3dd4bdd8a06 0x140c1a78b4897bf 0x4f409f868c9693)) (q (w 0xd241d183bc97c3 0xef417c867497c7 0xa843434be58746 0xd1c1de4be7853e) (w 0xa840db4be9871e 0xc041c54beb853e 0x3c4284bed870e 0x18625f7c8a90022))) (q (q (w 0x5341c34bf18c62 0x2fd60a381bc97e7 0xa36017828d177d 0x18925dfc00b17dd) (w 0xa625f7c4c50976 0x91c1c34bf7812e 0x2fee2b78bee97f3 0xa6a5fec2ad052d)) (q (w 0x149a3bac2990eea 0x16925ffc52d01aa 0x27ec52e4c0183ce 0x14641eb851a9807) (w 0x146e4548bbe8a33 0x2ce25dfc21503f5 0xf8259ccb670ade 0x15bc5fd8b5d083e)))))) (q (q (q (q (q (w 0x21444d88b7c96bb 0xb643238626980b 0x10a621485d6980f 0xe0a604c1e70525) (w 0x2012605c38701a6 0x7341434c0d873e 0x30463178666981f 0x25e2607c6e7181d)) (q (w 0x168c2d485ab039a 0xf84261852a92f3 0x305618083b09827 0x33c0d84c1784da) (w 0x14b425e8b829833 0xc141724b838a62 0x19ca60dc62d0c4a 0x10542004c1d8be2))) (q (q (w 0x308627484e3183f 0x12743164c23893e 0x1894182862c984b 0x95c5334c27893a) (w 0x309c172862c84af 0x9143d84c29893a 0x304e5648c129857 0xa6a616c1f10669)) (q (w 0x7da617c1af035a 0x7de2d185a9042a 0x64e1c98193077d 0x178a618c4570c0d) (w 0x169a5c8c5eb1722 0xfdc1f04c33883e 0x8441758330986b 0x7e658681f90382)))) (q (q (q (w 0x30de0ec81d114cd 0x187261cc5670c31 0x1b9c1414c3b8f26 0x30fe162831c987b) (w 0x31061e4857914cd 0x139a621c4270bb5 0xc72622c41f082e 0x307a623c7110dee)) (q (w 0x307e27484e30062 0x2c32624c2750c0d 0x16a2625c1f9005e 0x304a626c02f0062) (w 0x304e27484e307ee 0x139a627c3f709cd 0x1e4c30f4c5189d6 0x315601a85a898a7))) (q (q (w 0x1adc25284bd0a59 0xdbc0e68bc298af 0x2f0e37386970506 0x243262cc4bd0949) (w 0x3443144c5b83ae 0xaf41cc836e98bb 0x2ab60e68aac8733 0x17aa62fc5670c35)) (q (w 0x1f1a630c5e5089e 0x1f42042c0850126 0x318e04288350102 0x11aa264c4c90085) (w 0x24c3614c6587d6 0x316e62d88a498cf 0x205a634c10109ad 0x4ec4094c6b8752))))) (q (q (q (q (w 0x2082636c8b9106a 0x31be46388430276 0x1792638c53d0abd 0x4045694c738bf6) (w 0x31de24e862498eb 0x23bc49983eb08d9 0x31ee29285ea98f3 0x31241c34c7d86fe)) (q (w 0x1b32624cc610bca 0x31fe1ca8a95952a 0x189c3128c7d1891 0x8cc34586dc98fb) (w 0x3c005875a8467 0x6b41494c81924e 0x320e007800b035e 0x2a642c83d001d))) (q (q (w 0x32143a14c87907a 0x17c04c4c85990e 0xa4c02f8b3e990f 0x32266058b3f852e) (w 0xe1a641c0111905 0x322e11c8c899912 0x3212646c14f167d 0xcda642c83d0022)) (q (w 0x1d8a647c1ef021a 0x1972648c62710ee 0x1a641ff4ba19742 0x108c20c85a69927) (w 0x32562b785a88847 0xe0a64bc56f0b49 0x8441494c99860e 0xf8c2d44c9b842e)))) (q (q (q (w 0xa6c11e8774993b 0x8e45468386993f 0x326617f8c989943 0x328e10b82110521) (w 0x2e22652c47511dd 0x140c3f04b898b5a 0x31142e24ca7904a 0x1a3c3b681ca9953)) (q (w 0x32b62508c209957 0x32be2988ac9086d 0x23c2658c1ef066d 0x18c43ed4cb39532) (w 0xfac4504cb58fbe 0x32e62b388aa996f 0x169265dc0631541 0x91c2f54cbd8b56))) (q (q (w 0x14c406b8384997f 0x2c4c08b4cc1829e 0x7cc14c4cc389c6 0x7945fb4cc5989a) (w 0x9140d78c85198f 0x2540d64cc98472 0x332414b8293012e 0x25c04a87429993)) (q (w 0x79404b82909997 0xcc14c4ccd855e 0x9ac6424ccf805a 0xac41568c8499a3) (w 0x335611e8c7299a7 0x10d466bc14b0a59 0x14cc29e880519b3 0x179403485e299b7))))))))) (q (q (q (q (q (q (q (q (w 0x12141ea848699bb 0xa640308250890b 0x8440df8c9b090f 0xadc6424cdf842e) (w 0xfc0954ce1856a 0xbbc05f84d299c7 0x3396033815289a7 0x1a525c9c43b1725)) (q (w 0x12041f04ce788de 0x33ae0a6852a99d3 0xb32676c41f0b8d 0x1b5c37981e1036a) (w 0xdcc00d80c30d16 0x1c14141828506de 0x8bc1dd871112da 0xa140268372836b))) (q (q (w 0x6d4388896d0e0a 0x17520dac22f0776 0x10544b44cef845e 0x345c84cf1883e) (w 0x33ce0f581e705ca 0x18b43238b07190a 0x169267ac56f0c4a 0x33cc2d24cf78b7a)) (q (w 0x9ac5838c850b72 0x15bc5b385eb1672 0x33e660983fe99e7 0x321412681e70d32) (w 0x33ee034856f107a 0x8f4582841719f1 0x34c0678cfb037e 0x2406b82db05c2)))) (q (q (q (w 0xcd216dc56f107a 0x5b46064cfb843e 0x1c1c09a836f181b 0x9a41338afd1616) (w 0xb944248cfb190a 0x126431286490996 0x27a421783e110e6 0xfec01b80351642)) (q (w 0x20c416d874307fa 0x1a4112856f107a 0x2b141f042698576 0xfec2b7883d085e) (w 0x1a413489b106fe 0xff4250874284d3 0xfec251874285b7 0x9a431688770e12))) (q (q (w 0x9a62b7883d00d2 0x132e25184350e85 0x20f41eb83fb164e 0x33c67c4cfb8ade) (w 0x171a67cc00901a6 0x1e8459081bf18e6 0x192467c874307fa 0x179421a84990c4a)) (q (w 0x318467d83e110ee 0x9a62b7883d04d2 0x1254312864919e5 0x2c9c2b783db10ee) (w 0x15bc41e83fd05b6 0x19243d04cf384d2 0x1e861ed84990c4a 0x1e841f08a771085))))) (q (q (q (q (w 0x2d9c135883d07fe 0x1e862b782690bd6 0x1e84550806519e5 0x1e862b782690bd6) (w 0xa0c631829d015d 0x11d441c4cf38512 0x2bc3e3808508d6 0x20b43718cf2810b)) (q (w 0x894543824900b6 0x106420982690bd6 0x1a640e683f713d2 0x2c9a134c56f0f42) (w 0xfec13487430946 0x15bc41e87a107ae 0x132c33d8b3884d3 0x1e8613483d507f6))) (q (q (w 0x31845b385bd19a1 0x1e841f087091642 0x19142b7883d05b6 0x33d23d0c2690c8e) (w 0x32142de85a5006e 0x9a42b78b6704d6 0x79c583824c99a3 0x32142de85a5006e)) (q (w 0x1d0a67ac2690ade 0x1694582803705c2 0x31842178cd099f3 0x191c322883d07c2) (w 0x3032322c56f04d2 0x1eac33886730a66 0x25dc2f6827704ea 0x6fc67c823d0bca)))) (q (q (q (w 0x19ec3034c0d8ade 0x20c46068cf50bca 0x1d0c4d880d30192 0x16ec1fb83fb13d2) (w 0x1e84316864507aa 0x9a42b7862f0c8e 0x2cf43f146459092 0x266441c812f0ea6)) (q (w 0xbfc181882f0cc2 0x1894244862705aa 0x198c19a47a18ade 0x189c06b82e5167b) (w 0x30362b78b210c4a 0x3214606824118f9 0x2c842de85b50f42 0xfec01b802b006a))) (q (q (w 0x35c41b89e90e86 0x1914312862705b6 0x2ba216dc2690ade 0x16d62b782db0486) (w 0x8945838a811061 0x20e42f68c6119b6 0x16d433d8cdd0c0e 0x1c424856f0576)) (q (w 0x33ca2dac26905b6 0x83c10980850dca 0x16c6428a49105a 0x20d4112826b0492) (w 0x132c2f54085839a 0x16d431682db000e 0x294404246458ade 0x1a45b38a8707c6)))))) (q (q (q (q (q (w 0x90c64285bd0b4a 0x189c32382db0c8a 0x19ec2b782690b6a 0x16dc1f0408584d2) (w 0xf5459c42698bf2 0x191c16dc2690b8e 0x321416a862710ee 0x9241218b6703ee)) (q (w 0x85441e800700d2 0x2144b4856f0b52 0x35c0f987428487 0x301c3128627049a) (w 0x7cc12645b58c8e 0x189c06b82d90e86 0x192416d46458c4a 0x177c64285b50c8a))) (q (q (w 0x16a410a883d04d6 0x90c04289690ade 0x177e377868685b7 0x2d9c12685250709) (w 0x1924593830f05b6 0x16d43228305107a 0x2142d48243038a 0x7cc265430f8ade)) (q (w 0x19143248b27061e 0x16a441e81c50b6a 0x2d9c12180850ade 0x1e8c3a1430f85b6) (w 0x1c222dac0d70997 0x189c43b864d0b76 0x2d9c121883d0b6a 0xc3c642824105b6)))) (q (q (q (w 0x25a42b785a9042a 0xb840fb42db810a 0x132e2d484cb0012 0x90426582db0c59) (w 0x90c1878c85047a 0x25a42b785a9042a 0x1e6c3204243810a 0x32143248bb085b7)) (q (w 0x20f44218c7304d2 0x2144b485a9042a 0x2162b782430bca 0x90e0cc8341146d) (w 0x9a62b389810cf1 0xc3e27984f90fe9 0xc3c40084f51229 0x23dc28187f2861f))) (q (q (w 0x16d628187e28997 0xc3e18784cb1209 0x132e3f884f511c5 0x1916270841713b1) (w 0xbaa372c0610525 0x1c2619a832f019e 0xa623d0c111106d 0x21442246e58dca)) (q (w 0x86c10a82988f47 0x6060c08b7e905b 0xe141c382451831 0x27a6299852a9303) (w 0x26b43e3819b1071 0x292623a88a0935b 0x2a062fc842f0bcd 0xd74583c0e30265))))) (q (q (q (q (w 0x131c5bb4b3996c2 0x18162c2860496ef 0x1ea22e1c5830b85 0x154463447a98022) (w 0x2ec608a8cb096ff 0x2cba257c553095d 0x15445d24b2f8aa2 0x30362a68998974b)) (q (w 0x2c9a620c1ab1881 0x15fc31f4b279476 0x8ce0d382328c7f 0x2ce2509c1951425) (w 0x69461b4b398392 0x1f062bd87c0986f 0x2724dfc551137d 0x30aa04dc09b000e))) (q (q (w 0x6645a4409d801a 0x21dc32686269693 0x2d460168b509857 0x54a634c1ef1619) (w 0x2c7a63ec0070012 0x165258fc9690ade 0x11d43ef4cb18ace 0x11d44094cd191ea)) (q (w 0xfac49c4cdb8f8a 0xc041984cf391ea 0x33e61f5883499eb 0x171a67dc2e1066d) (w 0x15ca2e3c5a50d32 0x1a41264cfd8c46 0x306267fc5e50bc6 0x31843034d01806a)))) (q (q (q (w 0x446174d038bca 0x3c00880129a0b 0x16a2683c92b0016 0x188c2984c939926) (w 0x18c44834d098ada 0x91c6444d0b9206 0x1b9401680989a1b 0x8f41494d0f8532)) (q (w 0x344e08883309a23 0x32423d0c7a10fc5 0x7ac2b84d1585be 0x345e16f8a7f1856) (w 0x24ac4938631125d 0x277c3188c80925f 0x2c00780110026 0x440d9492f925e))) (q (q (w 0x34662c0800b001e 0x6b268dc2d10f51 0x12fc3254d1d8022 0x251c3188942897f) (w 0x348604188a09a3f 0x15ca691c6311165 0x12745894d2583e6 0x4e409b868c9a4f)) (q (w 0x34a6077868c826f 0xe2a695c14d0a59 0x1a840824d2d82a2 0x10d435b4d2f8d06) (w 0x346c1d683869a63 0x34d615982969a67 0xa6a699cd330715 0x1b40ae4d37812e))))))) (q (q (q (q (q (q (w 0x34e6066838a80db 0xcc269dc0350669 0x34f616f8a7f0066 0xcc0f48d1b0661) (w 0x350633d88429a7f 0x1d0a6a1c0970e85 0x351601680cd00be 0x222a6a3cccf0e85)) (q (w 0x1054553488b8d1e 0x169a6a4c4e309d2 0xb419a4d4b87fa 0xb443254d4d805e) (w 0x17c5464d4f85be 0x7bc14d4d518716 0x35466a883829aa7 0x17926aac1110fc5))) (q (q (w 0x14c26abcd0304e2 0x44c1984d59884e 0x35760f8832e9ab7 0x346a6afc48913d1) (w 0x3586198833503d6 0x29446b1c7ad173d 0x359e6af861c9acb 0x210236ac3eb0da9)) (q (w 0xc7a042c845010a 0x326c68c4d69858a 0x34041974d6b9932 0x2e5e5cb8ae49a03) (w 0x35b603280691541 0x302a6b7c8570c51 0x2c0d74d718472 0x2c42d4d738022)))) (q (q (q (w 0x35d64748011001e 0x35de47581d71141 0xf826bcc2d3065d 0x3c43f94d7b88fe) (w 0x2f743ff4d7d8202 0x218a5eeca511226 0x35fe00780110016 0x35f43f580f31145)) (q (w 0x35fe4858d7e9afb 0x3c008800b0e95 0x446404d819236 0x30f661e86cc9903) (w 0x12745648d490a55 0x105c20f89e49b07 0x104c20d89e4883f 0x27942cd86449b0b))) (q (q (w 0x107c1f0879910e6 0x12742958ac91542 0x19162a9887a883f 0x21ee1f5809308d9) (w 0x27ca6c3c1010641 0x60c41c4d898202 0x17ac67e838a9b17 0x33f635b81510496)) (q (w 0x128c1c585e11595 0x24426c6c14f175a 0x254c3c64d8f8cf6 0x20e404988e49b23) (w 0xe1c11282829b27 0x2d44552898e9b2b 0x61c1de4d97893a 0x182c6ab4d998682))))) (q (q (q (q (w 0x34fc19a4d9b8bca 0x317660c8c5c9b3b 0x28fa22dc45b0c0d 0x75c4984a3f8126) (w 0x367e14389a9115a 0x18a251bc343146d 0x7145574da185be 0x9dc13880b0955f)) (q (w 0x36960f282989b47 0x31026d3ca5112ed 0xa7c0288c2b05da 0x2fc00c82bb0542) (w 0xc844da82830512 0x15944518a0103ae 0x28646154c418c9e 0x31fc45d4a199922))) (q (q (w 0x310450c82bb05be 0x294436686e70e02 0x17442b289070c9e 0x159c481858904f6) (w 0x172c2f188fe9433 0x172e21385650bda 0x238c2378b3308cd 0x1ee42f685cb0c1e)) (q (w 0x23dc5288837031e 0x219c5f145cb920e 0x13ec29c85570f82 0x217446886510b96) (w 0x241c47b8a51120a 0x2c0a2c5c58b0b56 0x2d6a2e5c66b0caa 0x1c74393856b0886)))) (q (q (q (w 0x2f8c2b08687036e 0x26644e786cd0e36 0x20da599c4ff09f6 0x310647b8b5b831e) (w 0x31045f1888b1665 0x23e446884fb09fe 0x241c47b890510ba 0x36a652886cd0e36)) (q (w 0x23dc5288c4112f9 0x1964318856a9b57 0x36b634387c10e3a 0x36b41a4863d12f5) (w 0x36a46d585390a6a 0xa8414f89e312ca 0x241442e88f911a2 0x36a648388f714a2))) (q (q (w 0x18bc6858ae51175 0x25941de865b072a 0x294436689e30e36 0x20dc0c78dab920e) (w 0x189c6854daf91ee 0x26d432d82bb0c5e 0x1b344f1870112ca 0x36bc4514db194a2)) (q (w 0x16bc0ff834d1b62 0x18f45c74daf920a 0x343445d4b8f8c62 0x36ce483838d072a) (w 0x19d433b8261171d 0x36de13086729b6b 0x2f8c1de81b70caa 0x36d429c85570e4e)))))) (q (q (q (q (q (w 0x1b3457e871b1412 0x23446d784ff09f6 0x2944482885d11f2 0x22246d9890711ee) (w 0x159447f829d1b52 0x36ee29a87269b73 0x2e226dec34f16b1 0x1c7a5c4c65f15a2)) (q (w 0x18c4471856b08e6 0x36b44bf82610ce6 0x14d45c483490772 0x28244b28db50a72) (w 0x23446d78afd13c6 0x2944482885d11f2 0x22246d9890711ee 0x159447f829d1b52))) (q (q (w 0x17cc33b471f9b72 0x15ac3b587270a72 0x13fc27d8631171e 0x17cc2ab86748be7) (w 0x66c44a4557877e 0xacc12387d31176 0x2d6c1df45f39b36 0x29446d986cd0e36)) (q (w 0x23fc2b285f311ee 0x240448388f714a2 0x265c68545f38e3e 0xeec32d8225071a) (w 0x259445188bb0506 0x36c45eb86930e36 0x294433c86cd13c6 0x7442d7834d120e)))) (q (q (q (w 0x222438f89050aca 0x162c32d41d18be6 0x1c9c29c8b33076a 0xe8c1d38b8f036e) (w 0x1c6c50489650aae 0x23443668afd13c6 0x241c528885d11f2 0x13fc27d81d10e3e)) (q (w 0x162e482890111ee 0x2cca3e9c3a31381 0x1c9c32d8539076a 0xa0c5c781b70b1a) (w 0x155c11283a3074e 0x13ec27f858b1b36 0x159442e88f911a2 0x241c47b88ff120a))) (q (q (w 0x19e434981d10e3e 0x2bf450486cd0e36 0x222452889e312ca 0x31041df45578be6) (w 0x16340a68d948b17 0xe9c45d8b8f0cb2 0x20542c5838d072a 0x1c6c4b285571426)) (q (w 0x19e436689e30d26 0x23e42f9888903a2 0x23dc528890510ba 0xf020e8c71f120e) (w 0x9d4644455796b6 0x91c2f28d031b36 0x18bc5728d0a8be7 0x270611285d68e3f))))) (q (q (q (q (w 0x2df2599c31d1145 0xe542c54b8985c6 0x5444e5458b920e 0x34f45208c2b172e) (w 0x1fcc2c588bb05be 0x155c19c8a01069e 0xef22c5c8f7120a 0x2f5e1ca8b8f96b6)) (q (w 0x175c34a8b931b61 0x13fc2e5866d1146 0x197c32d8dab09f6 0x23dc42e88f911a2) (w 0x278c4b286790f06 0x1c6c1de825d17c6 0x172e52889070d9a 0x17b43378ce70c1d))) (q (q (w 0x14e43e04b9394a2 0x25fc34a84fb19cf 0x365423a88e29b2b 0x16bc36386ed0552) (w 0x97464482250b96 0x2d6c5f183bd071a 0x217447c88d104f6 0x1c6c5eb88bb053a)) (q (w 0x23dc4838a510d9a 0x228c0eb8db08b97 0x278c4b2865b0e3e 0xaec599471f94a2) (w 0x175c1128383132e 0xe341db8b931432 0x1c7c2d5858d171e 0x2f5c45d85cb1112)))) (q (q (q (w 0x19e43c188f7120a 0x1c6c2c5829d0e02 0x240452889070d9a 0x15940e885671206) (w 0x31fc5ef83728b97 0xaa238fc5cd04c2 0x1bb4393822f08f2 0x31fc12a86c7036e)) (q (w 0x14e431385630576 0x19dc317863b0caa 0x1a5c2b2871f0ce6 0x28244cc89cf0d9a) (w 0xecc1a6834315fa 0x2b72376c3b90692 0x30ac5cb8bc700ca 0x2b9416f89931596))) (q (q (w 0x280437688bb14fe 0x1c6c2c585cb0672 0x294447b89070d9a 0x159442e88f911a2) (w 0x7442b38903120a 0x2f1c1228adc83a3 0x2b2c53f89931856 0x1b322c5cae505be)) (q (w 0x2d6c5b845cb94a2 0x1c7e52888668ddb 0x264e29c85350e51 0x74450cc67b1201) (w 0x2cce648832e83a3 0x36ea57bc4ff15ed 0x1c7c3764b8f8a72 0x272a5ebc8bb11ee)))))))) (q (q (q (q (q (q (q (w 0x228c3f98a411702 0x1a3c446833f0696 0xe8c1d483a7102a 0x155c19c83bf071a) (w 0x1c7c5ad885d11f2 0x23fc47e88f717ae 0x2f5e0e885690eda 0x2f7e32d84ff0b61)) (q (w 0x30b42d486e51a01 0xef419c8a0103e2 0x159444488f716b6 0x28641ca829d11fa) (w 0x34060e88bd70e3e 0x34045f38c4117c5 0x217447c8a19120a 0x2f5c0e885690e3a))) (q (q (w 0x7c45004d018e3e 0x91c6d98293077a 0x2d6c5f18be71112 0x240433d88f7120a) (w 0x23e438f8d011176 0x1c7447f88fd10ba 0x2f5c14e81d10ad2 0x3406308870897af)) (q (w 0xc44e582e11665 0x7c42d486e50532 0x2cce0e888fd0aca 0x32ae318863d1955) (w 0x2d6c5998a010779 0x72c38e8be71112 0x23e468586310c7a 0xa7448281d110ba)))) (q (q (q (w 0xce46ae8a009667 0x19626cacb5b077a 0x13fc4b98d9b881a 0xb045f58b8f106e) (w 0x36a642e88f911a2 0x30ac3b682ed0d1d 0xa846d489030396 0x1e7c15d8d951112)) (q (w 0x9844bb8c7f0eba 0x23e433986750b9a 0x74447e856510ba 0x1bb45998a5117ae) (w 0x240433d88f7120a 0x1eb438f88bb072a 0x1b944e546ed94a2 0x1eb661681f1199e))) (q (q (w 0x2e3c27f8d9b0ac5 0x1d743cf87ab0cea 0x1eb44448beb12ee 0x2ccc19c8a011482) (w 0x2f8c1de87f3053a 0x23dc5ad8dbd077e 0x234450c890514a2 0x74447e885d11f2)) (q (w 0x19f2599c6ed0e3e 0x18343d64bd79432 0x74447e8565138e 0xa1400d81e09b2b) (w 0x8945f94d9b8506 0x222436686e71b36 0x1a1c52086d11b2a 0xd3c1a1834d0fe6))))) (q (q (q (q (w 0x23dc2ab83391402 0x217447c8bd714a2 0xea440a8a19120a 0x2ccc1c683a3074e) (w 0x2fce0e8871f0dda 0xe12600c5b91801 0x272a6cac14505ae 0x30043658d95198a)) (q (w 0x159464482450472 0x2f7a6d4c1d111fa 0x1a3c3cf897b0efa 0x222415089771956) (w 0x2f5c52888f71b52 0x24145f9829d0766 0xea41d388151432 0x1bb4599838d0746))) (q (q (w 0x7460e8885d11f2 0x241a376c01f03bd 0x20b42e341d183a2 0x2fc1674a198b4a) (w 0x2f5e1228d509667 0x366a5efc07102c9 0x18625f9c6870da2 0x177c1654d518912)) (q (w 0x36a612586ce8bbf 0x264c471840716a5 0x23442b185610a72 0x2a2a5a9c73711f2) (w 0x8946214dab8946 0x36b612482969887 0x7c453f4daf950e 0x28f26d8c3391402)))) (q (q (q (w 0x25411d4a3d812a 0xe140a288148477 0x17526dac38d0752 0x1a344c94db98f06) (w 0x36fe544848e9b77 0x1d244718af707a5 0x31c29c8535091e 0x342c30c861b0cea)) (q (w 0x74447c88d11206 0x241448388f714a2 0x294444a4dc18cf6 0x23dc5ad89071b87) (w 0x371e21a8cfc9b8b 0x295450489cf1b81 0x370638887130e32 0xd341d380c70bbd))) (q (q (w 0x155c1df8be30c36 0x2bf451b87110f26 0x217447c8b7312ee 0x22ea2efca5103a2) (w 0x283c4e54dc59b8a 0xce41c68db51a7a 0x228c2ab83bf05be 0x29444bb8a370e22)) (q (w 0x2d6c483867b120a 0x155e48088f71b8a 0x2d6c1b285df120d 0x342c48188f71b8a) (w 0x240433d89050aae 0x35340f782988aaf 0x19cc2378bb48bbf 0x16ac32b865312fe)))))) (q (q (q (q (q (w 0x272c37281cd0b2a 0x26243d688fd0bbe 0x36f419c8a010fe6 0x1c443d58773077a) (w 0x29440e889770cf2 0x155c14e867b120a 0x2d6c48388bb072a 0x2a2232bc90111ee)) (q (w 0x19cc3ac820704c2 0x1e4c29a8be3077a 0x2bf46b187110f56 0x195c4818d0b12ee) (w 0x74442e88f916b6 0x19ec48288f714a2 0x241c45d83950aae 0x226c4be46579202))) (q (q (w 0x264c3d6c9770f56 0x2f8c1de8af70d1e 0x238c3f9c9770eba 0x23e4468871f1882) (w 0x241447b8a5110ba 0x241c45d83950cf6 0x195c444829f0542 0x2f4a32bc9010aae)) (q (w 0xbc4d889cb029e 0x195c12382970526 0x33f238fc557053a 0x1c7c6d780630ade) (w 0x155c14e8247052e 0x15c42c5471f8cae 0xef419c8db11402 0x294438f89770e22)))) (q (q (q (w 0x23dc32b8b5b0cf6 0x1c443f9458b9202 0xa7c471871f92ee 0x155c2c588890542) (w 0x23dc33d890516b6 0x234447c885d14a2 0x25f22c5c901120e 0x11c45c7872709f6)) (q (w 0x274c5a988e315ee 0x23444bb86790eba 0x2d6c33d890514a2 0xa843478beb11ee) (w 0xa7447f8db31112 0x21741d388f90aae 0x2404483858b0746 0x19ac5358b928fe7))) (q (q (w 0x280652889770f3e 0x228c15d827d0639 0x32244cb83831112 0x1e0c50085d5044a) (w 0x1fcc36686790e02 0x7442c5838d0766 0x19ec482890714a2 0x195c5ad8557053a)) (q (w 0x20522c5c90111ee 0x14cc29e848919d6 0x37041de87ad16e6 0x195c5ad8a5103a2) (w 0x19ec4828d0b11ee 0x2404483858b1206 0x196c10581b683a3 0x13fc3cf87b9171e))))) (q (q (q (q (w 0xecc4bd89771402 0x342c0e883a3074e 0x155c14e8b5b0b16 0x294442e88f911a2) (w 0x19ec482890711ee 0x310c29641d19202 0x4fc33f45578716 0x195e5288c7e8b17)) (q (w 0x17d23d6c1e719ed 0x221c36645f58d8e 0x15340c78b028d8f 0x221e11286568fe7) (w 0xf82444c29d136d 0x1f414c48a3807e 0x2a265c781b694d7 0x19fa5a9c1cd0521))) (q (q (w 0x89414a4b9381fa 0x642058a64852b 0x111402584b90172 0x5dc2af85610cea) (w 0x1eac0ad815902f2 0x1c1435a86c1139e 0x4ec29e83710e16 0x2efa025c54d073e)) (q (w 0x73414940b9805e 0x1f414a4159844a 0x11162568642852b 0xa5a25cc6d10d0d) (w 0x10242d9454d80fa 0xc72321c5950b32 0x162a5dfc345039e 0x3106343858b827a)))) (q (q (q (w 0x2ad25c9c0f71725 0x89c11681d5039e 0x2a561178a949887 0x187a67bc71d0ad1) (w 0x15a4222c61b088a 0x1a1c347871d0f36 0x15a431a861a99fb 0x36fa6d8c76b036e)) (q (w 0x21c3454db3895a 0x89c1414db5811a 0x36fe06b82e48507 0xa126e0cd7d106d) (w 0x32441984dc59336 0x372e5c78bea9b93 0x141e36487570a0d 0x2e9a3abc47f19d1))) (q (q (w 0x2e9e1b9836f0186 0xcbc3728ccf1831 0x187a674c1f1185a 0x4244e54dcd8ace) (w 0x3746299897c9b9f 0xcca58cc21f1631 0x1e2c2fb4dd3839a 0x37560ce816a8f17)) (q (w 0x159c57e87810bb5 0x190e3be86429baf 0xc1c1974dd98d1e 0x36d45f54ddb8602) (w 0x2df61708b7c9bbb 0x209a583c353160d 0x20326efc8230c62 0x21b41674de18686))))))) (q (q (q (q (q (q (w 0xef4336865c9bc7 0x379e3888de58f3e 0x37a61d583ad0a35 0x23ca6f5c47511e5) (w 0x9144414ded8106 0x37be0a68d329107 0x157c2b084f31bd5 0xe2c13383b09bd7)) (q (w 0x1aac0a14df1870a 0x24c47946ab8d0a 0x5ec4cd82889be7 0x37d604988129337) (w 0x1d326fbc09311e9 0x31424881430d62 0x292652487ca9bf3 0x37ee1e183c709b5))) (q (q (w 0x73414082990085 0x378a6fec29d00fa 0xf026f1c1a90186 0x2bb43c64dff854e) (w 0x17f42f34aed8202 0x38061d488128bfb 0x1a1a701c3eb0e19 0x23c3554e058676)) (q (w 0x30541c54e078112 0x2072704c247070e 0x91c69b4e0b8b52 0x13c423989b29a6f) (w 0x9042fe43e587ca 0x26ce04186c28bfb 0x37ac2af84f30fb9 0x209466d8bbc9bd7)))) (q (q (q (w 0x25346688bbc9c1b 0x2ef66f58e0d0a7a 0x169a652cca50fb1 0xa744ad4deb8b7a) (w 0x383e2638d4e9c1b 0xa5a708c5c107c1 0x2f6c4174e138556 0x29ec5e887ea97b7)) (q (w 0x35f407a87e297a3 0x9046394e15899a 0x3866049817a9c2f 0x3c6b94e1b81e6) (w 0x27fe0eb89fe9ae7 0x1ea20f6c1ed0d31 0x249a70ec2b5056e 0x249c6404a3b9476))) (q (q (w 0x387e0d6832e9903 0x388641083a9128d 0x14de29d85370e51 0x31ca29dcc0f0669) (w 0x3ac29d4c0f844a 0x1c2229dc6c30d9a 0x1014106470983d6 0x15fc2bd865898e7)) (q (w 0x73419c83349c47 0x344a712c2870782 0xd0c5814e278576 0xa22581c847105e) (w 0x7ac53f4e29844a 0x19d42218b429c57 0x8fc1c34b438ce2 0x38be71083bc9c5b))))) (q (q (q (q (w 0x216a718c46f0169 0x264a719c151029e 0xc143d44e358fa6 0x38e61c682789c6f) (w 0x38ee2a180e502cd 0x216a71ec0e30251 0x387a71fc14b028e 0x29f449f4e1f8362)) (q (w 0x2de61ab8b7894fb 0x344a083c6a1020d 0x4b2350c35305aa 0x1bec1914e4181c6) (w 0x390e03880ac8df7 0x9e264ec5651939 0x391603a82410bf6 0x1f12723c2c50e9d))) (q (q (w 0x197a724c1950336 0x1662725c34309e6 0x13c3454e4d87d6 0xeb41d58c849c9f) (w 0x37866f088249ca3 0x394e450834311e5 0x146e28d83431a0d 0x3c00580110ed1)) (q (w 0x395e71d87569cab 0x3966278847312fd 0x3c00580110ec9 0x39760ca88129cb7) (w 0x21c449088db13c1 0x1e9e10987a693c3 0xebe1d7827302cd 0x2992297c4890a5d)))) (q (q (q (w 0x3046974e5f8916 0x35ca697c4d909aa 0x75c6584e6184ca 0x399609d81789cc7) (w 0x292a733c4f312f5 0x253441288470276 0x8bc49d4e699196 0x24c4184e6b918e)) (q (w 0x6145704e6d9172 0x39c60cc87fc9cdf 0x39ce0c781990fc5 0x24ca72dc9231cb5) (w 0x140c4794e7587d6 0x140c4654e778fe2 0x1f7428187c29cf3 0x157c2b08e7708ea))) (q (q (w 0x200c281894c9cf7 0x39e673c87ec9cfb 0x23d273fc53d1049 0x2082740c8130a7a) (w 0x2532741c9470a7a 0x257c2af4e7f9cfe 0x319c6368afa92bf 0x3a1e0168ab89d0b)) (q (w 0x13a2744cbef164d 0x39bc6534e8b8b42 0x108428e4e6f9cf2 0x44c08a81b29d1b) (w 0x39a6734893e9d1f 0x3a4647884750fb5 0x3a4e466822f1281 0x25ea384c1c10e11)))))) (q (q (q (q (q (w 0x168a74acc671966 0x92c2f54e978b06 0x1ea40058ab29d33 0x3c0058d1c9d37) (w 0x29764bb8a5c9a3b 0x3a765bd85711a29 0xcd2566c1091599 0x13043a84e9f8222)) (q (w 0x44468984e3025a 0x24ec68f8c5e8983 0x20429d47519286 0x3a8624686aa8a77) (w 0x39524dec9bd0509 0x2a5c4484e559036 0x336a751c3db085e 0x25fc752ccd10a7a))) (q (q (w 0x13d44804ea792fa 0x11546d14ea98ffa 0x116a22ac6030c02 0x160c20f427784ee) (w 0x116e1d58d94883f 0x385211dc2ab0475 0x153c63246018626 0x21ee2a7887a98cb)) (q (w 0x2e5a51fc553147d 0x152c57b4b9785a2 0x2bde1718d8c8a97 0x391262ec00918b9) (w 0xc1c67a4d8d856a 0x2d062be8b4099eb 0x31d2655c1ab1955 0xb8c6b745518aa2)))) (q (q (q (w 0x17d62be85f498eb 0x386a621c1a91885 0x15f43c54d6f8a9e 0x12e0c2804a8f17) (w 0x319a0c2c1a91569 0x70468b45538aa6 0x15262a48bbc956b 0x36325dec56f0c49)) (q (w 0x15fc6554c67875a 0x2c260ca8b089957 0x1b5268bca771d45 0x11d4234454f8a9e) (w 0x12f41ed89f08dab 0x35ca4f8ccaf094a 0x994127426b84d6 0x122c16087c084cb))) (q (q (w 0x2dcc30d85ef0be2 0x1e0c318856719de 0x36364f187950cf2 0x33926caccf9107d) (w 0x18b4295852705c2 0x38566fd88d09b47 0x32ba70dc2751a05 0xb740d84e4581a2)) (q (w 0x3aae0f885c69d47 0x22ee45d84f31179 0x377a5ddc0051775 0x3ab633b86730a7a) (w 0x233445e8aff101d 0x245c27989069d5f 0x2cee1f18b3a9d63 0x205a759c5671281))))) (q (q (q (q (w 0x39f448b4eb5994e 0x3ae609a84ae9d6f 0xdc275dc49d0a4d 0x3afe1cf8ebd8276) (w 0x2122760c6e71351 0x399646688271cca 0x12746d18873164d 0x1b4c00181e09b47)) (q (w 0xe0d486c50f76 0xa4a761c07308b9 0x13cc6bf4487890e 0x2442762c6cb1a0e) (w 0x3b1e4a2890109e6 0x2bca45dc8bb1195 0x1fec570856701d6 0x13ac75a87e30ffe))) (q (q (w 0x187c556859895e7 0x138c273848907c6 0x3b2616e8d5a955b 0x3b2e08c80cd1301) (w 0x2ab2766c2391ae5 0x78c3724ecf8ace 0xa5c59f8cba9da3 0x2546d64cbb9ada)) (q (w 0x3b4e0d78d029b5b 0x308a76ac1131429 0x2e5c6154ed78226 0xb7c5788ed98ae2) (w 0xb740898ab295e3 0x29045588b749db7 0x37560388dd49563 0x210a558c1091561)))) (q (q (q (w 0x2fac4ad4edd831e 0x25f44c98b8f0fa6 0x3b860888a169dbf 0x387a767c1111d9d) (w 0x2322771c1b31a2a 0x18c4772c3bd072a 0x35c5864ee78caa 0x9146964ee9866e)) (q (w 0xe1416e81ae9a5b 0x4446e74eeb870e 0x14cc404852a9b9f 0x5440a787649ddb) (w 0x122429987029ddf 0x4a2381c5310a5a 0x742778c0df033a 0x3bce27584f309c6))) (q (q (w 0x1f9a77ac09311d5 0x23ba77bc0cd1b9e 0xa743724ef98126 0x44473787e29df7) (w 0x9245744e6f81d6 0x3ac57d87a09dfb 0x3b8677087e68f43 0xe2a77fc19d02c9)) (q (w 0xd8a780c24705ba 0x387c0dc81bd023a 0x63c4024ee19dc2 0x63c3a14f03832a) (w 0x5fc5ef8f029e0b 0x2f7e17583010606 0x20fa783c18f1069 0x29cc0944f09831e)))))))))) (q (q (q (q (w 0x5147824a73825a 0x51c7824f0b9e06 0xfc0564f0d8296 0x647274f0f833a) (w 0x44c6c14e4f836e 0x1d3c0758ab69e23 0x4a789cafb0fe6 0x63c4234f15829e)) (q (w 0x219e4338a4c9e2f 0xaec2448a6f0c39 0x1f8c0888ab309c6 0x25f43ca84eb0a06) (w 0x2ab2526c84513c6 0x1e5427585031aaa 0x28cc4f1897d1546 0x182c6d74d55908a))) (q (q (w 0x29341228d550bca 0x29362b9883f0cfa 0x35560d481ab0c3d 0xa8c43383390a75) (w 0x219e04a8d348a77 0xa5c0f182ad001d 0x1b0c3fb807d0536 0x2ba6d7c0eb0222)) (q (w 0x3b6c7704f19807a 0x91c0d8838a9db7 0x91c76c4f1b9e02 0x3b7a76cc2df0716) (w 0x2f8c32c834d0b5a 0x278c4b2863115a2 0x37fa78ec9770e22 0x2c2c4294dff869a)))) (q (q (q (w 0x2faa78fc1a70352 0xa845d34f218692 0x3b461588ed09e47 0x6cc0de81b11855) (w 0x19cc13087c09e4b 0xe5444a8be30cb2 0x1e7c38885350c62 0x25f422089770f56)) (q (w 0x78c1494f2792fe 0x13fc6e54f298562 0x3c7444a8be31ac6 0x3cae4bb8711072a) (w 0x2fac76f873118e5 0x225429a8be30542 0x1c44279897f12fa 0x31ce4cc875312ee))) (q (w 0x19d2796c4050b2d 0xef45f58655171e 0x1c441ca889517c6 0x3cbe27f89770f56) (w 0x3cc6034800d18ad 0x315a5e6cbcd1dd5 0x3c0478d8f33886a 0x1e03)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(32,954875282531164297),(33,11677712430),(37,2535548817783202240660741470543901),(54,386605299826214757733571640212996262854666),(66,127001244287006),(77,11678122127),(78,8929066404873044705419),(92,1049465169229701263),(112,64383048328715367900954771),(131,118477903405421912725274630),(155,123615100178952994481725446),(172,96768767647783),(192,86441664338046867269173273),(194,2028404386284037923462673126735878),(201,1441184319573041169),(209,80273610948643),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,155186539809360768382819225098628385595426),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,194621209362531),(232,1753174),(238,1094492920508293259),(239,10847144907794660253702),(240,10847144912192706764806),(246,1040455772226789511),(251,8523413684433464967302),(252,599232499111764944048062873734),(253,1035927981128999046),(257,113652309244507546731610184),(262,846853145309238579751365017670),(281,163425616307353245215308726278),(282,10994736874783114616842),(283,10994736881380184383498),(285,96218878451851),(289,436900844592824345),(294,837765199746654346),(295,1053937981860438154),(296,1053944578930204810),(299,16616688737389691836617105506075492358),(306,1053939631262097546),(308,4243233078744483151910),(309,1067478468093370536),(315,16108069005),(321,11142099159290017587238),(326,100067437764751),(330,792729752825061391),(357,11289668611578937106450),(358,11289920813158069854226),(359,11289920815357093109778),(365,15053101674829869383732),(370,837769598330101906),(371,1089973376620331187),(372,1089971177462849682),(373,1089973376486105234),(379,212523165492200682788326650029407069528578917757329434),(390,121508719665298),(391,136353804386393),(424,614054529363309102598229131288),(442,129207381745803),(460,11585118260682304167978),(471,544750745893543643508466991252),(489,14794739153262386675778),(498,3579060206902842753046),(502,13318999609771288756258),(504,12027664488512367419398),(505,12027736546106405347334),(506,70124486732194071539032209),(520,12322848430735546228806),(527,133606300901530),(529,127007083249801),(532,13355929156954645700650),(534,1486246156249423882),(546,921139219441970303187357696050),(554,8855504637145870639246),(557,102816485187731),(578,16107839632),(579,8633913992795529773222),(583,1522263958689046546),(584,1522279351851835410),(599,10551893412126692425745),(602,100062068129825),(604,10884029392041627942946),(607,134706416476340),(608,65289927187904618030137497),(612,1425454),(613,963853889651286094),(617,1378133375638200343),(643,2434136767347830231678982132613144),(652,136354006220952),(653,9150404814659709632569),(663,120959836307539),(667,123314123386407213708361757),(669,6751931695183339708433),(671,247617025508219547944967749660),(672,307039356319737415769300418588),(676,106394622413788640529014816),(677,12987052816778052313120),(678,96768768688143),(679,465561775529117575319551556915063255744546),(680,26296202859679909463449614),(681,355810211233259542),(683,109415904084787369702416482),(685,1058466872805515403),(692,194620672491619),(693,194621209395299),(694,16242262243),(696,15705358563),(697,16242229475),(698,136355885326525),(709,117570471193471488694116358),(728,1621353597059530792),(729,1621361843598065704),(730,684613670324084766),(737,1080992019110232231),(738,1117020816129196200),(739,9150666051479267508390),(741,432),(751,828762948562706567),(761,1080993118353318063),(762,32947139636544433371283490),(763,1639378441399271468),(766,1058458625931436205),(768,83568722632727),(769,131957302050988),(770,130307833176236),(771,131957301805228),(799,297140974714950986839901093940),(800,13724936101522781667380),(801,123323642009937538569273382),(802,23879015370781403396653070),(805,134706416484532),(806,136355885252788),(811,68723436568618),(828,3473502),(831,14351864145614343323654),(832,13651153631026661179442),(833,14499438098204019736582),(834,14647012050793696149510),(835,14315123789751604543522),(836,2312442300355490579888528234397714),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,3449143),(841,3481903),(842,436900847076114464),(843,3547451),(844,127008761258150),(846,3481873),(848,1094492919233421465),(850,3449113),(851,3514649),(852,3547417),(853,163425615864559321056148537350),(855,3318043),(856,3350811),(857,3416349),(858,3514653),(859,115462278439051),(860,3121439),(864,3514655),(865,423355959239426062),(866,14499591230488700059682),(867,423371354281426970),(868,14499591248083033849922),(869,963869287847886934),(870,3539038),(871,103366643761291),(872,3186983),(874,100948885029553636389298190),(876,3186987),(877,2150183021712667094620374800023562),(879,2213825487468602064910),(881,2482270),(882,96768768655499),(883,3547439),(886,10847144907794660253719),(887,3186995),(890,3350835),(891,3383607),(893,16624574905800796888285198),(896,3547447),(897,500174323094440531331448569878),(898,3383611),(899,3416379),(900,8929264565456276480169),(902,13208332681418425950255),(903,80273610948675),(909,3547457),(910,3187043),(911,1393961288191071254361907394508569213296459808),(912,3187015),(913,136355885252797),(914,3285329),(915,14942313105852063088706),(916,15052993570294320398402),(917,3318091),(920,3318099),(922,80273610948709),(924,3383631),(925,1693481561117065304),(926,3514703),(929,80273610948638),(931,3187027),(933,1035908187906162790),(935,423371354281492506),(936,111834567619477435633688626),(937,3514711),(939,1085492868750647441),(940,111838108835827811588161620),(941,1089951383434608754),(943,309520072249205632218914324512),(945,136355885252793),(946,131951194357894),(948,702641815480746012),(951,3383655),(952,837771247530205330),(953,3481959),(954,8633913992245169733770),(956,1040449725516931207),(959,3383659),(960,3416427),(961,3481963),(963,1085494518957662409),(964,1040450275608019079),(965,37480722140563735033741346),(966,10551929453568162258970),(967,3579064710499651502097),(968,65289669010057027776749704),(969,3416435),(970,3449203),(971,1089975025887764626),(972,1026942225639629000),(974,396364600662482975),(976,55313927587465191147913240),(977,129208119345182),(979,126455515504777),(980,1026919683100868776),(982,1121523315976298665),(983,1441184320109936669),(984,8929066404872709161106),(986,10551974489564368805902),(987,100616656593031),(988,563013732344250460),(989,282280554095039643588122443794),(990,16617155289764583561958767352223170594),(991,2809950),(992,2454431560583041301546289728946210),(996,972895730502123655),(1001,15089999657227509891106),(1011,684627416971264024),(1012,914334090999840907),(1017,53330340937759),(1028,1035943925054292115),(1045,8633918497494601515146),(1046,128104850071694),(1061,226503153811488),(1062,2170465435547780508135207559380998),(1064,819735405792378934),(1066,837749804301860922),(1067,1053958323832209555),(1069,80273610948686),(1071,14315123807345938333762),(1073,80273610948704),(1075,1085463728873414795),(1076,7822338331537795268742),(1078,11326598117525976858630),(1081,133605831188693),(1083,133605831123122),(1085,100949106358957323512569887),(1087,98967590600828),(1089,846779546028187787),(1091,94016633266226),(1092,1441249195926708280),(1093,170157800778040556971716553478144728039458),(1094,1058449279075721355),(1095,63475173277808086433841299),(1096,1089992070465749194),(1097,94909679945352030299062331),(1098,563001634427633696),(1100,12618523257621661278278),(1101,114852565094394337404878905),(1105,8412670172893012959369),(1117,1117010367815032890),(1149,133606032556210),(1175,9150675030637351862389),(1191,125359158403281),(1192,3383583),(1193,2629919),(1194,11843233051280771596310),(1195,1044962120432017583),(1196,1117019161626460249),(1197,51681073430560),(1198,157783945510944),(1199,871584749912845576394383261728),(1200,2941215),(1201,157783677075488),(1202,3449209),(1203,207261968826400),(1204,1094503917638443206),(1205,1026940026482163865),(1206,3383599),(1207,3088737),(1208,299616551934922587820161171488),(1209,1585320401054597151),(1210,2892063),(1211,3383390),(1212,571996609764109550677930729494),(1213,544999332895195192),(1214,436900847076180000),(1215,436900846807679008),(1216,6936818041062713122950),(1217,100617260548153),(1218,74962256293719262833090758),(1219,1026940026280878283),(1220,1094475876802961555),(1221,73450766883216111613165715),(1222,3547423),(1223,1058448728514674830),(1224,11142297321521979711530),(1225,123315045737123898500644930),(1226,103366643761179),(1227,1094478076094898346),(1228,3506270),(1229,232746933813729620145547165710),(1230,131951864815675),(1231,1058439924568932382),(1232,101167351095319),(1233,108205613165563492789141574),(1234,1040450275608043655),(1235,1040440377856114857),(1236,11142315338119512449038),(1237,91280762051611474205589518),(1238,1179681),(1239,1044962120431952007),(1240,1094477525801844870),(1241,3468343687822224572433),(1242,1396182408629731366),(1243,1441220604195176496),(1244,29319698112943136233275424),(1245,118211527385238),(1246,232747236229669978938445873166),(1247,8296213655892576140887563882840074),(1248,1630397080600928330),(1249,2629947),(1250,37782510797050629058805791),(1251,1044962122311065775),(1252,28411970586423007132172302),(1253,963850593868234838),(1254,55314591967526261657600136),(1255,3514721),(1256,2892097),(1257,3481935),(1258,10588867999156358742048),(1259,4612208486565724749856),(1260,1035946675981140168),(1261,2580767),(1262,86322065752122),(1263,80273610948732),(1264,72538648572195291275821096),(1265,3440734),(1266,133605160050886),(1267,2213825487468333629454),(1268,14094123101),(1269,11437373169657520209951),(1270,1445722008624758840),(1271,2629943),(1272,8929278091646307811466),(1273,1292563332980850710),(1274,1292563883072208918),(1275,3449175),(1276,2810143),(1277,3383639),(1278,2547999),(1279,3800452647788931833870),(1280,4888496507157277491996741264146464),(1281,1040432131183337622),(1282,1117010367546597430),(1283,16617114724944771795730637837180223498),(1284,3416445),(1285,136351656443961),(1286,16309330098),(1287,103366643826827),(1288,66527232204887),(1289,4612122919274195320861),(1290,118761685434515),(1291,824241204979908742),(1292,74962256293718159898493070),(1293,1094504467595583658),(1294,2892111),(1295,1094503917571162290),(1296,136904835039334),(1297,2744607),(1298,1085494517078286505),(1299,1040432130981970062),(1300,10469482555),(1301,563001633689305117),(1302,8486331036855090659496),(1303,28411823012470417455759374),(1304,1053905541636317214),(1305,1089999759597133854),(1306,1053905541636317280),(1307,544987235649716256),(1308,7563885732483294199948),(1309,15369650290),(1310,842269899086766219),(1311,23878056036510077672480790),(1312,842274297670213779),(1313,8929278094948869767372),(1314,72846304000435343800713352),(1315,129206173802669),(1316,819734303528853558),(1317,94905289007684416478355482),(1318,185597739678871730589459011024974875657302445541031966),(1319,13557252179),(1320,95),(1321,6494024117452704669832),(1322,3383667),(1323,136351858475181),(1324,1026938926702100680),(1325,3039543),(1326,544992735825428536),(1327,130307833036972),(1328,102816753819802),(1329,2213875032012842336282),(1330,2028448957264014187361744988487686),(1331,2028404384168011861222355525255174),(1332,12507189738243388162054),(1333,96768768655375),(1334,13872496542212319518776),(1335,136347294523422),(1336,11142315338119445266446),(1337,455612715245090992391564951686),(1338,828762947891413043),(1339,132506923581645),(1340,121510196510876),(1341,136349642858551),(1342,9150639005139001606187),(1343,1094477526137757862),(1344,132506923409578),(1345,125359158263965),(1346,129207784136843),(1347,129207784038539),(1348,20771215915288153484462606280588328994),(1349,120960373448851),(1350,103915594293390),(1351,11585073225236054728730),(1352,788222854663643278),(1353,13355960682153647882282),(1354,3948026603128125538351),(1355,1080993118353596618),(1356,66528306159694),(1357,7416487435123968778406),(1358,131951059410991),(1359,102816283836459),(1360,133605092835482),(1361,3449191),(1362,118211594215559),(1363,1026942225639637192),(1364,1080963428250878096),(1365,128657626120396),(1366,7505377983709173572520184189345890),(1367,136351858401432),(1368,69520134534379144507187334),(1369,8486326530506415587462),(1370,74962366987671961165291689),(1371,100615380738099),(1372,1094477526070509718),(1373,1094477526070542490),(1374,119311374540934),(1375,133605160050838),(1376,8412683683694915035271),(1377,152227352245898735853438927594917568786319055415146385637267595336),(1378,133605831123098),(1379,118211594494102),(1380,14094540954),(1381,1094498968359362743),(1382,828762948898070675),(1383,309513421755047010233657466894),(1384,4612231017210527285304),(1385,232749654376493142173167042574),(1386,1441220603993653277),(1387,4464634531777025081376),(1388,118761685434439),(1389,109412682498185),(1390,134702725243050),(1391,14765211731),(1392,86441664356061815668711446),(1393,515043509127709532471063355532),(1394,1099011914909311159),(1395,15906521293),(1396,129207784259723),(1397,14764630043),(1398,26296202859679909463449626),(1399,61057026490673648194666635),(1400,74962366969657562588463243),(1401,2194747647783684571283310387231292583988572693950753931288),(1402,1085494518957400233),(1403,1094503914618151059),(1404,1035925232752582790),(1405,423355959239458838),(1406,3407966),(1407,4612122919274195189789),(1408,238048294404128),(1409,9150404767373192331294),(1410,8560329705972183711912),(1411,65288746582760457151651976),(1412,4612122919274195386397),(1413,423370803921633306),(1414,8929061901822569136274),(1415,157783945576480),(1416,423369154989801494),(1417,118761685926023),(1418,73450729886136926427529384),(1419,950360688727310483),(1420,1040455771153162409),(1421,1121523315976364201),(1422,1121529913046130869),(1423,8966176093294126874824),(1424,1044962122311319752),(1425,1121529911972389045),(1426,129207381934285),(1427,1117026313418997970),(1428,8929070911221921120426),(1429,1121523315238314134),(1430,175934275977248),(1431,12618090908207934595091),(1432,1630361895557636173),(1433,11289920815357093109783),(1434,1967626492089843368627883596832785),(1435,1121521666105204940),(1436,75263159357832243644145800),(1437,118761684787223),(1438,1121524412602171542),(1439,792729753094414482),(1440,32947139672586426409041964),(1441,63140865388218089759925032312006836290),(1442,259998239548003133278107533346),(1443,71032730754029767500349595),(1444,4464548966684787441689),(1445,13556752411),(1446,14764564507),(1447,103366642786331),(1448,118211594018951),(1449,792729753094307879),(1450,62871706699349633019265160),(1451,1040450275608289415),(1452,1441205211099496473),(1453,117654254436385),(1454,73450914551760238665187532),(1455,8966203116541158547657),(1456,1121521666105114777),(1457,2908499),(1458,74962366992199753001500882),(1459,1094504467595583690),(1460,1441220604195176480),(1461,972895730301067417),(1462,1044962121573015718),(1463,133605428011155),(1464,1441220604195110944),(1465,522480785271013458),(1466,842273746773524627),(1467,134706416558269),(1468,65288746528717261354746001),(1469,8966176069101918019757),(1470,133605830877331),(1471,12617969311018801094687),(1472,1040432681274515591),(1473,1026935627563204762),(1474,1094478076094898330),(1475,1121529911972421813),(1476,133605830910099),(1477,53199119357155448965939336),(1478,13097638680886774136866),(1479,122408351372412926619615298),(1480,8670987639222433071242),(1481,117570471175457090184601610),(1482,247603725700719154157431570448),(1483,8966135536155247419546),(1484,1026931779137937562),(1485,13651153627726985224245),(1486,6937391252185562137352696987500616),(1487,14020088512500852293692),(1488,299616551934922590019721297952),(1489,13208413748962376736809),(1490,10551929453568162258958),(1491,52174511276858908223245567086349860904),(1492,1612398074985767010),(1493,1094503914618151051),(1494,133604220297363),(1495,1094493471136465043),(1496,968374537145409671),(1497,136354006221005),(1498,1085495067505197165),(1499,1117020815256895700),(1500,1094477525197996179),(1501,1338782651207984607975840436797446),(1502,1099011915513651410),(1503,11437526291494759424041),(1504,37783396492985339107278880),(1505,1072111691360620170398830813226),(1506,1117024664621359281),(1507,116009685147786),(1508,68613440138143526198296711),(1509,8892389100502855794830),(1510,6936818045462168944774),(1511,13557252189),(1512,136351656902713),(1513,1058448728716075162),(1514,1094503917571096746),(1515,842270998598623371),(1516,14020088505352482938909),(1517,100059182391311),(1518,8928908745346887942176),(1519,4908803691883431086592124913459233),(1520,123615100291544634567647238),(1521,1441220608355901472),(1522,14020966716625668972576),(1523,14315123789751940145186),(1524,1441184319908610073),(1525,14905419600110645796898),(1526,102816485294234),(1527,133605831155925),(1528,13651153631026661310546),(1529,411078048925814595148352666896638757109794),(1530,815237854619844742),(1531,792729752825897095),(1532,1058449279075868826),(1533,1094503917571219669),(1534,1085463729074946190),(1535,14765605011),(1536,1085494518957334697),(1537,1544801199621603384),(1538,73450582312183234219262006),(1539,1121529913046163637),(1540,1040428282691272873),(1541,103366643761299),(1542,28723388447),(1543,1085496717980573739),(1544,1121523865061097589),(1545,8523422700980447428758),(1546,103915862720668),(1547,103915862761628),(1548,98416425255046),(1549,8966135548799832473746),(1550,14020088509751536091181),(1551,1035946125889290383),(1552,1035946125889290374),(1553,1035946121862733958),(1554,133605831139506),(1555,133605831139509),(1556,8966135551548611543186),(1557,1117026313418735794),(1558,1040432681274695830),(1559,788210208669253766),(1560,131957301944492),(1561,1040450824424702118),(1562,8523422700980582056135),(1563,2089335797133173826439968242941962),(1564,13651113095330943262802),(1565,1878064824006098994),(1566,423364756406353958),(1567,11437499272096421175334),(1568,16616688732437931716369072554770653190),(1569,247607957310063223079140941863),(1570,128107534688406),(1571,1445686270402904102),(1572,8855495625550381531290),(1573,599232499111764944048062873743),(1574,127008760782983),(1575,1040450275608436886),(1576,118210788769881),(1577,1878064273109434418),(1578,1040455769877831815),(1579,73147908202978552159813771),(1580,1089992620221554834),(1581,1035927976296177703),(1582,1099011909875818634),(1583,13651113095330943262770),(1584,129207784546474),(1585,9664061455),(1586,12322888959833724805134),(1587,8892389092256384262289),(1588,73146875099735434166681735),(1589,85770296361021),(1590,102265051004955),(1591,131953878859803),(1592,106390084249006641569333277),(1593,1393961290517281101646495609427620859713175584),(1594,9003105611335123452051),(1595,134156727894231),(1596,100954161410856513853538318),(1597,1058470171407368347),(1598,102265051635847),(1599,563001634427650090),(1600,1089970077414260850),(1601,8412526042313250930856),(1602,98967590600734),(1603,85221816000646),(1604,846779546095444138),(1605,846779546095444141),(1606,842269899086971035),(1607,824256600088977543),(1608,1117026313418776754),(1609,1040455773099180166),(1610,1094503917571063974),(1611,1094503917638443174),(1612,102816753819818),(1613,101716571013289),(1614,127004733890631),(1615,6862977020473640075402),(1616,842269349196808334),(1617,833262149740863630),(1618,131951059804241),(1619,9150287705671201398812),(1620,9150634525731381903510),(1621,37783396502000237560561704),(1622,8966153565944704819334),(1623,128656954572938),(1624,13208386729564038815782),(1625,133049028091982),(1626,1089950282781990928),(1627,819711762869313590),(1628,8486321992267675230262),(1629,8966085990511495233675),(1630,127008760971369),(1631,1058470170803527855),(1632,111063292403859),(1633,7969961829223346929810),(1634,1040455770549117063),(1635,792729753027223687),(1636,56523923687580200839815198),(1637,788210208870621214),(1638,788223404620783751),(1639,96768768532615),(1640,79173159493713),(1641,1085466478122491934),(1642,1085496717980590253),(1643,120959836332171),(1644,129207381500043),(1645,702640713217220636),(1646,129758144512139),(1647,1053944579802652841),(1648,1085466478122246174),(1649,65289410570967669760229521),(1650,914332989407846546),(1651,170161290163813531935665755039884986646562),(1652,1040432681274704047),(1653,120960373448861),(1654,1117024664621359272),(1655,13355929156955920621615),(1656,1094503917571219657),(1657,126452159406151),(1658,103916131229846),(1659,213862125977699),(1660,56630687883294),(1661,1094475325906272403),(1662,4125806661722910743014263376384913609589063714),(1663,8707921672960638042284),(1664,6863017558368784269427),(1665,1080993118353195178),(1666,564555066033151200969620537478),(1667,1116991675178483832),(1668,1053967120931905690),(1669,1089988765688963158),(1670,1058449279075877039),(1671,792729752825946256),(1672,1058442681200779430),(1673,968375087236792473),(1674,9150679559526753444023),(1675,1090000317608280269),(1676,124806650757288),(1677,8412557571359201657000),(1678,1026919682631073959),(1679,133057014079605),(1680,819684821075894287),(1681,9150404784419448447030),(1682,1089995916138832007),(1683,133605160050823),(1684,1012654900665982928595003260938),(1685,120959836577949),(1686,102816284008587),(1687,3813555389741971526666017119122403945823158278),(1688,129206710657163),(1689,68915671624569631903293594),(1690,1085463728873414798),(1691,8670811983992216232071),(1692,842270998262898835),(1693,896317493198766215),(1694,1094477526137757831),(1695,68915671629080378624761991),(1696,2039838),(1697,6457018031068129869854),(1698,85222285762590),(1699,6494042126903478927390),(1700,8412710711340798935190),(1701,1044962121572728967),(1702,101167351849095),(1703,1103498469489172659),(1704,1666447868389384290),(1705,824254950485901447),(1706,203417369329699),(1707,1080993118353236138),(1708,14094123083),(1709,968375087236792467),(1710,1040432681274720431),(1711,10335526995),(1712,69823878640316744065187990),(1713,4612231017210527318076),(1714,563016481593065532),(1715,13651284232667075944498),(1716,11437499272096421175318),(1717,8375664084311025746090),(1718,133605092581515),(1719,86441406191725022686732313),(1720,846779546028318867),(1721,1026919682631098536),(1722,98967590600782),(1723,1035927975088218151),(1724,828762948898177171),(1725,8892357580805304287377),(1726,963870386016215063),(1727,98967590600800),(1728,1035926881885814886),(1729,1094500068206264470),(1730,133605092892873),(1731,11437373169657520111647),(1732,10588822941716789379103),(1733,6442721309),(1734,1393961290683576597796596625242778160240910370),(1735,2039904),(1736,11843201538727830872090),(1737,6442835983),(1738,126449676247070),(1739,8966176083945324929159),(1740,1441184869798633497),(1741,747804643539490373091471999016),(1742,68915671629080378624622727),(1743,747786514375139103323181146126),(1744,1099011913835569335),(1745,74962366951658557443334300),(1746,792729753027199111),(1747,413),(1748,129205234262155),(1749,133605428256915),(1750,1058442681200550027),(1751,2687532469668233766272639116126896133578678296),(1752,549957784193497929607120731413282958934050),(1753,2373289537630070031098943830769682),(1754,122406174417886809864421391),(1755,14020088509748381884461),(1756,1914089222441812010),(1757,20771215915288153484462596383238602758),(1758,1441218407722090521),(1759,950361788171845811),(1760,963870386016665623),(1761,68723436552224),(1762,1292559484488859662),(1763,129208052834443),(1764,9150679559526484951190),(1765,20771215915288153484462606280923930658),(1766,13651108587333000773682),(1767,6752197464743073595478),(1768,995348850271780896),(1769,828762948696719399),(1770,66497856761726133561598091),(1771,4243233078744483184682),(1772,59485386955573298366970991795922845730),(1773,103916131229862),(1774,2028404384168196360188290884845583),(1775,1089956879851757596),(1776,1116992773615460380),(1777,282270278373146871828672757766),(1778,1020159311048953521966351319072),(1779,124523971651311920491200544),(1780,6973711533059362496566),(1781,1121523314097201318),(1782,1116958680366063631),(1783,8412557571358597644445),(1784,842272098311438490),(1785,1116958681439920143),(1786,702587382473654287),(1787,68172875292687),(1788,34457485285851971472023562),(1789,1540282755446235158),(1790,51680335159311),(1791,1441218403963764753),(1792,85770296213565),(1793,108202661326189092844003375),(1794,117269494108169190139822114),(1795,1602473784304346536324238242103311),(1796,8670811983992618975386),(1797,8338820125312871612444),(1798,97313087782944),(1799,1103503417291497651),(1800,9187528012779088347305),(1801,788225053955334286),(1802,1540348726613663766),(1803,1085496717980688557),(1804,86441664446142054620454934),(1805,8855504637700055998634),(1806,8892357563211104788625),(1807,828762946549137542),(1808,16107405373),(1809,206716307021912),(1810,792372905794208177751364730894),(1811,968375087236587571),(1812,1360181098864492558),(1813,8966158054153451397289),(1814,846779545893945483),(1815,1441283832623333408),(1816,6493974569610130817105),(1817,102814740168782),(1818,2535548817784198423396314847182882),(1819,1103507265045233832),(1820,8707655931444491026493),(1821,7859033637662647066764),(1822,55617266144289887205113992),(1823,86322065752142),(1824,65288783476248604570755222),(1825,62870046285209169762017416),(1826,1053926985334677642),(1827,4243174508307478405146),(1828,85771571437601),(1829,13872496536165609562167),(1830,13208332681419566997542),(1831,16616688715104353277841031299877453839),(1832,851283145185796126),(1833,136351656296505),(1834,810742502202245148),(1835,4888625278310244445694417156841612),(1836,3579091736498683846688),(1837,131953476337832),(1838,85768417165345),(1839,156546505898354161178027518096747805097990),(1840,1026919682966642856),(1841,108203104088588605979025455),(1842,86445058993871123843907598),(1843,4464634536727109361720),(1844,94909827478753528008081455),(1845,1080992565912002603),(1846,102258474082319),(1847,389324238186601568387996183148891504058392),(1848,131951596675105),(1849,10201341985),(1850,1080990360245231687),(1851,1116976276981882958),(1852,9150422813660022513722),(1853,871584746666182590624483213344),(1854,1116976278793887833),(1855,1116978477548707933),(1856,85768417288270),(1857,131951865110621),(1858,56220806419595459647758358),(1859,8965959893569615552647),(1860,1117026313419038930),(1861,8523418197380820164758),(1862,1117012018827821193),(1863,1022435325195247754),(1864,1089950282312065105),(1865,1053944575707963435),(1866,4908642733986214944749938689695766),(1867,127008962789574),(1868,1058470170803527819),(1869,569521333595312034896233693334),(1870,614091710215439258525422248109),(1871,968375087236694169),(1872,19109417214561679305691327249642504198),(1873,842273747645841542),(1874,702640713217318993),(1875,5756032722676344356896),(1876,1080981568514433113),(1877,74962256293718160435437736),(1878,940907575624922861466907582524),(1879,6862891408644775559200),(1880,117656066662489),(1881,1053910490243981411),(1882,1116978479696125980),(1883,136349643407449),(1884,10552235711536962986001),(1885,133605428486346),(1886,11584825526706189361181),(1887,11585118260681968443421),(1888,15975362285431414972430),(1889,71334740861516989502693515),(1890,9150548929847785488473),(1891,136355549724761),(1892,968376736571383955),(1893,64684468167423723425685638),(1894,8412557569709665771688),(1895,7505377983709173572521833456820327),(1896,1085468127255666827),(1897,72544220164500477556375686),(1898,118761685704851),(1899,1035946124077326470),(1900,74962366969657562588635290),(1901,614087780653118682969928712326),(1902,16106922017),(1903,1393932703973728535025425972046429407810961440),(1904,9150553435094935224454),(1905,74962366776000577105117318),(1906,96722994631040267217993760),(1907,792354772017481872902189686816),(1908,8929174493463661822102),(1909,6936818045460759527558),(1910,8486326528306050130013),(1911,131953945960582),(1912,55616380669045303061651592),(1913,945838393240854617),(1914,1035883992542601231),(1915,55314075418151553732362264),(1916,131944549703695),(1917,96218408640561),(1918,129207784300683),(1919,56825306493165181198278796),(1920,599234011302075149810255741062),(1921,10469777441),(1922,657601420891791393),(1923,6510198817),(1924,126450683093025),(1925,6899780417384910430241),(1926,707150362641702945),(1927,62871558918227612193112204),(1928,8966144558747664728211),(1929,453115374297832969643344781338),(1930,9150427318911669158008),(1931,136347495702561),(1932,62870636635067122243977356),(1933,71031291808897980798419078),(1934,1393961290683495455776968236982361277304422432),(1935,102260889903130),(1936,122105972343534686463975458),(1937,427413596380028176164827685574127175172138),(1938,1117026308049682566),(1939,170161290366637627972219370781903897772064),(1940,1085468127255675049),(1941,1393961290683495455776968236883278237211574304),(1942,13208337187767570735142),(1943,170161290062386627730093958624646464290848),(1944,8929188004811494342795),(1945,73148683020272843489427595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561603,get4 s2561603 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561603 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cd66e38f1b1db5 0x21744818f1d120d 0x385626b8e1511fa 0x32cc46e88750e3d) (w 0x21d476f4f378c62 0x196430e840d11ba 0x278c3ca897f1e6e 0xa8414f879f1c46)) (q (w 0x1c441de834912b6 0x33cc26a4edf92ee 0x3b7c79dc9071e73 0xe1c1c5838d0576) (w 0x3cf64cc875300d2 0x1c3c3ad8f1d13bd 0x215c79e874b0346 0x14ac2968e230912))) (q (q (w 0x25f44bb85330f3e 0x383414b4f3d8086 0x315c03180691c1b 0x16ac5da4f3f801a) (w 0x2a7a5dac6590ce6 0x24f43ad85d705ba 0xa745da86310cd2 0x11bc3cf87ab0f02)) (q (w 0x25fc4bb8afd12b6 0x19f4296842712fa 0x2a7e6e88bcd071a 0x159c29987810aad) (w 0x25044be8afd05ba 0x2a7c4ef89391296 0x3cf45e6838d1e7e 0x3bac79883868aaf)))) (q (q (q (w 0x3cc60068f32953f 0x68c3878f1d0eb5 0x1d7a799c7350e96 0x2ed2776c6311dda) (w 0xa7414f82a11e6e 0x256c237879f0f56 0x3bb4492897f12ee 0x3ce2776c0431e66)) (q (w 0x14cc3a9852b0912 0x3bb4483897d1332 0x3c0454f838d1e62 0x25022abc67d0aae) (w 0x3b7c49c894b1b9a 0xe1c1c5838d0576 0x14ac296848900d2 0x25f44f185330f2a))) (q (q (w 0x37362ab8edb0086 0x383276fc6310ebd 0x127c770824500c6 0x25f4299852b0a5a) (w 0x155c6e68bcd071a 0x256a2abc5571e6a 0x2f8c1c686751b96 0x217446888f91a16)) (q (w 0x13fc2798eb1153e 0x21764bb87ab0e22 0x2f7447cc2b71e31 0x39f26e6cc810fb6) (w 0x1a044978cb511f2 0x11bc29d8dcd0c3a 0x12242998695149a 0xaec16885310a5a))))) (q (q (q (q (w 0x8fc034805b00c2 0x1e5433e8387070a 0x14ee2ab885d13c6 0x237443a871f11e1) (w 0x1a41c582bb0c3a 0x15f4295852d0912 0x1eac33a86730a66 0x1c7e4bb89e30f2a)) (q (w 0x252c4a08ecf1cf9 0x195438f88f99272 0x256c1de829f0542 0x217476d853b071a) (w 0x278c3888aa30f2a 0x155c275804312ee 0x14cc56f8b728a77 0x342c47f8d630ace))) (q (q (w 0x195675888fd1206 0x14cc34a8d631d21 0x219c70680630a5a 0x1e54556471f848a) (w 0x278c6d785671546 0x24e44a5894105a2 0x91438f88490716 0xe3432a8ed51dc2)) (q (w 0x13ac33e853b179a 0x14ee2ab850309e6 0x10c42e8dc71db5 0x2ba22abc5570a76) (w 0x14ec2ab8f1b048e 0x1064200453b8ae6 0x385407581f88aaf 0x1e7c71189990ea6)))) (q (q (q (w 0x1956244804312ee 0x25ec74a866d1091 0x1c444be834f1b7a 0x1f94795471f92ee) (w 0x200c3fc87ff0fde 0x3ac088871f0fda 0x7e44bb879f1c46 0x14ec021800d0caa)) (q (w 0x1a040d48f1c83f3 0x3a4c6eb89408cab 0x2f8c6e5471f8caa 0x21ac461893916e2) (w 0x252c43a8c728fcb 0x10143f2871f1192 0x25f40e884d50786 0x26643a9871112fe))) (q (q (w 0x1e7c71189e30f2a 0x3ccc4ef471f92ee 0x7e438f849f0ff3 0x14ac2968489084e) (w 0x14ec021897d0a66 0xfac32a88f083f3 0x33cc1e184050fca 0x388c295848909aa)) (q (w 0x1e7c3a987950a66 0x278c4be897f0e22 0x10c0e889771332 0x127c21a87f88cab) (w 0x19546e8852b0a5a 0x7e629d804303f2 0x230c4648c391189 0x19567738675072a)))))) (q (q (q (q (q (w 0x2dcc27386511751 0x250440185670222 0x14cc32a89391296 0x13ac298852d0912) (w 0x2a8c4bb87ab0e22 0x231238fc9e30f2a 0xf242bc85671e56 0x1fe634086190352)) (q (w 0x249446e88751e5d 0x15e43f2485d9192 0x217430c87f90792 0x1c4427f8ee70caa) (w 0x278c3ca89770f56 0x3a4c54989408cab 0x39e23fcc9391296 0x14cc0888d63072a))) (q (q (w 0x1954244852b1de6 0x1c7c21387f910ba 0x7442818afd0f02 0x10d43f347f989e6) (w 0x140c77985310222 0x13ac27981d11daa 0x1c4477386708fcf 0x3c3c66846718f56)) (q (w 0x1a5423786711006 0x17b4299854707c2 0x14b4543805b0b0a 0x140c5c885eb0bc6) (w 0x1d6a338c97714ee 0x1cd40d1870f1e56 0x1cd63a5885513be 0x124c39a84350ce1)))) (q (q (q (w 0x74476a87f90fce 0x15cc0fc84eb09e6 0x7e633e853b0086 0x1f4c3478db712b5) (w 0x2dcc0d583c91326 0x388c295840d0912 0x14cc1a4834d0cb2 0x25fc568879f0f56)) (q (w 0x19c6318897712fa 0x6dc0e68f2d171d 0x175c112822b0526 0xd343348653084e) (w 0x2f8c1de8bb50a5a 0x2a8c3c0853308de 0xa74388879f0f56 0x278c57e897d12fe))) (q (q (w 0x24f41ca889512ee 0x24d449288dd10ea 0x1e2a39ac6711192 0xd9c11583bd069a) (w 0x187c2ed85d30c6a 0x14b4244842716e6 0x1e0429984410a56 0x25fc2b387110f2a)) (q (w 0x25dc4f18afd12fa 0x21f44a588cd1282 0x3bc21b3c7351272 0x3a44068849b1146) (w 0x1ffc19c84350eb6 0x36f41de852b0a5a 0x2bfc38885331046 0x249c4bb897d12fe))))) (q (q (q (q (w 0x29dc33888c9072a 0x3cea24dc3670ae6 0x122421a89df093e 0x1d4c299852b0a5a) (w 0xd9c24d899912fa 0x126e06b8b1686cf 0x19f429d836703f1 0x1f3404186d486cf)) (q (w 0xa7444a88311172 0x18c0348d35052e 0x3bf438f4671884e 0x1cf428186710ae6) (w 0x13ac76a8ee11332 0x7e41b384f303a2 0x23e229dc67d0a76 0x278c29d8aa30f2a))) (q (q (w 0x74476a8ee11dfa 0x7e41b384eb09e6 0x19445b941f98ae6 0x1ffc3fd8af30ace) (w 0x26643608e7912b2 0xd9e28189e31546 0x1f9229dcaf11dc5 0x1c7e1e181d107d6)) (q (w 0x33cc42c8c731171 0x1354202871f0786 0x1c443cf87531c46 0x25dc4cc897d12fe) (w 0x1cd602181d109e6 0x19c60e8867119e5 0x19c40d981b11b91 0x1d4c26b84d501d6)))) (q (q (q (w 0x14ec0e889990e7a 0x74427987350cfa 0x1224251849d0a76 0x7e4308852b0a5a) (w 0x128c2ba8da08ce3 0x14ee16f853b070a 0x39bc2b88543164d 0x74424e84e30fce)) (q (w 0x13ac27985030d82 0x7e429d897d1332 0x10920fcc6710a66 0x358a020c5bf0082) (w 0x1d6c4ef83a90a7a 0x5340a781510ed2 0x3a4c57f881e8a77 0x3abc51486c7045e))) (q (q (w 0x10c4338ea68aeb 0x4d4032814b0aea 0x1d2c0d18f268b7f 0x21543ad89df0e1e) (w 0x39943188bb48347 0x95414b87bb00fa 0xbbc14e8207044a 0x1d3c4ad86c7077a)) (q (w 0x1b042378e231452 0x25fc388879f0f56 0x10c4bb89991d5e 0x68c05b81470aea) (w 0x14ec09a83130b7e 0x3a4c51486c68aeb 0x130232ac655119a 0x2cfc0d0829d165a))))))) (q (q (q (q (q (q (w 0xd9c32a804310ce 0x1e843888ef30912 0x140c275813512ee 0x52c03284f303a2) (w 0x13ac27981d11daa 0xe5419c87f286cf 0x21544ef87430666 0xd9c77b81b1035a)) (q (w 0x13cc28181d11daa 0x19f429d857509d6 0x13cc76f436783f2 0x277c4e583a90a7a) (w 0x53c3b48ee10eb6 0x15cc0fc8a85029a 0x9543dd44c186ce 0x21246da8e648a77))) (q (q (w 0x1bac75682a911c2 0xd3436281b70bea 0xef4050825505de 0x3a94363895b0e9e) (w 0x1b042208e231452 0x3abc388879f0f56 0x25dc4cc897d12fe 0x2dc0a385c91e3e)) (q (w 0x15cc54281350346 0x3bcc0d78c7a8347 0x140c0e88ef71daa 0x2a140d184eb09e6) (w 0x15cc0fc83670982 0xd9e2448aaa8347 0x130606980d50c59 0x3c4a2bac1511dc5)))) (q (q (q (w 0x21543a189df072a 0x4d40e884f30b7e 0x7e42b884c10aea 0x368a2dfc67d0346) (w 0x15d42df8ee10296 0x68c0fc85710982 0x70464c8b148aeb 0x5245078a470762)) (q (w 0xb7c771806700ca 0x19564c1897a8b7f 0x19c02f80651795 0x396438f88988ce3) (w 0x14cc7408e230a4e 0x25f44b289f70e36 0x74427989e30d9a 0x1bae26189d88d8b))) (q (q (w 0x1274293854707ae 0x52c2f385f90d8a 0x10c792806700ca 0x15d433e81f90b7e) (w 0x18bc32a45bf8346 0x33406a86291de6 0x68c0fc85bf01a6 0x1956237860e8b7f)) (q (w 0x171415685fb12e2 0x1d8c0f183d71a32 0x3bcc31783390616 0x13043148331066e) (w 0x3c9406980cd01aa 0x68c2ba85bf0ce2 0x2d6a0d1c67d03f2 0x29bc5b941f989e6))))) (q (q (q (q (w 0x3c0c0a48f0a8aeb 0x25ac2188b988b7f 0x8fc69946718a1e 0xb443388b791d36) (w 0x2122338c1111566 0x33ac1c685331ac6 0x19c442284a5153e 0x1c471d818f107a)) (q (w 0x5fc73989ad1e0a 0x44455946719e06 0xee4309865c8d8b 0x640ec82870b32) (w 0x33e426c84d51a5e 0x20a4419804909e6 0x1b140e84613831e 0x27dc55186e70c26))) (q (q (w 0x25dc4f186cd0f3e 0x19c45ef818f108a 0x4744d683131e0a 0x68c0218f091ce6) (w 0x19c65588e728c27 0x17b45a0825319fd 0x19cc42085350a72 0xe542d68d8d1ac6)) (q (w 0x20cc53788490cb2 0x25dc3d5879f1052 0x10e27988310086 0x21140218c2303a1) (w 0x184c0848671031e 0x68c7848e730ae6 0x10d42b88b268087 0x1efc26a46138a62)))) (q (q (q (w 0x744279818f19f2 0x38ec3098489093a 0x26b4739817f00e2 0x223a309cf091e06) (w 0x3c1425182e10212 0x3c0c73980430c26 0x68c7818f0d0346 0x211451985748087)) (q (w 0xb7406c8489031e 0x37c0848f091e36 0x15d67818e731e0a 0x35ea309c18f1079) (w 0x294c71d80b1007e 0xacc4338071012a 0x19c476c85748ce3 0x39cc4d68f030c26))) (q (q (w 0x19f40d1817f0086 0x19cc12d8ce68aeb 0x31fc1a4848b1ac6 0x399c32c861d072a) (w 0x20a44198a6f1092 0x1e544bb87ab0f3e 0x30840e8448b93c6 0x42406c82bb0916)) (q (w 0x63c418884501be 0x184c0bf86711e0a 0x10c73989ad1e06 0x68c78485750cfa) (w 0x74467c84d48917 0x27dc2458489093e 0x19c4782818f13c6 0x3c0c784861302fe)))))) (q (q (q (q (q (w 0x19f40218e73135a 0x3b540fc448b8346 0x19c4782848b09d6 0x39cc4d68f030c26) (w 0x68c021867d02fe 0x128c17080d883f3 0x3c1408480df03f2 0x10c0bf867d0ce2)) (q (w 0x184c78189ad1ce6 0x68c7818f0d0346 0x7e62468e5e8347 0x1c2c1de8ab706e1) (w 0x345469e448b8e32 0xa6c10b8ecc8aeb 0x54462b46c58532 0x10c429346cd801a))) (q (q (w 0xf6c22788908e3f 0x10c40a8852c8e6b 0x1d8e74b89848e97 0x2aaa3d0c49f1515) (w 0x10d4293471f8e3e 0x2c6438447bf9556 0x18063008dc08e13 0x1f961ed84991555)) (q (w 0x171a3f3c1bb1da5 0x275a2e3c1ad0372 0x1f9a3fcc3a90c62 0x30d44f247e78366) (w 0x217606580e68ff7 0x223e018802d09cd 0x239244ac0830fbd 0x63c48748999e0e)))) (q (q (q (w 0x61c3f048a39082 0x3664078895491f3 0x282444d48fd94a2 0x294457e897d0fe6) (w 0x75c37182889137 0x275425746e394a2 0xc8247fca5108ea 0x1dc24aac34503a6)) (q (w 0x60c47c4771819e 0x25661fc8ac091f3 0x25de7818d8b102d 0x4aa4c1c2b30531) (w 0x1a1a4c2c0df0216 0x4543e449cb8692 0x275604a8f048f93 0x23e43f181911009))) (q (q (w 0x23e670088f48323 0x1ea2519c0930dc5 0x2cd2526c2d90472 0xe12549ca5108ea) (w 0x2fda526c387149a 0x1d41274aad83e6 0x5140d74ab180e2 0x2b064cb8b8500ca)) (q (w 0x37aa56fc3fd135d 0x7cc2d44ae983ce 0x6345494af187fa 0x2bce12281ae9527) (w 0xef414e838d1911 0x12f625e86ea962b 0x22ba375c18b095d 0x210a58bc93303ae))))) (q (q (q (q (w 0x28ce49988af1466 0x386258cc2491d1d 0xf024faca5113ea 0x6544884b15962a) (w 0x3c5c48a4b2d9042 0x12d625a88a4966b 0x2d6e5c28065132d 0x2e825d4ccb311e5)) (q (w 0x44c0d74ba194a2 0x298a5dac3371762 0x30b419b83390576 0x29440bb4a6383e2) (w 0x5ee528817a82ef 0x158a26aca5109a9 0x29442af456394a2 0x5e652881788abf))) (q (q (w 0x15820beca5102f9 0x29442ae456194a2 0x136652884d88abb 0x135a26dca5109b5) (w 0x294423444d794a2 0x11ae528846a88d3 0x11b2233ca5108cd 0x29444e4446d94a2)) (q (w 0x1b0e52886c29393 0x28aa517ca51145d 0x29445694a2b94a2 0x25f6528897c95a7) (w 0x2b42567ca51159d 0x29445704ad194a2 0x2c465288b1095c3 0x278a4bdca5112f5)))) (q (q (q (w 0x294457e49e394a2 0x2666528899895fb 0x2c2a33cca510cf1 0x29441064b0b94a2) (w 0x2bee5288afa841b 0x2d22208ca510821 0x29445ce4b4994a2 0x2f2e5288c78973b)) (q (w 0x284a4bfca5112fd 0x29441344a1394a2 0x2dce5288b7284d3 0x90a4b8ca5112e1) (w 0x294434a424394a2 0x60652881808d2b 0x1d3a3dcca510f71 0x294451b474f94a2))) (q (q (w 0x2a565288a94946f 0x30f24adca5112b5 0x29445814bdf94a2 0x27fe52889fe9607) (w 0x37f2584ca511611 0x29443634bf794a2 0x308e5288dfa8d8f 0x39ea4d9ca511365)) (q (w 0x29444af4c3594a2 0x30f65288e4692bf 0x266a4deca511379 0x294436a499b94a2) (w 0x315e5288c708dab 0x3a1252eca5114b9 0x294457f4c7194a2 0x31ce5288ede95ff)))))))) (q (q (q (q (q (q (q (w 0x68a021ca510085 0x29443af41a394a2 0x31e65288e188ebf 0xa6a381ca510e05) (w 0xb7419581b1005a 0x31ee0168d5294a3 0x20ba63fc75309b1 0x34ea300cd7d0c02)) (q (w 0x42c5d74cb3806e 0x32d64fc84da975f 0x7ea67cc3eb09b5 0x2e414b4d0b805e) (w 0x20c0bd40b98526 0x2cee59d846a9a5f 0x59a69dc9750ac1 0x14043944d5380e2))) (q (q (w 0x8f42b6450189fa 0xaac55682931926 0x64c4a981789ac7 0x24c23541938276) (w 0x362e2ff8ec29af7 0xcc42718305097d 0x36362258482860b 0x1a326d1c13b02f1)) (q (w 0x63c4224daf81da 0x37066e2817a9b6f 0x299625580c514c9 0x14c00f820104ad) (w 0x5e41438285017a 0xbd44c686e702f6 0x7c029868c84af 0x5e41438285017a)))) (q (q (q (w 0x24c4a8896d18f2 0x16e41ab83f485eb 0x28742b043f583d6 0x244048c2092db) (w 0xf0412b83be9013 0x2ec0bb42578e36 0x389205dc0ed023e 0x199a50ec71b0dce)) (q (w 0x170c19a4305860a 0xd6c2738305082e 0xe3c1dd44178a22 0x8b434581b70676) (w 0xa140e781d5044e 0x170e38d86e7050e 0x13cc4cc89cf0ab9 0x372e4a781329b8b))) (q (q (w 0x3736095894f0169 0x5f46e8c98d0b95 0x36de6db89129baf 0x2d26f5ca0915f9) (w 0x1dc6fdc167024e 0x380621080469bfb 0x832706c29d12b5 0x7fc3e94e15880a)) (q (w 0x34e270cc3c1077a 0xdfc4f84d3985ba 0x53c7224e2585ba 0x263c7128c7a9c8b) (w 0x7bc16e81ac98f7 0x16a2712c3350662 0xd4c1984e4783e2 0x397e2b3893e9cb3))))) (q (q (q (q (w 0x399639f898d02f1 0x3416007800b1a09 0x399e1af835d1ae5 0x17da737c2c5118d) (w 0x96c1b94e7b8f0a 0x61c6b7425b84c6 0x3996732846884c7 0x2272425cda71095)) (q (w 0x367e6cf88c313fe 0x322a742c9db06e5 0x14cc2b04e95855a 0x23f60c388fc9d2f) (w 0x2c5274dc9ef1b0d 0x104c2d14ea7848e 0x3cc26b44139642 0x8f47094ead89f2))) (q (q (w 0x384e3a984da847b 0x5f261dcc3b15f9 0xb646924eaf8126 0x2c042e54d259a6e) (w 0x25c01c80b29603 0xec08689cc9d87 0x27364a981768077 0x11fe03b847f0169)) (q (w 0x2982766c0df02cd 0x24c0bc4ecf829a 0x3b663c186789da7 0x342e14b8d0b0525) (w 0x1a22174c0d705d1 0x82c5a24edb817e 0x3b7e39e8998968b 0x50a770c3431601)))) (q (q (q (w 0x37440bc4ee38186 0x3bb62178d2a9dcf 0x3bde1d683ab1905 0x1ef2780cdeb0ced) (w 0x25f431b85f10bde 0x1eac33a86770d2a 0x8ac53347bd9b4e 0x5e41b9804f0032)) (q (w 0x1c1c4cc86c115f6 0x13c43944f0795fa 0x14f434a4f0b89da 0x31fe63f89989e1b) (w 0xbec5334f0f87d6 0x47c104801704ba 0x5ec09083c10176 0x2ee1ca8f00802f))) (q (q (w 0x272a090c6310f71 0xefc1de82a5054e 0x11dc23c885e8413 0x1ee62448c3885f7) (w 0x30e62938ce50a55 0x1d92672c1830f5d 0xc1c1984f0182a2 0x78c4918d1b1cb6)) (q (w 0x5e403e8a8c9e27 0xce456a871112a2 0xdec42181830662 0xeb44108947026a) (w 0x27a43de437b9e26 0x186c24486391222 0xce419882bb0c3e 0x1c6c2ca83bd0416)))))) (q (q (q (q (q (w 0x172c5158aa30f2a 0x236c49d856713c6 0x24cc0e6892110e2 0x250c410838d128e) (w 0x2aec2b985e5165a 0x9d413383ad06f6 0x2f321bdc1f11e26 0x7bc777837b03de)) (q (w 0x396a3dec33506f7 0xc1c1498c9b04da 0x1ef4122837b151b 0x1c0a88bcc9e27) (w 0x26542574f139e26 0xa741e0871112a2 0x23bc19c8293151a 0x25c3ec88430316))) (q (q (w 0x1ef4168837b0d8a 0x3c4c16e87651246 0x24cc3ca8750932b 0x91c2b68c4d13c6) (w 0xaec49186c5132a 0x3c4c16e876505a2 0xdec55c89450f7a 0x1f6475c88428ea3)) (q (w 0xa441c68097070e 0x23bc425829d077a 0x172c38d89990d82 0x26560c388428523) (w 0xd6c3fe83390522 0x1d441ac8e5b0472 0xb743b282d10f7a 0x396a148c37b1e26)))) (q (q (q (w 0xcda3a8c35306ae 0xef2148c37b0522 0x1b043888017802e 0x369c57d804d0d4e) (w 0x210c0c386c31332 0xdee490887111b6 0x914651805f0715 0x5ec1c68b0e8d4f)) (q (w 0x333c03e8bb51d96 0x3ac49186c51936 0x85c42181870672 0xca419386a70ffa) (w 0x1a9e3a88e5b0522 0xdea3dec2451931 0x32645da890109f2 0x3ac4a286a70f7a))) (q (q (w 0xa4419383290672 0x396a1bdc7510ffa 0xdee1bd835506b2 0xe0a27cc9cd0779) (w 0xc9c1bd8239151a 0xcbc1bdc2910652 0x1a9c0f78f008d4f 0x1a9e1488d390716)) (q (w 0xcac14d805f14a1 0x1ef60c789108ea3 0x7c45e385711595 0x2736122824714fe) (w 0x34f44e68d390ec9 0x2082528c37b0522 0xa2c7548ef715fe 0xcbc1c5810903c6))))) (q (q (q (q (w 0x248c60c87651302 0x3a82145c37b0522 0x43475484d715fe 0x4d4026828b002a) (w 0x24440c78afb0d86 0x21c446d84cd128e 0x1d4c14880eb06ca 0xa2e52889431332)) (q (w 0x260608981150ec9 0xa444c0828b1201 0xe344e4428b9086 0x1f414e8bcd031e) (w 0xa6c14987511222 0xdec14880eb065e 0x210c1458245000e 0xa2c12286a686f7))) (q (q (w 0xa2e1bd82910656 0x176a148c1831455 0xd0c465437b9db2 0x1d460c188248d4f) (w 0x22c44228db71749 0x294622385f49457 0x186a302c2750c09 0xb145854a8d8c62)) (q (w 0x2c2e4ed8ebe9597 0x2da2587c2b11811 0x12424f7cd6913de 0x328e26c84db0952) (w 0xcfc1c88c4102f1 0x256c4c680fd0676 0x3a862e586c31096 0x2e4c1b8838f0d0d)))) (q (q (q (w 0x162c7024eb982ea 0x61475c8afb1622 0x2942702c5cb0d2e 0x23c7024eb984c2) (w 0x3a841c8833f0112 0x369c38883bf0782 0x2d562258b549c0b 0x340a78857195d)) (q (w 0x3a862928b1290af 0x263a671c19d19c5 0x3b2e1238297041e 0x2a9a6e7c10d1b9d) (w 0x2a9e094812d0842 0x2a609780a90259 0x5da097c14502c9 0x24c2364ed992ea))) (q (q (w 0x2d2e2138b4a9e03 0x3c4e1a982d10661 0x32d60808cb51749 0x29e62968a790a61) (w 0x2f3478bc38d12b5 0x17c01686e5053a 0x3c661958095135a 0xa4c78ec2ad0f51)) (q (w 0x20e278fc2d11e52 0x3c9e73987f5030e 0x239251aca351219 0x3cb641c8f2b8aa6) (w 0x135a27ac4f50f85 0x278c4fb897d1abe 0x154c09a84cb0f87 0x744739884315f6))))))) (q (q (q (q (q (q (w 0x45408680eb0cf6 0x3ac7964f2f9d46 0x4343fa8839030e 0x13220c3cf2f1d46) (w 0xcac16f818718f6 0x3a8c08a83271a9a 0x31ee1228f1e830f 0x353659b8b610231)) (q (w 0x1ada751cea91221 0x1c0a88a9f09ba 0x20d447c89c8953f 0x3cbe11f86ce9e5b) (w 0x179a798ce21077d 0x154c47744338866 0x3cd638d83be9e67 0x288e63c8a231e01))) (q (q (w 0x12fc6a783db0f7d 0xb7c707818705a2 0x26b40a48d52897f 0xa6a6a7c17f12ee) (w 0x61c19582451e32 0x160c7088d329aa7 0x1b342a184dd0cce 0x18c29685450d6e)) (q (w 0x67c57144dd80be 0x1b341ea84530222 0x30540df852d14f2 0xb7c25f84dd182e) (w 0x26c02c8063064e 0x61c02f83871aa6 0x242c3cc806a80b3 0x25dc7398d4f02c6)))) (q (q (q (w 0x137679988428137 0x39c0a883870136 0x3ac088850d0a12 0x184e309890a8137) (w 0x14ac35b879909ba 0x144c28a84a502a2 0x1c075809b0232 0x86c055409b8992)) (q (w 0x52469980710442 0x160c0bf8977135a 0x2bc54e895a8233 0x2e6402e84310906) (w 0x34cc2e082210436 0xe3408c85830992 0x32944884483870e 0x3cd439f846909bb))) (q (q (w 0x1e6654e8c631e5a 0x67a20ec41d1b19 0x107405880af0246 0x9cc03584270f32) (w 0xe342418c17182a 0x132433d80eb070e 0x61c02c81191aa6 0x199a08cc18702a2)) (q (w 0xb7c02c81190136 0x61c19382d105ba 0x16625f8d530cf6 0x26b204dca9f0ccd) (w 0x2ba055c17f0156 0x1a402d80611706 0x318c6e088428233 0x86c0558119153a))))) (q (q (q (q (w 0x160c3d485c10442 0x8fc02d80690136 0x894030837906fe 0x354c26484bf00b2) (w 0xc9c07582d105be 0x179202cc67b030e 0x368c424405b848e 0x38aa04dc8cd104e)) (q (w 0x29846b9411986b2 0x313464f41238422 0x61e0f88c93000e 0x121a110c0d3035d) (w 0x2b82139cc8303c6 0x26843a743279616 0x16419a441d95f6 0x15d47198b9680b3))) (q (q (w 0x1c0a241c2df1856 0x3ac70f8e5d00d2 0x3c4c1838acd0756 0x23cc47288e309e6) (w 0x38cc5c28abb0cf6 0x34641ab8ab4890f 0x2aec5c28267090e 0x23940d18e330ade)) (q (w 0x121e33d848311e6 0x7d440983ad1d39 0xd4c19b8b091a32 0x1edc69e810d0672) (w 0x23d416f8483090e 0x23cc47288e309e6 0xeb456044838cf6 0xd5c5848d191026)))) (q (q (q (w 0x122426a44878672 0x269c4fd8da107c6 0x2b5c6ba87110c5e 0xe341d683ab1b7a) (w 0x66416f81a31582 0x1fc41a78b091026 0x239447184f30906 0x12fe47a867b11e6)) (q (w 0x53455d85e10e05 0x3ac01a85a70ae2 0x6640f4821f1572 0x3b3c1b145c19a7a) (w 0x12fc69e85750b82 0x1fc41a78b091026 0x239447184f30906 0x120e33d88f311ea))) (q (q (w 0x45419b849d1549 0x33aa25fc48305be 0xe345a48533093a 0xd3c58488131582) (w 0x168462845c18a06 0x4446158337090e 0x17043f886a11a26 0x23cc24184bf0346)) (q (w 0x19ec16f88e511ea 0xdc01a8ab88907 0x12fe0178e86890f 0x23ea241c48311dd) (w 0x2aec13381231a32 0x2e14183821105be 0x48e16f8331066e 0x215a1bec37d1919)))))) (q (q (q (q (q (w 0x13cc2af45c184f6 0x16602c832e8e07 0x4340f483570659 0xf8459b87c88f33) (w 0x7a41ac805890af 0x9ae2c2826a83d3 0x309424e8e8b0ae1 0x26860c7891691f7)) (q (w 0x3b5a4d3c00d18b9 0xadc1fa4a9f8012 0x1cd622b873487eb 0x39124acc3d512b1) (w 0x63447f4acd801a 0x12f61eb84bc91ff 0x64a36dc1a70db5 0x15ec5a241938306))) (q (q (w 0x1061eb804095c7 0x37f2532c3c714c9 0xf1c0fc4b0b833a 0x19c60ce867083f3) (w 0xa5a5a2c1a51c31 0x193c0d14b49848e 0x25661ec89588347 0x32ea021c64f0085)) (q (w 0x12040204b83801a 0x120608988088083 0x105a338c14b0ce1 0x25740bc44178222) (w 0x25762888d269013 0x32d260ac0930991 0x2e82628c3eb0106 0xd0c4174c5d89e6)))) (q (q (q (w 0x32ee14f8ae2994b 0xef44e8c9d10e05 0x40467c4d139072 0x13400d8de299f3) (w 0x1e346c389eb0742 0x263438083bd174a 0x2fdc6c34d4f8e36 0x29ae14e8a6a9aa7)) (q (w 0x30726c6c0f7059d 0x18bc4bd439d873a 0x225644a8848983b 0x36864bf8ea512f9) (w 0x232a1d7c3af02d1 0x18b26e0c7ed069e 0x2626fec4a105c6 0x1a52707c009001a))) (q (q (w 0x378a708c18d08ea 0x5ac4bb4e1985de 0x32944234e2b82fe 0x1a9e353889c9c8b) (w 0x397645783431289 0x1002743c34316d1 0x42c7784a9b9536 0x26164b589849d17)) (q (w 0x36274ecef91085 0xea44664ea58216 0x2b8a514ca29101e 0xac478e4ecf8f82) (w 0x3c661f584d49daf 0x14c278ec07702d5 0x17aa62cc52d18b2 0x2b6a135c5e304d6))))) (q (q (q (q (w 0x178e05880af033a 0xddc1ca82c51295 0x39d4477437386e6 0x22ac080883e86ef) (w 0x2b6e738855e8bd7 0x11b20eec43503b9 0x14442714e7180fa 0x3340d9862c9ceb)) (q (w 0x10d4271852b1832 0x3cb675d849d1626 0x13545bf8cb70bd5 0x17ae26a8d9509ae) (w 0x157c2b184731325 0x14c12a86da996f 0x211a79bc37106de 0xbda79cc7e3069e))) (q (q (w 0x97c0ae42f78816 0x1ca434f868f01ba 0x93c4cb40dd87a6 0xe445e1415d96b6) (w 0x742127c29f044e 0x97e27584f31a4e 0x102e15582af1909 0x3241bc8c9b0251)) (q (w 0x2b34778469f819e 0x33240a28bd3007a 0x29c72b4bc38816 0x19f423f8a5f0c1e) (w 0xd7c108821f0d8a 0x51434f8bd31786 0xf40df883d1992 0x29e0bf840b12ee)))) (q (q (q (w 0x59403b84371981 0x2542df874301be 0x5fc4bb8839012e 0x372c0b445bf9a1a) (w 0xa640a280df0422 0xf4059883d1992 0x25dc05385bf0816 0x1752053c17f0816)) (q (w 0x111c29f45bf9956 0x3c9c0e080a68d3f 0x1d0c6928d56814f 0x302c159840b0706) (w 0x9ec4cf8d0d111a 0x351c55346c586ca 0x29840b4807705ae 0xacc0a68165070a))) (q (q (w 0x20f40bf80e31086 0x25dc72888831e4e 0x350c22a499f814e 0x1d413c8d711d2a) (w 0x267c2058c850472 0x3944362817f1106 0x4ba053c977014e 0xe45c5412f81be)) (q (w 0x19e44e9846c8817 0x4c4184812a88ab 0x1b161c988128613 0x1b0445084af0f95) (w 0x267e57d89990202 0x95a52fc22f0d8d 0x236c54e87d90316 0xffa5e1c8711242))))))))) (q (q (q (q (q (q (q (q (w 0x87c2d34cab890e 0x2e02664c1eb14fe 0xbdc2af4d0d86b6 0x1d741df83bd0ac2) (w 0x1aec4a886b30e22 0x246564d258726 0x350e1a787e0995b 0xcfc5f382830d0d)) (q (w 0x110c2e942838676 0x33450145d38876 0x15bc2604d4785c2 0x125428584e29aaf) (w 0x200453d8b589b97 0x1c4418a89b696b3 0x8bc6d38a9517be 0x159c4614e57872a))) (q (q (w 0x32e44564e95918a 0x3cee279897e9973 0x8da79ec77d0b65 0x12745a84f3f8dba) (w 0x3d0e76f8c649e83 0x2f4a7a2c7531331 0x1c042e54f479362 0x11ac203855c9e93)) (q (w 0x1a544e989cf02e2 0x3d2e23986791332 0x310e3a78c430d8d 0x3d363ec818b1085) (w 0x1d8e2d186610ec5 0x2fee5fd8cf107c1 0x65e23a819712fd 0x206151808104ad)))) (q (q (q (w 0x212a678c66300b1 0x13cc26a4f4f853a 0xcdc10f8d1a9ea3 0x210a10fc583066a) (w 0xd4c1964f538f7a 0x2f7a7aace611a36 0x172a7abc225053a 0x2463440818102)) (q (w 0xef414e8e3898d3 0xd4c71e4e398782 0x9e422b816a9c7b 0x115c307407980f2) (w 0xa746e1427988a6 0x28562888a1488af 0x3d6609a878d1009 0x20827adc49d13d1))) (q (q (w 0x37d40bc4f5d8cf6 0x2aa60e08aa89beb 0x139c1f18d7b1009 0x13cc65381d10222) (w 0x3d7e7ae882509d6 0x3d861c68b5b1451 0x207c7b1ca5f0991 0x5445ea8a27101e)) (q (w 0x4d4033806500be 0x3d7441288170346 0x3c827b2cf61000e 0x100c6e18b01171e) (w 0x2aec1f084c9101e 0x18c2188499144e 0x3d9429689e900d2 0x201c40c881b0a66))))) (q (q (q (q (w 0x205c0d188271022 0x3d840038f5d104a 0x17c43838f229e43 0x2ec57e8dc31602) (w 0x207c264880f045e 0x18c21a8a271576 0xc4c413881900d2 0x3d7441288170346)) (q (w 0x3c847b08611000e 0x13cc4be4f239eca 0x3d947918aa1102a 0x3c847ae8825102e) (w 0x2f5c6ed83b09e43 0x2f5e0f88c7b141e 0x20146edc5531025 0x13241d88cf501d6))) (q (q (w 0x2bd46d4856c9e47 0x3c847918a0f1a36 0x209440b81a317ae 0x206c41080071eba) (w 0x17ee2fd85e6941f 0x2f3a507cf2f141d 0x283c1c68b9f02a2 0x20944138da70f56)) (q (w 0x283e79088231eba 0x122c40986c11da5 0x289c2648ddb01d6 0x2f3c09a805f100a) (w 0x3d7441288170346 0x283c514880f000e 0x209c7ae88251aca 0x283c5148f211046)))) (q (q (q (w 0x744713836e8917 0x13cc65383390d2e 0x19d463989d70f66 0x122c1128065179e) (w 0x377c507880f1452 0x3d744128f211046 0x209a032c827102e 0x122e7ae88251aca)) (q (w 0x122e2458f211045 0x283e1c683871451 0xa7c1a4854b1511 0x256c580875d0542) (w 0x283c24588131b4e 0x1a40318a270992 0x20640d1806500ce 0x3d744128811100e))) (q (q (w 0x1964138817000e 0x3d740328de11601 0x5443f48a788917 0x122c1c68a290e96) (w 0x10a4409448b8a66 0xa745f58a010e4e 0x13fc57e8a370f02 0x132440f897d09f6)) (q (w 0x206411282450496 0x205c4128811100e 0x3d740328de1101a 0x28a441383a30916) (w 0xe3451486cf1042 0x3d740328de11602 0x2c4c0e8406592ee 0x122e30685a48853)))))) (q (q (q (q (q (w 0x1b3e0f98c4d0532 0x13042518ac5164d 0xce424d8de08fd3 0x3d743f44bd79eba) (w 0x10145a289929b53 0x122415d84d5136a 0x204440c89e9070a 0x209440b84f3104e)) (q (w 0x1c044fd8f591eba 0x1e7c1c6871b131a 0x197456b89710f4a 0x15d44068de118ba) (w 0x1946d4876912ee 0x3d74412881709e6 0x195c607881e968b 0x132472a8c0f952a))) (q (q (w 0x37240f782bb05aa 0x378408683350f6e 0x28a456b83391a86 0x25dc4138b45101e) (w 0x13cc0328da90ed2 0x2d167ae8825102e 0x39540f78c0f0991 0x350c08687b7066a)) (q (w 0x209c7ae88250672 0x36ea607c80f1452 0x158c0298405017a 0xdbc26a84d70e06) (w 0x1c144fd89cf06e2 0x36ee27987110e32 0x2da46f082d5181d 0x20644078a291b76)))) (q (q (q (w 0x209c00a8811100e 0x36a43b4881712ee 0xaec7ae882500ca 0x18bc31284890c4e) (w 0xf8c7054c0f968a 0x135472581cd0b1e 0x1bdc4fd8965136a 0x205c27987110e2a)) (q (w 0x2b8a6ddcf5d104a 0x1354725858f0812 0x1c044fd8965136a 0x157c3b3875d0ec2) (w 0xef41e083a70cda 0x15d44068de11b76 0x189415d8489181e 0x2d14317863d0c4e))) (q (q (w 0x3d74412880709e6 0x1da440b8977104e 0x2c4a2c7c0651b52 0x74424e86259d12) (w 0x36a43b48f5d0b1e 0xcc62a458f80ca 0x31340f98a18968b 0x163e2c788209433)) (q (w 0x303e013849d09d1 0x42c4d384c51d19 0x380262ac4e109d2 0x7ea6d4c4e90216) (w 0x36ee01482130346 0x155e2ab8da909c1 0x2a6c62ac4a118a9 0x12842ab821d0432))))) (q (q (q (q (w 0x20946dd80650ed2 0xac60742199eba 0x25f210cc2190aaf 0x18a406989771eb6) (w 0x13ac6f0897b0c5e 0x3d7441284e31316 0x3ad460e4a9b8942 0x44c08589a71bc2)) (q (w 0x155c3b48c551536 0x1947ae88250432 0xcd46f04219902e 0x2c022abcf5d0672) (w 0x303e55c8a9b9452 0x9c60ec55712ee 0x260c6d04c558052 0x3d74412881509e6))) (q (q (w 0x37263b986789b53 0x36a440588131c06 0x20540128c55101a 0x86440b882112ee) (w 0x96014858f0aca 0x20742d385ab14b9 0x205c2798557004a 0x20940158029004e)) (q (w 0x967ae8219102a 0x31d4407897716d1 0x369c4bd87110c5e 0x209c03280250ed2) (w 0x86440a881709e6 0x2e92013cf5d104a 0x263438083c11aa6 0x13cc40b40298e36)))) (q (q (q (w 0x2054412865d18ab 0x8740234d539eba 0xa4406832f0212 0x18bc4bb8d530f4a) (w 0x86440a80cf134e 0x201403280250ed2 0x354c01487a4808f 0x876402881512ee)) (q (w 0x1e9640289770051 0x1e943aa8c5516fd 0x3d7441286290912 0x8743178815100a) (w 0x27a4381421d8432 0x1bfc4e7881712ee 0xaec06980d713d6 0x11c67d880d043a))) (q (q (w 0x20547ae8825100a 0x19401287690432 0xf542a38daa808f 0x11c032876907ae) (w 0xfc3f0421d804a 0x3c3c58080f51c92 0x203410e8a291026 0x209440b84f30346)) (q (w 0x940238423103a 0x11e10c88151eba 0x278c3488d871009 0x203410c8815039a) (w 0x209440b8dbb03e2 0x15bc01380471eba 0x209402388171b76 0x3782013cf5d0b1e))))))) (q (q (q (q (q (q (w 0x9c19c8d431312 0x3d7441280250ed2 0x26243b4402580ca 0xce46a18de11702) (w 0x9e0328f5d104a 0x742023c10d0ed1 0x13ac2798ca7175e 0x13a210ccf5d104a)) (q (w 0x303a10ec4a11316 0x12864bb802703ea 0x25f43a7813513d1 0xb7c779880f1452) (w 0x3d7441282bb0c46 0x1e9640b89770b1e 0x194427d8b431ebd 0x152c2ca8cb71326))) (q (q (w 0x1eac55182a10fa6 0x212c580873d139e 0x20644cc8da713c6 0x3d744128811100e) (w 0x15c42e488270aca 0x2a6c24181cd0b1e 0x202c3d283310672 0x128440e8c1d03de)) (q (w 0x376a250c81712ee 0x333a328c0eb12ee 0x2014328880b1e9e 0x25dc250810d1a86) (w 0x3172250cf5d104a 0x27a44bb88150c5e 0x351c0688e8f134e 0x1da4170858f1406)))) (q (q (q (w 0x12840d1802700ca 0x194640b8f5d104a 0x18bc63a89771535 0x15bc013865112f6) (w 0x12843b481a30432 0x205c2c78f5d104a 0x36ac514402780ca 0x18bc5d08ad70a66)) (q (w 0x209410c80d50c52 0x3d740138de1102e 0x17662ec881e8943 0xe0c21385e1044a) (w 0x19bc1c6877f0a4e 0x2e8456b879f0a66 0x163c2b288250cba 0x9c6f08827102e))) (q (q (w 0x1946314862f1eba 0x10a627584f30851 0x10a456b86511451 0x205c41286290c5e) (w 0x1e967ae80271bc2 0x2054014875516fd 0x3784406849d100a 0x207e2448f5d004e)) (q (w 0x2626279849d03a1 0x12843b487a5103e 0x3d740328817104a 0x262441244a192ee) (w 0x17624c4cf5d102e 0x19a45e784270bc2 0x1c643bf89cf0abe 0xe341de8ad70e22))))) (q (q (q (q (w 0x20941c58385044a 0x209c40b858f0aca 0x2a6c7ae80271bc2 0x3d740138de11312) (w 0x2e822ecc4a112ee 0x27a431787690432 0x12842ec86290f4a 0x378440b8065104a)) (q (w 0x12864bb8f5d004e 0x157c3b380291009 0x9c6f0880d13d2 0x12843118ef312ee) (w 0x3d7441288170b1e 0x4d457688048bb3 0x9c6f0880d0bb2 0x3d7425082bb12ee))) (q (q (w 0x67c70e80b28bb3 0x25ac16c846f19b6 0x15c42178a9b1372 0x1da45a883fd1026) (w 0x27a429380d3084e 0x194012881b0a66 0x3bcc4bb80271bc2 0x3d744128821102e)) (q (w 0x74427483e309c6 0x163c25086230bb2 0x12843118ef312fa 0x205c2c7882512ee) (w 0x379c4be40259eba 0xaec18f89770dee 0x20344138817104a 0x3ac7ae80271bc2)))) (q (q (q (w 0x1c6c6f244a1804a 0x19422c7c75513f6 0x17662508a29103e 0x163c24e84d71029) (w 0x122401280eb104e 0x176456b862f0c52 0x3d740138de1104a 0x1c644e7855f0942)) (q (w 0x378440b85d9077a 0x1da2013cf5d004e 0x8640e884a1821e 0x25dc01384f3194e) (w 0x3d744128817004a 0x42c250402580ca 0x19424f8768804f 0x196c67381208433))) (q (q (w 0xe8c14e879f1402 0x2c044258da7074e 0x20844138ddf0aae 0x8643c48037103a) (w 0x7440138ef309ce 0x201c2798ca709f6 0x9441180651022 0x205c2758f5d104a)) (q (w 0x1224340402792ee 0x128656888268433 0x3d7441280251046 0x11c7124557804e) (w 0x31a2023c0651482 0x68c40b458f821a 0x163c3b48109185a 0xce46a18de1008e)))))) (q (q (q (q (q (w 0x1947ae88250aae 0x27a46394047804a 0x3d7441288271452 0x205c01380251046) (w 0x2f5c084833101a6 0x350c19c80650ed2 0x155e7ae8de1104a 0x93c343858b1be9)) (q (w 0x544cc85cb0d82 0x201c40c880f0aae 0xce440588051022 0x3784412834d0692) (w 0x32dc413424f9eba 0x20444cc89cf1026 0x3674129868f004e 0x1945208769021a))) (q (q (w 0x11c127881b1a86 0x20641a68de10672 0x3d744128349100e 0x9441184a1102e) (w 0x25dc0138f5d104a 0x9e70d85e4804b 0xf5c284849513b1 0x1d7439c8466808f)) (q (w 0x5dc03f858a80cb 0x2fa4620407f82f6 0x12862798c56849f 0x12dc20684711d9d) (w 0x29744bf82fd04ba 0x2c045ee884b12f6 0xd3c0cc88dd10ea 0x23c40ccc7ff0a06)))) (q (q (q (w 0x142633d8942896f 0x212a25bc4b71292 0x244a2abc2a10696 0xe3458044b7896e) (w 0x88c0728bb68bb3 0x1d4640803b06ae 0xe401780b51c7a 0x37ea01dc4b7033a)) (q (w 0xec0594223833a 0x67406f81270eb6 0x129c1f0403b896e 0x4a45f5803f0e4e) (w 0xe343f983390692 0x88c038803b02d2 0x2d8448189491456 0x3ac4938b0b12d6))) (q (q (w 0x237412b829d0aa6 0x4d449288750b96 0x1b0444b809302f2 0x11c423784b7033a) (w 0x14cc478897f08e6 0x26644e789130abe 0xce42ec403b9b6e 0x3202093c12d02d2)) (q (w 0xf8401880750082 0xe423f80b3016a 0x1172020c19d124e 0xf41f08c810bfe) (w 0x2c405a8063007e 0x38c020875b00e2 0xec09380df01ca 0x25fc2af846f0a66))))) (q (q (q (q (w 0x273c4a18913124e 0x95c14e855301d6 0x249443a85cb11ba 0x23c40498179026a) (w 0x26643608db7112e 0x362a01dc4b7033a 0xf84640807902c2 0x184031803f007a)) (q (w 0x1d6c03880b1016a 0x39407187570082 0x1060ce892701be 0x1046718a83024d) (w 0x249c0ce803b09d6 0x154c0758943096e 0x172c46e8257053a 0x5e409a892510ea))) (q (q (w 0x36dc44b88f10126 0x1b201dc9990d82 0x2fac34d80db0742 0x1a2c33f87290a6e) (w 0x10140108471026e 0xa7c0498f0108d2 0x372020c139017a 0x2f941d486750966)) (q (w 0x1a547a584711296 0x109c296853312fa 0x2f401d88230082 0x95c0bc82a1026a) (w 0x1c4447880930aa6 0x1ad4360873d1412 0x266457e8da70b96 0x225c49288dd10ea)))) (q (q (q (w 0x12dc6db8913023a 0x2b8c32d403b8142 0x14cc4b684688083 0x186298852b084e) (w 0x109c3ae8e970a4d 0x4d40bc8e6512a2 0x21d4040406180c2 0x225c6db803b0fb6)) (q (w 0xbda01dc8dd124a 0x2bfc7868b010d6a 0x2112036c53d1332 0x34d44a1403b8076) (w 0x26cc36187db00fa 0x21140758db711e2 0xefa03cc03b048a 0x30641c080db871a))) (q (q (w 0xa5c14d829d0066 0x1b0c388813500fa 0x3ac01d8da715f6 0x1e4566875a81bb) (w 0x3a441598942824f 0x4b66db803b0d2a 0x109c2eb866f12b5 0x4d4299852d1296)) (q (w 0x19e457d812d0f06 0xec0938ccf053a 0x374112893d01d6 0x3766db884500f2) (w 0xb6019802d131d 0x1d6c60c80cd17a5 0xec03c80dd005a 0x33a445840799226)))))))) (q (q (q (q (q (q (w 0x2c0414e83390686 0x252c1ca803b1b86 0x5ec42240dd9192 0x224436412781d6) (w 0xc7447882f1059e 0x5e407e80f717ee 0x263446e887515f6 0x368a096c5cb0e02)) (q (w 0x4e675f813793b6 0x5860a3814b0eb5 0x88e071835d0621 0x280a188c35b0661) (w 0x36bc280438185fe 0xec7538ee488ff 0x177c0d144a79b6e 0xd0c4588ce90967))) (q (q (w 0x12de01d84a70672 0x2522253c343094d 0x369c388867b096e 0x220a25bc94b1286) (w 0x127c06e875b1dee 0xec6db89270a56 0xec6628c0102c2 0x3b820b0c4f31206)) (q (w 0x78c74f45278fa6 0x149c58088b10672 0x249443a81fd0fa6 0x177e4818db70076) (w 0x323c77b8c8b1a35 0x19460d1811118d2 0x74c5b48d8d0639 0x2f8c293834312aa)))) (q (q (q (w 0x1a446db892510ea 0x22c46d3871113c6 0x58449a85df0ca2 0x2e3c4c986f3108a) (w 0x140c27f89030ffe 0x208c284894909e6 0x12dc2b6894b1e1a 0x249c49288dd1286)) (q (w 0x1a54299897f0076 0xdc0d141619b6e 0x12de2738c2d066a 0x212c45883390222) (w 0xa74275803b146e 0x1ffc279890302c2 0x25246db897f0a06 0x12dc45841618a12))) (q (q (w 0x25242798a371206 0xce401d84eb0a12 0x2dc446480791096 0x36dc6d387111296) (w 0xe1c4e0893c80f3 0x34ac0a6842717f2 0x1e44be85330cde 0xea45b888231192)) (q (w 0x369c388803b1296 0x256c1c686790f06 0x117c47840799b6e 0x2b545b486aa896f) (w 0x237443a834301fa 0x2dd2284c0551b6e 0x68c06e85df83e2 0x1b0c09385091162))))) (q (q (q (q (w 0x211423680b702f2 0x25404b88f10eb6 0x369c3888db70076 0x2664360867913a6) (w 0x1f433d89491296 0x1c9c27d897c824f 0x11e423b81b7171e 0x1c445f18dff054a)) (q (w 0x7c40d144779b4e 0x2d3c096447983de 0xef4464838d108a 0x22c41a189b516d2) (w 0x49c14c81cd08f2 0xec14e89e30d22 0x11dc3ed8da70e22 0x1e44a5867b1292))) (q (q (w 0x23744928db702c2 0x13c119412790ea 0x19ac5a785d702f2 0x26d419080fd01ee) (w 0x82c0ff88450cb6 0x23241c6825d172a 0xd0c49e8b69077a 0x249446e8875094e)) (q (w 0x1a444b2803b04f6 0x1b0433c878313c6 0x1c446db8be31332 0x2dd406e412d9b4e) (w 0x1d6c0d181990212 0x1b9414c809711e2 0x12dc09688b108f2 0x252423b87db024e)))) (q (q (q (w 0x249446e88750cf6 0xa740b08db70076 0xee4a1894b00f2 0x34da03cc07d1391) (w 0x9b46b540dd83e6 0x2c041b48b10824f 0x1d34651412d95f6 0xee01d891282c3)) (q (w 0xa4c6ae81270705 0x424557412783e2 0x3b5a0ccc2510376 0x8ce6ae8ce905aa) (w 0x36dc317849d1125 0x1c6c5b4897b15a2 0x9461ca85cb0d2e 0x129e0418b3b1a5d))) (q (q (w 0x12de2b78a7716b9 0x1a5c61f815906dd 0xea0acc2c50e02 0x1942ae4509992a) (w 0x30fc13e836e8abb 0x17b405d4651858a 0x150c59b87fa8cd3 0x309401d466f8a8a)) (q (w 0x2b2c5758c3a8d6b 0x2fec7964739858a 0x1d6e69087ca8e9b 0x20e23b4cded0fb9) (w 0x63448a477f92fe 0x22ba0c6c8470fba 0xa1a07ac7fd01ea 0x1a440e78d87040e)))))) (q (q (q (q (q (w 0x1e9635f86930d7a 0xea3edc5871c6d 0x6141b7462d8c5a 0x14be213852e830b) (w 0x7c44958c7b1289 0x40455089048fff 0xa4c76b8944900f 0x202e4958bed0716)) (q (w 0x201c40ac9f31a5d 0xe2c15d88f30316 0x18c0e688b3108e 0x83c51e87dd052e) (w 0x202c55d800703f6 0x201e14e829283f7 0xbc6838bfd1289 0xe344ad880703ca))) (q (q (w 0x341a403cbed070e 0x62c1d687dd199a 0xe1c5f688070ea2 0xe2c0fd89b1108e) (w 0x7bc78f894483f7 0x240fd892b0f2e 0x302c0094807870e 0x35c657480b900e)) (q (w 0x253240dc8070026 0x24143d085330cee 0x3b2c03e846d07d6 0x109c2f682751a0e) (w 0x1eac40d8cbf00b6 0x23cc4cc8da70e7a 0xb5c0fd8573126e 0x202c1c688070026)))) (q (q (q (w 0x3041058a668f43 0x32c4129895b0042 0x211c0c589b304d2 0x3b443ee81cd1906) (w 0x25144338c7b1dae 0x187c30d894d0c72 0x159c4f18aa30f2a 0x2741c68efd127e)) (q (w 0x1e840248bed070e 0x21e449488df0576 0xec49b88f31256 0x7ee1c581fb0ae6) (w 0x2fb47658ca11a0d 0x36245d247a1848e 0x211c6098751120a 0x7c460c88b305d2))) (q (q (w 0xa4c50d81cd005e 0x9b413a83ad00c6 0x7ec4958d07148e 0xe2c15d8bed070e) (w 0x1d463d0807d048e 0x383c0168c2d0f2d 0x1e841c3838b0132 0x79c10d8c971936)) (q (w 0x1d440fd8c09055e 0x1ffc04e4797848e 0x79c10d8c970f2e 0x7ec1c587511812) (w 0x62c773421b848e 0x1f74423821b026a 0x1f40698013012e 0x20223a8c21b00be))))) (w 0x383c59f829d0316 0x86c09a807d108e 0x91c3a88383071a 0x7518fba)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(11,29233222134314316329596796922178171858345584148490),(18,1277980),(19,1080993118353334442),(20,15975272211790069760031),(22,1058448728514551943),(29,1982578),(32,62476170260686007257792003055032827938),(33,8486326528304707739745),(35,1121529913314828501),(37,2535548817783202240660741470543901),(44,1121499123901980838),(45,1062978719843836079),(48,63472184558449734371762190),(50,1589814654229102662),(54,20771215915279992792381778674554478618),(60,5276039047449000796182),(63,7890565457472423925014783756255249),(64,30225580672271335360290833),(66,127001244287006),(77,10552375365462783164430),(78,8929066404873044705419),(83,842269347316768798),(84,65288783350142316842197135),(85,792711609139134497),(92,8597218666330316988586),(93,68726725247035),(109,175934544412704),(110,8671010148973494280327),(112,64383048328715367900954771),(122,1080963976328306711),(131,118477903405421912725274630),(140,9187573050422951600297),(144,563016481593196636),(145,1094477526070411414),(147,69823841746828046554751146),(150,2176968032515577339926),(151,56826413324833400894414988),(155,11621714496409299034126),(156,37781108803955435071840270),(172,1072109273214080734491128037431),(174,73450877464594764998754476),(176,123323051687096784127180818),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,1288046537603203086),(192,10551785325185745502233),(194,427411269541433626037819477481425268195334),(195,69823804974938738677637293),(198,136349106503713),(200,10470228001),(201,2176931990524217401358),(203,436897547668365329),(204,5030616993865876554747850454548614),(209,1035928528602734689),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,155186539809360768382819225098628385595426),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,194621209362531),(232,1753174),(238,1094503916496986251),(239,10847144907794660253702),(240,10847144912192706764806),(244,1121499123834757255),(246,1040455772226789511),(251,8523413684433464967302),(252,2332724718724998253256490438705158),(253,74961887160650264221007992),(257,113652309244507546731610184),(260,960738189015586722443776229393),(262,103375628089503363965288518),(268,13651540942794041221170),(269,9150643509288452178040),(270,8966158069546546806931),(271,8597025012095827361942),(272,806238351946498182),(273,75264635128894884081279129),(281,73451135912689120964960431),(282,10994736874783114616842),(283,10994736881380184383498),(285,96218878451851),(286,1058442131310518414),(289,53330005327897),(294,837765199746654346),(295,3568255355678995814374085643310471410817900550),(296,66498852741772779496890424),(299,8782530966338077492384473463119886),(301,1414190210337841178),(303,1094448934606872665),(305,10551929466763308425241),(306,1053939631262097546),(308,517972787932479526),(309,1058470170803470504),(313,579424854020289055635369484460),(315,16108069005),(316,1085495068377850032),(321,7870322672225898957079418149060642),(325,131953946189999),(326,100067437764751),(328,68722698215453),(330,792729752825061391),(357,11289668611578937106450),(358,11289920813158069854226),(359,11289920815357093109778),(365,15053101674829869383732),(370,837769598330101906),(371,1089973376620331187),(372,1089987120515678387),(373,1089973376486105234),(378,8377647825138995449960361045000223),(379,25942769225122153660669548427196984680334556897306),(381,117269494288329120636485649),(386,616567288136468207895427080342),(388,7969808679346279465096),(390,121508719665298),(391,136353804386393),(392,1121496924475826326),(403,37781108803955435071840278),(424,614054529363309102598229131288),(435,128657626071123),(441,11585645181838706425882),(442,129207381745803),(443,131956831084615),(445,58830449360938),(446,851283145722814619),(448,8523229028602338467990),(460,11585118260682304167978),(462,14020088509751536082989),(471,66497783078335928956305556),(489,14794739153262386675778),(498,3579060206902842753046),(502,13318999609771288756258),(504,12027664488512367419398),(505,12027736546106405347334),(506,8892371075658583056529),(517,435807185773817442327222927495),(520,1504253408134668358),(521,1044962122311319761),(523,75264561576132710384459929),(526,55617339480852335115362330),(527,133606300901530),(529,127007083249801),(532,945830146903646297),(534,1486246156249423882),(537,1062978718434410635),(546,921139219441970303187357696050),(554,43435675926542),(555,97315168149536),(557,102816485187731),(563,1504246261309063238),(564,1504246261309063182),(565,1504246261309030414),(566,1504245711217672206),(571,20771641853318679663114797128268120081),(572,824254950284402785),(575,136129065463146919049809389030130734678022),(576,1035946124077547667),(577,133603213631566),(578,16107839632),(579,1094484123408851079),(581,1085494518957351078),(583,1522263958689046546),(584,1522279351851835410),(589,116010826260627),(592,106390084357094681826557981),(595,6775032974612055878588697816588305),(599,10551893412126692425745),(601,69520023853915803237687393),(602,12214255649),(603,73451135930705171694952662),(604,10884029392041627942946),(606,126458670014677),(607,1094477526070321287),(608,133605830647955),(612,1425454),(613,963853889651286094),(617,1378133375638200343),(618,1540279456911474758),(619,1540279456911474710),(620,1540279456911376406),(621,1540278906820018198),(622,16107307089),(634,5608458770086332391440),(636,2213861508018545573910),(640,123314123386405014953541657),(643,2434136767347830231678982132613144),(644,1058472919313989746),(652,136354006220952),(653,9150404814659709632569),(659,1012672735531866478068896120864),(663,120956614500427),(667,123314123386407213708361757),(669,2312442299146564760276648040136722),(671,247617025508219547944967749660),(672,307039356319737415769300418588),(676,106394622413788640529014816),(677,12987052816778052313120),(678,96768768688143),(679,465561775529117575319551556915063255744546),(680,26296202859679909463449614),(681,355810211233259542),(683,25841274978329),(685,1058466872805515403),(686,29319845722925073020043334),(687,1585320401323098144),(688,1585320401323032608),(689,1585320401054597152),(692,194620672491619),(693,194621209395299),(694,16242262243),(696,15705358563),(697,16242229475),(698,9150679559526753427591),(709,117570471193471488694116358),(711,8929061901823173140615),(728,1621353597059530792),(729,1621361843598065704),(730,684613670324084766),(735,60150102410084754279964678472482504744),(736,128655411011631),(737,71946493676244855658828510660783128590),(738,1117020816129196200),(739,74962256293718157952106630),(741,432),(745,1630361895557537869),(748,12684034080),(751,8523238035801190350995),(753,515043206896254627164032450700),(757,12618608874393092939858),(761,1080993118353318063),(762,32947139636544433371283490),(763,1639378441399271468),(765,1085496716369961130),(766,1058458625931436205),(768,117659959230487),(769,131957302050988),(770,130307833176253),(771,131957301805228),(777,1876001),(786,9150679559528632696967),(790,124258908258418),(799,297140974714950986839901093940),(800,13724936101522781667380),(801,123323642009937538569273382),(802,23879015370781403396653070),(805,134706416484532),(806,136355885252788),(808,6369444173129812637842476311650351),(810,1085497268139065425),(811,68723436568618),(820,130300517253179),(823,75264598429087362048516253),(824,72846193135295276053045387),(828,424),(831,14351864145614343323654),(832,13651153631026661179442),(833,14499438098204019736582),(834,14647012050793696149510),(835,14315123789751604543522),(836,2312442300355490579888528234397714),(837,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(840,3449143),(841,3481903),(842,53332488618016),(843,3547451),(844,127008761258150),(846,3481873),(847,269901155251897008759276847132),(848,1094492919233421465),(850,3449113),(851,1116994974383554617),(852,3547417),(853,163425615864559321056148537350),(855,3318043),(856,3350811),(857,3416349),(858,124259243802738),(859,115462278439051),(860,3121439),(864,3514655),(865,17594266599438),(866,85767141957691),(867,32989308600346),(868,14499591248083033849922),(869,963869287847886934),(870,1089988771125354635),(871,1085494518957334663),(872,3186983),(874,12322861933837510909966),(876,3186987),(877,262473513392659557448776220682),(879,2213825487468602064910),(881,463901001343385614),(882,96768768655499),(883,3547439),(885,1288072926217846801),(886,10847144907794660253719),(887,3186995),(890,3350835),(891,3383607),(893,16624574905800796888285198),(896,3547447),(897,12987052816778924843040),(898,3383611),(899,3416379),(900,8929264587446643253417),(902,13208332681418425950255),(903,80273610948675),(909,3547457),(910,3187043),(911,128657626120331),(912,3187015),(913,136355885252797),(914,3285329),(915,14942313105852063088706),(916,15052993570294320398402),(917,3318091),(920,3318099),(922,133056813514957),(924,8117089873214856159274),(925,1693481561117065304),(926,3514703),(929,80273610948638),(931,3187027),(933,120960037904523),(934,73450914551760238866522316),(935,32989308665882),(936,74962071628090999571603576),(937,3514711),(939,1085492868750647441),(940,111838108835827811588161620),(941,819734300642762767),(943,37783211944482009621430304),(945,1080990919330308294),(946,131951194357894),(948,1116971880478400527),(951,3383655),(952,102266997989527),(953,3481959),(954,8633913992245169733770),(956,1040449725516931207),(959,48383880593438),(960,3416427),(961,3481963),(963,1085494518957662409),(964,1040450275608019079),(965,37480722140563735033741346),(966,10551929453568162258970),(967,3579064710499651502097),(968,65289669010057027776749704),(969,3416435),(970,3449203),(972,824256599686324359),(974,396364600662482975),(977,129208119345182),(978,86743637538542289527496718),(979,126455515504777),(980,1026919683100868776),(982,1121523315976298665),(983,1441184320109936669),(984,8929066404872709161106),(986,10551974489564368805902),(987,100616656593031),(988,13651540937845836177511),(989,282280554095039643588122443794),(990,16106397727),(991,120960373588107),(992,2454431560583041301546289728946210),(993,5682034072250747191318),(996,972895730502393991),(1001,15089999657227509891106),(1005,134702188298408),(1010,133606368051413),(1011,1080993112984207494),(1012,136355751149715),(1017,53330340937759),(1020,37783396492987537861902365),(1021,73450766964290252902662348),(1034,195611150781955346336275677201),(1045,8633918497494601515146),(1046,128104850071694),(1061,3758489632),(1062,2170465435547780508135207559380998),(1064,819735405792378934),(1066,837749804301860922),(1067,75264044954698759489904775),(1069,80273610948686),(1070,954879131560116373),(1071,14315123807345938333762),(1073,80273610948704),(1075,1085463728873414795),(1076,7822338331537795268742),(1081,133605831188693),(1083,133605831123122),(1085,100949106358957323512569887),(1087,98967590600828),(1091,94016633266226),(1092,1441249195926708280),(1093,170157800778040556971716553478144728039458),(1094,1058449279075721355),(1095,118761685377159),(1096,1089992070465749194),(1098,79173159346191),(1100,639009),(1101,37783396411922744837668895),(1105,15704342561),(1117,1117010367815032890),(1148,10469621821),(1149,8966171580345093513366),(1150,270246216292581401),(1151,3579082724898160984081),(1175,9150675030637351862389),(1191,125359158403281),(1192,3383583),(1193,2629919),(1195,1044962120432017583),(1196,118210990121095),(1197,4026925088),(1198,1121529912307687559),(1199,106394622792095407274688544),(1200,2941215),(1201,157783677075488),(1202,3449209),(1203,207261968826400),(1204,1094503917638443206),(1205,1026940026482163865),(1207,3088737),(1208,36574286124865180886564896),(1209,1585320401054597151),(1210,2892063),(1211,1277985),(1212,571996609764109550677930729494),(1213,66528238829624),(1214,53332488683552),(1215,53332220182560),(1216,1080982120351064202),(1217,1085463728604979342),(1218,564565645203929936007949082760),(1219,1026940026280878283),(1222,3547423),(1223,1058448728514674830),(1224,11142297321521979711530),(1225,123315045737123898500644930),(1226,16106397721),(1227,1094478076094898346),(1228,428),(1229,14206428078128464511811598),(1230,131951864815675),(1231,6715263409007521685530),(1232,8321769503),(1233,108205613165563492789141574),(1234,1040450275608043655),(1235,134156727279763),(1236,11142315338119512449038),(1237,91280762051611474205589518),(1238,1179681),(1239,1044962120431952007),(1240,1094477525801844870),(1242,1396182408629731366),(1243,1441220604195176496),(1244,29319698112943136233275424),(1245,118211527385238),(1246,14508844018487257410519054),(1247,8296213655892576140887563882840074),(1249,2629947),(1250,37782510797050629058805791),(1251,1044962122311065775),(1252,2213825479221526577166),(1253,117270269065076169429549090),(1254,73449143452635238231269527),(1255,3514721),(1256,11843354684208932642848),(1257,3481935),(1258,52895891710510119625957409),(1259,4612208486565724749856),(1262,86322065752122),(1263,80273610948732),(1264,72538648572195291275821096),(1265,420),(1266,133605160050886),(1267,2213825487468333629454),(1268,14094123101),(1269,11437373169657520209951),(1270,1445722008624758840),(1271,37783174879837282938126358),(1272,8929278091646307811466),(1274,195611453197918226425913270294),(1275,3449175),(1276,2810143),(1277,3383639),(1278,2547999),(1279,463901001410535438),(1280,4888496507157277491996741264146464),(1281,1040432131183337622),(1282,1117010367546597430),(1283,16617114724944771795730637837180223498),(1284,3416445),(1285,136351656443961),(1286,16309330098),(1287,93468958605373),(1288,66527232204887),(1289,563003285641232413),(1290,1121514514984124563),(1291,824241204979908742),(1292,9150666051479267565703),(1294,130872972157180921396854798),(1295,1094503917571162290),(1296,136904835039334),(1297,23879015370789649801011222),(1298,1085494517078286505),(1299,1040432130981970062),(1300,12483526717),(1302,8486331036855090659496),(1303,2066251526631850164238),(1304,1053905541636317214),(1305,8855473083355740102698),(1306,1053968764360220768),(1307,66524144861216),(1308,7563885732483294199948),(1309,15369650290),(1311,23878056036510077672480790),(1313,8929278094948869767372),(1314,72846304000435343800713352),(1316,819734303528853558),(1317,94905289007684416478355482),(1318,73450656103665879947215002),(1319,13557252179),(1320,32947139713105627036581922),(1321,6494024117452704669832),(1322,3383667),(1323,136351858475181),(1324,1026938926702100680),(1325,3039543),(1326,66527433523256),(1327,481918149437284378),(1328,102816753819802),(1329,571983612963129055019895357466),(1330,2028471242300489109506482273075206),(1332,12507189738243388162054),(1333,96218407903247),(1334,13872496542212319518776),(1335,136347294523422),(1336,11142315338119445266446),(1337,455612715245090992391564951686),(1338,828762947891413043),(1339,132506923581645),(1340,112163743301786),(1341,136349642858551),(1342,9150639005139001606187),(1343,1094477526137757862),(1344,132506923409578),(1345,125359158263965),(1346,129207784136843),(1347,129207784038539),(1348,20771215915288153484462606280588328994),(1349,120960373448851),(1350,13651153631026661310514),(1351,11585073225236054728730),(1352,788222854663643278),(1353,3579082724901046706193),(1354,481918149437308975),(1355,1080993118353596618),(1356,66528306159694),(1358,131951059410991),(1359,126458267099283),(1360,133605092835482),(1361,3449191),(1362,118211594215559),(1363,564567458592767445992035500180),(1364,131953543487632),(1365,128657626120396),(1366,1040428282691068039),(1368,8633859946850014077069),(1369,8486326530506415587462),(1370,74962366987671961165291689),(1371,100615380738099),(1372,1094477526070509718),(1373,1094477526070542490),(1374,119311374540934),(1375,133605160050838),(1376,8965964399369407144070),(1377,152227352245898735853438927594917568786319055415146385637267595336),(1378,133605831123098),(1379,118211594494102),(1380,14094540954),(1381,517946396431958042),(1382,128655411044499),(1383,37781108803954884980383758),(1384,563016481593032760),(1385,16926990841650492131688462),(1386,1441220603993653277),(1387,4464634531777025081376),(1388,118761685434439),(1389,12987588775371487281240),(1390,134702725243050),(1391,1044962121572802695),(1392,10551803340134145040406),(1393,31738066224962816346259490),(1394,1099011914909311159),(1395,15906521293),(1396,1121523314097250473),(1399,61057026490673648194666635),(1400,1040455773166362759),(1401,842269349062525062),(1402,1085494518957400233),(1403,1094503914618151059),(1404,1035925232752582790),(1405,17594266632214),(1406,416),(1407,563003285641101341),(1408,4026990624),(1409,1116992767172804638),(1410,8560329705972183711912),(1411,65288746582760457151651976),(1412,563003285641297949),(1414,8929061901822569136274),(1415,1085494515534741673),(1416,30790016974870),(1417,118761685926023),(1418,11806758476523107713056),(1419,1080990366620311591),(1420,71032767692543465094471831),(1421,1121523315976364201),(1422,1121529913046130869),(1423,8966176093294126874824),(1424,1044962122311319752),(1425,1121529911972389045),(1426,129207381934285),(1427,1117026313418997970),(1428,8929070911221921120426),(1429,1121523315238314134),(1430,16107405345),(1431,12618090908207934595091),(1432,1630361895557636173),(1433,11289920815357093109783),(1434,16643981345),(1435,1121521666105204940),(1436,75263159357832243644145800),(1438,1121524412602171542),(1439,792729753094414482),(1440,32947139672586426409041964),(1441,63140865388218089759925032312006836290),(1442,127008760848519),(1443,71032730754029767500349595),(1444,1058448728581857422),(1445,6241738779),(1446,14764564507),(1448,118211594018951),(1449,792729753094307879),(1450,7564079388915934544008),(1451,1040450275608289415),(1452,96723215838844014482128951),(1453,1094478076094898315),(1454,73450914551760238665187532),(1455,8966203116541158547657),(1456,1121521666105114777),(1457,2908499),(1458,74962366992199753001500882),(1459,1094504467595583690),(1460,1441220604195176480),(1461,972895730301067417),(1462,1044962121573015718),(1463,133605428011155),(1464,1441220604195110944),(1465,63779392733266),(1467,134706416558269),(1468,65288746528717261354746001),(1469,8966176069101918019757),(1470,133605830877331),(1471,12617969311018801094687),(1472,1040432681274515591),(1473,1094492918763610251),(1474,1094478076094898330),(1475,1121529911972421813),(1476,133605830910099),(1477,53199119357155448965939336),(1478,13097638680886774136866),(1479,122408351372412926619615298),(1480,8670987639222433071242),(1481,117570471175457090184601610),(1482,247603725700719154157431570448),(1483,8966135536155247419546),(1484,1026931779137937562),(1485,13651153627726985224245),(1486,846849518089030855946956030024),(1487,14020088512500852293692),(1488,36574286124867380446691360),(1489,13208413748962376736809),(1490,10551929453568162258958),(1491,52174511276858908223245567086349860904),(1492,136355683147854),(1493,1094503914618151051),(1494,133604220297363),(1496,968374537145409671),(1497,136354006221005),(1498,64986515114354248252702858),(1500,1094477525197996179),(1501,1338782651207984607975840436797446),(1502,1099011915513651410),(1503,11437526291494759424041),(1504,37783396492985339107278880),(1505,15975961310911032188942),(1506,1117024664621359281),(1507,116009685147786),(1508,68613440138143526198296711),(1509,12323506031598225670158),(1510,6936818045462168944774),(1512,136351656902713),(1513,1058448728716075162),(1514,1094503917571096746),(1516,14020088505352482938909),(1517,100059182391311),(1519,26391433527334),(1520,123615100291544634567647238),(1521,1441220608355901472),(1522,14020966716625668972576),(1523,14315123789751940145186),(1524,1441184319908610073),(1525,14905419600110645796898),(1526,102816485294234),(1527,133605831155925),(1528,13651153631026661310546),(1529,411078048925814595148352666896638757109794),(1530,815237854619844742),(1532,1058449279075868826),(1533,8966176092744169758924),(1535,14765605011),(1536,1085494518957334697),(1537,1544801199621603384),(1538,73450582312183234219262006),(1539,1121529913046163637),(1540,1040428282691272873),(1542,28723388447),(1544,1121523865061097589),(1545,8523422700980447428758),(1546,95662813470735),(1547,103915862761628),(1548,98416425255046),(1549,8966135548799832473746),(1551,1035946125889290383),(1552,1035946125889290374),(1553,188022327369750),(1555,133605831139509),(1556,8966135551548611543186),(1557,1117026313418735794),(1558,1040432681274695830),(1559,788210208669253766),(1560,131957301944492),(1561,1040450824424702118),(1562,106394622395774242019573792),(1563,2089335797133173826439968242941962),(1564,990907379225952402),(1565,63779392602162),(1566,517946946456313882),(1567,11437499272096421175334),(1569,247607957346974727824092749850),(1570,128107534688406),(1571,1445686270402904102),(1572,8855495625550381531290),(1573,599232499111764944048062873743),(1574,127008760782983),(1575,1040450275608436886),(1576,255041945254986797511415685137),(1577,1878064273109434418),(1579,12987070831177165439005),(1580,1089988771125084306),(1581,1035927976296177703),(1583,13651113095330943262770),(1584,129207784546474),(1585,9664061455),(1586,12322888959833724805134),(1587,8892389092256384262289),(1588,8929061901823173116039),(1589,85770296361021),(1590,102265051004955),(1591,131953878859803),(1592,6862891382802493988886),(1593,309521584070576447957808676896),(1595,134156727894231),(1596,10551893420373096783894),(1598,102265051635847),(1599,48384350666774),(1602,98967590600734),(1603,85221816000646),(1604,846779546095444138),(1606,842269899086971035),(1607,824256600088977543),(1608,1117026313418776754),(1609,1040455773099180166),(1611,1094503917638443174),(1612,102816753819818),(1613,101716571013289),(1614,127004733890631),(1615,6862977020473640075402),(1616,842269349196808334),(1618,100063678767134),(1620,9150634525731381903510),(1621,8966081500107618345143),(1622,1094501167717859475),(1623,128656954572938),(1624,13208386729564038815782),(1625,109413756493959),(1626,26297162157928485549760526),(1627,8276094665860160089353458796740640),(1628,8634112154473641828406),(1629,31738066224962816346284066),(1630,127008760971369),(1632,111063292403859),(1633,7969961829223346929810),(1634,1040455770549117063),(1635,792729753027223687),(1636,8966158060200966676649),(1637,788210208870621214),(1639,96768768532615),(1640,79173159493713),(1641,1085466478122491934),(1642,1085496717980590253),(1643,120959836332171),(1644,129207381500043),(1646,129758144512139),(1647,1053944579802652841),(1648,1085466478122246174),(1649,65289410557456870878118033),(1650,1441184320109928477),(1652,1040432681274704047),(1653,120960373448861),(1654,1117024664621359272),(1655,13355929156955920621615),(1656,1121524412870746278),(1657,126452159406151),(1658,103916131229846),(1659,213862125977699),(1660,103366957998188231465033759),(1662,4125806661722910743014263376384913609589063714),(1663,8707921672960638042284),(1664,6863017558368784269427),(1665,1080993118353195178),(1666,8412526041763293757582),(1667,1116991675178483832),(1668,1053967120931905690),(1669,8486322025807343861928),(1670,1121523313090437255),(1671,792729752825946256),(1672,1058442681200779430),(1673,36573400636098251780784158),(1674,9150679559526753444023),(1675,1090000317608280269),(1676,124806650757288),(1677,8412557571359201657000),(1678,1026919682631073959),(1679,133057014079605),(1681,9150404784419448447030),(1682,47688082829932397457917331615655370778),(1683,133605160050823),(1684,1012654900665982928595003260938),(1685,120959836577949),(1686,102816284008587),(1687,10551893412126692392977),(1688,129206710657163),(1689,68915671624569631903293594),(1690,1085463728873414798),(1692,842273747041968275),(1693,1292586425543950368),(1694,1094477526137757831),(1695,68915671629080378624761991),(1696,2039838),(1698,85222285762590),(1699,8966158051953823932563),(1700,8412710711340798935190),(1701,1044962121572728967),(1702,75264044963701557141061766),(1703,71946777681974904163101240706308759581),(1704,1666447868389384290),(1706,203417369329699),(1707,1094503917570711699),(1708,14094123083),(1709,968375087236792467),(1710,1040432681274720431),(1711,10335526995),(1712,69823878640316744065187990),(1713,73148535446313658018480273),(1714,563016481593065532),(1715,13651284232667075944498),(1716,11437499272096421175318),(1717,8375664084311025746090),(1718,133605092581515),(1719,86441406191725022686732313),(1720,846779546028318867),(1721,1026919682631098536),(1722,98967590600782),(1723,1035927975088218151),(1724,828762948898177171),(1725,12322785372643577421855),(1726,963870386016215063),(1727,98967590600800),(1728,1035926881885814886),(1729,1094500068206264470),(1730,133605092892873),(1731,11437373169657520111647),(1735,2039904),(1736,11843201538727830872090),(1737,6442835983),(1738,126449676247070),(1739,8966176083945324929159),(1740,1441184869798633497),(1741,747804643539490373091471999016),(1742,68915671629080378624622727),(1743,747786514375157185341655736334),(1744,702640713217277984),(1745,10551803340134145040398),(1746,792729753027199111),(1747,413),(1749,133605428256915),(1750,1058442681200550027),(1752,549957784193497929607120731413282958934050),(1753,2373289537630070031098943830769682),(1754,122406174417886809864421391),(1756,1914089222441812010),(1758,1441218407722090521),(1759,950361788171845811),(1760,1116994972370288697),(1761,68723436552224),(1762,544988887400505424),(1763,129208052834443),(1764,359),(1765,1094492921246458006),(1766,37887480728195765903539943364824760456),(1767,824242854582894678),(1768,287),(1769,828762948696719399),(1770,66497856761726133561598091),(1771,17044175241230),(1772,59485386955573298366970991795922845730),(1774,2028404384168196360188290884845583),(1776,1116992773615460380),(1777,282270278373146871828672757766),(1780,6973711533059362496566),(1781,381),(1783,8412557571358597644445),(1784,842272098311438490),(1785,1116958681439920143),(1787,68172875292687),(1788,34457485285851971472023562),(1790,1094498968694907027),(1791,1441218403963764753),(1793,108202661326189092844003375),(1794,2028436574840827119644608366379039),(1795,1602473784304346536324238242103311),(1796,8670811983992618975386),(1798,11878760480),(1799,9866182799),(1800,436899746691670033),(1801,1932092074401251350),(1802,846853145309211557603643629641),(1803,1085496717980688557),(1804,282270278373169389826809610246),(1806,8892357563211104788625),(1807,828762946549137542),(1808,16107405373),(1809,206716307021912),(1812,1360181098864492558),(1813,990895282450432033),(1814,846779545893945483),(1815,1441283832623333408),(1816,6493974569610130817105),(1817,102814740168782),(1818,2535548817784198423396314847182882),(1820,96722773211589328304013344),(1821,7859033637662647066764),(1822,55315034689386229911437448),(1823,86322065752142),(1824,65288783476248604570755222),(1825,62870046285209169762017416),(1826,136351656124446),(1827,1040455772025577647),(1829,13872496536165609562167),(1830,13208332681419566997542),(1831,16616688715104353277841031299877453839),(1832,851283145185796126),(1833,136351656296505),(1835,4612167936026800947247),(1836,824258249557745814),(1837,131953476337832),(1838,136355549462585),(1839,9150638968851158327395),(1840,1026919682966642856),(1841,108203104088588605979025455),(1843,9187505471138766872729),(1844,94909827478753528008081455),(1845,1080992565912002603),(1846,102258474082319),(1847,1080966172868272179),(1848,1504280895925338182),(1849,10201341985),(1850,1121514518809354390),(1851,1116976276981882958),(1852,9150422813660022513722),(1853,1747464832456163372),(1854,1116976278793887833),(1855,1116978477548707933),(1856,85768417288270),(1857,131951865110621),(1858,1292566082363932698),(1859,11806479223651947700256),(1861,64986551913254707258335368),(1865,1053944575707963435),(1866,8634112156672665083962),(1868,1058470170803527819),(1869,11843201539279130247199),(1870,16106512399),(1872,972895730636382343),(1873,131955757875289),(1874,64987511238522682488291475),(1875,11806974655902626807840),(1876,1080981568514433113),(1877,74962256293718160435437736),(1878,12618117929806504124441),(1879,10551893420373029634070),(1880,117656066662489),(1881,1053910490243981411),(1882,1116978479696125980),(1883,136349643407449),(1884,32947139713105627372126242),(1885,133605428486346),(1886,11584825526706189361181),(1888,15975362285431414972430),(1889,62870636662092568835793031),(1890,9150548929847785488473),(1891,136355549724761),(1892,968376736571383955),(1893,1058448728514699406),(1894,66496823744058005826723980),(1898,118761685704851),(1899,8892357563211104788655),(1900,1589788262728417302),(1901,2312442300355490579888528234397719),(1902,16106922017),(1903,335),(1905,10404224894390000377866),(1907,17594266632206),(1908,8929174493463661822102),(1909,6936818045460759527558),(1910,1058466872469971101),(1911,131953945960582),(1912,55616380669045303061651592),(1913,945838393240854617),(1914,1035883992542601231),(1915,68915745429563624255717533),(1916,131944549703695),(1917,96218408640561),(1918,129207784300683),(1919,56825306493165181198278796),(1920,12322780866295170981919),(1921,10469777441),(1922,657601420891791393),(1923,1193225992035504769351963476334033625973735442),(1924,126450683093025),(1925,123314123386405015691821122),(1926,563003285104230429),(1927,463919145969901590),(1928,8966144558747664728211),(1929,842273747780182166),(1930,9150427318911669158008),(1931,12683968544),(1932,12618036865563303231567),(1933,71031291808897980798419078),(1934,66498484090639526938230929),(1935,596756014607177867081553363110),(1938,1117026308049682566),(1939,1245217),(1940,1085468127255675049),(1941,432371404898557974),(1942,1094503916833013975),(1944,1441283832623267872),(1945,1080889751239909398),(1946,238048294338592),(1947,52174349017582079009859655311515041832),(1948,136349642858526),(1949,544988887064903712),(1950,1837534625711849512),(1951,14905446625006609326090),(1952,133605092352135),(1953,463918595744325646),(1954,343),(1955,73450914353572713774268550),(1956,311),(1958,16107307041),(1960,12618117935304398225478),(1961,1966113),(1962,37886791143605540932545076570524688534),(1963,97318255058982),(1969,783685163061567514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561603 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c3a880971e29 0xcb445947518436 0x2cd41de8ba50672 0xe3414787110d82) (w 0xe141c58da71332 0x2b3424f80d7120a 0x1f4006814f195e 0x4a3a8c751108e)) (q (w 0x12ba3cbc097012a 0x274c36086d5169a 0x1a5433c89990a66 0x211c03e891508ea) (w 0x1e5c0c687dd11e6 0x2ee401d418d8ea2 0x1e5e656803a8ea3 0x231c4ce8b2d12b5))) (q (q (w 0x1ffe0498ee68f43 0x201e42489b71061 0x1bea404c2610be9 0x1bee0d381a9034a) (w 0x2ef2405c3ab1a31 0x3cda324cb650c92 0x206e10382c50676 0x34ba40ec2ad1a21)) (q (w 0x2bba40fc4751a76 0x16d44234823812a 0x127624e803a8b6b 0xea175c61105d5) (w 0xb6401d42d585aa 0x191e323803a85b3 0xea313c6270075 0x18ac01d46298c52)))) (q (q (q (w 0x15be2b7803a8c57 0xea325c6110c95 0x18442b648459362 0x1886310803a8adb) (w 0xea311c6230075 0x126401d4495892a 0x129630884a48933 0xea251c4a30075)) (q (w 0x184417342df85be 0xb8e171803a85cf 0xea170c2e10075 0x18442b9486d9542) (w 0x21d6562803a8ae7 0xea441cb270075 0x2c8c01d48939572 0x22c65b2803a912f))) (q (q (w 0xea464cb5f0075 0x21cc01d48dd92d2 0x21de43b803a90e7 0xea478cb670075) (w 0x1844521490393ca 0x224630888909227 0xea492cbad0075 0x2dbc01d492797de)) (q (w 0x24f6614803a926b 0x2c324a1cc270075 0x301c01d49498c22 0x276308809c9297) (w 0xea4aac6111895 0x18445bb4969980a 0x26265ae803a92db 0xea4c5cc910075))))) (q (q (q (q (w 0x30ac01d49b19a2a 0x270658f803a9367 0xea4eccd270075 0x184468f49db98ee) (w 0x27ce69e803a93cb 0xea497c611125d 0x265c01d4a1b95ca 0x28ae53f803a932f)) (q (w 0xea51ecab50075 0x306c01d4a41970e 0x291e6b6803a9487 0xea533cd970075) (w 0x2dec01d4a7f972e 0x2a8655f803a9537 0xea20fc41f0075 0x360c01d4aaf9b0a))) (q (q (w 0x2ae657b803a956b 0xea55fcb890075 0x2c7401d49a7934e 0x2b965ea803a958b) (w 0xea575cdab0075 0x184459446a18d42 0x2bbe5de803a95db 0xea57bc6111a2d)) (q (w 0x184439a4b0b96fa 0x2c363088ee88e6b 0xea58ecf250075 0x2e0c01d45758aea) (w 0x2c8e788803a963f 0x1b32384c6110e11 0x130401d46cd8c22 0x1f963f2803a8983)))) (q (q (q (w 0xea593cebb0075 0x2b0401d4b2996b6 0x2936526803a9583 0x2ea23fdc7fb0075) (w 0x2aec01d4b3b8c22 0x27c630889f09577 0x105a182c6110609 0x18446b144178c22)) (q (w 0x27364e6803a969b 0xea5a7cc970075 0x120c01d4b5b970a 0x46608c803a8907) (w 0x1ec2091c1230075 0x23ec01d47b18c22 0x25764ae803a91f7 0xea25fc4bf0075))) (q (q (w 0x121c01d4a0d941a 0x2d763088c58890f 0xea5afccc90075 0x57401d4b659e5a) (w 0xdce308837282bb 0xea12fc25f0075 0x37f401d41dd83ba 0x2dbe655803a96cf)) (q (w 0xea5bacd570075 0x2fec01d421d843a 0x2dee3088c6896ef 0xea2c7c6110b1d) (w 0x2eac01d4b7d9e8e 0x2e166e5803a9707 0xba25c3cd470075 0x189401d42e98c22)))))) (q (q (q (q (q (w 0x11e023803a8c23 0xea312c7e90075 0x8cc01d47e99e82 0x287e50f803a8467) (w 0xea25bc4b70075 0x1d3401d466f8cde 0xee324803a8e9b 0x28e2324c99d118d)) (q (w 0x1274657499d833a 0x1fe61a187f89473 0x3a5c4c3411601 0x36e25cbc2af0556) (w 0x2c425d4c6790ace 0x22bc1a08bab858a 0x23c0be4bad8ffa 0x2ede57f88a4975f))) (q (q (w 0x60c45a880d09d6 0x25f25dcc80d105e 0x19ec4574bbd8a66 0x2e7c34f8672979f) (w 0xc0c1c2469f8c62 0x5340b480cb01ce 0x2b42065c4bb1772 0x39e27588b317a2)) (q (w 0xc0e0e88d7d0f85 0x59c0738451166d 0x32c1d588b510ba 0x22a46958ceb0976) (w 0xc0c5de8bb9029a 0x229427587eb0312 0x183a065cbb9029a 0x1964457829d0b56)))) (q (q (q (w 0x22d4691818f12b6 0x369c0b5879f071a 0x22cc225844f08a2 0x143c28885451732) (w 0x229427588a912d6 0x6260658bb9029a 0x4a445a833915a1 0x129428b80df0842)) (q (w 0x14cc0758ceb0976 0x2294275897d0f86 0x22cc0e88bb9029a 0x62406588a5031e) (w 0x12942288ecc8607 0x144c56485451732 0x6241818b610a2a 0x2ee4454814d0196))) (q (q (w 0x98434740cb905e 0xe546e189930ce6 0xd241a68653116a 0x227444f884f114e) (w 0x25f46d387ab1166 0x62620684eb114a 0x22d2181cb691169 0xc0c0c486590c62)) (q (w 0x1e7c38888b3113a 0x63c4b984eb1b4e 0x22942758da70eba 0xd82065c0cb105e) (w 0xaec3144189860e 0xc1e5e880168607 0xd8625a8bd116d1 0x28ba210c42f164d))))) (q (q (q (q (w 0x15bc2f9444f8672 0x12ee32a8466894b 0x144e40781951179 0x342a28ac2a11bb1) (w 0x196a28bc1bf0472 0xc72329c34312ce 0x2d232ac31f0dda 0x30ca15ac2b500ea)) (q (w 0x33c55a46ed882a 0x130649e86b50982 0x22cc4528bd11741 0x12d4275896b166e) (w 0x15c445489db0c5e 0x127429585331592 0x1f2c70e80ae927b 0x259e4548475115e))) (q (q (w 0x12d44b380650ac1 0x2284031805d114a 0x240c42883e30832 0x109c557893d13b2) (w 0x21b456483e10a66 0x250c24e88750a56 0x15c426086b505c6 0x3b6462b40659152)) (q (w 0x203409a882f116a 0x3ac25a8ceb0a56 0x2294275849d09d2 0x106645484c11206) (w 0x1fec4288d3100c9 0x12745648b3713b2 0x22a426086b505c6 0x1d6c0cf80ac80cb)))) (q (q (q (w 0x3ac03e84e90056 0x20bc25a817702f2 0x13ac2af875d12a2 0x114c22c89d912ba) (w 0x5340a8854712d2 0x12d44418065026a 0x14cc45484c1093a 0x26e2032c8a510e6)) (q (w 0x2284452845112ce 0x13ac493898707c2 0x1fa44ec83f90056 0x109c0a883e312d2) (w 0x194593852b0832 0x12d435a89430982 0x1472032c49d1152 0xff4274810f179e))) (q (q (w 0xf541ed842f0ae2 0x12744ec8b2700ca 0x10662b78aaa833f 0x25443ae8c571169) (w 0xb4450888118f2 0x12d407584190ae2 0x33ac40684eb00ca 0x67c452849d105e)) (q (w 0x2f6c322441993b2 0x2284555898f1102 0x67c20c84e907c6 0x2c9c21384b5105e) (w 0x2a943f4852b026a 0x2f44128419f893a 0x2cdc4b588b3116a 0x13a41fe8571085e))))))) (q (q (q (q (q (q (w 0x2c9c032849d1152 0x67c44e89d909d6 0x12d457d882e833f 0x14ac09a819f01d6) (w 0x1dd4440419f893a 0x23ec322807d17b6 0x13141f0842f1142 0x2a8431483e3082a)) (q (w 0x334069882f09d2 0x19c0cf885115d6 0x2c9c2958427026a 0x67e24e88a9096a) (w 0x1d7c1b8862f0605 0x22d425a889d073e 0x3ac6a48545101a 0x127409a882f02ee))) (q (q (w 0x157c3b38697131a 0x13ac25a88a9114a 0x22d2128c19f0a66 0x2b2459b896b06c2) (w 0x1c6c24e889d04a2 0x22a4452855f0ece 0x67c29984eb096a 0x5ec026830684a3)) (q (w 0x25ac07587eb02ee 0x148c2268ab5166e 0x1c6c44f884f114e 0x157c3b386a9131a) (w 0x13ac25a88a9114a 0xc0e417819f0a66 0x1f2c5ed89831101 0x23fc0bc87e9154a)))) (q (q (q (w 0x249435b81350366 0x944417830310da 0x19424e88a1115e 0x22942af8767131a) (w 0x67c29984eb096a 0x28245ec88b484a3 0x179c57085ed0d76 0x291c44e882f101a)) (q (w 0x3344288d3103ba 0x67c29984b50a46 0x94455080eb13b2 0x13f45a14303893a) (w 0x1d743d585610abe 0x229c45a8da7060f 0x67c29984b5113e 0x15bc20084030b92))) (q (q (w 0x6cc08587eb1206 0x3064314862f00ca 0x2a84181886d086a 0x229424e825113b2) (w 0x2634570882e8607 0x14cc25a86750f66 0x20341cf8aa101d6 0x15c41fb88b51506)) (q (w 0x22a4128890300ca 0x12c4174361833e 0xd8431786290576 0x227c42788a7113a) (w 0x2294541880d093a 0x1942b883f7116a 0x67c45482511206 0xa6c440404b8606))))) (q (q (q (q (w 0x291c21380631446 0x2b3441788510d6e 0xc0c2b885a10096 0x2764032849d096a) (w 0x2a84075890307c6 0x5e2025c8a104a2 0x1d1c044820d13f2 0x1ca442f8be10d1a)) (q (w 0x22d2032c0f901fe 0x158c22080650a6a 0x213c45387030a96 0x12c0e884b5113e) (w 0x16ac1eb89c0833f 0x2bbc31786591106 0x27ec4b284d50912 0x28140cf875d0ec2))) (q (q (w 0x7442b7867b1166 0x11c4032419f8096 0x22cc5028f3b0a96 0x12d444f884f114e) (w 0x26644e7804b03a2 0x1c0c2558f1880cb 0x12d44598a0500ca 0x273c3a9804b03a2)) (q (w 0xce45b440659332 0x22ac33d806484a3 0x229444e88af033e 0x2466a81f680cb) (w 0x21dc5778a430fb6 0x29dc2db83e10932 0x142446e8215115e 0xf8c1f588ab0ade)))) (q (q (q (w 0x12c0e888a900ca 0x67e3bd820280cb 0x7de32c840d0e4e 0x25fc220853512ca) (w 0x22cc691897d13c6 0x227c45385890cf6 0x22bc45284eb096a 0x10341f48592842b)) (q (w 0x14d469181f68607 0x2294275889f114e 0x67a0fbc8b30882 0x227c4538b8f1a46) (w 0x10342a0419f9166 0x39c5e88a6d14ba 0x2ee40aa889f114e 0x25fc22089e312ca))) (q (q (w 0x12d427588a512fa 0x2f3c454896b1166 0x32e5e780ca81cf 0x1464065819d1491) (w 0x12d44bf8bb901ce 0x32e5e788a509d6 0x1d243ac856703ed 0x259432c840d07a6)) (q (w 0x10e4453897f1166 0x14d44f18795113e 0x13ac4528d2312fa 0x32c5d984cd096a) (w 0x22b453b88ae81cf 0x1d243ac856501ce 0x1e5432c840d07a6 0x278c4bf853512ca)))))) (q (q (q (q (q (w 0x2ecc69184cd12fa 0x227c45384eb1166 0x32c21c88a5096a 0x85465c40e7916a) (w 0x22d4065856514ee 0x2b0c45541f7915e 0x39c32788ad042a 0x1e044f187951546)) (q (w 0x2e3c3bd81f715fa 0x228423983d30e92 0x25f429a88a712fe 0x22d445284b509d6) (w 0x39e44f80cb0872 0x39c21785f908b9 0x228423a87cb00ee 0x25fc299846f115e))) (q (q (w 0x2ee425a84eb12fa 0xb9a065c0cb114a 0x22240ac40e78602 0xe546d385cb0e22) (w 0x7de26588e482b3 0x287210ac4f50fa9 0xd0c1de436181d6 0x172c38d83ba873f)) (q (w 0x106627b8ae2882b 0xe7a226c4750ac5 0x16bc32d445393a2 0x1316049883c88b3) (w 0x146c7a489eb1079 0x1b2c50682bb0cf6 0x70c0e481c713b6 0x16042c38a1b1152)))) (q (q (q (w 0x25f41da8d648997 0x10a427ac53315a2 0x92c1bf81af0a56 0x12242b3891f0bca) (w 0x278c3ca86810c36 0x21fc48585850b02 0x71c0e4892f1256 0x10a616e82bb0386)) (q (w 0x12243df8ef309e9 0xcac1928e1f1876 0x10a448d85a503ea 0xf742c082bb05ba) (w 0x24ac497890b0b06 0x70c43f84cb0cf6 0x1b2a192c1c9038e 0x1fdc075811109b2))) (q (q (w 0x2b4419c834f0662 0x27dc0e381c90386 0x38a41c5442993c6 0x21a44748151098a) (w 0x10a42758ec51daa 0xf640e486790d26 0xf7c1ee81c70386 0x139c0e680371256)) (q (w 0x140c3fb8111066e 0x72421484eb1d8a 0x24ac48581c70386 0x139c76243d98992) (w 0xd8c568810d09d6 0x168c51680430672 0x16040e483d907c6 0x242c2c181c70386))))) (q (q (q (q (w 0x132c33d83251256 0x7240e381c310fe 0xce423c832e8087 0x373c3fb43259216) (w 0x3b14279850309c6 0x34b41928ad109d6 0x1e54244861b0576 0x247c2b389e316e6)) (q (w 0x10c4e3805b1b02 0x160433d892b125e 0x132c48585850b06 0x7240e381c310fe) (w 0x2b8c5008ba88087 0x212c11283a7053a 0x184c58a83bd17c6 0x259438884ff0cb6))) (q (q (w 0x21944f18da715a2 0x247c49584cb1216 0x24bc2c2858100b6 0x72428d887f0996) (w 0xc960e380430386 0x3d5c21384bb11d1 0x9a448f85e504d6 0xc8407584e707c6)) (q (w 0x1a444e984eb1d8a 0x278c33c8ad103ae 0xc942648b051b02 0x160c2c0892b0a36) (w 0x132c02188a90b0a 0x7240e381c310fe 0x184c5b840438cf6 0x1c441128293053a)))) (q (q (q (w 0x70c43f8da70cae 0x10c46081c9038e 0xaec06b82e508f2 0x242c0e48a0d1476) (w 0xb9633d892b0086 0xaec4548c8f0345 0x14cc2c486570e72 0x1c446de87f71aca)) (q (w 0xc9648583951b4e 0x247c2b3836716e5 0x14cc19282250bca 0x1604172892f1aca) (w 0x23041ca858507ba 0x71c0e1887f0086 0xb9633d892b0392 0x14cc5b9852f06f5))) (q (q (w 0x189c4978d650ace 0x8bc52f82bb026a 0x132467f891f152a 0x16142c3858105ca) (w 0x21fc02188c1072a 0x24ac0e481c70386 0x13fc44542e58cf6 0x10a46b282c109f6)) (q (w 0xaec150829f0c4e 0x161c2c08a9517be 0x242c46a88650aee 0x2c1448f822f072a) (w 0x23042c284c919fe 0x71c0e1887f0086 0x73433d892b0392 0x246c2d183e30b4a)))))))) (q (q (q (q (q (q (q (w 0xc962c0858305ca 0x7245068dbf1475 0x271c454851b02b2 0x19ec172891b064a) (w 0x10c46085830b02 0x7240e381c310fe 0x56608a8b7a8087 0x4441ad85110609)) (q (w 0x10e02189228387 0x135a0e3cf0510c5 0x384c4cc41c99806 0xc16758894c85cb) (w 0xc9632d865f0c62 0xcbe0218b371985 0xd9e1ed842f1121 0x25aa1ecc04307c1))) (q (q (w 0x10c52c43dd8086 0xf8602188b087bf 0x3a008c0430021 0x10c005400f8086) (w 0x10a60218b368017 0x2a0a25dc043129d 0x10c5b044c58086 0x13d602187a88997)) (q (w 0x262227ec0431825 0x10c68d45198086 0x14760218d328a37 0x3522291c0431a7d) (w 0x10c6b0452f8086 0x16060218d9c8aef 0x35ca2c1c0431569 0x10c5cc45858086)))) (q (q (q (w 0x168e0218b228b0f 0x29322d7c0430ce1 0x10c70e46138086 0x1b2e02187fa8ce3) (w 0x1d5a39cc0431ccd 0x10c6e647578086 0x1d860218d048ebf 0x3bda3d4c0431bdd)) (q (w 0x10c73047eb8086 0x1fee0218aa68fef 0x3472139c04304e5 0x10c78f483d8086) (w 0x21a60218d4c90cb 0x3b5a42bc04310ad 0x10c5bb48778086 0x22260218f549103))) (q (q (w 0x19ba3a6c0430e99 0x10c01d466f8086 0x8ce02182328077 0x2e5a25bc043096d) (w 0x10c4c2488b8086 0x10e02184c09123 0x1754260c5650c4d 0x31453484909153)) (q (w 0xfac78782e50952 0x1b0c57d804d011e 0x230650589ea9163 0x7141aa852300b1) (w 0x235618c884a8a47 0x23a61e383c917e1 0x11b2485c63116e5 0xdec39e82250a9a))))) (q (q (q (q (w 0xf241e283c31332 0x246e33d88de8a9b 0x11b423380a3146e 0xf141e189990e7a) (w 0x153414e82b30f9e 0x1cf478088328147 0x15361e283c31332 0x28e46780a30992)) (q (w 0x247e262814702d1 0x287c66a8c010fb5 0x1f6e24e856f15de 0x248e7538b69116d) (w 0x1c4452a88e90fb5 0x237c47083431246 0x1f6e05188d90cf6 0x22dc4708e871235))) (q (q (w 0x1c6c3e782b31692 0x32d43aa807d0106 0x1f6c46881011846 0xf1c1e188d3031e) (w 0x28e46780a311b2 0xf0c4678edf1e01 0x28e0518885078a 0x276c1ec84c70e99)) (q (w 0x1d362b788c914ee 0x242a051c0a31065 0x226a3edc3c70792 0x1c3c0ee8d311452) (w 0x27645b2810b0a66 0x20cc0c7849d1542 0x237c27585030fde 0x140e47088d30cf6)))) (q (q (q (w 0x157433884750f9d 0x233c1c58bed0c1e 0x2abc44185e10bba 0x13142a1841f10da) (w 0xf0c675814d0a66 0x20ca2aec49d078a 0x157445b83950fe6 0x140c4708b091022)) (q (w 0x1efa281c8d30cf6 0x184442283db10e6 0x127435a80431106 0x157633d85030ae2) (w 0x23442798f4509a9 0x23841a187db0aba 0xf0c33d88df11a6 0x236c0518313078e))) (q (q (w 0xf1c1e18f508147 0x177669a88848abb 0x23fc3e786450126 0xf141e1813500be) (w 0x234c419818f11b6 0x1f3c51185dc8f7f 0x21b40758063103e 0x20cc0c787bf0b06)) (q (w 0x236c46983c50786 0x30e22eec8cf148e 0x14cc38f8cd90ab6 0x156e24e800d0bba) (w 0x237c3f7834f0a05 0x2d94217842907ba 0x2ba281cb2711b6 0x112c22887cf0ce2)))))) (q (q (q (q (q (w 0x1ad44a1878f0056 0x13ac27488cf086e 0x1de44ec81150ae2 0x234c051889f0fd2) (w 0x2c9c46d88330ab6 0x140c24e852b026a 0x44c10e8a9e8057 0x227c015870f015f)) (q (w 0x227a015c55b0146 0x54a057c0a3015e 0x160c449852f0a8a 0x227c3878aa5022a) (w 0xac2ad849d0146 0x19ec46d402b815e 0x23447a2855c815f 0x237a015c8d30056))) (q (q (w 0xa62015c02b015e 0x35ac4d840af8562 0xf246298afc82a7 0x3af2015c02b078e) (w 0x16445b44378726 0x256c42583690672 0xac4698833031e 0x278c5518599039a)) (q (w 0xf0c1e480a3113e 0xa64442444b91ae 0x237c225829d0502 0x166408a81cd0346) (w 0xb94551807d11a2 0xf0c4f186c315f6 0x20cc0c783c70792 0x235c46980a3113e)))) (q (q (q (w 0x2a8c4d143c781d6 0xf1c01589e30576 0x227c1e483c311ae 0xf7c295402b8146) (w 0x153446743c7885e 0x112e4468eea8793 0x26341e08a6b02f5 0x260c3e744518e36)) (q (w 0x11b423a807d11b6 0x3b7c1e283c308ce 0x28c44f81f111a6 0x233c01583c9110a) (w 0x3c6c0a781ac8057 0x582051c1ef1dfa 0x3b469441ad8d1a 0x79c05743c38056))) (q (q (w 0xf164058612815f 0x16121e4c1e90015 0x258c0bc446786a6 0x197431a8ae28a07) (w 0xa84347454d8cbe 0x44c27e455b853e 0x14aa2aec481093e 0x14ba25ec493097a)) (q (w 0x30bc60a45998a3e 0x177603e885b0e86 0x3b2c6508bed0ec1 0x125c070470f848e) (w 0x125e742817681c3 0xc8c6c3804d1c31 0x2634380878d174a 0x15bc4d947bf8056))))) (q (q (q (q (w 0xf644408c4e8f9f 0xff424e84e88fb7 0x251474388c68fdf 0x138a405c947115e) (w 0x125644087db092a 0x291c2c182210d69 0x15bc3f7849518c2 0x125672e8b008443)) (q (w 0x69446a88a704ad 0x172c2a98093050e 0x1f6e01586790d26 0xac048808b0cfd) (w 0x1ffc0298b929023 0xa2442188338056 0x2fc1788be71022 0x3974190831d146e))) (q (q (w 0x21c44578b17128a 0x278c34888ef1242 0x125624a86790d26 0x212c04682810f7d) (w 0x221608086c30b96 0x16b42c984070cb1 0xf2629183c8880f 0x6940d58e4d10d5)) (q (w 0x16b627985628b27 0x3402446c02b140d 0x42c50a489f9af2 0x1f409a870e916f) (w 0x5da464cba50f1a 0x2442467c31f13fa 0x2db2468c5330e06 0xff428448d3988a)))) (q (q (q (w 0x35ea3f7c7ef0066 0x90457648d79dbe 0x19c62448d9875a 0x19e1258ae50ade) (w 0x38840bc86b90ced 0x19de4a38843165a 0x56c5f284490be9 0x1acc71088710cee)) (q (w 0x2b5410386bb1412 0x1c447988821128e 0x984421817912a2 0x25443888f310cee) (w 0x2c020adc84302f2 0x9fc6d144498c92 0x26643d086c70d82 0x192441088c71086))) (q (q (w 0x51c0a78135165a 0x9ec55946778992 0x1ae606980cd0012 0x8f43ec86eb11dd) (w 0x1c444a88da300fa 0xc2c108883d19ca 0x8f619883370672 0x18a411e86b90991)) (q (w 0x33409a8b0b0ae2 0x231c42180d501a6 0x51c5968821029e 0x81c7278da2847b) (w 0x1e8436082c104aa 0x2bec3a786c70892 0x210c49088711332 0x2cb43248821118e))))))) (q (q (q (q (q (q (w 0x2dc11e86b98056 0x8f60a3814f026a 0x30fc1a28e751289 0x240433f868703a6) (w 0x368c3c680fd009e 0x6043fe8b2d15f6 0x1b04348839b072e 0x26644f1874f1596)) (q (w 0x248443880b7058a 0x210c06a80cd026a 0x51c410814f118e 0xac11e88af1266) (w 0xe5e0668796809f 0xddc044808f0359 0x1e3435e89f711de 0x2dc1cb89010202))) (q (q (w 0x22bc421813510e2 0x3b9c015804f047a 0x51c5968843026a 0x112418b874e809f) (w 0x22bc32488c715f6 0x33409a86771406 0x13c421814f01a6 0x2e9a027c147165a)) (q (w 0x1a5c1df83bd040e 0xa2c41540cd8e36 0x251c1838910835b 0x32bc2e489951b4e) (w 0x18bc26383d90806 0x42c06787fd0c52 0x2b24490800d0b06 0x128c027852b0a66)))) (q (q (q (w 0x3aa43e1423d8056 0x8f4480804f01ea 0xac03f82fa81eb 0x85c1378e5a85f7) (w 0x2cc0568b390266 0xbec3ec819d007e 0x1f463784c501be 0x2bec360846f09da)) (q (w 0x266434a897d0d86 0x231c299892110e2 0x210c08088430996 0x14ac11e89011222) (w 0x3d4251804f1592 0x2ce7a988af1222 0x114c07ac395128d 0x14cc4218911031e))) (q (q (w 0x231c251804f0a56 0x4ce4a2823d1202 0xe543178deb0ce9 0x251c25182e10c52) (w 0x22bc0598132847b 0x14cc11e88c68167 0x128c059804f0a56 0x18b42f0838a8167)) (q (w 0x14c40598009108a 0x32bc006804f0946 0x2ce251804f001a 0x3bfa099c77d0b61) (w 0x118c4bf423d80ee 0x1b0c751826f98fe 0x63c48087fd01e6 0x31bc3a742fb9222))))) (q (q (q (q (w 0x19f21cbc8c70c92 0xebc2a287fb06b6 0x3460c80c9033a 0xe6e02782d30012) (w 0x266439e84dd18c9 0x327a224c8ef1266 0x1126006844903e2 0x396c0f188870535)) (q (w 0x1f6470780830892 0xaec1cb89470736 0xb4c48088ef118e 0xd6c4a243979086) (w 0x14cc2a287fb1aca 0x6744a383af072a 0x1c1c5e184371042 0x132474e8afd0b96))) (q (q (w 0xaec0278843072e 0x240068c190192 0xb4e16980b3118e 0x207c15282a71511) (w 0x20c1ca89c907ca 0x210c4a389110202 0x243ec8a7302fe 0x23bc463892110e2)) (q (w 0x20821cbc02b115e 0xe6e0bf819d064e 0x247c4108b2d064d 0xaec1cd8129007e) (w 0x240068c190192 0x210c08089471086 0x3460c80c9072e 0x39c45788c70012)))) (q (q (q (w 0xb9c17f82ed0382 0x39e48082d30166 0x14cc4888ea315b5 0x13c6d3875d0a56) (w 0x3082073c0e701ae 0x306402780e709fa 0x39e06b8009001a 0x2a2c0048c190a5d)) (q (w 0x13c06b800d1592 0x40436142d381ce 0xce462383bc85cf 0x16742a384c30cce) (w 0x1fe41498945039a 0x14cc15d8821182e 0x15cc1c68947115e 0x1fec17d8842864f))) (q (q (w 0xc9c46c815f1ad6 0x3d4c5648bf90be6 0x210c74e82e6864f 0xc9c1cdc4c9072f) (w 0xb5c54580c90166 0x32bc47782dd115e 0x39c16989011ea6 0x240068c1901ae)) (q (w 0x91c1cd4327809e 0xb744578f53064e 0x13c06b800d195e 0xb4e169890101ce) (w 0x6b600682dd0359 0x2f7a193cc6f0d71 0x19e43498a711bba 0x31bc0ad439b8056)))))) (q (q (q (q (q (w 0x3b1c4f2865c87cb 0x23444a24449928a 0x14be085852e88a7 0x2cc54584c70c95) (w 0xe1416b82d301ae 0x89451944c7809e 0x13c27e855d0716 0x2a2a324c27b11de)) (q (w 0x22bc3fe831108a6 0x192448081011ade 0x1d74421855301d6 0x23bc4cc86c11b4e) (w 0x11bc14e80b488a7 0x114e7a984528c93 0x114c2648bd3195d 0x14aa229c04f001a))) (q (q (w 0x2cb45d2464b92da 0xd7c2244677915e 0x2cc1d88ef10672 0xd7e01e81bf0382) (w 0x2f0c6d3879f01a2 0x3a7413187fd0b96 0x2f4c2648843098e 0x1b04229849f1202)) (q (w 0x98e02788ef1332 0x131c67a83ab0ced 0x114c24f890101a2 0x3a7442189990d82) (w 0x9041c544498992 0x2f4c13184491cb6 0xeb46f84263809e 0x9542eb4677838a)))) (q (q (q (w 0x81c5ca84650be2 0x9ec56a86c31a5e 0x11244108b2d1e62 0x19dc72d82ed0756) (w 0x131c4908871128e 0x1e0c3608da70e22 0x40426d893b0cf2 0x210c13181ad115e)) (q (w 0x114c24f89010912 0x13c47789990ea6 0x1f640f38a908893 0x1b0c69784c900fa) (w 0x266436088ef072e 0x1ff21cbc8430202 0xe5c7a6835f1b32 0x40426d83770892))) (q (q (w 0x210c13181ad115e 0x34424484c7071a 0x1c44229849f1202 0x26643a98da70f3e) (w 0x192c16940d1809e 0x13c26380d101ae 0x39e07380d18166 0x23ba0d6c5671275)) (q (w 0x1a52131c84305f6 0x77c23883eb0822 0x1a2c34686d71e16 0x1b0c09f808f04de) (w 0x266439e855315f6 0x8040c782d38056 0x278c58886910646 0x23bc4908871016e))))) (q (q (q (q (w 0x34446382c51222 0x210c48081010166 0x424188867c85f7 0x39c13182fb115e) (w 0xce47938b6885f7 0x3646ad80df128e 0x2dc0068981064e 0xbec24f80e7009e)) (q (w 0x231c0598da70e22 0x3c45d640d981a2 0xd7e45788430ffa 0xd7c75280df064d) (w 0x231c02780b701b2 0x127c07380b301a2 0x254c5d2404f85f6 0xac42640b3873e))) (q (q (w 0x3460158684816f 0x1a2a002c02b0009 0xac34640d98056 0xbee01589be81cf) (w 0xf4a1afc02b0a81 0xac39343978056 0x1126015885e87a7 0x1b22229c02b0e51)) (q (w 0xac33f44c78056 0x175e01586828a83 0x14fa31fc02b0c7d 0xac5f0453f8056) (w 0x19de0158c368c97 0x6d233fc02b0f81 0xac5a041b58056 0x1a160158b8e8d07)))) (q (q (q (w 0x264a2a7c02b0a9d 0xac6da468b8056 0x1ae60158b928d1b 0x14da2c5c02b0b15) (w 0xac35545378056 0x1b260158b428d57 0x381a375c02b1bc5 0xac12b47278056)) (q (w 0x1406015850084af 0xbd22e1c02b0b85 0xac78342f58056 0x5e01580168e53) (w 0x141a3d0c02b1c09 0xac78545078056 0x1fe60158d4e8f83 0x32da17bc02b05ed))) (q (q (w 0xac69247fb8056 0x2060158080903f 0x93a415c02b1885 0xac5dd424f8056) (w 0x1b6015806c909b 0x11da03fc02b00fd 0xac71a44778056 0x616015818490bf)) (q (w 0xc1a23fc02b08fd 0xac34f43078056 0xae01588b08d3f 0x221e2f882071729) (w 0x2aea458cb330641 0x13c3b248d1829a 0x237e777858291b7 0x5c3da804d02ed))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c38d898d0d52 0x22bc3fe855f14f6 0x4540878533065e 0x160c2958ac901d6) (w 0x13c24e88711242 0x5e0c789d909d6 0x1d7408f81570abd 0x60435e89510d4a)) (q (w 0x63c1a080f111fa 0xb7c08a8336823f 0x3974584894682af 0x208408f87fd12ba) (w 0x244400b8135029a 0x55c45789d909d6 0x5e421849d154a 0x13245f6888b163d))) (q (q (w 0x1f6427083e31446 0x3d4c08b8a9307ba 0x14cc55d88ef1086 0x2b240758a47084e) (w 0x237c3b285310a56 0x127448880171dde 0x11840bc4017809e 0x47e089821c822f)) (q (w 0xa120abc1c511b1 0x5e40c0c3bf06d6 0x172c360871b0dce 0x1224172421d9332) (w 0x39146898846865f 0x2314743893e86d7 0xc8a230c941115a 0x13b41af46a5858e)))) (q (q (q (w 0x1a544b9841109e2 0x369c3ae867913a6 0x1aa6668856286bf 0xbf43dac25d15c5) (w 0x29743f9884b08e6 0xbf60c78f3b12f6 0x22d41a1890710fa 0x236624e852a8fb3)) (q (w 0x2d5246fcb670085 0x268442448e18072 0x15c4311877891d3 0x23fe6e48cb091fb) (w 0x1ffa485c14b0b0d 0x3ac2a9491b826a 0x247c48d8122923f 0x132448dc8cd0906))) (q (q (w 0x247c11c8126923f 0x21244d8857105be 0x11442e54923919a 0xb7c0f88a0301d6) (w 0x17640ae49258ae2 0xce44248923124a 0xdf2491c8cd1362 0xe0c5e9815304da)) (q (w 0xb7c48d84c9048e 0x54e4248923119a 0x1f45a48c150905 0x1c444a8884902f2) (w 0xe341368135077a 0x246e1208a9b1576 0x247a491c3391601 0x34b44ef491f86ca))))) (q (q (q (q (w 0x27cc19889cd1a72 0x241a492c91f05be 0x3ac079889311f6 0x2aec1c6813509f2) (w 0x200c11c891b0706 0xd541ad835910fe 0xd94492833902a6 0x23a4424891f05be)) (q (w 0x28444a8f4282a7 0x299248dc90708ea 0xc7a48fc4050882 0xc7e1a1865d0c2e) (w 0x233441381450895 0x185e1c68391074a 0x212c1d3834d0d0d 0x369c3888be312b6))) (q (q (w 0x249e04b8982924b 0xef41b8833914e9 0x1aec4a887070e22 0x1ae4421492b82f2) (w 0x2484463838f0d0e 0x14c1b8492f90e2 0xc5c57d493d86de 0x357c2af494f8e9e)) (q (w 0x1c644fd89cf09ae 0x150434349638e22 0x25a62b78a4292cf 0x20c24b5c09713a9) (w 0x1c47824973831e 0x39cc0bf80b11d86 0x2c64d6896b1e06 0x20a47228ad10a9d)))) (q (q (q (w 0x26643ce873d0ea6 0x2c22a7c3eb09e6 0x11f2058c9ad0eae 0x256a263c4c70e82) (w 0x2ea2036c3a900da 0x4d40bc43a98bda 0x11561f584548e83 0x22ba4b5cad11091)) (q (w 0xe0461649859cde 0x2a3c4e1839e8703 0x11a421e8694930f 0x10f64cc873d08e2) (w 0xef2234c7210891 0x1c86165834705e2 0x2fac4c4cce90991 0x3b406c498f853a))) (q (q (w 0x26564ab84c89327 0x2e52083c5d7020d 0x26d41c7839103fe 0x16a24d0c39f146e) (w 0xc222d4c1f507fa 0x2c24d1c10f0072 0x3d2461f40b18566 0xc2c17f86289373)) (q (w 0xc2e34681b685ff 0x375a396c5d70e59 0x754343858b0d72 0xa1c1168227039e) (w 0x26fe2e586e7050a 0xf624e1c9590989 0x10c42c349cd87ee 0x1086262842093a3)))))) (q (q (q (q (q (w 0x243c45e8ec10b95 0x27e61ee8aa093ab 0x2a8424e8ae707b9 0x6cc0d889b293fb) (w 0x281e2b888829403 0x3c9c4d688e107b9 0x1fa44ec817f164e 0x13142878f2691c3)) (q (w 0x23864bb89d911c2 0x270e79389c312ed 0xadc6cf8e3d0015 0x169c2b98f531722) (w 0xc4017810f000e 0x2d44292845d04e2 0x53447085cb0dce 0x1f414e80970992))) (q (q (w 0x1dc05a89c3015a 0xe40bf897707ba 0x2f12138c9ad1e4e 0x149422e82710c12) (w 0x2d428889c316a2 0x25dc1ee8077015a 0x26b4793803902fe 0xade15b8f5284e3)) (q (w 0x5ac071826d0016 0x1dc05a8271133a 0x25dc4e1817f07ba 0x5ae79389ad0072) (w 0xf6400583f90f21 0x2b2138c07700ea 0x4c40728271111e 0xe40b589a30256)))) (q (q (q (w 0x3c9c4bb89ad021e 0x3c24486416b82fe 0xfe64b988bc84e3 0x18264d680391e4d) (w 0xa6414d82170fed 0x23863ab8f528f23 0x5ac0bf812b01ca 0x43c4d689770c12)) (q (w 0x142c47040e59e4e 0x3c9c072816b135a 0x127c0a3852881cb 0x4ac66b81c68257) (w 0x1322095c97701ca 0x208c17c83b9137e 0x5bc11286751756 0x1d3c32b87ab02e2))) (q (q (w 0x20e41ca82c51b4e 0xfe44bb88611212 0x16dc5b6416b935a 0xa7414689ff04e2) (w 0x2b405a84c900fa 0x1c40bf87570162 0xfc4bb80e5038e 0x3b7418989ad1e4e)) (q (w 0x2c607281c702d6 0x3c1ad82b50cf9 0x38f45bc81311376 0x5fc05884b50222) (w 0x15141ee85430a66 0x26b479384c5007e 0x71c0a5812b10da 0x338a058c97701ca))))) (q (q (q (q (w 0x42c06f84c507ba 0x3c9c09585450162 0x2c647489ad12ee 0xf6401f88e10159) (w 0x1c403184311c76 0x26b44bb8f2702fe 0x131401f88908257 0xc041d7416b8a8a)) (q (w 0x127c752816b02d2 0x5fc09581c701be 0x26b44bb8f2701ca 0x52c0a381c68257) (w 0x3944bb80b10256 0x11ac32482868163 0x26642e5873d0dce 0x51e1ca8d648257))) (q (q (w 0x1e5a0b4c68f08a5 0x219c264416b8216 0xc0615984c8851b 0xfc55780631c85) (w 0x2b2429784c5038e 0x53424e88d910da 0x25dc79380e502fe 0x5921d7c0b1135a)) (q (w 0x38b2235c0e30756 0xeb409781c70292 0x2c4072817f00ea 0x4be4d689771e4e) (w 0x52428789d107b9 0x142e4bb80b11e4e 0x52400687b1075d 0x2de2006c0b112ee)))) (q (q (q (w 0x4bc007800d0222 0x142c0bf8f27135a 0x3c9c4bb814908d6 0x294a006c17f0162) (w 0x3c01e800d056e 0x2c40bf814908d6 0x4bc4d689771e4e 0x3a2c10b875e801b)) (q (w 0x11ac0b38011007a 0x71c0a2810b01be 0x2c4072817f001a 0x4bc4d689771e4e) (w 0x4416b80e0801b 0x37c671803d07b2 0xf7444881450216 0x340388077038e))) (q (q (w 0x3c9c4bb89ad025e 0x3605880e502fe 0xdba01ec2570b95 0x1a1c1418227062a) (w 0xcec1da85c31022 0x1de37383b9067e 0x2c606887330859 0x1f0426c84050ac5)) (q (w 0x192a068c5390d16 0x7413440df811e 0x1541bd401b8036 0xb1419140e180a6) (w 0x4be15684c881cb 0x13220b3c2390991 0x2ba426442179942 0x8e61ca8b88844f))))))) (q (q (q (q (q (q (w 0xade4c68c790991 0x1322137c26f0d85 0x254c46443af9432 0x1c3c264446b9d4e) (w 0xf141d686128a17 0x27dc18f84d6878b 0x157a18fc9650d22 0x129426445c392ea)) (q (w 0x239c42c891e894b 0x74137897d12fe 0x135c57d86c3009a 0x31fc00ec9990ea6) (w 0x239400e84d88c13 0x19264cc8f0f0ea6 0x1924475826f1219 0x8343a384488c93))) (q (q (w 0x274c208853508e6 0x19e44be897f13ee 0x15422a470f93c6 0x3c640fc808902f2) (w 0x27dc4e9841108e6 0x25f44bf80ff131a 0x3c3c2e589e30cf2 0x36436b441187d6)) (q (w 0x206a0efc1df0e67 0xd74720475f8766 0x6dc1c8820886bb 0x5ec07f80d90a82) (w 0x1d9c38d898d1bfe 0x1e3c2b1813d027e 0x229c3ad87cb08ea 0x3aaa104c8a1109e)))) (q (q (q (w 0x40407245638e12 0x24cc490841081cb 0x278c55185931d8e 0x214c45d84108e13) (w 0x74441888b9117e 0xab615685169037 0x1c446e1875f16d1 0x145e57e87071b4e)) (q (w 0x208e0d381a50511 0x29ca433c7911859 0x40457d48918342 0x6641708a029193) (w 0x281410488b28333 0x1e72104c1d1113a 0x2e943b484f3003a 0x266436082090202))) (q (q (w 0xe54581401d83a2 0x211c56787dc85c3 0x1da45d248e19196 0x1b0400e8be31166) (w 0x7442e5871b1332 0x741708830803b 0x158401f8e30803b 0x247e0ce8533098a)) (q (w 0x19608080651141 0x24dc4a9c02b11e5 0x192632484f310f2 0x19524b9c4890c59) (w 0xb8442444b98972 0x25d614f80cc85c3 0x26762b580e70ed9 0x13224d1cbe317cd))))) (q (q (q (q (w 0x388c4944297852e 0x7c41c088669377 0x1f44c1876890cf 0x3ac03e88669307) (w 0x26643608afb02f2 0x270e16289a0937f 0x245a020c3a70081 0x114a506c8a51d0e)) (q (w 0x194c0f04a1589f6 0x1b4c2d88633071e 0x175c3be845317ce 0xa8400f80e70a82) (w 0x10b40108f009433 0xdb46d8872b01b2 0x1dc44c5436d8512 0xffa395c56f0442))) (q (q (w 0x391c34c872b0d9e 0x1cae2b781f10466 0x2b8a3b8c685131d 0x2b4432d83a70a0a) (w 0x1fb46e08b011096 0x18c46d3879f10a6 0x3bec00945059196 0x3ac08a81131392)) (q (w 0x262e0f88a631306 0x22cc4a68395151d 0x286e0758a62931f 0x261a50ece0f1291) (w 0x2d342334a1f872a 0x7c41fa8ce90526 0x8840e844678566 0x6ba516c0eb0202)))) (q (q (q (w 0x2ab4149872b0332 0xacc0f882330dca 0x228474388f48333 0x2332517c8b911e6) (w 0x28ee46586a715a2 0x290e2e589751b85 0x29264338b19144d 0x29363ff89bf0991)) (q (w 0x3abc14380eb1ba5 0xaec6ae84c91b26 0xce41da83b90e9e 0x172c4c686e7031e) (w 0x29a643384c894b3 0x1b52535c0d90de5 0x29340418e111696 0x1cf445c88bd0f9a))) (q (q (w 0x287443346d59332 0x32cc4d7486783e2 0x227c12481af0c1a 0x1f419c8a270532) (w 0x219c07586c308a2 0xdb2124c5cb03e2 0x1cf409f813d1432 0x1b9c41186c31332)) (q (w 0x1ffc14f82a10b96 0x1f5c1b6c54b087a 0xa8c3ea87d10fba 0x9242648c63043a) (w 0x2bf43ae87930daa 0x9262e485891b4e 0x1f5e23885390ac1 0x1a3c44fc5010ff5)))))) (q (q (q (q (q (w 0x279a50ec7d7068e 0xd2c1a381e117d6 0x1f5c23f87fa94db 0x29b45b48719139e) (w 0xf0c2eb80d90da6 0xd4223fc39501de 0x1b4e16085d7943a 0xf041de87b50cb5)) (q (w 0x233419c863117c6 0x214c2c482b319d2 0x28a429e8d648f6b 0x482536c8cd101e) (w 0x2f8c5f585f50d0a 0x10f4150829f119a 0x1ed42648e6d04ae 0x22e446588bd0a96))) (q (q (w 0x1c6c2e488bf10a6 0x369c3cf875d0b96 0x33a4128894c8f6b 0x359c5f242518566) (w 0x11fc1a886390582 0x2534150829f16d2 0x13242a98093043a 0x4d409f813d04a2)) (q (w 0x21e44798915149a 0x1c6c18985891252 0x1e4c6d387ab0b96 0x7f443f4a7395fa) (w 0xe3c0758b950702 0x114430b887d125a 0x6bc5b483c1077a 0x36b440e82930672)))) (q (q (q (w 0xacc0f88ce9124e 0x114638d80a104f6 0xdb230bc27f0d8d 0x369c3ae88f5125a) (w 0x19cc29c85f486db 0xe543188be31aca 0x604150829f06da 0x172c373871b1046)) (q (w 0x370a1b6cda70f56 0x216447a858b1346 0x268e049808d11ce 0x2f8c6b28a510ce5) (w 0x245c1ca863114a3 0x6041b682a1053e 0x1b9c38d89a31046 0xdb66d387ab0b96))) (q (q (w 0x23d41ca86171b85 0x13241b68a4d02f2 0x1e4c3da8a7308a2 0x9242e58afd131a) (w 0x22ea124c5c90b12 0x1d62228c4eb1daa 0x1c4452846178ad2 0x1ed635d89511412)) (q (w 0x384427f82a710bd 0x22fc51d8a370fe6 0x1a9c44e88cb10a6 0x25bc32d4a51919a) (w 0xe8c42f8ae30ac2 0x22e24b7c97109fe 0x9243e688bd14a2 0x1a6c12c806e92e3))))) (q (q (q (q (w 0x1ae41b780a50fae 0x4fc382869d139e 0x272438887170e32 0x64c1ca8b7111c2) (w 0x1da44a682c508ea 0x1be43c88b30fba 0x2966e18a371169 0x294479406f80de)) (q (w 0x1ae403f406f80de 0x1c2c34386c100ff 0xa9c152875f0676 0x8d406c86dc8327) (w 0x27bc4e280fd046b 0x238409f813d0326 0x1da44a682c5054a 0x24a443c88b30fba))) (q (q (w 0x1cf427584a68327 0x172c4cc897f131a 0x36c452d865484b3 0x127c4ef44a78dae) (w 0x1e3c275878909c6 0x129c06c8049027e 0x74407580f701fa 0xa94153855115a6)) (q (w 0x24b43ef82c50686 0x15462c488b510fa 0x7623a82590039 0x127c2628cd910a1) (w 0x139c3c484e307ee 0x28141a48bc08d37 0x3ac406869b0412 0xa9c3da8d2f1b46)))) (q (q (q (w 0x213c06587cb054a 0x25c41ca82490b92 0x1a1425342098c62 0x82c20781a704aa) (w 0x27145e089d70af6 0x82416283430ca6 0x16242a883950c62 0x9244b8806f0326)) (q (w 0x5d44f742098b92 0x1d6c44a8343143e 0x25c403781930412 0x23d2037c5c90492) (w 0x239c45081938a2e 0x25c412485c900de 0x103c504869e80df 0x194c104c7130962))) (q (q (w 0x3a1c09c8bc113ae 0x20c1ca8631058a 0x1f5448b88a51416 0x20e484891511ca) (w 0x24a443c80810fb9 0x2bf43c9836c8273 0x2043e842a58ffe 0x4e415288e710b2)) (q (w 0x16244b8808300de 0x232a037c2490b92 0xe8c0204081946e 0x28ec580879f09fe) (w 0x18c435388531b4e 0x204020c8cb119a 0x1624040c89d117a 0x172428b40838492)))))))) (q (q (q (q (q (q (w 0x4e6459894d1252 0xc6437388330505 0x154c2e58b010cae 0x253416283950272) (w 0x24a443c88f31166 0x1dac3a486168273 0x67c342839709e6 0x2e7c3eb854b0a6a)) (q (w 0x29545048965139e 0x1c4438987150e32 0x19ca0cfc631114e 0x81c5ca82611bd6) (w 0x67c5f18b7116d2 0x213c45a83950c62 0x67e2e48589114e 0xdca141c3c70b0d))) (q (q (w 0xa0c09a8503052a 0x74441388d3098a 0x27ac21b81cd01d6 0x1bdc38289b51ad2) (w 0xd0c16283c10e22 0x2e540ff89b8852b 0xd0c0508391071e 0x129a153c92d10fa)) (q (w 0x7c0ff825501b2 0x1c144da8d6906de 0xa9c1cf87110dee 0x17242c4813f027a) (w 0x24b443e8343058a 0xdcc0448234854f 0x1be4360870702f2 0x2e540ff8c3f0dfe)))) (q (q (q (w 0xe441c780f701fa 0xa541538987119e 0x2842e4887d125a 0xd0c16284c90566) (w 0x15ec073868a846b 0x4f40d380fd09fe 0x2f0432989d7027e 0x18c450f89c513de)) (q (w 0xb141a18235072a 0x4e42e482a5033e 0x92403780a10106 0x14e4532406f8b12) (w 0x4fc07e868109fe 0x27bc52a8bc113ae 0x1c441628395143e 0x22847298b3b11ea))) (q (q (w 0x1bc4738859145e 0x1be12480830272 0x194c4eb813b0411 0x18c450f8e871782) (w 0x245c4528a0b072a 0x20c0378909122a 0x1dc2037c67d0492 0x11cc12b83390692)) (q (w 0x3cec2e582fd12fa 0x14c14440838b12 0x39b4041413983c2 0x214c45f872b0992) (w 0xbf20cfc8cd1196 0x74445d819f0d4e 0x214c03785890e9a 0x67e46388bd1196))))) (q (q (q (q (w 0x1f7453c80710bc5 0xa741518435150e 0x7340fa89e7163a 0x16dc34c88dd0826) (w 0x2c2c53b887507b2 0x1c63a6856f15ea 0x24c03881351499 0x1cac4a684c9072a)) (q (w 0xbf42c589ca80e3 0x1e7c37389bb1046 0x172c07f82a1053e 0x9bc3ff821d1b4e) (w 0x1324104c4f30126 0x67c2c480710e56 0x1c6037874d03a2 0x1d7432587d70f81))) (q (q (w 0x9bc6d38afb011e 0x21e44a682358d86 0x13cc13742499252 0x74403880650492) (w 0x19f40cf806f0e9a 0x162c1a48be680cb 0x1ffc10e8b0101fe 0x2c02038c0930aa6)) (q (w 0x132439582499416 0x245c0e8839500e2 0x21840cf806f0e9a 0x244403289151212) (w 0x3854342406580ca 0x14d45f38beb0e8e 0x370c44d83490ea6 0xe5479d87f3181a)))) (q (q (q (w 0xa5647a819f89e6 0xa9e473885911e6 0x103422084691739 0x197c2d687030912) (w 0x27ec4b289cf15de 0x1c5438c862f0c76 0x16245b48ad70e22 0x1322159c4f3072a)) (q (w 0xacc72982a70e56 0x239c3a688f503a2 0x107a153c8f31172 0xcac60c8b4f150a) (w 0x15bc11087ef0d6a 0x239415388ee8443 0xc7a032c06f00ca 0x2dd44b4406f8202))) (q (q (w 0xa9e2b788750932 0x14cc4748395173d 0x135c277888c8567 0x4f4295848905ca) (w 0x1b047578135027e 0x106218fc9990ea6 0x2b441dd865b0582 0x5bc52c837104b6)) (q (w 0x35943398447063e 0xacc47483950c62 0x1c443cf87ab0d2e 0x119c2648da70b96) (w 0xfe479381d10b12 0x218400689ad166a 0x19444c818f1212 0xace032818f1222)))))) (q (q (q (q (q (w 0x12d450581011755 0xfe40e882b3063f 0xace032818f001a 0x23a428f866911e1) (w 0x25dc299854307c2 0x35fc3388b8a86db 0xe41fa8b070f9e 0x29121b9c56f189a)) (q (w 0xf643ab839787f6 0x12dc53b8373054e 0x218c33e80390ade 0x5fc1b68cd9126a) (w 0x26b44bb83f91e4e 0xacc032800d031e 0x37143d586c880cb 0xf3c29c86311b4e))) (q (q (w 0x29b445e42b38796 0x24c04d436d9196 0x13247348d6511ea 0x1a5c14e833919d2) (w 0x172c4ad8b010d82 0x194514809b9332 0x359445a43738a66 0x378409d8a8f131e)) (q (w 0x28a42e58b010d2e 0xdce1b9853306da 0xeee46587031179 0x23cc49f809314e1) (w 0x243c6c98a70878f 0x1b9c1dd83c70e06 0x13246d385cb0eba 0x1a640e889c7039a)))) (q (q (q (w 0xf1e2b687870b6e 0x8d21e5c8bb1475 0x22cc48a894d0202 0x28321f0c92910f2) (w 0x1d7451783e10e06 0xf2c209cda70e22 0x15b43c383c703a2 0x391c26443c780ca)) (q (w 0x257c2878b6a8833 0x251220fc3f71222 0x107c0e889110e06 0x202a20fcda70eba) (w 0xf1c20f8da70e22 0xdce2998373098a 0x2cd40c78147122d 0x51e299837307f2))) (q (q (w 0x10f441188191431 0x4ec09f813d14e2 0xa9452680930a96 0x369c3ae85891d02) (w 0x297a1b9c5cb0dce 0xdcc48788170276 0x33a42648e6918e2 0x2c0434b829d0672)) (q (w 0x28a42e5809b12b6 0x244a04dc06506da 0x21521b6c3d70f0e 0x1f341c68b571baa) (w 0x38446b284eb08a2 0x293409a88bd12fa 0x3b8c34043739196 0x2d5c42a84890092))))) (q (w 0x80c27584511de6 0x1a2c34286b10ef6 0x5542c4811106e6 0x293431888bd117e) (w 0x278c3ca8da70f3e 0x2039196 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,1805962143481282566),(5,98967590600839),(6,1761313),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(11,131955825270898),(13,517972787932028935),(14,41209840848172371512224330795100397585),(18,1277980),(19,1080993118353334442),(20,15975272211790069760031),(21,282281462007011051268118667286),(22,1058448728514551943),(29,9150643533480057020530),(30,30224916589484681816432654),(32,5030498150410596429624253637599264),(33,1017931725769457778),(35,1121522765482598514),(37,118209714733110),(39,1966227),(44,1121499123901980838),(45,1062978719843836079),(48,63472184558449734371762190),(50,1117021915707818015),(51,8855495628299160346738),(54,37782621648639761320222746),(55,127243907144467899847467039),(56,20106601892632663079181060334483144735),(59,589421233734336549391709442841101262397458),(60,5276039047449000796182),(63,7890565455356656166736593024065546),(64,74960263824620789730590752),(65,172871438969338810334984406689339672067812564505190414),(66,127001244287006),(77,614088081814644401106191646751),(78,6899902034917157068915),(81,8670987630975894544551),(82,819721656594726944),(83,842269347316768798),(84,65288783350142316842197135),(85,792711609139134497),(87,1085494515534733454),(88,32039338462675541940060166),(89,36573216047057574356574222),(91,264949393471234821048244518918),(92,8597218666330316988586),(93,68726725247035),(101,119309226369078),(102,8782565638935489725668479102959648),(104,67797768039999964398932169738355474454),(108,1823976541990764550),(109,175934544412704),(110,8671010148973494280327),(111,123615579906890551015989263),(112,58830448975883),(114,93695994163116321102151711),(115,1841990940500246534),(122,16106627131),(131,212942008510136900825406062598),(139,86441184830811531334901786),(140,9187518983037898793074),(143,1040449723704696946),(144,563016481593196636),(145,842273745968218226),(147,69823841746828046554751146),(149,3245544581513081584834207688212494),(150,2176968032515577339926),(151,132503030833198),(153,1837526379173314600),(155,11621714496409299034126),(156,50184320121860138040179832348880232454),(163,9150625513582378246175),(169,102816619135090),(171,8670811987840976789619),(172,7932937721842857205875),(173,72541305038460888046321678),(174,70729097265501268822294642),(176,123323051687096784127180818),(179,102815948431406),(180,247613398103517349159771635746),(181,1035946122064060530),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,1288046537603203086),(192,792372901218956279758641651726),(194,52174227224088951577941800193437548550),(195,69823804974938738677637293),(196,1116996623853338792),(198,1116995523670302840),(200,10470228001),(201,284758249259557378852057890848),(203,436897547668365329),(204,614091105789413929959304601714),(207,170161290346347790728073603044439086071839),(209,1035928528602734689),(214,1080992561147732067),(215,94018043199622),(216,98416089710726),(217,124804368777350),(218,18943669410320545996094440448819847202),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(225,9187523502030688821363),(227,80273610948641),(228,36573843362474465589395478),(229,194621209362531),(232,1753174),(238,1058464120469282930),(239,252553672137058329290067755014),(240,10847144912192706764806),(244,1121499123834757255),(246,1040455772226789511),(251,117657945448526),(252,2332724718724998253256490438705158),(253,74961887160650264221007992),(257,1520408451358657244650669468732975245790226532439647584287),(260,41208522293463521587571832957775904799),(262,103375628089503363965288518),(266,684626314170916880),(267,842268248410013742),(268,13651540942794041221170),(269,9150643509288452178040),(270,2176931999320511864846),(271,8597025012095827361942),(272,1058472920454979698),(273,75264635128894884081279129),(275,1121523314097201198),(281,8892371076209278574706),(282,20771215915286340353956066274958368790),(283,10994736881380184383498),(284,562982392705581081),(285,96218878451851),(286,61964384938171274156474513),(289,53330005327897),(292,1116992769588953120),(294,837765199746654346),(295,435578046205519662110949182453532078579718),(296,53174150465735261684349999300882161696),(299,1072086298937728802744458010638),(300,64983341832968020840144913),(301,1414190210337841178),(303,608052477799702617),(305,16107880600),(306,1053939631262097546),(308,517972787932479526),(309,1058470170803470504),(311,29319698144468330805977110),(312,15435874337),(313,70729023460508926341406892),(315,16108069005),(316,1085495068377850032),(321,8670960624772433813658),(325,131953946189999),(326,1085460978416574510),(328,68722698215453),(330,164715609117155298397265129847542427942943),(331,96768432914478),(338,2454456320291185470156363392090143),(339,8671010163267883942002),(342,8892366574258851537069),(345,309521584070616984753105723469),(346,72845455256526777952116872),(347,15975664037600491200534),(357,11289668611578937106450),(358,11289920813158069854226),(359,11289920815357093109778),(361,1115169303941853391809273635642691675551350802),(362,100617462112370),(364,102816485367922),(365,15053101674829869383732),(367,102816619585650),(368,1116992767105695774),(369,102816350888050),(370,47834259308566),(371,391843406298734606),(372,950359589014364275),(373,837768498751094899),(378,1022662088029581465168818470943),(379,3166841946426044148029137236295895989476368410),(381,1012721393541430119660534218762),(382,2454424131129564483342029243564063),(383,115461137539186),(384,132503030603822),(385,13208332681419567013961),(386,136353804157017),(387,68457777371357753251562782948707270681),(388,7969808679346279465096),(389,2028369720335754596056372753874959),(390,121508719665298),(391,136353804386393),(392,1121496924475826326),(399,614073269853524612327554687007),(402,113648177592672550789120056),(403,1080966175620227090),(407,116004315774998),(424,614054529363309102598229131288),(430,75263602079690012673384598),(431,20605062415813225906826670323599138844),(432,130872971697813208642543630),(435,1058466873074098291),(437,74960115845328837609259038),(438,596757829619414444837667676275),(442,129207381745803),(443,131956831084615),(445,58830449360938),(446,851283145722814619),(448,1040432131384664214),(459,72846304000435343800205447),(460,11585118260682304167978),(461,17780452830676257372643791779796344850),(462,14020088509751536082989),(463,1441218405239021600),(468,1067416340786896938),(471,9150666051479267237934),(477,106394622548868041376481312),(481,15089589791725851959306),(482,68613440133636077340803186),(484,1121499123834781831),(485,9150548933146991026234),(489,1824012830304206920),(492,14228750536),(494,119311441690777),(495,118211661627592),(496,614073270037951516269957349407),(498,72542412068292992595918862),(502,13318999609771288756258),(504,12027664488512367419398),(505,12027736546106405347334),(506,8892371075658583056529),(508,12482723873),(515,113652235457531251960594505),(517,435807185773817442327222927495),(520,19109741775214669350266416369177460767),(521,614074481251189918435299819551),(522,4026990640),(523,75264487744112170787610739),(524,1040455772025577518),(526,55617339480852335115362330),(528,8670938101276738822258),(529,127007083249801),(532,136903762043084),(534,1486246156249423882),(537,1062978718434410635),(542,436892599731879950),(546,921139219441970303187357696050),(548,1747451636638908488),(549,71031328720404924974973062),(550,12986944725439192760337),(551,6825511497648914481166),(553,1837523629186318408),(554,463918595677175822),(555,97315168149536),(556,13872496542763081728041),(557,102816485187731),(560,96723216208175473514856480),(563,596756922297666755833250324595),(565,581888342202947982872447025183),(566,1504245711217672206),(571,2535600812172690388554471153336337),(572,824254950284402785),(575,6277727068405099112468298593560301573808525523314583007248394),(576,1035946124077547667),(577,102816619053134),(578,16107839632),(579,896319142465953906),(581,1085494518957351078),(583,1522263958689046546),(584,1522279351851835410),(586,9150666050926557913120),(587,18136064199188913963876374),(588,14295916658),(589,116010826260627),(590,14430134386),(592,106390084357094681826557981),(593,14161174642),(594,8855495628299160141870),(599,10551893412126692425745),(601,69520023853915803237687393),(602,12214255649),(604,421967084667289578646179748031015021772834),(605,14832836817),(606,126458267345050),(607,842273745229897842),(608,134152364900451),(610,14832697501),(611,30226687643574785622474768),(612,1425454),(613,136903761952921),(617,1378133375638200343),(618,1540279456911474758),(620,1540279456911376406),(621,1540278906820018198),(622,16107307089),(634,98968060395688),(636,2213861508018545573910),(638,1040449725516693654),(640,15052993577442018426905),(641,2066251526631850197006),(642,5030498141344021775945552953245728),(643,297135835857889432578000748568),(644,1058472919313989746),(645,1058448727105191982),(649,102265050841121),(650,487304289940056460222226387314046782455842),(651,309519770349819125342000234528),(652,8671010165468786425970),(653,842273747646120104),(654,6899906535768945041562),(657,1121499123834855559),(659,1012672735531866478068896120864),(663,8154429269961918849171),(667,15052993577442286829597),(669,2312442299146564760276648040136722),(671,30226687684108831536250908),(672,1751918947952836614),(676,106394622413788640529014816),(677,12987052816778052313120),(678,62476170258210127769589112657001414690),(679,337590350458075875671160952489220783071287),(681,355810211233259542),(683,25841274978329),(685,15089887040847741313058),(686,968374536876802195),(687,1585320401323098144),(688,1585320401323032608),(689,614090803558139171936910303347),(692,194620672491619),(693,194621209395299),(694,15705333875),(695,129208120270962),(696,15705358563),(697,15436898419),(698,9150602976892342558834),(699,8523238036351483216022),(704,6899911046515666370695),(705,118207835979890),(706,98967590625448),(707,111064097464474),(709,14351832620417824284678),(711,6863013050369298194547),(713,1612415116274950179),(716,995413728840736918),(721,968374535534567538),(724,1040455773166428295),(727,8892118859784725340299),(728,1621353597059530792),(729,1621361843598065704),(730,1116976276981882910),(735,60150102410084754279964678472482504744),(736,128655411011631),(737,1292586425544015904),(738,1117020816129196200),(739,74962256293718157952106630),(741,432),(745,1630361895557537869),(747,263420325755663203587176585869569321004239666320523296),(748,12684034080),(750,80273610948623),(751,8523238035801190350995),(757,12618608874393092939858),(761,1080993118353318063),(762,32947139636544433371283490),(763,1639378441399271468),(765,1085496716369961130),(766,1058458625931436205),(768,117659959230487),(769,131957302050988),(770,130307833176253),(771,131957301805228),(772,3579064714897765163030),(776,9150602992287317287026),(777,6936818041063652671602),(784,134705409581170),(785,124808731189362),(786,136354609651826),(787,134155586650226),(788,134154512908402),(789,1099002567986659442),(790,124258908258418),(799,36272091640008665385730100),(800,13724936101522781667380),(801,123323642009937538569273382),(802,23879015370781403396653070),(803,136905640812658),(804,614087776926471003328047472662),(805,15089702383366206349318),(806,136355885252788),(808,6369444173129812637842476311650351),(810,767611684168065468537604784168),(811,68723436568618),(820,130300517253179),(823,9187519001731743850610),(827,255045873156951779398740230154),(828,424),(831,299613227610234533879222730786),(832,13651153631026661179442),(833,4021867635813772754988),(834,14942425704640249831496),(835,14315123789751604543522),(836,2312442300355490579888528234397714),(837,15053106169082507141192),(838,14942074387581001416719),(839,15089887040847405711394),(840,3449143),(841,3481903),(842,53332488618016),(843,3547451),(844,127008761258150),(847,63140865400600210235890982374546571292),(848,968374537346556018),(850,11437499269896189689875),(851,1116994974383554617),(852,12987156414414096891936),(853,17530678889124769464139782),(855,3318043),(857,3416349),(858,124259243802738),(859,115462278439051),(860,14351814606019314769930),(864,3514655),(865,17594266599438),(866,85767141957691),(867,32989308600346),(868,7707625169460216035147098670899272),(869,8523368657785053610098),(870,963881383482187891),(871,1085494518957334663),(872,3186983),(873,17677838815972499326595821013697190033178280626301599599575072),(874,69822329095778155331059743),(876,3186987),(877,262473513392659557448776220682),(879,2213825487468602064910),(881,463901001343385614),(882,96768768655499),(883,3547439),(885,34456525915544701768908806),(886,127008157278374),(887,3186995),(890,3350835),(891,3383607),(893,247723820377620494),(896,3547447),(897,12987052816778924843040),(899,3416379),(900,41210936217154368306732109274552729631),(902,13208332681418425950255),(903,2535583481012140424776713698328608),(909,3547457),(910,3187043),(911,128657626120331),(912,792374110107909430037184716818),(913,136355885252797),(914,3285329),(915,195612056885992719552767737871),(916,145657469609199642671983077534381105168402),(918,1472695771055865862),(920,3318099),(921,1328580582980009990),(922,130306490867827),(924,1121498023584948377),(925,1693481561117065304),(926,3514703),(928,1288114707726852110),(929,80273610948638),(931,3187027),(933,120960037904523),(935,32989308665882),(936,842266599142613106),(937,3514711),(939,132505379938449),(940,111838108835827811588161620),(941,819734300642762767),(944,810744151738220686),(945,1080990919330308294),(946,131951194357894),(948,1116971880478400527),(951,3383655),(953,3481959),(954,8633913992245169733770),(956,1040449725516931207),(959,48383880593438),(960,3416427),(961,3481963),(963,1085494518957662409),(965,37480722140563735033741346),(966,10551929453568162258970),(968,833264898855452814),(970,3449203),(971,1035946121862733938),(972,824256599686324359),(974,396364600662482975),(976,247611886318976968973818789919),(977,129208119345182),(978,86743637538542289527496718),(979,126455515504777),(980,842273747042107549),(982,1121523315976298665),(983,1441184320109936669),(984,6899902032168378056819),(986,390664928867130294257962794742765569982496),(987,100616656593031),(988,13651540937845836177511),(989,282280554095039643588122443794),(990,16106397727),(991,71946777681972486200700469567958466566),(992,15052993577442018517068),(993,5682034072250747191318),(996,972895730502393991),(1001,15089999657227509891106),(1003,12987070831176561827872),(1004,4340886302836922328684611395772447),(1005,6714970653592272502815),(1010,128657626144882),(1011,1080993112984207494),(1012,118207097659506),(1013,6973711529761297465501),(1015,1058472920454586482),(1017,53330340937759),(1019,98967926169768),(1020,8782565635006407011434389515264029),(1021,1010265462141132823407404638240),(1023,355810211233259546),(1027,1441254139098431518),(1028,32947139636544433706827810),(1032,14351922699557398528015),(1034,195611150781955346336275677201),(1037,614082943879604765019272069152),(1038,1085496714558021798),(1039,5821299173575732080023232848306202),(1041,166029410197518),(1045,30225359365397192252907546),(1046,128104850071694),(1049,7890052946971171092316472484290583),(1054,98967590600871),(1058,842271545871089778),(1061,3758489632),(1062,143617366974359995321851920390),(1067,9187446939189165613191),(1069,80273610948686),(1070,954879131560116373),(1071,309515236545922659105659748386),(1073,80273610948704),(1074,72844680538322124993282214),(1075,69822329095795203936223347),(1076,9187455941986816770182),(1078,118211057238130),(1081,124259646742642),(1082,124259109388402),(1083,1085466478256726191),(1085,100949106358957323512569887),(1087,98967590600828),(1088,1058472920589369458),(1089,1117016966630621298),(1090,282276625233717865230715060255),(1091,20771398481735502201922978649685114896),(1092,3793263735438554786575352534868118),(1093,810745251450986635),(1095,118761685377159),(1096,455612715097517039801888538758),(1097,842273746773524594),(1099,1121511768218574962),(1100,639009),(1101,37783396411922744837668895),(1103,8276094665860160089348510792810521),(1105,15704342561),(1108,109416789487935323655462954),(1112,6288304630892586417713187142393894),(1115,136903627317395),(1117,1117010367815032890),(1120,767597784472799113673240363039),(1124,391843406298734618),(1128,842273747042017394),(1130,247724370401951767),(1131,360331405596942367),(1132,120960708722802),(1133,16107257990),(1135,1017931725500735602),(1140,1015841),(1148,10469621821),(1149,8634044598283698094194),(1150,70730536237639808068935794),(1151,517972787999858726),(1153,118761685827698),(1157,111064097464459),(1165,7895764966532841070609),(1167,7139955403181281157124233328599072),(1169,12415631392),(1170,117270416733627991049125920),(1171,1085463728604979335),(1173,3712091998898230544401024973750286),(1175,594267436158345111372214493194),(1178,120956816351346),(1182,1414163272303001611),(1185,124259243827314),(1188,6863013045421294633075),(1189,1121520564580032626),(1191,18136064266755552825303066),(1192,3383583),(1193,5030334721773229036532871182147606),(1194,569508639874179046496250486899),(1195,1044962120432017583),(1196,118210990121095),(1197,4026925088),(1198,1121514514984001650),(1200,2941215),(1201,97021979058146242017361942),(1202,3449209),(1203,247603725516224686323537100806),(1205,544998782736465950),(1206,134705007009907),(1207,93547158688892175056152168894401340796468004322033696),(1209,124256760250451),(1210,71946777714159531832676183560560132128),(1211,1277985),(1212,571996609764109550677930729494),(1213,66528238829624),(1214,53332488683552),(1215,53332220182560),(1216,1080982120351064202),(1217,74962292934971739143921679),(1218,1080966177365057587),(1220,1040432681274703918),(1221,2765620475205328603722388008714685321067094042),(1222,3547423),(1223,94909827244530060749135898),(1224,11142297321521979711530),(1225,122404993754203550075928582),(1226,1044962120432017454),(1227,846779546565165170),(1228,428),(1229,14206428078128464511811598),(1230,34458297014635613919461382),(1231,6715263409007521685530),(1232,435612939698057066606588923758007199989776),(1233,792318197325614205942454509583),(1234,1040450275608043655),(1235,134150553231474),(1236,11142315338119512449038),(1237,91280762051611474205589518),(1238,1179681),(1239,1044962120431952007),(1240,9150602976892477169778),(1241,1117016964482875506),(1242,1396182408629731366),(1243,1441220604195176496),(1245,206724829847640),(1246,14508844018487257410519054),(1247,8523220016995036815386),(1248,8671014676764995158130),(1249,435612939698094217199404732686791027720208),(1251,1044962122311065775),(1252,2213825479221526577166),(1254,1040449725651321031),(1255,3514721),(1256,923347885311082635),(1257,3481935),(1258,8633913948806540812302),(1259,4612208486565724749856),(1260,118761685311602),(1261,134155586953330),(1262,86322065752122),(1263,80273610948732),(1264,72538648572195291275821096),(1265,420),(1266,131949516464243),(1268,14094123101),(1269,11437373169657520209951),(1270,1445722008624758840),(1272,8634040081488521805939),(1273,842274297670066290),(1274,195611453197918226425913270294),(1275,3449175),(1276,968386080339574898),(1278,1067471319455678578),(1279,463901001410535438),(1280,9150395788766475239538),(1281,1040432131183337622),(1282,1117010367546597430),(1283,9150639029330808291442),(1284,3416445),(1285,136351656443961),(1286,11806735928833190879264),(1287,93468958605373),(1288,66527232204887),(1289,563003285641232413),(1290,123314898163171308555829320),(1291,824241204979908742),(1292,741813904313684329711500221520123655433520597078070411274),(1293,571983612962723730501864210455),(1294,479138343840596640478122039811007288967193),(1296,136904835039334),(1297,23879015370789649801011222),(1298,1085494517078286505),(1299,1040432130981970062),(1300,12483526717),(1301,842274297670320242),(1302,8671010108833265868823),(1303,11807033202148496752672),(1304,1053905541636317214),(1305,8855473083355740102698),(1306,1053968764360220768),(1307,66524144861216),(1308,1053960520640577650),(1309,9150422830153904881722),(1310,74962034734607802572284018),(1311,23878056036510077672480790),(1312,1121511768487010418),(1313,2535583481010775235092725908193312),(1315,118208976740466),(1316,71032915320556843022278798),(1317,94905289007684416478355482),(1318,8523219964218478682138),(1319,13557252179),(1321,6494024117452704669832),(1322,3383667),(1323,136351858475181),(1326,66527433523256),(1327,481918149437284378),(1328,102816753819802),(1329,571983612963129055019895357466),(1330,2028471242300489109506482273075206),(1331,8670938091379456270450),(1332,1040432129304018990),(1333,1382623778508455942),(1335,136347294523422),(1336,11142315338119445266446),(1338,828762947891413043),(1339,132506923581645),(1340,112163743301786),(1341,136349642858551),(1342,9150639005139001606187),(1343,8338770595064497520754),(1344,132506923409578),(1346,129207784136843),(1349,120960373448851),(1350,13651153631026661310514),(1354,481918149437308975),(1355,1080993118353596618),(1356,66528306159694),(1357,8670816494190054449266),(1358,131951059410991),(1359,126458267099283),(1360,118761685434482),(1361,3449191),(1364,131953543487632),(1366,1040428282691068039),(1368,8633859946850014077069),(1371,100615380738099),(1372,1058448729051390066),(1373,842273747041992818),(1374,119311374540934),(1375,124257364500594),(1376,6936818045460960821362),(1378,1121520564311597170),(1379,118211594494102),(1380,14094540954),(1381,517946396431958042),(1384,563016481593032760),(1386,1441220603993653277),(1388,118761685434439),(1390,134702725243050),(1391,1044962121572802695),(1392,10551803340134145040406),(1393,31738066224962816346259490),(1394,1058472919582457970),(1395,15906521293),(1398,6936818044912748806259),(1400,1040455773166362759),(1401,842269349062525062),(1402,1085494518957400233),(1403,1058470171608981619),(1404,1035925232752582790),(1405,17594266632214),(1406,416),(1407,563003285641101341),(1408,4026990624),(1409,1116992767172804638),(1412,563003285641297949),(1413,124257096065138),(1414,7785363769252576936051),(1415,1085494515534741673),(1416,30790016974870),(1417,118761685926023),(1419,1080990366620311591),(1421,1121523315976364201),(1422,1116972981198831730),(1423,968370688653090930),(1424,1044962122311319752),(1426,129207381934285),(1427,120960709116018),(1428,846779546564911218),(1429,1121523315238314134),(1431,12618090908207934595091),(1432,1630361895557636173),(1434,16643981345),(1437,136347294523470),(1438,1121524412602171542),(1439,792729753094414482),(1442,127008760848519),(1443,71032730754029767500349595),(1446,69823362077433436214272115),(1447,1058473471284396146),(1449,792729753094307879),(1451,1040450275608289415),(1452,96723215838844014482128951),(1453,846779546565034098),(1454,963881381267652723),(1455,8523287577596651708530),(1457,2908499),(1460,1441220604195176480),(1463,7896107292887120011378),(1464,1441220604195110944),(1465,63779392733266),(1470,71031291772857637833588850),(1471,12617969311018801094687),(1472,1040432681274515591),(1473,1058448729051324530),(1474,968391028141899890),(1475,8523220017003292156018),(1477,53199119357155448965939336),(1478,13097638680886774136866),(1480,8670987639222433071242),(1482,247603725700719154157431570448),(1485,13651153627726985224245),(1487,14020088512500852293692),(1489,13208413748962376736809),(1490,10551929453568162258958),(1492,517973337956999210),(1495,10551893411576601034759),(1496,968374537145409671),(1497,136354006221005),(1498,64986515114354248252702858),(1499,6715177841165833863197),(1503,11437526291494759424041),(1504,37783396492985339107278880),(1507,116009685147786),(1508,68613440138143526198296711),(1509,12323506031598225670158),(1510,6936818045462168944774),(1511,16711598134),(1512,136351656902713),(1513,1058448728716075162),(1517,100059182391311),(1519,26391433527334),(1521,1441220608355901472),(1522,14020966716625668972576),(1523,14315123789751940145186),(1524,1441184319908610073),(1525,14905419600110645796898),(1526,102816485294234),(1529,411078048925814595148352666896638757109794),(1530,815237854619844742),(1532,1058449279075868826),(1535,14765605011),(1536,1085494518957334697),(1540,1040428282691272873),(1542,28723388447),(1544,1121523865061097589),(1547,103915862761628),(1551,1035946125889290383),(1552,1035946125889290374),(1559,788210208669253766),(1560,131957301944492),(1562,106394622395774242019573792),(1564,990907379225952402),(1565,63779392602162),(1566,517946946456313882),(1567,11437499272096421175334),(1572,8855495625550381531290),(1574,127008760782983),(1576,255041945254986797511415685137),(1579,12987070831177165439005),(1581,1035927976296177703),(1583,13651113095330943262770),(1584,129207784546474),(1585,9664061455),(1586,12322888959833724805134),(1587,8892389092256384262289),(1589,85770296361021),(1590,102265051004955),(1591,131953878859803),(1593,309521584070576447957808676896),(1596,10551893420373096783894),(1598,102265051635847),(1602,98967590600734),(1603,85221816000646),(1604,846779546095444138),(1606,842269899086971035),(1609,1040455773099180166),(1612,102816753819818),(1613,101716571013289),(1614,127004733890631),(1618,100063678767134),(1620,9150634525731381903510),(1623,128656954572938),(1624,13208386729564038815782),(1625,109413756493959),(1628,8634112154473641828406),(1629,31738066224962816346284066),(1630,127008760971369),(1632,111063292403859),(1634,1040455770549117063),(1635,792729753027223687),(1637,788210208870621214),(1639,96768768532615),(1640,79173159493713),(1641,1085466478122491934),(1642,1085496717980590253),(1644,129207381500043),(1646,129758144512139),(1647,1053944579802652841),(1648,1085466478122246174),(1650,1441184320109928477),(1652,1040432681274704047),(1653,120960373448861),(1654,1117024664621359272),(1655,13355929156955920621615),(1656,1121524412870746278),(1657,126452159406151),(1659,213862125977699),(1660,103366957998188231465033759),(1662,4125806661722910743014263376384913609589063714),(1663,8707921672960638042284),(1664,6863017558368784269427),(1665,1080993118353195178),(1667,1116991675178483832),(1668,1053967120931905690),(1670,1121523313090437255),(1671,792729752825946256),(1676,124806650757288),(1681,9150404784419448447030),(1685,120959836577949),(1686,102816284008587),(1688,129206710657163),(1690,1085463728873414798),(1696,2039838),(1698,85222285762590),(1701,1044962121572728967),(1704,1666447868389384290),(1706,203417369329699),(1708,14094123083),(1710,1040432681274720431),(1711,10335526995),(1714,563016481593065532),(1716,11437499272096421175318),(1717,8375664084311025746090),(1720,846779546028318867),(1722,98967590600782),(1723,1035927975088218151),(1728,1035926881885814886),(1731,11437373169657520111647),(1735,2039904),(1736,11843201538727830872090),(1737,6442835983),(1738,126449676247070),(1741,747804643539490373091471999016),(1744,702640713217277984),(1745,10551803340134145040398),(1746,792729753027199111),(1747,413),(1752,549957784193497929607120731413282958934050),(1753,2373289537630070031098943830769682),(1761,68723436552224),(1762,544988887400505424),(1763,129208052834443),(1767,824242854582894678),(1768,287),(1772,59485386955573298366970991795922845730),(1776,1116992773615460380),(1780,6973711533059362496566),(1784,842272098311438490),(1785,1116958681439920143),(1787,68172875292687),(1788,34457485285851971472023562),(1793,108202661326189092844003375),(1796,8670811983992618975386),(1798,11878760480),(1799,9866182799),(1800,436899746691670033),(1803,1085496717980688557),(1808,16107405373),(1809,206716307021912),(1813,990895282450432033),(1815,1441283832623333408),(1817,102814740168782),(1820,96722773211589328304013344),(1822,55315034689386229911437448),(1823,86322065752142),(1826,136351656124446),(1827,1040455772025577647),(1829,13872496536165609562167),(1832,851283145185796126),(1833,136351656296505),(1835,4612167936026800947247),(1836,824258249557745814),(1837,131953476337832),(1838,136355549462585),(1839,9150638968851158327395),(1841,108203104088588605979025455),(1845,1080992565912002603),(1846,102258474082319),(1848,1504280895925338182),(1851,1116976276981882958),(1852,9150422813660022513722),(1853,1747464832456163372),(1854,1116976278793887833),(1855,1116978477548707933),(1856,85768417288270),(1857,131951865110621),(1859,11806479223651947700256),(1865,1053944575707963435),(1866,8634112156672665083962),(1868,1058470170803527819),(1869,11843201539279130247199),(1870,16106512399),(1872,972895730636382343),(1878,12618117929806504124441),(1879,10551893420373029634070),(1880,117656066662489),(1881,1053910490243981411),(1882,1116978479696125980),(1883,136349643407449),(1884,32947139713105627372126242),(1892,968376736571383955),(1901,2312442300355490579888528234397719),(1902,16106922017),(1910,1058466872469971101),(1914,1035883992542601231),(1916,131944549703695),(1918,129207784300683),(1920,12322780866295170981919),(1926,563003285104230429),(1927,463919145969901590),(1929,842273747780182166),(1931,12683968544),(1932,12618036865563303231567),(1934,66498484090639526938230929),(1939,1245217),(1940,1085468127255675049),(1941,432371404898557974),(1944,1441283832623267872),(1945,1080889751239909398),(1946,238048294338592),(1947,52174349017582079009859655311515041832),(1948,136349642858526),(1949,544988887064903712),(1950,1837534625711849512),(1951,14905446625006609326090),(1954,343),(1961,1966113),(1969,783685163061567514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561603 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c45d873b1641 0x1e7c5f1854b0a0a 0x18c46d3871b139e 0x22f446685cb181a) (w 0x15b42c488b91196 0x14ac4e883de8407 0x7c08343738296 0xf7e26f8b0c878f)) (q (w 0x9440bd80eb10cd 0x11b439f871b131a 0x260c1ef8529084e 0x391c0f8813507c6) (w 0x28745b442519316 0xf1a20fc7110eba 0x24c2a98a7108fe 0x4fc09e82510992))) (q (q (w 0x24fc4a68a4d072a 0x24a443c88f3122a 0x1b9c189856d0b12 0x1dd2128c4cd0b96) (w 0x14aa034ca2700d2 0x391c23c813507be 0x7821e3c56d137e 0x208c0ff801f0e66)) (q (w 0x29c409f813d1352 0xa9452680930aa6 0x172c37383130b12 0xe6c00f86c2854b) (w 0x2f9c16489a30b16 0x370c5f186570d8e 0x23b447a822f072a 0x1c4415288e710b2)))) (q (q (q (w 0x39c403442a59b4e 0xf7c4728529084e 0x7c41e3813507c6 0xa9426489bf1c8e) (w 0x1cf40a3856d04a2 0x1fea128c0651332 0xf1e17d82c98f82 0x8d43eb813f02ea)) (q (w 0x23cc48a894d149a 0x369c3ae892910f2 0xffa21bc9990d82 0x132419c8e471966) (w 0x16ac21b82a5064a 0x1e7c12881d11642 0x26c101856d1b4e 0xdb204dc065028e))) (q (q (w 0x1942b6809b07aa 0x28400e409b828e 0x81c19d822b172a 0xe545b48a950cae) (w 0x24544a682c50f42 0x24a443c88cb1166 0x369c3888461145e 0x28da00ec09b00ca)) (q (w 0x10645e889d0082 0x270a050c47504b1 0x51e45a887d125a 0x229c427834d1729) (w 0x3a1c5b48be3073a 0x1d620a3c1470c62 0x1d242bf857907a2 0x4fc09e80051432))))) (q (q (q (q (w 0x1ffc411843d003e 0x51c049855314e2 0x1d74388854b0142 0x1e543488da70f56) (w 0x13342e586e713c6 0x740208a0d014a 0x1c442c48a2f08c2 0x106032809b1b4e)) (q (w 0x82479d8475028d 0x1a446d387ab0e22 0xf2c50680a513c6 0x7445178461003a) (w 0x26c6d387110082 0x29c200ec0650b12 0x4f4490893b1432 0x874411843d027e))) (q (q (w 0x24c52685530a96 0x1d742e586e70b12 0x231c48888ef1b4e 0x15b42b184c9128a) (w 0x1952020c01d00ca 0x1a1c368858b0ffe 0xe441c780fd03fe 0x28dc1cf812d187e)) (q (w 0x24844578e5d130a 0x369c38888ef10e2 0x251446389e30d22 0x762c4801d0082) (w 0x298c40f80eb15c1 0x1061ca813b0a7a 0x26e29a82610d05 0xee40e68cbd0649)))) (q (q (q (w 0x132404989d514e2 0x1e7c0c7856d08ce 0x342e586e71b4e 0xfe418f81d0828f) (w 0x51c4884203801a 0x228c44c818f0406 0x3c9c1fc8b35135a 0x1fea00ec065003a)) (q (w 0x1f5c2a5845309f6 0x1da423a8060828f 0x172a101c8f30fba 0x24c36f829f019a) (w 0x80c0cc84c914fa 0x74424e894d072a 0xc4c48a88cb1252 0x10dc46540cd91e6))) (q (q (w 0x19400e8b35019a 0x253c67240cd928a 0x369c388813b0726 0x28e402e891e84a3) (w 0x2d6409a886d11b2 0x25341ca8b69129e 0x1d74388849d0406 0x21e43d0829d1b4e)) (q (w 0x94441288f31252 0x1741f081d080bb 0x24544658b35003a 0x19447980cd1166) (w 0x19d4221863e80bb 0x1eac1ca86950176 0xe7434740cd9b4e 0x33429c80d10c7e)))))) (q (q (q (q (q (w 0xcec3e184f109da 0x1eac3a98135067e 0x266457d812d0eba 0x226a066c1011b4e) (w 0x203c4668a290a7a 0x1d9a068c8bd00ba 0x39e42af8a27056e 0x4442998a4700c6)) (q (w 0x160c46c8a3901d6 0x12743bc89dd10da 0x20c26442039172 0x2934137819902ea) (w 0x74445d88cd0daa 0x17400e80d10406 0x22f445c8853117e 0x13e2041c8c700ca))) (q (q (w 0x8cc19c80250276 0x28040a5858281a3 0xbfc1b1811f0222 0x12743bc823319be) (w 0x1c7c0d98882823f 0x31e2101c7e5126a 0x1b2c07584eb0b86 0x13142a18545158e)) (q (w 0x12743bc82030a66 0x160c08887e084b3 0x2c0409a813b069e 0x17400e8a29149a) (w 0x26fc7b142a58106 0xa944768c6d0d8a 0x157a152c08300ca 0x1d7408885331cee)))) (q (q (q (w 0x38fc6d3858311b2 0xa9408f84c904b2 0x7424e877900ca 0x34650d80d084b3) (w 0x13246c981371495 0xe5440b813b01a2 0x3ac0e6899a81a3 0x16dc1fb8ac70b4e)) (q (w 0x13242628d93045e 0x245c068811f0406 0x12743bc8259121e 0x346041801d00ca) (w 0x334208fc1990991 0xce43f98f3b072a 0xa5209bc2330332 0x132410488e710b2))) (q (q (w 0x20c00e8589026e 0x4de02e80d103a2 0x1c414e83391311 0x245c1ca8dc316d2) (w 0x24244728da70e22 0x3440e8813710c2 0x207a038c08300ba 0x31bc61c8da30a66)) (q (w 0x21c4490804f1042 0x34647780838126 0x4de0d881b30d69 0x160a038c0710cf9) (w 0x14fa101c0eb026a 0x26cc33a85651662 0x25ec27784f7060a 0xaec00182ed05e6))))) (q (q (q (q (w 0xee4150829f152a 0x364c4ea8a71076e 0xc4c2c481990992 0x369c3d5890903a2) (w 0x244400685cb0dce 0x63c0c18afd0f02 0x1c41fc89ad1146 0xe02e801d00ca)) (q (w 0x7fc37a88b11369 0x273c3488b95028e 0x278c05083a304ba 0x233451b87f3181a) (w 0x227445c8853117e 0x74445d82fc80e3 0x214c45c86a700e2 0x74001805d0b12))) (q (q (w 0x2b8c52e407184f6 0x23d443e854b09d6 0xe541c789cf1542 0x1fcc606825d01d6) (w 0x12c1a180a5025a 0x82607e817a8333 0x1ca212cc5890331 0x1a2c427834d0c96)) (q (w 0x3fc1ca8b6917c6 0x1f64239810101f2 0x28bc23089bb04de 0x3cec6d387110f3e) (w 0x13cc00185890826 0x976032805d03a2 0x17400e807104b2 0x160c0e840718006)))) (q (q (q (w 0x2214075813504b3 0x227435385530ffe 0x66412e426f9172 0x162403884c904de) (w 0x176001805d003a 0x282c5808395122d 0x176001805d117a 0xe742f8862f1151)) (q (w 0x7542c540718456 0x1c45ca86871056 0x23a41ca89b703fe 0x63c48488610316) (w 0x1e046d387ab0e22 0x2c4415e82bb15fa 0x278c3488d870202 0x12d400681d107f2))) (q (q (w 0x174451818f1416 0xe00e80650006 0x7636180df15f5 0x604411858b17cd) (w 0x268c57d405d82f2 0x1b046d3871102f6 0xe544ba40719332 0x24844a38e6b1b86)) (q (w 0x1b1a06fc5cb118e 0x3cec0e84181826a 0x9765a984c88333 0x742137c1590345) (w 0x2fa408342958e12 0x17409f813d054b 0x13242a98e9d0ffe 0xc4c0d1801504de))))))) (q (q (q (q (q (q (w 0x26643608da70e22 0x21c447785cb0dce 0x24ba15bc4cd1242 0xe440e984af027e) (w 0xe7c0968c3f1342 0x12544578e5d130a 0x24844998295056e 0x369c38888ef10e2)) (q (w 0x278c34889990d82 0x8620e9c9450006 0x4d405e852b0596 0x2e442cc85530ffe) (w 0x9bc00381150992 0x8662b983130346 0x227435384590a4d 0x51c5f186f50432))) (q (q (w 0x230c45c881b0c62 0x22fc42988cb119a 0x369c3cf875d0e22 0x86600189e30f2a) (w 0x8d40098a9f03a1 0x21e449480eb199e 0x18e479b429591e6 0x1e5419882bb0c36)) (q (w 0xade2e5869713c6 0x185417fc8090ce5 0x894794431f9e6e 0xbb41608d070cae) (w 0x335414a82b7063e 0x17242b9827b1dfa 0x24a42e586970f56 0x1d7447987d710f2)))) (q (q (q (w 0x2da41038339072a 0x370c14e8da70e22 0x2f946af8c3a852b 0x28741a886390582) (w 0x13243ff829f026a 0x2da46e18207052a 0x24a443c894d11e6 0x369c3d5875d0e22)) (q (w 0x96c34742958626 0x2f8c339864b069a 0x18c40a3839516d2 0xade48c886b1272) (w 0x249c18fc91b0fbd 0x9be0d1847904de 0x4f402e84550549 0x1ffc0498427027e))) (q (q (w 0x9bc2648b9100e2 0x1b042b9892d10fa 0x1c18986e71332 0x1a5c0d18015056e) (w 0x1c443ae87ab0b96 0x26c339405d9b4e 0x1f5c1ca8dc30cea 0x17242a5805d0c62)) (q (w 0x1766d387ab0eba 0x19cc1a685391011 0x2da46e18be30cea 0x216447a8b3b072a) (w 0x1c442e4829500ba 0x2f9a02ecda70f56 0xcec32b85531066 0x2da46e182c50a2e))))) (q (q (q (q (w 0x24a443c894d1166 0x12ba038cda70e22 0x75c5ca86870b16 0xe3c1c881db03fe) (w 0x21f4162839f136a 0x26e49c88b5125a 0x19cc427834d1011 0x1f5c1ca8b6917c6)) (q (w 0x29404d86311d0e 0x86402e8a2f00e2 0x369c3d5875d0e22 0x278c34889990d82) (w 0xc2b985c914ee 0x19cc1a68eb880bb 0x2da46e18be30cea 0x245448b8631072a))) (q (q (w 0x1eac02e88bd10c2 0x1762e48da70e22 0x244402e81d3118d 0x11dc23d405d80ba) (w 0x249409086950bde 0x1bbc3928685028e 0x1c637886f30dea 0x13ec33f85d30d29)) (q (w 0x28ec32d83a710be 0xc4c1a1839f1746 0x186c06380710596 0x1e543c08be3080e) (w 0x1c6c4e7879f1546 0x2dcc6d389e315fa 0x3a542e586311332 0x232c46288cd1186)))) (q (q (q (w 0x23d2038c8bf10a6 0x17da04dc93904de 0x162c10e8785053e 0x10fc47a87ff0126) (w 0x13247498cef06f6 0x21f40d180150136 0x1e0449c89410ace 0x3dc6d9409b95fa)) (q (w 0x187c30d838f0722 0xe7c5d18b1113d6 0x26c45a82c50686 0x1c6c3808aa30f2a) (w 0x25042e5856713c6 0x24e44a6892d10fa 0x26e001805d00e2 0x24a41ce86d30c35))) (q (q (w 0x17c42ea40a590f2 0x18e41a841d38456 0x21e449480a5143a 0xb0433b839a814b) (w 0x297c54a813f027a 0x21e449484c914fa 0x29447941db927e 0x81c4f187950626)) (q (w 0x2966e183951602 0x4fc343807f1729 0x294459898f0676 0x81c0e981db04f6) (w 0x273c3d586970f02 0x2bf46e18b010d82 0x26646d385670b96 0x24a443c8937127e)))))) (q (q (q (q (q (w 0x174038809b072a 0xd3417f407f8006 0x2c043d585390692 0xe546d38dc31136) (w 0x259a0edc86f014b 0x2a5409f813d0352 0x76c25984c914be 0xd34339857d04c2)) (q (w 0x1eac14e83390692 0x546d38dc31602 0x5a210cc3950346 0x22ac453884f080e) (w 0xd241a6839d1972 0x2a8c29c85350686 0x2c040ed879f0f56 0xe546d389e31136))) (q (q (w 0x1fc31882190c62 0xc02e80710136 0x27842b3840680ff 0x14d4130893b1266) (w 0x2f8c44d86730a72 0x2da410389450c62 0x2a8c4a383951b86 0x278c388879f0f56)) (q (w 0xc038807f1b4e 0x12ac0b4407180ba 0x101c1ce82071662 0x1e045808d6517c6) (w 0x1c443cf87ab1546 0x2bf41ca8dc316e6 0x245c3188da713c6 0x21844848915121a)))) (q (q (q (w 0x1c451a890f117a 0x264a02ec00300ba 0x14cc6b2407181de 0x12241b4852b00ff) (w 0x1e543188b730c36 0x254a04dc13513c6 0x4b20edc8b30202 0x4b650588a50202)) (q (w 0x15c429781dd1639 0x25f44418eb704be 0x236456485330a86 0x3c6447a4219893a) (w 0x1c0c299852b0912 0x4d410c81d1060a 0x26643a98da70eba 0x4ec41389171272))) (q (q (w 0xc02e88cd129a 0x97e23c83348433 0x9be2c181150345 0xd3c12f810d0fe1) (w 0x40412c42958672 0xb543c8425981d6 0x4540f78bb1066a 0x1e4215bc4c9054b)) (q (w 0x1072160c25f08f2 0xb5419b42ff8672 0x22ba160c4790582 0xb5472c43638f1a) (w 0xb06160891686d3 0x25341608df70991 0x1b04075817900fa 0x86402e899915f6))))) (q (q (q (q (w 0x15c421083dc8583 0x12740218aa1158e 0x3c441381d11006 0x233445a82510202) (w 0xc1608afb01d6 0x2c0210cc21900ba 0x39a160c8b3129e 0xdb60d18147002a)) (q (w 0x2c0204bc0970991 0xe9c4ad42ff85fe 0x232c13788bc8737 0x122478c88b8873b) (w 0x22ec1dd85330a56 0x26643a9875d1186 0xe740e881351b4e 0xe76001805d026a))) (q (q (w 0x13a42008e6d056d 0xade03e849d158e 0x22fc45c808906d9 0x24921b6c8bd10a6) (w 0x21c346854117d6 0xeee6d3871117c6 0xadc0e880f906d9 0xe7457d817901d6)) (q (w 0x369c4cc875d0d82 0xc465805d0432 0x10ec02a80b0856f 0x281a058cc6508da) (w 0x20940098543086a 0x1fd41a78b0086db 0x44408a836d04de 0x168c2c1886d11b2)))) (q (q (q (w 0x2c2137c135093a 0xfac0ba80b181fe 0x266439e88f30c92 0x172448a893710f2) (w 0xbec3e0436d827a 0x19243eb8f1902ea 0x1b046d3875d11e6 0x21e449489990ea6)) (q (w 0x220c2448915126e 0x4d41b6857110ea 0x4ec13781d1027e 0x1924486436d872a) (w 0x278c55185930056 0x15fc0528908873b 0xb3432b8255036e 0x3fc00280d90de2))) (q (q (w 0x370c1038593073a 0x2c041a489e31546 0xa5426440a5872a 0x239c42c81a3033e) (w 0xc4c052819f91ca 0x2422052c3951602 0x95426481b704be 0x1bc41668657152a)) (q (w 0x3ac07f800501b2 0x81c1898593073a 0xce44f18aa31b86 0x2941ca8b010692) (w 0x4fc1ca8b01033e 0x9bc1b681d1027a 0x19ca052c3950276 0x29209dc57f0afa)))))))) (q (q (q (q (q (q (q (w 0x86415b805d0006 0x81c12a85d6814b 0x1d741b88b7105de 0x1aec4a887070e22) (w 0xe540bb84f9092e 0x19120cfc8791252 0xa9421384c90126 0x31f426283e3164e)) (q (w 0x30845638c1f09d2 0xc4c0cf80eb0b06 0x67e48a88f3093a 0x97e12a813b0f75) (w 0x81c3d58349017e 0x2c0457d874f0d8e 0xc4c0cf8dc31b4e 0xbbc12f419f872a))) (q (q (w 0x1b1c10387ab01f2 0x369c5808afb0e9e 0x2940cf81d11b86 0xc18982b7072a) (w 0x1c9a052c21900ba 0x55458886c30186 0x3ac44e88530a8e 0x236456484bd1172)) (q (w 0x174001849d0b06 0x67e09a80a50d4e 0x40445e88bb0c11 0x22740cf825f83a2) (w 0x203a0cfcafb014a 0x10bc5848b270a8a 0x1fb427583dd117a 0x67c07580f11542)))) (q (q (q (w 0x17400180430ae2 0x294353889d0432 0x67e052889d04be 0x160c087810b0025) (w 0x15c46f0813503ba 0x10c1288e87129e 0x1c441ca8b010096 0x76c49b410b9b4e)) (q (w 0x2f4408581d110f2 0x2940cf83951602 0x76e02e80030432 0x1224345840509a9) (w 0x14cc0ba852b05f6 0x28143818f3b0f86 0x76c743884f025a 0x1d743888135027e))) (q (q (w 0x4ec4cc87530d82 0x42c0e88da70f56 0x67c1ca8b0117a2 0xc02e8219014a) (w 0xd2405f853a8217 0x253c3a786c715f6 0x1eac09d810b0582 0x370c6d38b01040e)) (q (w 0x864052819f072a 0x207c0bc405d80ba 0x13bc21d84c6814b 0x3c3c632845509ee) (w 0x266439e800d03a2 0x62c0b781711132 0x63c4848b3504e2 0x4b6474805c8217))))) (q (q (q (q (w 0x136c04484f703f1 0xfac0be8f0f175e 0x173c2f488a282df 0x5bc0b98455084e) (w 0x359433984470bda 0x340e885730c62 0x1d4c3608da70f56 0x5be11282711332)) (q (w 0x22406380e702c1 0x1b040be8baf09b6 0x174418141618ea6 0x1cdc3a2842d08fa) (w 0x115421d805701ce 0x5cc07f80f918ca 0x7441f5816f02c2 0x266439e818b001a))) (q (q (w 0x218413889e31546 0x1b1c3a7818f1212 0x42c0968899072a 0x1740c788bd166a) (w 0x208c12b40038006 0x113c680405d8dce 0x292414e8aa900fa 0x219c4e380eb1a1e)) (q (w 0x15b44e3410b83e2 0x29d41b8410b8216 0x5860478208825b 0x9ca089c1130f2d) (w 0x352a0b7c88b0476 0x19ec001417383ea 0x20820c5c8c702fb 0x67e63780a5814a)))) (q (q (q (w 0x76e29984c507c9 0x56e6378e8302b5 0x1aec38386650259 0x260409a8b5702f2) (w 0x56c1b9828311b6 0xe542dd85c903b6 0x1322096c5891442 0x4b403e80931492)) (q (w 0x2a5c296412d8b3a 0x7e621a8a8503b7 0x13c09685a90fce 0x254524412d8006) (w 0x8260ac89c70eca 0x199c4a8862f060d 0x169c075832918f2 0x131428683f71656))) (q (q (w 0x42a10cc5c90a66 0x100c10c410b8412 0x1ff40ad8cd91216 0x42c26481c30126) (w 0x24844a38765086a 0xc0b985c9009e 0x56e03e80608217 0x5f40c5812d0215)) (q (w 0x14a403e80688217 0xa740a584c51392 0x10437280eb1042 0x28843b28949072a) (w 0x162402788711242 0x391c1ef81f10b76 0xc2b681f102b2 0x14cc262819e80d3)))))) (q (q (q (q (q (w 0x292096c92110e2 0x24844388c6f1d06 0x67e2d488da814b 0x67a076c0ed08fd) (w 0x15b409680a506e6 0x132404980030b76 0x62c0be810b00d2 0x31e44a8841e80d3)) (q (w 0x1b7c07682a1053e 0x67c3fe83950092 0x21c44908e6b128e 0x24c2b685890626) (w 0x15b44e384c90386 0x62c001810b00d2 0x192c164406982fa 0x251c11a87d701fe))) (q (q (w 0x1d74076c8711242 0x1a40e88a4d1b4e 0x5f4477817d0316 0x251c02084c880d3) (w 0x208406888711242 0x106001849d0cde 0xf541eb850d0d95 0x10438f88da81a3)) (q (w 0x88424e87790cf6 0xd459e40418006 0x1f9c0fa8b4f0a12 0x2b1413584350cf6) (w 0x42e2b78b1b1616 0x289c31184dd02b5 0x13d43fb81870556 0x198c6748d5d05aa)))) (q (q (q (w 0xc43ba412d8b7a 0x4b44ab83ff000e 0x4b633d810b03e2 0x13220adc14b13a1) (w 0xc4c09680df81be 0x104001867b0216 0x1b92020c18b00d2 0x7c44a388db08ae)) (q (w 0x37c2dd895707f6 0xc085867b0082 0x1060c580690626 0xc020867b11dd) (w 0x1a62aa86c88083 0x9a206fc7c10821 0x25f449d84eb15b2 0x82c17c89e08217))) (q (q (w 0x14d40e9861907ce 0x9a447f8dc316d2 0x1c4449d89470ace 0x42c4f187951b4e) (w 0x252477e8489039a 0x1b0c0758a171842 0x56454f8573087a 0xaa42c586e88217)) (q (w 0x2da40e982ff040e 0x251c2b383951b86 0x369c38888711276 0x3bf43f3412d8142) (w 0x564085808f025a 0x1e0454f857304f6 0x5f4463893315fa 0x3bc127410b8082))))) (q (q (q (q (w 0xa8414f89210ffa 0x1ffc2a98823043a 0x42c26484170126 0x369c2e587110dce) (w 0x1040be88c70006 0x192c49080de81df 0x10f4361817901fe 0xd7a085c9990d82)) (q (w 0xc9c06f815508e2 0x1d4c1f58b2f1242 0x4ec06f412d9332 0x39c09683950fae) (w 0x2cbc085808f0112 0x369c3d5875d07d6 0x164c49989990ea6 0x3bc0e889e31546))) (q (q (w 0x226020817d118e 0x224047c17d11dd 0x26040ee816e8113 0x127444b867b0b06) (w 0x26040f7892a81df 0x3bc09a814b11b6 0x2944a384dd072a 0x22424e867b00c2)) (q (w 0x7742ee40618006 0x291c195829a814b 0x2942b88a390d6a 0x160c5648547022a) (w 0x127402381130a56 0x4d417f40a580fa 0x251c0308395014a 0x22433d8041118e)))) (q (q (q (w 0x3b40bc40618006 0x26643608da70eba 0x5d407a82fe814b 0x2a8c2c989330056) (w 0x74446380a513c6 0x22433d804100c2 0x19ec46340618006 0x288c1f1890281df)) (q (w 0x109c075811510d2 0x127429885831592 0x2c9c2138f0081eb 0x215c274854507c6) (w 0x20c0a588db1302 0x5e435f89d30cf6 0x44c02380f5026a 0x11e0778093093a))) (q (q (w 0x11c0e8867b0149 0x184264809301de 0x10604480410006 0x23a023cb1f0991) (w 0x363c00140418082 0x15e422240418082 0x80419d879b05a6 0x3944f5801d027a)) (q (w 0x1b0416281010f1a 0x278c3ca86911332 0xe5409d823480c3 0x369c3d5810100c2) (w 0x20e49087a080c3 0x104044c17d115d 0x95409e8966811f 0x30f449e833f0676))))))) (q (q (q (q (q (q (w 0x20c1ca8b690cae 0x1c444388921128e 0x5842e586971b4e 0x62c16289990d82) (w 0x23bc0be808f0107 0x694030408f82fa 0x278c34888c701ca 0x23bc04188ae80c3)) (q (w 0x1ff44ae81b28107 0x208411c866f06e6 0x944068804f128e 0x12c021867b118e) (w 0x296001808f0082 0x40457d80ed118d 0x22bc4778da70eba 0x10405281d102fa))) (q (q (w 0x8040d281de814b 0x139c24989cc81a3 0x13cc30440ed89c6 0x4f4068832281df) (w 0x3b2068c2c51ad2 0x2ecc44040f587ba 0x18b45e381308217 0xc8c19082bb0672)) (q (w 0xf6434c803f039a 0x15bc21a842f0a32 0x186c256848e8227 0xac47241158c3e) (w 0x35dc191412d8202 0x964799413d8aa6 0xf743f8414b826a 0x13ac4be8533164a)))) (q (q (q (w 0x3c40e88aa1093a 0x1ffc57d878d01d6 0x52e4cc86c10296 0x22820acc1ab1339) (w 0x10c0e8416f8ffe 0x61e255897c82fb 0xfc206fc2fb01bd 0x40407e80f70e5a)) (q (w 0xc8417786ea8317 0x1340eb808d0646 0x95406c8f3e833f 0x5d437189ff00a6) (w 0x5ea0d5c0f701fa 0x26343808177033e 0x77654089f8833f 0x23ac4798a9918bd))) (q (q (w 0x1dac0e5837a83bf 0x1c3c342845f07d6 0x152c79d84f30e06 0x187a100c999139e) (w 0x35641bd42098ad2 0x278c3ca861f0912 0x3ad40cb88128433 0x30d20cbc7e10f8a)) (q (w 0x36840cb8e7d0a7a 0x8760d985c6832f 0x13220f1c1e30991 0x7bc2644221848e) (w 0x7ce0f984c883df 0x13220f2c1e50991 0xa4c2644235935e 0x8ee14c84c88473))))) (q (q (q (q (w 0x932123c2b10991 0xa6c264424d84f6 0x91612284c8849f 0x13220f8c1f10991) (w 0x9ec04f4251851e 0x25604a84c8813f 0x13220f3c1e70991 0xaac264425f855e)) (q (w 0x9ce13d8b4684df 0x1322141ca250991 0x30bc264428f9792 0x27604e84c88527) (w 0x132214ac27b12a9 0x322426442999812 0xa9666984c88537 0x1322154cb3f0991))) (q (q (w 0x335426442ab9936 0xac65d884c8855f 0x132215bc6e50991 0x333c26442c19a6a) (w 0xb3641684c88593 0x1322169c9c70991 0x299c26442d59b4a 0xbe66b884c885df)) (q (w 0x132217dcd6b0991 0x323426442ff9802 0xc1e13d8cfe8607 0x1322193cf290991) (w 0x16bc2644329979a 0xd7e13d8af88657 0x13221b6c27b0f4d 0x1eb426443718c26)))) (q (q (q (w 0xf2e57884c8873b 0x2ac21e8caad0991 0x2b7c26443df84f6 0xf965da84c887c3) (w 0x120205cc0b90991 0x1d8426443e784f6 0xfde5fc84c887e3 0x1322200cbd30991)) (q (w 0x1fac2644403969a 0x104650184c8880b 0x1322145c28b0991 0x9ec132405b80b6) (w 0x104e58784c884cb 0x132220ecd2d0991 0x3574264437d86fa 0x108643284c8883f))) (q (q (w 0x572053c0a70991 0x332c264415d84f6 0x10de43b84c8885b 0x132221dccc70991) (w 0x163c2644441998a 0x11165be84c88887 0x1322227cb870991 0x382426444518be6)) (q (w 0x115e36784c888a7 0x1322016c02d0991 0x177c26440dd81ba 0x86e10d84c888b3) (w 0x1322093c1270991 0x63426441fb83f6 0x8ce11984c8831b 0x132222fc81d0991)))))) (q (q (q (q (q (w 0x2bcc264446188f2 0xab615684c888d3 0x1322051c0a30991 0xf1426440af815e) (w 0x9ee13d855c878b 0x132223bc7910991 0xe042644479924e 0x11ae23584c88703)) (q (w 0x132223dc8670991 0x340e8446788ce 0x11fe001884288fb 0x11bc2ac86690c1d) (w 0x16ac4bd84ad0a9e 0xa7472584f31e32 0x10543cf875308fa 0x20d46d389991602))) (q (q (w 0x391442483951086 0x20c441c8847107e 0x1242240c0030626 0x15ac07d84ad16c6) (w 0x380c26c84d50cba 0x1bdc3b987530f3e 0x1582248c6fd0dfe 0x15e430d42f785ee)) (q (w 0x16ac60844958afe 0xf8c24485971876 0xc8c07584e709c6 0x278c55185cb0e02) (w 0x129e0478830892f 0x38aa047c08f1085 0x17b413b80bb0a66 0x89409a85e5004e)))) (q (q (q (w 0x23a41ca8657187a 0x23c2b983f9058a 0x1db42468208804f 0x23e34786870a82) (w 0x58400e81590c85 0x253c09f893311de 0x6a44f18aa3131a 0x3cdc1618317062a)) (q (w 0x81c2e586970676 0x4ec3888b691b86 0x210c1ca8da70f56 0x120432785c9128e) (w 0x210a00ec8c7004e 0x9c00e89110296 0x9e01b823a803b 0x120200ecf530039))) (q (q (w 0x64a00ec01d0cf6 0xb144f18795092a 0x24e4080802a806f 0x278c55185931092) (w 0x50400286ac8057 0x1d3c49e80fb0206 0x2ee2e586971622 0xe3c0ff81a50971)) (q (w 0x2c044258c3f0722 0x1e5424a85cb0e02 0x25aa07dc2c513c6 0x19444db413f89e6) (w 0xe5438d87010d2e 0x162418980808283 0x3a1c4244081803a 0x1940408da70e22))))) (q (q (q (q (w 0x740328847003a 0x52e29989d68103 0x64e08181d50645 0xd0c0d2c13f1071) (w 0x194040884708fa 0x5044244081803a 0x84441e41ff8b96 0x4c41848a57040f)) (q (w 0x19404087a28413 0x13c3f34065803a 0x18445c40818796 0x1943278831117a) (w 0x21f419f8cfc8423 0xdbc28b839101f6 0x172410882c5092a 0x1a5c327801d0b12))) (q (q (w 0x1944f187950b96 0xe742c282ed044a 0x74400e867b1a06 0xb1432b40fb80ca) (w 0x89407d83f911d2 0x181c1838cdd0102 0x74032867b1a06 0x9cc1e581ae8103)) (q (w 0x76c54b8bff150a 0x29dc2178c6115ee 0x293a040c01d0102 0xb14565861f026a) (w 0x138207dc9e30f2a 0x18bc24486670b36 0x35a430d861f0672 0x172c3808565058a)))) (q (q (q (w 0x20425389e30f2a 0x10a407680eb001a 0x842139c01d00ca 0x18448b421187f2) (w 0x172401b85171092 0x84416284950c9e 0xde03289e30f2a 0x159411285e101f5)) (q (w 0x344011846c80c3 0x40461e893d02e2 0x3b7441c839501ca 0x226403085e7084e) (w 0x844162803711d2 0x1a5c380801d0b12 0x8e4cc873d0b96 0x2444052c0a51085))) (q (q (w 0x218403b814081a3 0x34447488991dba 0xb1430f8495091a 0x1a5c2b2801d0422) (w 0x8c4f187950b96 0x181c13981d10102 0x129a011c0650cf6 0x1de006806180c2)) (q (w 0xd9c2a28977006d 0x2042f3807703a2 0x129a01bc023085e 0x278c3ca861f058a) (w 0x1cd4573800d0912 0x8c0408565006e 0x242c2898060806f 0x179c112824d01f6))))))))) (q (q (q (q (q (q (q (q (w 0x10bc1ea80810aca 0x187a01bc0370046 0x12244f18795130a 0x1594189803715ce) (w 0x19433d80230102 0x2444052801c8047 0x186032867b006f 0x14c19d833f0db5)) (q (w 0xe5432b874f0176 0x172447488291076 0x1de0c7819508fa 0x12541b781a7011d) (w 0xcec19f8193127a 0x1c0434b8795076a 0x1dc2e589e303fe 0xb1423e85c9031e))) (q (q (w 0x94c2c483f91222 0x19ec00e80610046 0x8940c0402380ca 0xa9c0898ae503b6) (w 0x8c006817f0ade 0x172c3808313003a 0x23a45168395006e 0x172404289ad1e4e)) (q (w 0xdc1fc801d0046 0x20a00ec0650cf6 0x24ca011c8430626 0xc5374037835a) (w 0x8e7a9802280c3 0x23d4021802b03a1 0x742b880230626 0x24ec066817c8057)))) (q (q (q (w 0xac1ca813b10e2 0x193c46380230626 0x369c3d5857108fe 0x24440528843003a) (w 0x75419040239ea6 0xaec260402b8206 0x1961f685b28087 0x1de114829f1321)) (q (w 0x1452040c67b0045 0x1c441de884b0746 0x20e4f18aa31b4e 0x3b6a047c33f1bb1) (w 0xc7419083a30542 0x369c38883bd1096 0xb82052c5cb0e02 0x120205dc3130006))) (q (q (w 0x2ec41840818102 0x10c32b40bb8006 0x18f45ca822b03a6 0x82c568865d0c5e) (w 0x1e7c0cd8e4b09e6 0x11f457e87811b4e 0x20ec42488071072 0x391442388411052)) (q (w 0x1c44001831307f2 0x10e05d801d1b4e 0x73c52e820b17bd 0x102410640cd868a) (w 0xa7c5f58ae30e62 0x3963e9813281a3 0xb6a07dc3f90175 0xa7c65d868f079a))))) (q (q (q (q (w 0x44e54a8415057a 0x1e6c2d883cd0c81 0xe441c7868f0efa 0x392c32e80cd0226) (w 0x21f44968917060a 0x8bc1a18da70f3e 0x38401581848227 0x6a4347876d0396)) (q (w 0xa7c1508a5f0276 0x395c1ca86570732 0x3ec11781ff0226 0xc04085890686) (w 0x1a5c3808da70f56 0x10c23e800d0b96 0x211c05d801d1146 0x76011867b0006))) (q (q (w 0x2f7a011c3951485 0x104421402b839a 0x74044882e8083 0x7bc19a40418082) (w 0xd7c0554043821a 0x1f4095408186da 0x5fc0e6836d0102 0x20623e827107d6)) (q (w 0xe41998e3d05d5 0x5fc00481f5021a 0x102044c01d096a 0x118423c40419ea6) (w 0x2c14a8b8a8157 0xbac0208ce10f32 0xe40868e3d0012 0x2faa05dc01d105e)))) (q (q (q (w 0xe545cf80fb8d0a 0x2aa089cdc317c6 0x7441781a30176 0xc42380411072) (w 0x3cec5c281d08177 0x4ae020846f0eae 0x4ac15a87b71909 0xe40868e3d0176)) (q (w 0x211c02088390346 0x2ee00e8003105e 0x1d406980c902c9 0x161413383e5085a) (w 0x119c11d82b706a6 0x118418089890472 0xc41783f5108e 0x2122064c041003a))) (q (q (w 0x1c443d5854b0226 0x3244cc8da7139e 0x20ec4148831108e 0xc05d8839106a) (w 0x7401188488193 0x8bc001883b1062 0x20c40648085023e 0x74001882f0176)) (q (w 0xe5442440238082 0x8c05dcf391602 0x2ea011c0031062 0xc4188023033a) (w 0x1a8444784768047 0x13ac0e880430886 0x11840d1877f1e76 0x211c00e882f1072)))))) (q (q (q (q (q (w 0x20d441c84750006 0xc01180438f8e 0x3265b488488177 0x369c38880bb1e72) (w 0x5a205dc0031062 0xd341c884ff09f6 0x370c42440d38692 0xc41887c70546)) (q (w 0xf2a05dc0230176 0x1e8c15b81b111fa 0x104423d82a51c1e 0x104088838114d2) (w 0x66400e882f03e2 0x211c41c811388ea 0xc01187c7106a 0x32441840bb8176))) (q (q (w 0x20e42da844c8193 0x32438c89cf0257 0x1f1c41a80bb1e72 0x256a05dc0030046) (w 0x1dfc425843d01a6 0x20e441d8829108e 0x20d4418883908ea 0x1f1c05d82a318c6)) (q (w 0x68a011c0030046 0x10c055c8390156 0x104423801d105e 0xe4c5808f390006) (w 0x2622021c0031062 0x2ee02083011246 0x211c05d81130f8d 0xe4c41a801d105e)))) (q (q (q (w 0x8c40280431062 0x32600188390006 0x20bc05d812b0f8d 0x10c1c98835003a) (w 0x3ce43d78719139e 0x8c40288310192 0x11c450a40438006 0x152c29b869512fa)) (q (w 0xd3414f868f1072 0x2c044ad89cf0692 0x20ec41488471332 0xc41a88310726) (w 0xc0218023100a 0x10405589ac8047 0x74001882f108e 0x119c08f40438046))) (q (q (w 0x3c9c02189ad0082 0x3400e8003105e 0x15436340438046 0x22c1428455076e) (w 0x4143518005045a 0x1d4c3738f190182 0x744cc85cb1e1e 0x68c279801508fa)) (q (w 0x7441788471072 0x11f441a88291062 0xc41f80430046 0x560118f27023a) (w 0x211c279806112f5 0xac64940ab8006 0x34451856d045e 0xc1c2b2809a8057))))) (q (q (q (q (w 0x17d42f6825304b6 0x23a403082b30ce6 0xd34044802b0b92 0x2ac19c83b90692) (w 0x20ec4148831108e 0x1a5c6d387ab08fa 0x26b441c89770b96 0xed409f402b8006)) (q (w 0x211c23e88390056 0xa843dd402b8006 0x6d417980c3053e 0x2f7a030ca9514be) (w 0xe3c1db8bf3040a 0x25ec52e80610722 0x18611785cb0dce 0x24436b80c301b1))) (q (q (w 0x366c54a8a5f0116 0xee41da834d1356 0xac042822f00c2 0x211c00e883909e6) (w 0x11f441d88291062 0x20d42e586e70b12 0x5402180230006 0x227a001c0231e4e)) (q (w 0x19ec00140158fae 0x68c43140038082 0x8e1e98bea803b 0x23944098aff11e9) (w 0x250467982688057 0xc7c49c40419272 0x1861b280028087 0xc3d887410e85)))) (q (q (q (w 0xc2b98450810b 0xe3470682388113 0x142c1fb8445005e 0xbe0018dc70442) (w 0x22bc4218d911e61 0xa743f382ef03a2 0x4d4181814d029e 0x2246e38221005e)) (q (w 0x25c222402f8006 0x25dc4d6814d0a16 0xc0448dc7005e 0x9b41e487e6805f) (w 0x265c55d8ab906fa 0xbc6e384510ae6 0xbe00182210cfa 0xdec21f83a10f15))) (q (q (w 0xba46574089874a 0xc5f6838b013a 0x26e16880028123 0xa055c2d70005) (w 0xeac00140bb85b2 0x34e12080028193 0xa082c24b0005 0x211400141138442)) (q (w 0x47e0a88002823b 0xa095c14f0005 0xdfc0014133829a 0x5260a480028283) (w 0xa0a2c1450005 0xe1c001414d8706 0x5461c48002829f 0xa0b2c3850005))))))) (q (q (q (q (q (q (w 0x18411b41698716 0x5f603082ce82e3 0x50a0c0c0610595 0xb7c001414380c2) (w 0x59e0b38002830b 0xa0c9c2450005 0xb74001419585c6 0x66e1bc80028333)) (q (w 0xa0d3c23f0005 0x1844ee41a9875a 0x6c64498002835b 0xa0dacadd0005) (w 0xa3c00141cb86ea 0x7fe545800283a7 0xa102c7510005 0x1adc001420d9892))) (q (q (w 0x8864a580028423 0xa04ec09d0005 0x184269422b8536 0x85e10b8002845b) (w 0xa117cceb0005 0x3264001423794c2 0x9064d88002847f 0xa122c51b0005)) (q (w 0x34c4001424b8a3a 0x94e5158002849b 0xa12dca3d0005 0x290400142679982) (w 0x9de6e3800284e7 0xa147c5770005 0xbbc00142958b02 0xa9653f80028537)))) (q (q (q (w 0xa153ca9b0005 0xbec00142b385f2 0xade22d8002856b 0xa15ecab90005) (w 0xc0c00142c3957e 0xb2e2fe8002858b 0xa167c0610d55 0x1846fc42d19c66)) (q (w 0xb66633800285af 0xa16dce510005 0x15d400142dd9d92 0xb86194800285bf) (w 0xa171c74b0005 0x2ca400142eb8d9a 0xbce560800285df 0xa17cc3710005))) (q (q (w 0x34ac00142fb9be2 0xc1674c80028607 0xa183cabb0005 0xfdc001430995da) (w 0xc5e2008002862b 0xa18fc7a90005 0x37a40014329880a 0xa2e14580028667)) (q (w 0xa02dc05b0005 0x1704001433596b6 0xd96241800286bf 0xa1b3c41d0005) (w 0x7a400141198232 0xdb61be800283d3 0xa1b7c0610ff1 0x1084001405980b2))))) (q (q (q (q (w 0x48e091800286e3 0x1a221bac7b10005 0x385c001437980c2 0xdfe789800286fb) (w 0xa1c0c4bf0005 0x29c0014383890e 0xe165af8002814f 0xa0aec15d0005)) (q (w 0x87c001438796de 0xe262228002843f 0x21321c5cb830005 0x1144001438f80c2) (w 0xe4e44480028723 0xa1cac4530005 0xb4001439999e2 0x37606e8002805b))) (q (q (w 0xa1d0c4590005 0x49c001421b8436 0x7ee0fd8002824f 0xa1d2cbed0005) (w 0x27cc001418d831a 0xeb623480028757 0xa156c2ad0005 0x148c00143b79dda)) (q (w 0xfb62528002879b 0xa051c0a30005 0xf2400143c5878a 0xfde46880028793) (w 0x1efa1fcc50b0005 0x184442440180c2 0x10462258002880b 0xa0abc1570005)))) (q (q (q (w 0x54c001406780ce 0x5e00b800282a7 0xa20ec0610e41 0x1840d5400388d6) (w 0x67e030819e8357 0x24ea030c0610149 0xb3c08b40a5805e 0x86429982c70d2a)) (q (w 0x5840aa81330606 0x10ac21385cb131a 0xcfc5ca411786f6 0x3cc456a8be51c22) (w 0x17c408b88211d06 0x24cc4a380371752 0x22bc438892111de 0x210c6d387ab0e22))) (q (q (w 0x89401780a51222 0x32e430f40a59ea6 0x45e07b80bf0182 0x24444a3806d1041) (w 0x4d409988711242 0x3d4c01780a50122 0x1ad40a08a38814b 0xc0e12f843a82c3)) (q (w 0x32bc244837705c9 0x2634080878d026a 0x74445788430b96 0xbc2b8819302c2) (w 0x1844500402f814a 0x108624e88df1286 0x1c7a12ec07d04b9 0x1274210864d10e6)))))) (q (q (q (q (q (w 0x5a210c94313b6 0x1e34421442d814a 0x2e9412e83228877 0x976380898d0202) (w 0x110e1c6829d077d 0x110c421825d115d 0x9760a781690576 0x229c45a806d1019)) (q (w 0x4cc21d8443909e 0x1c440e8825d026a 0x9762e5898d1b4e 0x20e448688610259) (w 0x10b40e8825d114a 0xa2c7a980a5005e 0xd640f18058805f 0x24dc67c88f2814b))) (q (q (w 0x17ac50284f3108e 0xe7c065412d83a2 0x91c16a818d111e 0x1c441c680c90b0a) (w 0x32bc24f81af1b4e 0xab40b281930226 0x22d469186188197 0x221c3f941e39972)) (q (w 0x25341488ba90142 0x211c49b893f11e6 0xbb4012839f1252 0x1c441c682250016) (w 0xec2050c1131b4e 0x32c0f180a10382 0x3554096849f035e 0x26644f187530f2a)))) (q (q (q (w 0xe341248caf0912 0x64c01782ad02ca 0x1ee442040a18226 0x5e4272883f14de) (w 0x1f401881d109d6 0xb5416485491b42 0x369c3ae82470606 0x278c3ca85cb131a)) (q (w 0x39143b481788197 0xa7418083c1146e 0x25041d4860e84bb 0x25fc57f846f1272) (w 0x223c01384e685ab 0x89465482d509d6 0x2122013c2c90226 0x1e34414883b00da))) (q (q (w 0x974012802703a2 0x1c4401780cb0886 0x6bc2e5898d1b4e 0x4d409981930256) (w 0x2e8c04440278226 0x92440b8ba915aa 0x21844878a0b146a 0x9c4528915121a)) (q (w 0x369c33c87110ee6 0x44c11280a10266 0x9247a2812c804f 0x594316838d0912) (w 0x44c2b880270d6a 0x1ad44b9812c8113 0x15c401389990ea6 0x1e3441c40a18226))))) (q (q (q (q (w 0x172c4c680a1114a 0x1ad40e88089026a 0x9e0898571004e 0x2264878a350431) (w 0x24e2050ce5f126d 0x187c05086311d66 0x12244f18c3b0f2a 0xaec0c98113195e)) (q (w 0x1f52065c0270282 0x20e448688e518a2 0x7447a2812d114a 0xc0c65781610912) (w 0x66c065811d05f2 0x64c2b880270282 0x182c1b640278226 0x15cc02d814d02d2))) (q (q (w 0x58c0af80b48197 0x150c1ca40b58762 0x8e410980b50eae 0x35c21b801103fe) (w 0xc541ba83a51c1e 0x182c162401187f2 0x15cc02d80cb0022 0x16e013802f055a)) (q (w 0x229441c8a0b0005 0x74479a87670a92 0xc041d881bd0536 0x4cc095836d053a) (w 0x5340b48367071a 0x79413b83888007 0x10dc27a82390552 0x16c00180bb032a)))) (q (q (q (w 0xe013802f055a 0x110a02dc25d1149 0x1c44360805b04ba 0x4cc1628da71332) (w 0x9c0178091026a 0x38341b6405b8006 0x2d60a68169071a 0x4b420d82090fe9)) (q (w 0x3d14307815f1d5a 0x18141ec854706d6 0x122424c853304f2 0x74408d82110a5a) (w 0xe340dc804700c6 0x2e40f2821303f6 0x8e4154822b052e 0x2ec0ca843709ea))) (q (q (w 0x9c001805b016a 0xe22001c02f055a 0xb0404b83170022 0x25dc4d681330656) (w 0xbc15681131e4e 0x18c46a88cae8023 0x159c4f1879511d2 0x32bc1f5832e804f)) (q (w 0xcac05381011132 0x25dc4d682710266 0x11f425a80111e4e 0x23d2001c02f0006) (w 0xba008c9170086 0x2012001c0030cf6 0x20a441d884900da 0x172c4c684430f1a)))))))) (q (q (q (q (q (q (w 0x10c63589168087 0x28a02dc5cb1e6a 0xc5c18383710ae6 0x7bc196406d8226) (w 0xec411f81bd005a 0xb140978245029a 0xc7c036811f0256 0x1aa2016c113064e)) (q (w 0x223c044868109d6 0x11e411d82bb031a 0x2a7c1d681ef0562 0x278c3ca8da70eba) (w 0x32bc24482250cf6 0x126a036c02d0326 0x24170838d1246 0x64c657806d13e2))) (q (q (w 0x2a3448b406d805a 0x8e423082bb146a 0x1e5403681fb02d2 0x1b6016867b13c6) (w 0x19ec0c282a51365 0x91478b81648113 0x1b414e812f048e 0x1b601685710112)) (q (w 0x26b4138832b004d 0x2cd44518f2712ee 0x15c433d808900da 0x9e001802f005a) (w 0xeb40f782c9066d 0x9c09582a90282 0x74009402d8006 0x15246e78392803b)))) (q (q (q (w 0x1b66d3875d032e 0x22641c8291102d 0x3834036838d0299 0x91415880110112) (w 0xa740978301048e 0x7bc0998977005a 0x9c08f812b003a 0xe001802f0cf6)) (q (w 0x22ba008ca37105d 0x2fd200ec6c30202 0xd5402c40278292 0x2940b382510b0a) (w 0x3240d48584805b 0x83c1f8402f863e 0xe9410b8297049e 0x226008884680db))) (q (q (w 0x28e0cd87230c4d 0x1d6a053caa90761 0x201205ac1790f1a 0x211c652884915aa) (w 0xeb418185848173 0x6a415c40cb82ce 0x6457d412d8652 0x664cc86c102f2)) (q (w 0xc1d683cb13e1 0x32ba0afc56d0326 0x32441e41618946 0x44c0af41958352) (w 0x65e46088a482bf 0x3a6a0dcc25f0531 0x31ca0f2c39f0686 0x203450288a50a7a))))) (q (q (q (q (w 0xb920f7c8b3116a 0x40478686c308c6 0x211c48a894d11e6 0x7ec0e681e483f7) (w 0x7bc2b680251926 0x1614064838d1606 0x59c089856d05fe 0x57c004849f03a2)) (q (w 0x19f40018caf0912 0x7960b281130326 0xbfc2c280ab02bd 0x59c33e800303ca) (w 0x1612055c1130ada 0xf4417f83ad056e 0x2ac4bb89ad0602 0xc08981670ada))) (q (q (w 0x2cc1b540ab8cfa 0x25dc4f481ef03a2 0x117c15785a109d2 0x33c1c684f502ae) (w 0xe941ba807d01ae 0x86c1fc8317062a 0x2ac001867d0826 0xa7403c824e81af)) (q (w 0xca40ca82db0202 0x24203cc38d0666 0xb92055c0d70156 0x74c306823507c6) (w 0x2ce08080b300fa 0x2cc45a8a05176d 0xe3458183c5004a 0xa0a059c1d102ca)))) (q (q (q (w 0x22ca057c0af0062 0xf14059802503f6 0x7441d680a3015e 0x28e40b084890932) (w 0x64c33e8003195e 0x28e05581650226 0x66c08e80af05f1 0x32a057c1930006)) (q (w 0x25dc4d680c902c2 0x64c05781650146 0x28e33e80ab0226 0x2f44300830f0391) (w 0xc3413c88910b56 0x29e40e8811b0912 0x62402385310a5a 0x7cc08e828d00c6))) (q (q (w 0x10dc0c681a90472 0xe940b4806d09ea 0x28c2098205029e 0x11e001867d0156) (w 0x28e42388c91165 0x7444cc86c106c5 0x4ac1d683cb1086 0x11c2b681350006)) (q (w 0x4cc4bb40ab8226 0x2ae02380ab015f 0x11c09584570759 0xc05581130ada) (w 0xf841668cec8157 0xdba059c9d90fd2 0x28c2e588430686 0xeb405981d1115e)))))) (q (q (w 0x4d4099812b004a 0x28e0558003008e 0x1fa41f0860d03a5 0x10c41c40b388ae) (w 0x11e405981d1133e 0x4cc09583ad03e6 0x2ac0518047026a 0x2bc02340438006)) (q (w 0x1f9a021c0430147 0xa055c1450292 0x11c08f812b043a 0x29e13680a68167) (w 0x3740538aa90611 0xc09982c50166 0x53c043008e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1884206),(2,1805962143481282566),(5,98967590600839),(6,1761313),(7,98967590600843),(8,819721655856398366),(9,1116972981198831736),(10,1010265462141132823406800273433),(11,16107888754),(12,17594266632199),(13,517972787932028935),(14,8855256858343669751822),(17,247613398103517349160107237410),(18,1277980),(19,99516339675270),(20,15975272211790069760031),(21,85767813185568),(22,1121496924005982254),(23,103916131123357),(27,1080992568865349731),(29,9150643533480057020530),(30,30224916589484681816432654),(32,8634112122587804524582),(33,136351657058350),(35,136351656919086),(37,118209714733110),(39,1966227),(44,136901547188390),(45,6715317452204123881498),(46,130869909538296972857040910),(48,20771499876439061652454516574141038624),(50,297137347420929252496962289698),(51,1080993118688469106),(52,63140865388218089759947553059124158536),(54,93468824289326),(55,127243907144467899847467039),(56,14942015839136175546378),(59,11142315362309238022189),(60,467996347247315885655465508896),(63,995364245246730300),(64,569502896074430196217824010273),(65,170161123969741812274508818131379560923168),(66,5801219808203412024130663837073422),(68,1116992766367498270),(71,487304289940056460222410881779130421264418),(72,8633895975097075654702),(74,79724190720046),(75,79724190687278),(77,12282405043),(78,819739803905843246),(79,78624343506991),(80,9150639029324633497699),(81,136351656034337),(82,136901479964718),(83,9150666053675337539630),(84,65288783350142316842197135),(85,1080993113722544262),(87,1269793),(88,3724368744993763753526966644780789643459313678),(90,86444911365854993513177114),(91,264949393471234821048244518918),(92,11807033199947728289822),(93,12148170866),(100,12685058205),(102,4464508412844644319273),(104,3813582615156239003213147860908945596058296354),(105,15772000427),(108,1823976541990764550),(109,175934544412704),(111,26125624200351757662704620084062555026105867288586),(112,58830448975883),(114,309516747887696143326615240738),(115,1841990940500246534),(118,1040450275608461462),(119,4464548962832469975062),(122,1040449725114032278),(125,2535548817784198423388617460539426),(130,15771984011),(131,212942008510136900825406062598),(133,9150643533480527052914),(137,15771983918),(138,111838108831314865306353682),(139,916146359717950851494646571027),(140,1121523313090568306),(142,98415552807026),(143,1269899),(144,563016481593196636),(145,100615649935474),(147,8523418179786486661166),(149,1269907),(150,8855288428079671803950),(151,132503030833198),(153,1286299),(155,968354193495605362),(156,50184320121860138040179832348880232454),(157,208915598712892),(158,6288116484558243265869659035131926),(159,4464630033127011975198),(160,12013887643),(161,1270030489893355530),(163,1010265462141227400649450840096),(165,8154023894308744527904),(166,12617924778),(167,12617859226),(168,103366039781530),(169,12281938034),(171,1058445979601313907),(172,4206335084793312657414),(173,112713364906123),(174,8633923003842873409583),(175,770200208474529838),(176,1053926985066168434),(178,12617924762),(179,11611234350),(180,11946770586),(181,1035946122064060530),(183,6714858063050825785370),(184,1342130966025822218),(185,1044962121572868231),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,1378164161628233746),(192,1378131176279400466),(194,12282388594),(195,436897548071493664),(197,193140409412957761349448032266),(200,10470228001),(201,11476754478),(203,93700901424902235555774495),(204,12282388627),(207,1072090532207275337998464704534),(209,1035928528602734689),(210,544998782669357086),(211,11611234443),(212,12684992669),(213,262474420197709230964178378775),(214,10537361542),(215,94018043199622),(216,100616455241842),(217,124804368777350),(218,16443154602),(219,14905419600110310195234),(220,1040424983753531438),(221,95117554827398),(222,99515601338502),(225,9187523502030688821363),(227,80273610948641),(229,15772385419),(232,1753174),(233,8375614537016328380462),(237,1080993118353440922),(238,72846451569863439907209330),(239,111834788935304901993021490),(240,10847144912192706764806),(241,916150591106109664907825397814),(243,127004935774254),(244,136901479964807),(246,1040455772226789511),(248,127005875298350),(249,127004801294382),(251,117657945448526),(252,131957167767691),(256,20771641887984023778770388681532719136),(257,118205150617623),(258,93468824330354),(259,101716906573991),(260,614083548195174838264646516872),(262,1080993118353178778),(264,14094516363),(266,684626314170916880),(271,1049439330035351702),(272,136904365744242),(273,75264635128894884081279129),(275,1121523314097201198),(278,168229104672791),(279,14765670557),(281,8892371076209278074926),(282,1044962120431624238),(283,12416622746),(284,96768433111086),(286,61964384938171274156474513),(288,1117016964818460786),(289,53330005327897),(290,100617327837352),(293,824252201572737178),(294,15772303499),(295,93469629595694),(297,101167352037490),(299,1072086298937728802744458010638),(300,693617018469081111),(301,9150639004040094359666),(305,16107880600),(306,1053939631060500527),(307,13557530771),(308,517972787932479526),(309,1058470170803470504),(311,97318390079534),(312,15435874337),(313,136903292002418),(315,15772467339),(317,968374535534567471),(325,16107626542),(327,1040432681274671254),(329,657603620183785518),(330,828762948294066311),(339,1058449278807416946),(340,792727003308638254),(341,101716235460654),(345,103365704048686),(346,1022418831782789166),(350,129204898390130),(353,15167807602),(354,96768433020974),(356,96767157788718),(357,129206375235757),(359,1254504712646430900230),(360,10402971726),(361,1044962122311065646),(363,4206235996806088712202),(364,1085496714423672977),(365,103915124400158),(366,118209849516179),(367,1117016964683849842),(369,14765629579),(370,47834259308566),(371,391843406298734606),(372,950359589014364275),(373,117661301301363),(375,103366375071858),(377,846777345796784242),(378,1022662088029581465168818470943),(379,32156202863227121072993496880998664564072807374874),(380,846769099258085422),(381,98967993155738),(382,2454424131129564483342029243564063),(384,132503030603822),(386,129207784521867),(387,100616723710066),(388,846776797584769139),(389,2028369720335754596056372753874959),(392,1121496924475826326),(394,129205233991726),(395,129204562903086),(399,100616723824797),(402,113648177592672550789120056),(410,103366375194738),(424,614054529363309102598229131288),(430,75263602079690012673384598),(431,15704678447),(432,130872971697813208642543630),(434,12281856078),(435,11946516526),(436,824258247879999602),(440,8892154900677513232430),(441,990910128944554123),(442,819748601005752435),(443,131956831084615),(444,282280554021248159845097685010),(445,58830449360938),(446,132506923581613),(447,100617461899414),(448,100614911615090),(449,109413688991858),(450,1040440377856041074),(451,963880284776226930),(453,129204898324594),(455,16322417255883433553510406),(456,131957167767598),(459,72846304000435343800205447),(460,136904835522726),(461,68722698330144),(462,1121523315976249390),(463,1441218405239021600),(464,1040432129304059950),(466,12148097178),(469,101167351783538),(470,94018043166766),(471,9150666051479267237934),(475,129207381893277),(477,20771641853303566356222539050877313030),(481,15089589791725851959306),(483,32156225198001054857616006107706499371090952962058),(484,136901479989383),(485,1040455773166034990),(486,136901480063111),(488,1040428280677720110),(489,1824012830304206920),(492,14228750536),(494,119311441690777),(495,8633846428353745231919),(498,64986515114352048893673518),(499,1035946124077326383),(502,1080993118688264238),(504,810742502202130478),(505,12027736546106405347334),(506,8892371075658583056529),(507,100616723734642),(512,8782565635006296249892509514383366),(513,69823362068422387259301934),(514,34457595844717575797997599),(515,113652235457531251960594505),(517,435807185773817442327222927495),(520,8670816491989286207622),(521,1085494515199189038),(522,4026990640),(523,75264487744112170787610739),(524,1040455772025577518),(526,96725355219765863794286610),(527,1040432681274720302),(528,9150639027131986133106),(529,127007083249801),(532,136903762043084),(537,1062978718434410635),(542,436892599731879950),(544,1040455770548789294),(548,1747451636638908488),(551,8523220006007638736942),(554,463918595677175822),(571,833264898251276334),(574,704545),(578,16107839632),(581,1085494518957351078),(583,1522263958689046546),(584,3467930593980750763120406401560156361378422831),(586,203417369485362),(587,5050854846392788943917650935169062),(588,14295916658),(590,14430134386),(592,106390084357094681826557981),(593,14161174642),(602,12214255649),(605,14832836817),(606,126458267345050),(610,14832697501),(613,136903761952921),(618,1540279456911474758),(620,1540279456911376406),(621,1540278906820018198),(634,98968060395688),(638,1040449725516693654),(640,15052993577442018426905),(641,2066251526631850197006),(643,297135835857889432578000748568),(672,1751918947952836614),(677,12987052816778052313120),(678,62476170258210127769589112657001414690),(681,355810211233259542),(683,25841274978329),(685,15089887040847741313058),(692,194620672491619),(693,194621209395299),(694,15705333875),(695,129208120270962),(696,15705358563),(697,15436898419),(705,118207835979890),(706,98967590625448),(707,111064097464474),(724,1040455773166428295),(728,1621353597059530792),(735,60150102410084754279964678472482504744),(738,1117020816129196200),(741,432),(748,12684034080),(750,80273610948623),(757,12618608874393092939858),(762,32947139636544433371283490),(765,1085496716369961130),(768,117659959230487),(769,131957302050988),(784,134705409581170),(785,124808731189362),(786,136354609651826),(788,134154512908402),(789,1099002567986659442),(801,123323642009937538569273382),(803,136905640812658),(806,136355885252788),(823,9187519001731743850610),(827,255045873156951779398740230154),(828,424),(832,13651153631026661179442),(834,14942425704640249831496),(835,14315123789751604543522),(838,14942074387581001416719),(839,15089887040847405711394),(840,3449143),(841,3481903),(842,53332488618016),(844,127008761258150),(847,63140865400600210235890982374546571292),(850,11437499269896189689875),(855,3318043),(857,3416349),(858,124259243802738),(860,14351814606019314769930),(864,3514655),(865,17594266599438),(872,3186983),(876,3186987),(881,463901001343385614),(883,3547439),(886,127008157278374),(887,3186995),(893,247723820377620494),(896,3547447),(902,13208332681418425950255),(903,2535583481012140424776713698328608),(909,3547457),(910,3187043),(913,136355885252797),(920,3318099),(924,1121498023584948377),(926,3514703),(929,80273610948638),(931,3187027),(937,3514711),(945,1080990919330308294),(946,131951194357894),(951,3383655),(953,3481959),(960,3416427),(961,3481963),(963,1085494518957662409),(966,10551929453568162258970),(970,3449203),(974,396364600662482975),(977,129208119345182),(978,86743637538542289527496718),(986,390664928867130294257962794742765569982496),(987,100616656593031),(990,16106397727),(993,5682034072250747191318),(996,972895730502393991),(1001,15089999657227509891106),(1003,12987070831176561827872),(1005,6714970653592272502815),(1011,1080993112984207494),(1015,1058472920454586482),(1021,1010265462141132823407404638240),(1023,355810211233259546),(1032,14351922699557398528015),(1034,195611150781955346336275677201),(1041,166029410197518),(1054,98967590600871),(1061,3758489632),(1069,80273610948686),(1070,954879131560116373),(1078,118211057238130),(1082,124259109388402),(1085,100949106358957323512569887),(1087,98967590600828),(1089,1117016966630621298),(1095,118761685377159),(1100,639009),(1103,8276094665860160089348510792810521),(1105,15704342561),(1115,136903627317395),(1130,247724370401951767),(1131,360331405596942367),(1132,120960708722802),(1133,16107257990),(1140,1015841),(1148,10469621821),(1149,8634044598283698094194),(1151,517972787999858726),(1169,12415631392),(1192,3383583),(1196,118210990121095),(1197,4026925088),(1198,1121514514984001650),(1200,2941215),(1201,97021979058146242017361942),(1202,3449209),(1203,247603725516224686323537100806),(1205,544998782736465950),(1206,134705007009907),(1207,93547158688892175056152168894401340796468004322033696),(1211,1277985),(1212,571996609764109550677930729494),(1213,66528238829624),(1214,53332488683552),(1222,3547423),(1226,1044962120432017454),(1228,428),(1229,14206428078128464511811598),(1234,1040450275608043655),(1235,134150553231474),(1238,1179681),(1242,1396182408629731366),(1246,14508844018487257410519054),(1248,8671014676764995158130),(1255,3514721),(1257,3481935),(1263,80273610948732),(1265,420),(1266,131949516464243),(1270,1445722008624758840),(1272,8634040081488521805939),(1274,195611453197918226425913270294),(1275,3449175),(1278,1067471319455678578),(1279,463901001410535438),(1282,1117010367546597430),(1284,3416445),(1285,136351656443961),(1287,93468958605373),(1288,66527232204887),(1289,563003285641232413),(1291,824241204979908742),(1294,479138343840596640478122039811007288967193),(1304,1053905541636317214),(1305,8855473083355740102698),(1307,66524144861216),(1311,23878056036510077672480790),(1321,6494024117452704669832),(1322,3383667),(1326,66527433523256),(1330,2028471242300489109506482273075206),(1333,1382623778508455942),(1335,136347294523422),(1339,132506923581645),(1340,112163743301786),(1341,136349642858551),(1344,132506923409578),(1356,66528306159694),(1358,131951059410991),(1360,118761685434482),(1361,3449191),(1364,131953543487632),(1371,100615380738099),(1374,119311374540934),(1380,14094540954),(1384,563016481593032760),(1386,1441220603993653277),(1402,1085494518957400233),(1405,17594266632214),(1406,416),(1407,563003285641101341),(1408,4026990624),(1409,1116992767172804638),(1417,118761685926023),(1419,1080990366620311591),(1422,1116972981198831730),(1424,1044962122311319752),(1426,129207381934285),(1429,1121523315238314134),(1434,16643981345),(1437,136347294523470),(1442,127008760848519),(1451,1040450275608289415),(1454,963881381267652723),(1465,63779392733266),(1471,12617969311018801094687),(1472,1040432681274515591),(1474,968391028141899890),(1478,13097638680886774136866),(1485,13651153627726985224245),(1487,14020088512500852293692),(1489,13208413748962376736809),(1490,10551929453568162258958),(1492,517973337956999210),(1503,11437526291494759424041),(1504,37783396492985339107278880),(1509,12323506031598225670158),(1511,16711598134),(1512,136351656902713),(1517,100059182391311),(1519,26391433527334),(1521,1441220608355901472),(1522,14020966716625668972576),(1523,14315123789751940145186),(1525,14905419600110645796898),(1547,103915862761628),(1560,131957301944492),(1565,63779392602162),(1574,127008760782983),(1579,12987070831177165439005),(1581,1035927976296177703),(1584,129207784546474),(1593,309521584070576447957808676896),(1596,10551893420373096783894),(1602,98967590600734),(1603,85221816000646),(1609,1040455773099180166),(1614,127004733890631),(1618,100063678767134),(1623,128656954572938),(1624,13208386729564038815782),(1628,8634112154473641828406),(1629,31738066224962816346284066),(1659,213862125977699),(1667,1116991675178483832),(1668,1053967120931905690),(1670,1121523313090437255),(1676,124806650757288),(1681,9150404784419448447030),(1696,2039838),(1698,85222285762590),(1714,563016481593065532),(1722,98967590600782),(1728,1035926881885814886),(1731,11437373169657520111647),(1737,6442835983),(1738,126449676247070),(1747,413),(1752,549957784193497929607120731413282958934050),(1762,544988887400505424),(1768,287),(1785,1116958681439920143),(1793,108202661326189092844003375),(1808,16107405373),(1809,206716307021912),(1815,1441283832623333408),(1820,96722773211589328304013344),(1826,136351656124446),(1833,136351656296505),(1837,131953476337832),(1841,108203104088588605979025455),(1851,1116976276981882958),(1853,1747464832456163372),(1854,1116976278793887833),(1855,1116978477548707933),(1856,85768417288270),(1857,131951865110621),(1870,16106512399),(1872,972895730636382343),(1879,10551893420373029634070),(1880,117656066662489),(1914,1035883992542601231),(1916,131944549703695),(1920,12322780866295170981919),(1931,12683968544),(1932,12618036865563303231567),(1934,66498484090639526938230929),(1939,1245217),(1941,432371404898557974),(1944,1441283832623267872),(1949,544988887064903712),(1950,1837534625711849512),(1954,343),(1961,1966113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2561603 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b041d785dd0109 0xc095811f1332 0x29c2b68043008e 0x29e04c8292810b) (w 0xc4059c60d0469 0x29c0f980cb849e 0x4ac08f82c50602 0xc0218085008e)) (q (w 0x10c16240858146 0xd9c05340a3808e 0x2ec0da862901aa 0xc040978c8707e2) (w 0xc33e84130146 0x2160238043010a 0x240f980cb0551 0x10c33e80850006))) (q (q (w 0x1c8c4d34043808e 0xe041c381af07ae 0x8dc2c28477070a 0x59c12981b1066a) (w 0x64c0f8818507ca 0x2161458042808f 0x87c01a83e51925 0x2bd42d28419048a)) (q (w 0x44c0b381930ada 0xc021808503e2 0x107c15a848a806b 0xd411c8371025e) (w 0xc021808503e2 0xe0c05982c8806b 0x64c023844f035e 0x8cc0d88241024e)))) (q (q (q (w 0x7c40428035030a 0xeb201ac0030086 0x240af4043809e 0xa7402d40438086) (w 0xeb41e5844103a2 0x44c2b681330256 0x11e0018043026a 0xe40718b450251)) (q (w 0x3c9c4d680270e72 0x10c023817f12ee 0x59c2b6839d0b0a 0x9e01a80030226) (w 0x167426189230ccd 0x13d403c84030a8e 0x32bc04c83910372 0x2b2427e896d03a2))) (q (q (w 0x33c174838d0a56 0x5a404e814f00da 0xc01a83a506ea 0x6ec1d84043804e) (w 0x4cc095811f0612 0x4ac08f81bc808f 0x10c023c04700f3 0x9b41844043804e)) (q (w 0xc411382b91552 0x7cc1278239012e 0x55c0dc84f4810b 0x24418b8977135a) (w 0xd401380850086 0x2ac4bb40998006 0xd401380850086 0x11c04c40438006))))) (q (q (q (q (w 0xc01a8027010a 0x9c02183a48133 0x9c04840438132 0x9c04280470086) (w 0xb5a013c003006a 0x1e3402682e50952 0x74360879d0202 0xeb2021c999115e)) (q (w 0x64c01383ed02c2 0x10c42140478006 0x55417d404383a2 0xff465786230086) (w 0xe7411383e3008e 0xd40b381930b0a 0x10e001802707da 0x1884333886d1579))) (q (q (w 0xe7411385bd0556 0x254031814f025a 0xc0368169023a 0x7dc40a8214808f) (w 0x4c44218b7f0c02 0x1143b186631e8a 0xf5445783ff1642 0x34241088a790912)) (q (w 0x21b408d81d10576 0x305c0df8239039a 0x18c02381a10762 0xfb401a811d012a) (w 0x1b40a78169040a 0x11601380030086 0x8e4113826d1a31 0x1140f98031189a)))) (q (q (q (w 0xd4021814f00da 0x4ac1d640438006 0xa74099805a808b 0xc41fe81d303a2) (w 0x16141ce8227008a 0x4d4001803502ce 0x79c12740458086 0x53408e84f500be)) (q (w 0xa4a023c0030762 0x9b464382b3023e 0x6b402382c504de 0x11e01380450086) (w 0x18e4a887111e61 0x4cc03180b51085 0x8d4330888f03a2 0x93c14e8031012e))) (q (q (w 0x11c00481f30552 0xd40218135008a 0x6ca021cf530006 0xe940c982730946) (w 0x9c01a80430442 0x11e78b82f8808b 0x1984447801d03a1 0x1f40188843046a)) (q (w 0x114023829d03a6 0x88400181c1074a 0x7601380350086 0x16c0e840458266) (w 0x108c3768424808f 0x11741ec85bb07f6 0xa741e8848500f6 0x12642928521008e)))))) (q (q (q (q (q (w 0x1c0f98045093a 0x9cc00e813500f2 0xd402181c50c06 0x1e001802707da) (w 0x25dc79380c90445 0x10c05d8647000e 0xd433d8035004e 0xc541258c16800f)) (q (w 0xe64169401d862e 0x29411c801d0ada 0xd5423b802d060e 0xc01a81f100b2) (w 0x29418f401d800e 0x1641aa8477005a 0xc00381f1006a 0xc41cc8994804f))) (q (q (w 0x140c6a283a10e86 0x4d402f80270322 0x1f41ad8339003a 0x11dc0168239053a) (w 0x7c401a805906aa 0x23ba001c003000e 0x1e11280031466 0x7636181ab02f1)) (q (w 0x1e003804f06e9 0xc72013c2bb02a1 0x20a016c2bf0676 0xdc49d8077011e) (w 0xd611281688063 0x18d4378841d0c35 0x1605b8005020e 0x39ea013c225004d)))) (q (q (q (w 0xdec0ec843f0a82 0x19e434982891752 0x1b04411801c8087 0x7633c86931332) (w 0x28dc5f386b90641 0x394c4738859005a 0x21c04989e30d22 0x172400e81d7005b)) (q (w 0x7404988f30006 0x392022c5c90006 0x2b4432d8047881e 0x18c41a1839f03fa) (w 0x246449b89391b02 0x1c443cf804510d6 0x15cc003837d1b4e 0x196c023865c808b))) (q (q (w 0xd0c388879f073e 0x1b8c4088834808f 0xaec1638151044a 0x1a4434389b500b7) (w 0x278c14f838d0746 0x75c0088b0103fa 0x211c4248ca5190a 0x114414883b107e)) (q (w 0x15cc003837d0006 0x196c7808e52808b 0x19dc2c6859100aa 0x5c202fc8b3114e) (w 0x186c02f828900a6 0x2f9c36c86ef0302 0x5e402e80bd053e 0x229c42785c90d86))))) (q (q (q (q (w 0x266439e86c10b96 0x19e43498da70f3e 0x17e5ed89e30f2a 0x348c6d3871117c6) (w 0x22ac41788b51166 0xc72022c003008a 0x6da031c2bf067a 0x398c06c8ba30af6)) (q (w 0x3f411882290ace 0x208c371801d022e 0x19e43b986930d86 0x1a440eb80630f2a) (w 0x2164185406d93c6 0x2dc5d48bdf04c2 0x239c2b382c71746 0x23404988ed03be))) (q (q (w 0x19e43b9806300da 0x1b64f187950d22 0x190a03cc00303ae 0x3f4105823101ce) (w 0x1b0c4ff86e3022e 0x75c2ca89e30f2a 0x24fc6f986790ee6 0xc03c88790142)) (q (w 0x1ddc3a3848e80f3 0x30ec254840f0b62 0xc6418d8ad10cb6 0x18c46d3879f039e) (w 0xd14105865a80f7 0x18c1438289016e 0x45c07e807b80f6 0x266436086c3174a)))) (q (q (q (w 0x19e43498da70f3e 0x24644f187950d22 0x24e477a86311262 0x1e60018079126e) (w 0x259a041c57b0cb5 0xdec00d85f100a2 0x20d200dc6e31752 0xb1c00d80b707de)) (q (w 0x2e8c386861b00c6 0x21044248a3103ae 0x20ec41f8a6f108e 0x19e43b980791052) (w 0xc4f187950d22 0x19cc2238a648037 0x31c1c782f11aca 0x764010826880a3))) (q (q (w 0x1b0c0bc80e100a2 0x186c3d589990d82 0x1dcc20389e30f2a 0x1466d3879f0cf2) (w 0x22cc69188ad17b6 0x20bc0f188b51972 0x6c42788a71156 0xc02289e30f2a)) (q (w 0x7442148496808b 0xc7419183390202 0xc4f1869103ae 0x1c33d804480c7) (w 0x82c1148064808b 0x3cf2032c9ff0dc6 0x84204820b01ce 0x1e613488ff050e))))))) (q (q (q (q (q (q (w 0x2262042c3b913fd 0xc84042808f8126 0x11f425a810103ae 0x9c400189e30d22) (w 0x32940d24085808a 0x21433d847d108e 0x72003c007008a 0xc42189331df2)) (q (w 0xe92022c8af0b92 0x10240c54085844a 0x75c03689448123 0x2484018894680db) (w 0x75c036864f10e2 0x19e43b9869305da 0x11445788431266 0x2f7a018c0070006))) (q (q (w 0x1a4c142404583ae 0x1f6c475406d8cf2 0x45204ac83f0006 0x1b0c5d280f70636) (w 0x266436087310502 0x1a9204bc9e30f2a 0xa24043868d0d72 0x278c3498691012e)) (q (w 0x2f9c38e85690cf2 0xbb4001809517d6 0x246443585c9000e 0x2560038085107e) (w 0x18c15d80db02a1 0x15cc022822518c2 0x18e0018da70e22 0x1a3435c82c70279)))) (q (q (q (w 0x21644738beb17ce 0x1a4400382ed00c6 0x74043809313c6 0x18e00185c9012a) (w 0x24c031802d11e5 0x2540eb85c9003a 0x21402240638006 0x21633d8030808b)) (q (w 0x26d4064805b17cd 0x21442380b90112 0xbb403188291076 0x369c38881d7000e) (w 0xc04a89e30d22 0x20bc176805e80b7 0x21445a8d230006 0x16e02d88ab000e))) (q (q (w 0x16c018867b0035 0x78c69180508037 0x22d45ed867b1166 0x229c42789e30f2a) (w 0x22b465c882f1156 0xc018805b0036 0x9c404789fe8037 0x11441f40318006)) (q (w 0x6c25a80030062 0xee46c34031800e 0x9c40eb89e30d22 0x6c25a847d0006) (w 0x8f4265835c808b 0x4fc06480e3108e 0x3ac300883912ee 0x278c3e386910642))))) (q (q (q (q (w 0x20fc0eb82a30772 0x5fc0038003008a 0x6c25a847d001a 0x1ffc47540078062) (w 0xc60b7882e8037 0x11a022ce9d02f1 0x6c001405b8c62 0x17e003801b826a)) (q (w 0x21641dd867b11e5 0x743ff88f511ce 0x2bec07b80190b92 0x1c02f81350006) (w 0x4cc33d80b88033 0x646d38711000e 0x1c09a80030062 0x1c09a80448033))) (q (q (w 0xc00c89990d82 0x9a200cc0191086 0x23b442c8e630122 0x19e43b9801b03ae) (w 0x5e40438afb0ffe 0x4d400c89990d82 0x2da00dc003000e 0x18c45d1861b058e)) (q (w 0x1e545cd86e300ca 0x75c134840913c6 0x7633c87731cc6 0x7465280210641) (w 0x20ec414869100ca 0x10244f187951736 0x1dcc73181d704d2 0x19ec044401d8cf2)))) (q (q (q (w 0x20d423285db04fe 0x21245188783003a 0x75c42082690cf2 0x6400d8843107e) (w 0x1c09a80310006 0xa0451b40198006 0x6e04988f3005a 0xa1a00ec2810641)) (q (w 0x4142f3402d91aa 0x4142194031886a 0x10bc16581cb1862 0x14444d280f50eca) (w 0x3ac078804f0ffa 0x11617381d10d86 0x2512027c2e703a1 0xa84438892100b6))) (q (q (w 0x23bc6d387db128e 0x642c48003008a 0xc6c30f40459086 0x159411284890512) (w 0x1b9c53b8a811592 0x17e4f187950b96 0x200c53d8ad11001 0x17c07680f509d6)) (q (w 0x16a02fc0eb0006 0x18e1a186310106 0x1b040bc813500bd 0x13c361899901e2) (w 0xa8402d404f8cf6 0x14b447c814a80b7 0x3d41ea842f0b0e 0x13c00c405f91ea)))))) (q (q (q (q (q (w 0x19ec022404f808a 0x20a402d8088808b 0x16e4238da71076 0xc0278849008a) (w 0x3a72022c0190b12 0x13e02280030cf6 0x11602280030036 0x114424804f00b5)) (q (w 0x11600c85890006 0xb3c5f3833b15a9 0xf8c780842b0d72 0x24ec3fe851109ce) (w 0x3ac411802d1242 0x1cf407e80f101ee 0x7444a381790e36 0x1b0c4cc86c1174a))) (q (q (w 0xc02285cb0dce 0x13e0018e9d11de 0x24ec4a289e500f5 0x1e7c38089471242) (w 0x172c37385891b4e 0x2e9436180fd01ee 0x3a7400189990d82 0xc0228019009e)) (q (w 0x277c02486b8809f 0x13ac27d89a50892 0x24b42c4854b0a9a 0x127c48b80f11006) (w 0x3ac07a84391592 0x28dc14f80f11006 0x26644e780030686 0x208c4a68da70f3e)))) (q (q (q (w 0x1b0c2e586e70006 0x26643608179026a 0x6742628f1c80cb 0x2c0456a838d104a) (w 0xa22041c5cb0e36 0xcec18c8085816e 0x21c04180f4810f 0x24fc49488010fba)) (q (w 0x3f407880f701d6 0x26643608179026a 0x1b0c01682a10546 0x18c00185cb0dce) (w 0x1e7c2c4802d0542 0xc41186c31b4e 0x19ec03285cb0dce 0x1b045d281d10f0e))) (q (q (w 0x23ca016c56d1332 0x23b447a8b3b00f6 0x3dc07e802d11ce 0x1b042c486c3174a) (w 0x172c38086e71332 0xc33d8da70f3e 0x64027867b0036 0x210c00dc0450006)) (q (w 0xb433d805a805b 0x212400180190b12 0x2f8c2ad40198036 0x51c2e5871b0fb6) (w 0x20bc45988a7109e 0x228433d8999139e 0xc45788a5116a 0x2e043f840198032))))) (q (q (q (q (w 0x30c200dc339069e 0x414018814f04ea 0x5ca016c1cb023e 0x9ea022c1f50732) (w 0xc02287e70256 0x236c6868262808b 0x6433e802d008a 0xd640f58058805b)) (q (w 0x172c1b08552808b 0x34c41e404f8126 0xcdc0b4823703d6 0x10a4750405b8662) (w 0x9ac069820d18c2 0x1f9c0f483cd0792 0x1f4c44f406383f2 0xf9c2b9806280cb))) (q (q (w 0x18e00c8003005a 0x1ee5f1855b028d 0x251c4888945007a 0x21c44908e9d11de) (w 0x26642e589cf0e36 0x37a031c00300c6 0x2f2c21e817900aa 0x23bc48889011266)) (q (w 0x1cf443889211d3a 0xb400189990d82 0x162016c84300c6 0x139c1ad81c30b3e) (w 0x1fec28084eb0ffa 0x217202ac9111242 0x124c46d816d1a1a 0x8bc1b9802f00ea)))) (q (q (q (w 0x396c33a85331d06 0x15434782ed0c72 0x5e407581351656 0xef4388895102f6) (w 0x2a7402288711242 0x1ecc00182a1053e 0x251c48887670fae 0x15408887fc80c7)) (q (w 0x1f5c49087fb0a02 0x1f4c03140559222 0x21c4490876700aa 0x18e00182a1128e) (w 0x89400081e10511 0x1b44189831f0286 0x2f45f58be70d5e 0x38bc0bd81790746))) (q (q (w 0x1b9c4c68ad5077a 0x21c449080630e36 0x1142c4894711de 0x139a022c0030542) (w 0x14440e181110b3e 0x2634038817a80c7 0xd1c50e8beb0ece 0x1d9402480630ffa)) (q (w 0xce402c82dd03ea 0xc14f82a1008a 0x251c47788711242 0x18c3fe40459222) (w 0x1f4c19c834b00b2 0xbd438883bf0782 0x11402e876700aa 0x23bc43889210006)))))))) (q (q (q (q (q (q (q (w 0x1241e34045928e 0xd7c360813513e2 0x266421e87ff0eba 0x21c449089011b4e) (w 0x1564a388ef1d3a 0x273c07083c3113d 0x10f436187ff0ffa 0x11401b84171332)) (q (w 0x23bc43889210006 0xde49d8911128e 0xf438d89cf00f5 0xdc4a285cb1332) (w 0x23bc4a3891100aa 0x6449088711d3a 0x2dca016c02d0006 0xb4421403780a2))) (q (q (w 0x1e2022c67b005b 0x159c070804304fa 0x172c3738823017a 0x1561f580b080a3) (w 0x1f5c50e80651601 0xef202cc999139e 0xa7c1508a1d0fa6 0x56388875d002a)) (q (w 0x2f9c36881e10109 0x122427e40638542 0x19602d82bb0d02 0x18cc27d81870c39) (w 0x10f42a58db107a6 0x26644e78917129a 0x1c64f18795092a 0x25f431b84730a0d)))) (q (q (q (w 0x159473f861b0d2a 0xfd4683837d05b2 0x1f7421e80151002 0x12541518da7122a) (w 0x208c03889e30f2a 0xa7c15085cb0dce 0x186a03ac5890b92 0x2f8c3188be719ee)) (q (w 0x26c24a807100ea 0xa84411805b0576 0x1e540758135053e 0x1ffc027871b0dce) (w 0x13342e589e30aa6 0x16e2e480930b12 0x3ac40388ab705f9 0x3c02038c917129a))) (q (q (w 0x39fc213897d09a2 0x341c06982d90bf6 0x1f7440083f506fe 0x3ac4cc873d122a) (w 0x16c0e8855301e6 0x4e203ac04f0546 0x2fac5f380d90da2 0x388a03dc8230542)) (q (w 0x1d45f1807b1422 0xa7c150882300e2 0x1e7c07580f901fe 0x1ffc027871b0dce) (w 0x7442e58da70aa6 0x162418985c900b6 0x153202dc0030126 0x253473e8803069e))))) (q (q (q (q (w 0x25f427580a880e3 0x38e4299806b0672 0x56c21881a701d2 0xf6c2ff807305c6) (w 0x1c41bf80f5001e 0x1f7c2a5835f142e 0x2bd42c48917129a 0x1e7c38d8999139e)) (q (w 0x1ffc09a80eb1b4e 0x172c37388230aa6 0x13c151829f0126 0x15b42d487870006) (w 0x18e433a400f80b6 0xb8c1d983510a66 0x200450b80f50106 0x24543ee801506be))) (q (q (w 0x369c3d583131252 0xa7c2e586e71046 0x1ae00182a10546 0xecc6b2813b01f5) (w 0x273c2a58cbb0cb6 0x369c3d5879f1332 0x18c42e5871b17c6 0xa242e8861a80e3)) (q (w 0x8400f81811e02 0x865f380630dde 0x18c40388909121e 0x16a4007806b17c6) (w 0x15b42c483130f0e 0x1e5438d89990e7a 0x2f409a80eb13c6 0x1b9c41185530ffe)))) (q (q (q (w 0x16c02780930b96 0xd24031400f8006 0x241c75882fd01fe 0x24b448b894d1282) (w 0x24c2e586e71046 0x12429e82ce80d7 0xd7c03189f117ca 0x24a448a890501fe)) (q (w 0x208c05e8135127e 0x3fc03140498126 0x1c4484890f11ee 0x3c035804917c6) (w 0x1eac05e8823009e 0x154c3ff871b0dce 0xc4c02d85cb1b4e 0x640168589008a))) (q (q (w 0xa22007c0030126 0x400f804982e2 0x2f45f3807b0db2 0x14f40a1405b853e) (w 0x266439e802080d7 0x1b9c41189e30f2a 0x1a2010c0930b96 0x19744b784ff09f6)) (q (w 0x1ed450489650766 0x1a02034c6bb0d7a 0x278c06280c30f2a 0x5ec0bb808d0776) (w 0x1c614f82a100d2 0x19432e81111ced 0x1c4438a8a5512ca 0xc2039c8f30782)))))) (q (q (q (q (q (w 0x216c08880f50bf2 0xd3c00d82dd0fe2 0x23cc54c80730672 0xe34208403191ea) (w 0xf041df80250036 0x238c27989631426 0x1ce47a88f30062 0x23d42e48071026a)) (q (w 0x239c42c88f31532 0xb4203ac0030b12 0x1c441e080730036 0x1c403a817712a2) (w 0x216447385890006 0x23d402288f31532 0x6401685c9001e 0x197402f8e7680e3))) (q (q (w 0xb64740405f91e6 0xce41d9828f173e 0x29543cf87ab00be 0x23d44798a9900ca) (w 0x17e00182a30fa2 0xb645078e8118e5 0xfd41bf8d7501a6 0x23d407984f30fe2)) (q (w 0x17c0e8406581d6 0x3ac479813500ca 0x17e00182a30fa2 0x1e5405f80c10d01) (w 0x5e404689e30776 0xa7c150806900be 0x216447385890006 0x172447a88f31532)))) (q (q (q (w 0x1964f683c080bf 0x6c47c84eb1781 0xc4168813316ae 0x1042018c8f511e6) (w 0x6c099828f0352 0x284c03280250672 0x2a6401888e309e6 0x3ac02f88f511e6)) (q (w 0xb4007804500e2 0x30c340401b8032 0x1b0c04683bb018a 0xc64f1879515f6) (w 0x1ac14485cd0241 0x604000801f0c36 0x1e540ba80bd00c6 0x1bbc5f586af13c6))) (q (q (w 0x30461d400197ce 0x1a340bc401f817e 0xc400f8beb0002 0x17e04683ba8003) (w 0xc400f8001007a 0x1c6c373898d17c6 0xc00d88ed0b96 0x216447385890626)) (q (w 0x23d402288f31532 0x3c4728019001e 0x18d431980228003 0x21fc3db8e7c801f) (w 0xce411b800f12f6 0x152c411803d052a 0x3ac09a89cf0dce 0x1ffc4cc85cb087a))))) (q (q (q (q (w 0x25341be81a30aa6 0x15cc0018093125a 0xb400c88f5122e 0x142007c001008a) (w 0x24fc49b8257053e 0x208c3ff85531252 0x6e2e586e70126 0x9a402083ef0009)) (q (w 0xa84070804304fa 0x250412b8567053e 0x2f400d8939125a 0x24c2a987ff1046) (w 0x172c373871b0626 0x23d400189e30f2a 0x1140008019001e 0x95c5f1805a800b))) (q (q (w 0x208c38d8919126e 0x1f24009400f8dce 0x12f41ee827707b2 0x152009c00307ce) (w 0x5448a401b817a 0x6c48280131002 0xc04985c914ee 0x24a412b8929026a)) (q (w 0x208c6d389990e7a 0x154c3ff800f0dce 0xc4c2e585c90126 0x17d409040138006) (w 0x1a0424783cf0956 0x2f9c39886ef0302 0x95c14f82a117d6 0x1c6c5f186e71046)))) (q (q (q (w 0x196c1d9804e8047 0x6c011857b0276 0x1e7c4cc873d0626 0x278c3ca8da70f56) (w 0x172c37380931046 0x18c42a987ff017a 0x19dc36c80488037 0x208c12b829f17ce)) (q (w 0x6c009403d8dce 0x24c2a987ff001e 0xc2e585730626 0x163432c400f8b92) (w 0x604340861b099e 0x14c37780230512 0x5e412b803d17ce 0x1e7c37389990d82))) (q (q (w 0x2f8c4f187951b4e 0xc400f85cb0e36 0xc400f805f0027 0x239c42c88f31676) (w 0xc4c2e4800f11d6 0x8b4580400f8006 0x18e41d186f30c36 0x1e40ec867701b2)) (q (w 0x28412b80e1053e 0x1e54494893f126e 0x1b9c049882313c6 0x154c3ff80bd0b96) (w 0x24c401082568037 0x1b9c04988231232 0x154c3ff80bd0b96 0x4c2b380368043))))))) (q (q (q (q (q (q (w 0x18c42e586e71046 0x3840ec838e8027 0x15e448e84951962 0x2f8c01080130af6) (w 0x208c05e801b0c62 0x1c6c04985530ffe 0x1e5455185cb0dce 0x7c02f401b93c6)) (q (w 0x23cc59d80130062 0x6c47588e710b2 0x1140008005001e 0xb400c83130006) (w 0x1a3c0a388388003 0x20a414f82a1000b 0xd34002400f9076 0x3c4ad884b074e))) (q (q (w 0x273c38d884917c6 0x20ec41489990b96 0x1144238003106a 0x167a980018002) (w 0x13dc0e780e50d3d 0x1bc1928d8709de 0x242433d8b351416 0x63c2c4800d11d2)) (q (w 0x12d408086fb0306 0x1eac44c809308fa 0x369c4f187010f3e 0xc00280010b96) (w 0x1c0578000801f 0x1ef40004007801e 0x34c0d389f0801f 0xc7c0b28199048a)))) (q (q (q (w 0x3c9c09983f5005e 0x26b4009c00d12ee 0x1e0038001001e 0xfc04f81630159) (w 0xbac2c3800904ce 0x11bc213852d16ba 0x3c9c09988d708aa 0xfac006817f12ee)) (q (w 0x9c4001809308fa 0x444c89ad000e 0x25ac0098ca4800f 0x11f433d884709e6) (w 0x44d680071072 0x1fc1174009800a 0x3c641da84891092 0x19ec42384f312d6))) (q (q (w 0x144bb8839106a 0x2441f89990ea6 0x6000847d000e 0x4d40914005802e) (w 0xc63c817901d6 0xc049800106ca 0x2282003c00106ca 0x2702004c7f10682)) (q (w 0xec1eb800b0b72 0x2e2b7837d1106 0x182007c19f0b95 0x8941fb4013853e) (w 0x1ffc10185528033 0xa00dc0010006 0x90c450401f8fb6 0x7e00f88e50fe2))))) (q (q (q (q (w 0x3c403082810d85 0x21643f888a111ea 0x19ec5e8801b11ce 0x400f829f002e) (w 0x101200bcf270006 0x42a988a10012 0x5c0e886010006 0x5412140099e4e)) (q (w 0x20ec41488491b4e 0x1f8c41a8839105e 0x260018f270012 0x212400a839b00b1) (w 0x20ec3f188390aae 0x369c36080071052 0x41b280031332 0x1612004cf270012))) (q (q (w 0x34c0d783d903da 0x8841618875085e 0x15bc03381db041a 0x4c00840158002) (w 0x4001883b1052 0x67c4754013905e 0xc00085cb0aa6 0x40078002802f)) (q (w 0x1fbc126811c801f 0x42b7849d0d6a 0x2e944b0870c8037 0x210c74e83771266) (w 0x8650988f4803f 0x15ac12a833b1719 0x1e944cd8a3f13ea 0x248400f8101174a)))) (q (q (q (w 0x3a7443888ef162e 0x7e00180011086 0x4da011c545076d 0x257424e88b7049a) (w 0x315a016c0010012 0x3cc47418e2105ee 0x24447178921128e 0x1acc388875d10e2)) (q (w 0x943c686bb12a2 0x5409a8133115e 0xb40e880010f46 0x7442e4801e805f) (w 0x19f4017802d115e 0x4042a988f2803f 0xf8c3aa84d8805b 0xd0c27989790052))) (q (q (w 0x19ec001802d0202 0x40479580010ade 0x74400087a30006 0xc12014c01f0036) (w 0xe5c1ec402d886a 0x2c7400580390932 0x11bc23a87cb005a 0x229445988a11e76)) (q (w 0xb0c53b81d10052 0x42b7801b0216 0x2e00f867b0012 0x26f46c980930041) (w 0x7042e2860f053a 0x9431484bb0c9a 0x4cc1128141164a 0x77427583dd026a)))))) (q (q (q (q (q (w 0x25642c18b8513fa 0x5ac58e810f1626 0x19ec0048001093a 0x5a00dc00304ee) (w 0x1c3a00bc1d10202 0x22ac50288b507d6 0x5c45388a51142 0x2c000801b03a2)) (q (w 0x4a00bc01f0cf6 0x20fc423884903ae 0x2c00b882f1c8a 0x2e00f867b0006) (w 0x24188810d0fcd 0x5e33e8001030a 0xd4c68c85d9054d 0xeac3db82df0672))) (q (q (w 0xe2c00b867b163a 0x24000800b057a 0x25dc09980148017 0x82200ac67b0016) (w 0x71c34c803f0066 0xb443a862507b2 0x5fc00481330046 0x42c2b789ad12ee)) (q (w 0x54000800b001a 0x5633d8f52801b 0x13bc16b40178016 0xa2426c84db00ae) (w 0x364c1f5887b1d5e 0x274c36087531132 0x361c37e86ff0d26 0x316c00b8b351416)))) (q (q (q (w 0x4040c7800d04e2 0x44bb81550006 0x36005847d096a 0xc0eb80350511) (w 0x1594315401b8576 0x17ac701862f0912 0x25944fb8aa30cba 0x197200fc0010006)) (q (w 0x1dbc0be879f0c7a 0x56406c8e030de6 0x6a010c0010006 0x7c37080210116) (w 0xc8415d80bf0206 0x22646ca8491136a 0x23a44bb85c90266 0x1e8c41f81d71052))) (q (q (w 0x391400184b50002 0x11f400b8b3509e6 0x3600688390016 0x24084810d035d) (w 0xcc41b48206802f 0x41406980170362 0x24000818507ee 0x2e0058977001a)) (q (w 0x4cc000866f11b1 0xa0447c895a801b 0x172c361808d0802 0x140e881010aa6) (w 0x19ec002c0030002 0x256c3e989468037 0x10041f982810e5e 0x234172892110e2))))) (q (q (q (q (w 0x13b419f804d05ae 0x2bec2e586c309e2 0x42a987c3080a 0xc09981550b12) (w 0x409982591222 0x19ec00d800d03a2 0x9640078932801b 0x3400080050266)) (q (w 0x19ec4218bcf0cf6 0x394c00e8a36800b 0x1a442a986c311e6 0x1ffc015400d93c6) (w 0x2a8409a813309d6 0x400680eb04b2 0xa00dc003000a 0x6c0e88101001a))) (q (q (w 0x18c02e400d800a 0x3fc07c8be300be 0x172c07787110d26 0x12c0e88da70cf2) (w 0x229445688b3116a 0xc006884f114e 0x1624002800b0002 0x10141a18936801b)) (q (w 0xc0008101001e 0x13541f48684801f 0x8bc02e848917d6 0x14cc4068be300be) (w 0x2bfc3a9871101f2 0x369c07785cb12fa 0x22d44558a051332 0x213c45388a51166)))) (q (q (q (w 0x421081d1001e 0x3400580030ae2 0x19ac2df400d800a 0x9f414f8781008e) (w 0x2bf46d381cf03ae 0x212400980111606 0x20bc001883b1052 0x2c42088471c8a)) (q (w 0x1a002c005001a 0x6c2003c0051ba2 0x614004811111f6 0x64402400d8002) (w 0x1d740a984a10402 0xd9400688371b4e 0x211c420883b0002 0x1400388391a82))) (q (q (w 0x1e00a80058016 0x10ac0708c9d1e01 0x274c75780c3059e 0x75462d88990cf2) (w 0x21840cb8d87039a 0x554451818f0686 0x4040038b3512ee 0x266436089e30d22)) (q (w 0x11f425a800b0006 0x9c066400d800a 0x371420680e5177e 0x34420a838d0cda) (w 0x297400080030266 0x18ec4f189f70d22 0x3e279897b0c7a 0x5f4118810314d5))))))))) (q (q (q (q (w 0x2efc0668321017e 0x1a440008003039e 0x3c4bb401193c6 0x391441c88e91076) (w 0x1c59a800d1052 0x3e002847d096a 0x26d419080bf06f1 0x4400781d700ee)) (q (w 0x25ec34886930c7a 0x13cc47489e30cf2 0x20a441d88391c8a 0x12d40038b35001a) (w 0x14451847d0002 0x5a003c00b0006 0x6c4129812514a6 0xa2403681cd053a))) (q (q (w 0x89400480010006 0x96a006c6790d26 0x24000811906ae 0xbcc132840a801f) (w 0x2400182ef02ba 0x94a008c00107ee 0x1edc1ab800f0102 0xfdc1ef83650012)) (q (w 0x25dc0058003000e 0x2600289ad0002 0x1f404982db0021 0xd941fb8009001a) (w 0x5fc4bb89ad000e 0x2c0008003000a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h79 h95 h96 h97 h103 h109 h112 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561603 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3938,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z972 18),(R (R Z1795 u97 97) u103 103),(R Z2800 u126 126)⟩,⟨⟨Z308,Z4017,Z308,Z308⟩,Z1135,Z2056,Z3318⟩,⟨⟨Z531,(R Z4120 u56 56),Z531,Z531⟩,(R u82 Z1319 82),Z2241,Z3579⟩,⟨Z778,(R Z1494 u95 95),(R u98 (R u82 Z2577 82) 98),Z3803⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3957 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R u98 Z1840 98),Z2947⟩,⟨⟨Z353,(R Z4038 u103 103),Z353,Z353⟩,(R u32 Z1187 32),Z2106,Z3424⟩,⟨⟨Z590,(R Z4145 u56 56),Z590,Z590⟩,(R (R Z1366 u31 31) u59 59),(R u109 Z2309 109),Z3633⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u32 Z1512 32),Z2636,Z3860⟩⟩,⟨⟨⟨Z186,(R Z3976 u79 79),Z186,Z186⟩,Z1058,(R u34 Z1916 34),Z2990⟩,⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1242,(R u98 Z2152 98),Z3465⟩,⟨⟨(R Z640 u45 45),(R Z4161 u126 126),(R Z640 u45 45),(R Z640 u45 45)⟩,(R u32 Z1400 32),(R Z2354 u45 45),Z3690⟩,⟨(R u82 Z907 82),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2693,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3999 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1089 18),Z1962,(R u128 Z3114 128)⟩,⟨⟨Z489,(R Z4101 u126 126),Z489,Z489⟩,Z1277,(R (R Z2217 u111 111) u123 123),Z3539⟩,⟨Z716,(R Z1442 u96 96),(R Z2459 u64 64),Z3760⟩,⟨Z941,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),(R u34 Z1802 34),Z2898⟩,⟨⟨Z315,Z4023,Z315,Z315⟩,(R (R Z1155 u31 31) u55 55),Z2064,Z3324⟩,⟨⟨Z541,(R Z4133 u112 112),Z541,Z541⟩,(R u82 Z1328 82),Z2252,Z3593⟩,⟨Z784,(R Z1498 u125 125),Z2594,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3961 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z1855,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z384,Z4043,Z384,Z384⟩,(R Z1205 u56 56),(R u34 Z2119 34),Z3439⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,Z1375,(R (R u109 Z2324 109) u111 111),Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),(R u32 Z1516 32),(R (R Z2646 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z194,(R (R Z3980 u79 79) u126 126),Z194,Z194⟩,Z1065,(R u34 Z1924 34),Z3001⟩,⟨⟨(R u65 Z440 65),Z4062,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1254,(R u98 Z2161 98),Z3491⟩,⟨⟨Z652,Z4165,Z652,Z652⟩,(R u32 Z1407 32),(R u63 Z2388 63),Z3703⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1669 1) 34),Z2700,Z3900⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),(R Z1982 u55 55),Z3194⟩,⟨⟨(R Z510 u66 66),(R Z4107 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3545⟩,⟨Z720,Z1453,Z2511,Z3765⟩,⟨Z951,Z1754,(R Z2751 u125 125),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),Z1824,Z2912⟩,⟨⟨Z319,Z4028,Z319,Z319⟩,(R Z1176 u95 95),(R Z2089 u45 45),Z3333⟩,⟨⟨Z548,(R (R Z4137 u56 56) u112 112),Z548,Z548⟩,Z1337,Z2259,Z3614⟩,⟨(R u32 Z789 32),(R u32 Z1502 32),Z2610,Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3965 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u109 Z1887 109),Z2966⟩,⟨⟨Z403,Z4047,Z403,Z403⟩,Z1215,(R u34 Z2128 34),Z3449⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,(R (R Z1390 u95 95) u123 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3654⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1552 u96 96) u126 126),(R Z2670 u56 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3984,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,(R u98 Z1938 98),Z3085⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,Z2179,Z3498⟩,⟨(R u109 Z664 109),Z1418,(R u63 Z2401 63),Z3719⟩,⟨Z924,(R u34 Z1726 34),Z2719,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z275,(R Z4009 u56 56),Z275,Z275⟩,(R u82 Z1115 82),Z2013,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z518,(R Z4111 u103 103),Z518,Z518⟩,(R u18 Z1293 18),Z2228,Z3559⟩,⟨Z726,(R (R Z1470 u31 31) u61 61),(R Z2537 u97 97),Z3787⟩,⟨Z961,Z1768,Z2762,(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3953,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4032,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1180 u95 95) u119 119),(R u109 Z2096 109),Z3341⟩,⟨⟨(R Z560 u79 79),Z4141,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1349,(R Z2272 u112 112),Z3618⟩,⟨(R u32 Z796 32),Z1507,(R (R Z2620 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨Z172,(R (R Z3972 u79 79) u112 112),Z172,Z172⟩,Z1051,Z1905,Z2972⟩,⟨⟨(R u1 Z408 1),(R Z4053 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1234 u96 96),(R u34 Z2137 34),Z3460⟩,⟨⟨Z620,(R Z4157 u126 126),Z620,Z620⟩,Z1394,Z2343,Z3680⟩,⟨(R u82 Z901 82),(R u32 Z1623 32),Z2680,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3993 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1082 18),(R u98 Z1949 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1268,(R Z2195 u59 59),Z3517⟩,⟨Z694,Z1429,Z2450,Z3745⟩,⟨Z936,(R u98 Z1737 98),(R Z2725 u61 61),(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z293,Z4013,Z293,Z293⟩,Z1126,Z2029,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z525,Z4116,Z525,Z525⟩,(R u18 Z1303 18),Z2233,Z3574⟩,⟨(R Z748 u31 31),Z1478,(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨Z966,Z1781,Z2782,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3939 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z973 18),Z1799,(R Z2801 u126 126)⟩,⟨⟨Z309,Z4018,Z309,Z309⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2058 u103 103) u112 112),Z3319⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,(R u82 Z1322 82),Z2242,Z3582⟩,⟨(R u32 Z780 32),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3806⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,(R u98 Z1841 98),Z2958⟩,⟨⟨Z362,Z4039,Z362,Z362⟩,(R u32 Z1190 32),(R u109 Z2109 109),Z3427⟩,⟨⟨Z596,(R Z4146 u56 56),Z596,Z596⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2311 109),Z3635⟩,⟨Z830,(R u32 Z1513 32),(R (R Z2641 u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨Z187,(R (R Z3977 u56 56) u79 79),Z187,Z187⟩,Z1059,(R u34 Z1917 34),Z2991⟩,⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1247,(R u98 Z2154 98),Z3467⟩,⟨⟨(R Z643 u45 45),(R Z4162 u56 56),(R Z643 u45 45),(R Z643 u45 45)⟩,(R u32 Z1401 32),(R u109 Z2362 109),Z3692⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1663 1) 34),Z2696,Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4000 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1094 18),Z1965,(R u128 Z3115 128)⟩,⟨⟨Z497,(R Z4103 u103 103),Z497,Z497⟩,Z1280,(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z717,(R Z1446 u96 96),(R Z2460 u64 64),Z3762⟩,⟨Z948,Z1746,(R (R Z2747 u119 119) u125 125),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u34 Z1810 34),(R u128 Z2900 128)⟩,⟨⟨Z316,(R Z4025 u112 112),Z316,Z316⟩,Z1156,Z2067,Z3325⟩,⟨⟨Z542,(R Z4134 u112 112),Z542,Z542⟩,(R u82 Z1329 82),Z2253,Z3595⟩,⟨(R u32 Z785 32),(R (R Z1499 u95 95) u125 125),Z2597,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3962 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z1868,(R Z2963 u125 125)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,Z1211,(R u34 Z2122 34),Z3445⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,Z1381,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3642⟩,⟨(R u18 (R u1 Z840 1) 18),Z1532,Z2647,Z3873⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3981,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1069,(R u98 Z1932 98),(R Z3016 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,(R u98 Z2163 98),Z3493⟩,⟨⟨(R u109 Z653 109),(R Z4166 u126 126),(R u109 Z653 109),(R u109 Z653 109)⟩,(R u32 Z1411 32),(R u63 Z2390 63),Z3704⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1719 34),Z2706,Z3901⟩⟩,⟨⟨⟨Z244,Z4005,Z244,Z244⟩,(R u82 Z1109 82),(R Z1983 u55 55),Z3195⟩,⟨⟨Z512,(R Z4108 u103 103),Z512,Z512⟩,Z1286,Z2223,Z3546⟩,⟨Z721,Z1455,Z2512,Z3773⟩,⟨Z952,Z1763,(R (R Z2752 u119 119) u125 125),Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3949 u103 103),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),(R u98 Z1826 98),Z2920⟩,⟨⟨Z320,Z4029,Z320,Z320⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2091 109),Z3335⟩,⟨⟨Z554,(R Z4138 u112 112),Z554,Z554⟩,Z1341,Z2265,Z3615⟩,⟨(R u32 Z791 32),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3967 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,Z1888,Z2968⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,Z1218,(R u34 Z2131 34),Z3452⟩,⟨⟨Z617,(R Z4154 u56 56),Z617,Z617⟩,(R Z1391 u123 123),Z2329,Z3665⟩,⟨(R u82 (R u65 Z866 65) 82),(R u32 Z1617 32),(R Z2673 u56 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3985,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R u98 Z1942 98),Z3086⟩,⟨⟨(R u65 Z449 65),(R Z4085 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1264,Z2185,Z3500⟩,⟨(R Z665 u79 79),Z1423,(R u63 Z2402 63),Z3722⟩,⟨Z926,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨Z283,(R Z4010 u56 56),Z283,Z283⟩,(R u82 Z1119 82),Z2016,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z519,(R Z4112 u103 103),Z519,Z519⟩,(R u18 Z1297 18),Z2229,Z3560⟩,⟨Z729,(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),Z3789⟩,⟨Z962,Z1769,Z2773,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3954,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4033 u126 126),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R Z1181 u95 95) u119 119),(R u109 Z2097 109),Z3372⟩,⟨⟨(R Z564 u79 79),Z4142,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1355,(R Z2274 u112 112),Z3619⟩,⟨(R u32 Z797 32),Z1508,Z2623,Z3849⟩⟩,⟨⟨⟨Z175,(R Z3973 u79 79),Z175,Z175⟩,Z1052,(R u34 Z1906 34),Z2977⟩,⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,(R u98 Z2145 98),Z3462⟩,⟨⟨Z621,(R Z4158 u56 56),Z621,Z621⟩,(R u32 Z1395 32),Z2344,Z3684⟩,⟨(R u82 Z902 82),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3994 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z478,(R Z4095 u56 56),Z478,Z478⟩,Z1271,(R Z2196 u59 59),Z3521⟩,⟨Z695,Z1430,Z2453,Z3756⟩,⟨Z937,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4014,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1129,(R Z2034 u56 56),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,(R u18 Z1305 18),Z2235,Z3575⟩,⟨(R Z749 u31 31),Z1479,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z967,Z1782,Z2783,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3940 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R u34 Z1800 34),(R Z2804 u126 126)⟩,⟨⟨Z310,Z4020,Z310,Z310⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2061 u103 103) u112 112),Z3321⟩,⟨⟨Z533,Z4122,Z533,Z533⟩,(R u82 Z1323 82),Z2243,Z3589⟩,⟨Z781,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3959,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z1850,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z377,(R Z4041 u112 112),Z377,Z377⟩,(R u32 Z1196 32),(R Z2114 u97 97),Z3434⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1369,(R u109 Z2320 109),Z3637⟩,⟨(R u18 (R u1 Z833 1) 18),(R u32 Z1514 32),(R (R Z2642 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3978 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,(R u34 Z1918 34),Z2994⟩,⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1248,(R u98 Z2157 98),Z3488⟩,⟨⟨Z650,(R Z4163 u56 56),Z650,Z650⟩,Z1403,(R u109 Z2364 109),Z3696⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1666 1) 34),Z2697,Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4002,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1103 82),Z1971,Z3117⟩,⟨⟨Z498,(R (R Z4105 u103 103) u112 112),Z498,Z498⟩,Z1282,(R Z2220 u123 123),Z3542⟩,⟨Z718,Z1447,Z2488,Z3763⟩,⟨Z949,Z1751,(R (R Z2748 u119 119) u125 125),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3944,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u34 Z1811 34),(R u128 Z2903 128)⟩,⟨⟨Z317,Z4026,Z317,Z317⟩,Z1161,Z2080,Z3327⟩,⟨⟨Z546,(R Z4135 u112 112),Z546,Z546⟩,(R u82 Z1331 82),Z2257,Z3596⟩,⟨Z786,Z1500,Z2598,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3963 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,(R Z1877 u45 45),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,Z1212,(R u34 Z2125 34),Z3446⟩,⟨⟨Z614,(R Z4151 u126 126),Z614,Z614⟩,(R Z1388 u95 95),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3644⟩,⟨(R u82 (R u65 Z859 65) 82),Z1534,Z2655,Z3874⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3982,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,(R u98 Z1936 98),(R Z3017 u126 126)⟩,⟨⟨(R u65 Z443 65),(R Z4064 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1259,Z2170,Z3495⟩,⟨⟨(R u109 Z654 109),(R Z4167 u126 126),(R u109 Z654 109),(R u109 Z654 109)⟩,(R u32 Z1412 32),(R u63 Z2392 63),Z3706⟩,⟨Z917,(R u34 Z1720 34),Z2707,Z3902⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4006,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1113 82),(R Z1984 u55 55),Z3196⟩,⟨⟨Z513,(R Z4109 u103 103),Z513,Z513⟩,Z1288,Z2224,Z3547⟩,⟨Z722,Z1464,Z2513,Z3774⟩,⟨Z953,Z1764,Z2753,Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,(R u82 Z1000 82),(R u98 Z1827 98),Z2921⟩,⟨⟨Z329,(R Z4030 u56 56),Z329,Z329⟩,(R Z1178 u119 119),Z2093,Z3337⟩,⟨⟨Z558,(R Z4139 u112 112),Z558,Z558⟩,Z1343,Z2269,Z3616⟩,⟨(R u32 Z793 32),(R u32 Z1504 32),(R (R Z2616 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3969 u79 79) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,(R u109 Z1898 109),Z2969⟩,⟨⟨Z405,(R Z4049 u126 126),Z405,Z405⟩,Z1224,(R u34 Z2132 34),Z3456⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,(R (R Z1392 u95 95) u123 123),Z2341,Z3668⟩,⟨(R u18 Z891 18),(R u32 Z1618 32),Z2678,Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),(R u98 Z1943 98),Z3087⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1265,(R Z2191 u59 59),Z3503⟩,⟨Z671,Z1424,Z2446,Z3724⟩,⟨Z934,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z287,Z4011,Z287,Z287⟩,(R u82 Z1120 82),Z2020,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z522,(R (R Z4113 u103 103) u126 126),Z522,Z522⟩,(R u18 Z1299 18),Z2230,Z3561⟩,⟨Z735,(R Z1472 u61 61),(R Z2539 u97 97),Z3791⟩,⟨Z963,Z1770,(R Z2776 u56 56),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1010 82),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4034,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1182,(R u109 Z2102 109),Z3395⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,(R (R Z1363 u31 31) u59 59),(R Z2275 u112 112),Z3620⟩,⟨Z814,Z1509,Z2624,Z3854⟩⟩,⟨⟨⟨Z184,(R Z3974 u79 79),Z184,Z184⟩,Z1053,(R u34 Z1910 34),Z2978⟩,⟨⟨(R u1 Z417 1),(R Z4056 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1236,(R u98 Z2148 98),Z3463⟩,⟨⟨Z630,Z4159,Z630,Z630⟩,Z1398,Z2345,Z3686⟩,⟨(R u82 Z903 82),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3995,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),Z1955,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z483 u2 2),Z4097,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1273,Z2200,Z3524⟩,⟨Z697,Z1436,(R Z2456 u64 64),Z3758⟩,⟨Z938,(R u98 Z1740 98),Z2732,Z3916⟩⟩,⟨⟨⟨Z300,(R Z4015 u126 126),Z300,Z300⟩,Z1130,(R Z2037 u56 56),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨⟨Z529,Z4118,Z529,Z529⟩,(R u18 Z1306 18),Z2236,Z3577⟩,⟨(R Z750 u31 31),Z1481,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z970,Z1792,Z2789,(R Z3936 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3941,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),(R u34 Z1801 34),(R Z2805 u126 126)⟩,⟨⟨Z314,(R Z4022 u103 103),Z314,Z314⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2062 u103 103) u112 112),Z3323⟩,⟨⟨Z536,(R Z4123 u126 126),Z536,Z536⟩,(R u82 Z1325 82),Z2247,Z3591⟩,⟨(R u32 Z783 32),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3960 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1025,Z1852,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z383,Z4042,Z383,Z383⟩,(R u32 Z1199 32),Z2117,Z3437⟩,⟨⟨Z606,Z4148,Z606,Z606⟩,Z1370,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),(R u32 Z1515 32),(R (R Z2645 u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3979 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1064,(R u34 Z1922 34),Z2995⟩,⟨⟨(R u1 Z426 1),(R Z4061 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1251,(R u98 Z2160 98),Z3489⟩,⟨⟨(R u109 Z651 109),(R (R Z4164 u56 56) u126 126),(R u109 Z651 109),(R u109 Z651 109)⟩,(R u32 Z1406 32),(R (R Z2381 u112 112) u126 126),Z3697⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1668 1) 34),Z2699,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4003,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R Z1979 u55 55),(R Z3121 u123 123)⟩,⟨⟨(R Z509 u66 66),(R Z4106 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1283,(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨Z719,Z1452,Z2499,Z3764⟩,⟨Z950,Z1752,(R (R Z2750 u119 119) u125 125),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3945,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u34 Z1813 34),(R Z2908 u119 119)⟩,⟨⟨Z318,Z4027,Z318,Z318⟩,Z1167,(R Z2086 u45 45),Z3328⟩,⟨⟨Z547,(R Z4136 u112 112),Z547,Z547⟩,(R u82 Z1332 82),Z2258,Z3613⟩,⟨(R u32 Z787 32),(R u32 Z1501 32),Z2604,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3964 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R u109 Z1886 109),Z2965⟩,⟨⟨Z402,(R Z4046 u56 56),Z402,Z402⟩,Z1214,(R u34 Z2126 34),Z3447⟩,⟨⟨Z615,(R Z4152 u126 126),Z615,Z615⟩,(R (R Z1389 u95 95) u123 123),(R (R u109 Z2327 109) u125 125),Z3651⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1548 u96 96) u126 126),Z2656,Z3875⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3983,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,(R u98 Z1937 98),Z3071⟩,⟨⟨(R u65 Z446 65),(R Z4079 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1260,Z2174,Z3496⟩,⟨(R u109 Z663 109),(R u32 Z1413 32),(R u63 Z2399 63),Z3716⟩,⟨Z922,(R u34 Z1723 34),Z2710,Z3904⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4007,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1114 82),Z2011,Z3197⟩,⟨⟨Z517,(R (R Z4110 u56 56) u103 103),Z517,Z517⟩,(R u18 Z1290 18),Z2226,Z3553⟩,⟨Z725,(R (R Z1469 u31 31) u61 61),Z2525,Z3784⟩,⟨Z960,Z1765,Z2761,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3952 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1007 82),(R u98 Z1828 98),Z2922⟩,⟨⟨Z332,Z4031,Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),Z2094,Z3339⟩,⟨⟨(R Z559 u79 79),(R (R Z4140 u112 112) u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1344,(R Z2270 u112 112),Z3617⟩,⟨Z795,Z1506,(R (R Z2619 u55 55) u59 59),Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3970 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1048,(R (R Z1901 u97 97) u103 103),Z2971⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1227,(R u34 Z2134 34),Z3458⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,(R (R Z1393 u95 95) u123 123),Z2342,Z3670⟩,⟨(R u18 (R Z900 u2 2) 18),(R u32 Z1620 32),Z2679,Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3991,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z3091⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1267,(R Z2193 u59 59),Z3505⟩,⟨Z690,Z1428,Z2448,Z3726⟩,⟨Z935,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,(R u82 Z1121 82),Z2026,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z524,(R Z4115 u112 112),Z524,Z524⟩,(R u18 Z1302 18),Z2231,Z3572⟩,⟨(R Z747 u31 31),(R (R Z1473 u31 31) u61 61),Z2541,Z3793⟩,⟨Z964,Z1780,(R Z2779 u56 56),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4036,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u32 Z1184 32),(R u109 Z2103 109),Z3417⟩,⟨⟨Z588,Z4144,Z588,Z588⟩,(R (R Z1364 u31 31) u59 59),(R u109 Z2307 109),Z3632⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1510,Z2630,Z3858⟩⟩,⟨⟨⟨Z185,(R Z3975 u79 79),Z185,Z185⟩,Z1057,(R u34 Z1911 34),Z2989⟩,⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1239,(R u98 Z2151 98),Z3464⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,(R u32 Z1399 32),(R Z2351 u45 45),Z3688⟩,⟨(R u82 Z906 82),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2692,Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3996,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1088 18),Z1959,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,Z1274,Z2211,Z3536⟩,⟨Z713,Z1440,(R Z2458 u64 64),Z3759⟩,⟨Z940,(R u98 Z1742 98),Z2736,(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z305,(R Z4016 u126 126),Z305,Z305⟩,Z1132,Z2053,Z3317⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,(R u82 Z1316 82),Z2240,Z3578⟩,⟨Z777,Z1490,(R u34 (R u18 Z2561 18) 34),Z3801⟩,⟨(R u18 Z971 18),(R (R Z1794 u97 97) u103 103),Z2795,Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
