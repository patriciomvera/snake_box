import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614297257) (lf 2007157) (lf 126456051843126)) (node (lf 47830836387863) (lf 581699) (lf 3490079) (lf 15435874394)) (node (lf 1368227) (lf 5704933397) (lf 3178857) (lf 1368227)) (node (lf 15906218125) (lf 958565) (lf 1335326) (lf 15906218125))) (node (node (lf 10134610055) (lf 103916399648923) (lf 1693419988130267224) (lf 12483166266)) (node (lf 119307817394327) (lf 1876173) (lf 3359031) (lf 917605)) (node (lf 96218610196615) (lf 1540279456911474710) (lf 3408249) (lf 96218610196615)) (node (lf 105564995944616) (lf 1908841) (lf 16643981342) (lf 105564995944616))) (node (node (lf 11476787339) (lf 68723839311917) (lf 1711436585126035516) (lf 138551351017536)) (node (lf 102814874558611) (lf 15772246155) (lf 3547567) (lf 138554169589866)) (node (lf 12416524455) (lf 1558296054712647754) (lf 10939990040) (lf 12416524455)) (node (lf 7852236853) (lf 129758144315562) (lf 1335392) (lf 7852236853))) (node (node (lf 10134659219) (lf 1135012671898615964) (lf 3547567) (lf 16644595832)) (node (lf 8117414155484147122316) (lf 1630351) (lf 3539287) (lf 8117414155484147122316)) (node (lf 129205167022219) (lf 139103053652125) (lf 138548666662936) (lf 129205167022219)) (node (lf 1515577) (lf 876647) (lf 11677646894) (lf 1515577)))) (node (node (node (lf 1597575) (lf 136902151184537) (lf 112434528969722038816768052) (lf 136351656640566)) (node (lf 30238650327047) (lf 1630403) (lf 3227941) (lf 16912449626)) (node (lf 434221) (lf 14564368595) (lf 3309933) (lf 434221)) (node (lf 97318524510351) (lf 2007269) (lf 12885426206) (lf 97318524510351))) (node (node (lf 13355901063) (lf 103366643826842) (lf 136905641238745) (lf 12885450816)) (node (lf 972865490711134356) (lf 1468229558381068294) (lf 3522871) (lf 16643981413)) (node (lf 100617059360903) (lf 53332287348821) (lf 3539321) (lf 100617059360903)) (node (lf 92487031319405306755432466) (lf 136904835670185) (lf 12215148598) (lf 92487031319405306755432466))) (node (node (lf 7453250302387237781643) (lf 106115557187741) (lf 139104597409980) (lf 786499)) (node (lf 102265051635850) (lf 6241755211) (lf 3260741) (lf 136355683172466)) (node (lf 15637881001) (lf 1810525) (lf 10201096216) (lf 15637881001)) (node (lf 1396146674501828630) (lf 68727060930637) (lf 15436374118) (lf 1396146674501828630))) (node (node (lf 12013723795) (lf 175926223011896) (lf 3178773) (lf 786518)) (node (lf 157232243359766) (lf 925793) (lf 3490139) (lf 157232243359766)) (node (lf 1417261) (lf 6510321753) (lf 105563585773596) (lf 1417261)) (node (lf 66524816023607) (lf 925801) (lf 128654538260526) (lf 66524816023607)))) (node (node (node (lf 1335443) (lf 1116994424628641944) (lf 136905641320661) (lf 13087752250)) (node (lf 100615582834823) (lf 1459221260487196738) (lf 3162407) (lf 15704342624)) (node (lf 1417385) (lf 14832836821) (lf 3424627) (lf 1417385)) (node (lf 96768768688294) (lf 57731273252903) (lf 737310) (lf 96768768688294))) (node (node (lf 145138219417606) (lf 35738222026805) (lf 136905574121656) (lf 12885688384)) (node (lf 1269787) (lf 14564270279) (lf 3522875) (lf 128658296356966)) (node (lf 6715398561535624495238) (lf 66526426882073) (lf 3391869) (lf 6715398561535624495238)) (node (lf 133603213598867) (lf 7315742795) (lf 12886237248) (lf 133603213598867))) (node (node (lf 11745222791) (lf 139100906021021) (lf 3187075) (lf 15435874371)) (node (lf 88521223397525) (lf 14832738507) (lf 3211591) (lf 88521223397525)) (node (lf 96218878664843) (lf 53332555816989) (lf 10201333784) (lf 96218878664843)) (node (lf 101717107957911) (lf 139104127639725) (lf 16241680498) (lf 101717107957911))) (node (node (lf 14161436819) (lf 106115557171361) (lf 3424537) (lf 15704342614)) (node (lf 106113677893785) (lf 63228026216531) (lf 3318163) (lf 106113677893785)) (node (lf 12684992683) (lf 106993846205060452603936802) (lf 10469769244) (lf 12684992683)) (node (lf 35737953443865) (lf 1666395641519816754) (lf 105565330604086) (lf 35737953443865)))) (node (node (node (lf 319495) (lf 1414163272303001626) (lf 1135041812513980628) (lf 12483076154)) (node (lf 100065692762246) (lf 1679561) (lf 3162419) (lf 16912449632)) (node (lf 30239724199943) (lf 14832803989) (lf 3309941) (lf 30239724199943)) (node (lf 106114751783085) (lf 127558852821190) (lf 15435874334) (lf 106114751783085))) (node (node (lf 10403029131) (lf 68723570860085) (lf 68727329235005) (lf 128655746220096)) (node (lf 50029859659795) (lf 50032947060747) (lf 3408193) (lf 138553901154406)) (node (lf 3825541159) (lf 136903761928345) (lf 3383707) (lf 3825541159)) (node (lf 3557187605) (lf 129207851638955) (lf 1335382) (lf 3557187605))) (node (node (lf 3422724115) (lf 139100905906333) (lf 3350935) (lf 917571)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 3359063) (lf 6936696433977169445004)) (node (lf 129204227498123) (lf 68725987057693) (lf 128653061865496) (lf 129204227498123)) (node (lf 101167352135830) (lf 1135037413527748780) (lf 16912769148) (lf 101167352135830))) (node (node (lf 116558434312338) (lf 106115490054304) (lf 3359007) (lf 16912449622)) (node (lf 319523) (lf 133055068520594) (lf 3490145) (lf 319523)) (node (lf 11879686285) (lf 8929278099347788546210) (lf 10469900316) (lf 11879686285)) (node (lf 106115288719529) (lf 134156727894226) (lf 12214550582) (lf 106115288719529))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 68727597867123) (lf 128655075131446)) (node (lf 47832447000599) (lf 614467) (lf 3522847) (lf 15704342618)) (node (lf 1400995) (lf 7852466261) (lf 3211625) (lf 1400995)) (node (lf 1433647) (lf 1876195) (lf 11677319198) (lf 1433647))) (node (node (lf 11208351879) (lf 102816351084699) (lf 1693419988130136120) (lf 133053390143546)) (node (lf 101715631349909) (lf 1876181) (lf 3408183) (lf 1876080)) (node (lf 127005338443943) (lf 1540279456911376406) (lf 3424633) (lf 127005338443943)) (node (lf 1466419) (lf 13282160193960349040680) (lf 16912449566) (lf 1466419))) (node (node (lf 11476885643) (lf 68723839311901) (lf 14020088509751603462204) (lf 704579)) (node (lf 102814874558603) (lf 1053954476615417994) (lf 3178821) (lf 16241279088)) (node (lf 15637749927) (lf 1558296054712647706) (lf 100065759117336) (lf 15637749927)) (node (lf 7852171285) (lf 129207784521898) (lf 1335397) (lf 7852171285))) (node (node (lf 10403094675) (lf 1581121) (lf 3383707) (lf 16912449603)) (node (lf 8117414157133615890572) (lf 13557612686) (lf 3359067) (lf 8117414157133615890572)) (node (lf 6862972516324592599178) (lf 121510263619740) (lf 10469228572) (lf 6862972516324592599178)) (node (lf 35737953558581) (lf 876591) (lf 11677728814) (lf 35737953558581)))) (node (node (node (lf 1204363) (lf 136901614182553) (lf 112434676543674628493180980) (lf 138550679928886)) (node (lf 47830836371463) (lf 1663171) (lf 3260709) (lf 827488)) (node (lf 10773348927599370633250) (lf 14832804051) (lf 3285391) (lf 10773348927599370633250)) (node (lf 97318524477583) (lf 1892455) (lf 548894) (lf 97318524477583))) (node (node (lf 13356032135) (lf 103366643761306) (lf 136905641238713) (lf 13087801408)) (node (lf 972878684850667668) (lf 15503794375) (lf 3359035) (lf 16644874360)) (node (lf 127005875364007) (lf 48934106603545) (lf 3187075) (lf 127005875364007)) (node (lf 102816619585683) (lf 1049465172316979368) (lf 12482723875) (lf 102816619585683))) (node (node (lf 112710479093899) (lf 139101174472891) (lf 139104597278908) (lf 1597536)) (node (lf 102264984453258) (lf 7315497035) (lf 3293509) (lf 138554706460786)) (node (lf 1400875) (lf 53332555817045) (lf 13087473688) (lf 1400875)) (node (lf 1396146674501730326) (lf 68727060930605) (lf 15704809578) (lf 1396146674501730326))) (node (node (lf 14161207443) (lf 21475369020) (lf 3277077) (lf 827478)) (node (lf 19193389082) (lf 1728595) (lf 3539291) (lf 19193389082)) (node (lf 4094009387) (lf 193520556802136) (lf 10469531676) (lf 4094009387)) (node (lf 66524279136281) (lf 1990771) (lf 11677859886) (lf 66524279136281)))) (node (node (node (lf 1597587) (lf 1116998273120665752) (lf 139104664576213) (lf 12482953274)) (node (lf 83573018345606) (lf 1646787) (lf 3326251) (lf 917600)) (node (lf 1876141) (lf 16443449557) (lf 3506547) (lf 1876141)) (node (lf 96768768688270) (lf 6913024071) (lf 786462) (lf 96768768688270))) (node (node (lf 1138699) (lf 35738222026797) (lf 136905573990584) (lf 12885729344)) (node (lf 32437673631771) (lf 15638012103) (lf 3277117) (lf 15435956326)) (node (lf 8486285992611741450374) (lf 66526963769429) (lf 3416479) (lf 8486285992611741450374)) (node (lf 837769598262853778) (lf 7181262891) (lf 1335363) (lf 837769598262853778))) (node (node (lf 95667109314694) (lf 106115557073053) (lf 3285391) (lf 15436636262)) (node (lf 103914654638235) (lf 15906480331) (lf 3342663) (lf 103914654638235)) (node (lf 129204361732267) (lf 68725718605853) (lf 10201374744) (lf 129204361732267)) (node (lf 101717107859607) (lf 130307900154029) (lf 16643981347) (lf 101717107859607))) (node (node (lf 10182981059645553156114) (lf 106115557105825) (lf 3522841) (lf 917590)) (node (lf 10805805208) (lf 50033618214931) (lf 3375457) (lf 10805805208)) (node (lf 11611234445) (lf 133606435250403) (lf 15369207836) (lf 11611234445)) (node (lf 66524816023593) (lf 1666395641519685682) (lf 12214362166) (lf 66524816023593)))) (node (node (node (lf 581639) (lf 1414163272302936090) (lf 1135043461982748884) (lf 15369453626)) (node (lf 1253401) (lf 1745097) (lf 3277107) (lf 15435874405)) (node (lf 56628540203047) (lf 16443416725) (lf 3342709) (lf 56628540203047)) (node (lf 106114751783081) (lf 127558852821158) (lf 15704342558) (lf 106114751783081))) (node (node (lf 11476770955) (lf 68723570860061) (lf 1711436585663037532) (lf 12885819456)) (node (lf 32437673615371) (lf 58829979607051) (lf 3440961) (lf 15704391786)) (node (lf 7046897705) (lf 119311240331416) (lf 85772107743256) (lf 7046897705)) (node (lf 7852171315) (lf 129758144512202) (lf 737315) (lf 7852171315))) (node (node (lf 1812127763) (lf 864795044787617948) (lf 3449251) (lf 1597552)) (node (lf 8117288054694580748428) (lf 1663175) (lf 3408215) (lf 8117288054694580748428)) (node (lf 102816082649227) (lf 105181121517887267174711324) (lf 10201464856) (lf 102816082649227)) (node (lf 828762948696850582) (lf 925803) (lf 100067235512366) (lf 828762948696850582))) (node (node (lf 116558702747794) (lf 106115489988768) (lf 3408159) (lf 786522)) (node (lf 352291) (lf 5973385299) (lf 3514795) (lf 352291)) (node (lf 15906250925) (lf 827491) (lf 136349911810076) (lf 15906250925)) (node (lf 106115288719513) (lf 134156727894194) (lf 12214599734) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 106115288604825) (lf 68727597867093) (lf 12214730806)) (node (lf 30238650327059) (lf 680003) (lf 3178789) (lf 917594)) (node (lf 1466531) (lf 6241820693) (lf 3309929) (lf 1466531)) (node (lf 166029410254886) (lf 1908965) (lf 12214255646) (lf 166029410254886))) (node (node (lf 13355835527) (lf 846779546229620890) (lf 13872496542763149099064) (lf 136351925076026)) (node (lf 119307817394325) (lf 1026937276964864194) (lf 3424567) (lf 16241279077)) (node (lf 100616656707719) (lf 1540278906820018198) (lf 3449251) (lf 100616656707719)) (node (lf 63225878470707) (lf 136904835915977) (lf 11678277678) (lf 63225878470707))) (node (node (lf 13624369291) (lf 95509714816837451367415836) (lf 139104664527037) (lf 737347)) (node (lf 85772310036618) (lf 1679437) (lf 3195205) (lf 16643981424)) (node (lf 12416589993) (lf 1558296054712582170) (lf 102264782405656) (lf 12416589993)) (node (lf 1499191) (lf 1941613) (lf 1876131) (lf 1499191))) (node (node (lf 12013707411) (lf 175926223011896) (lf 3178761) (lf 16913031292)) (node (lf 157232243359766) (lf 7584096333) (lf 3391835) (lf 157232243359766)) (node (lf 8633859947400709554314) (lf 138553297895580) (lf 100066027552796) (lf 8633859947400709554314)) (node (lf 35737953558569) (lf 843823) (lf 15369355310) (lf 35737953558569)))) (node (node (node (lf 1335435) (lf 864792845495894168) (lf 112434676557187076642734132) (lf 105565599039546)) (node (lf 47832447049751) (lf 1728707) (lf 3309861) (lf 1876064)) (node (lf 1384611) (lf 16443416787) (lf 3359091) (lf 1384611)) (node (lf 96218744414351) (lf 7047274567) (lf 1597470) (lf 96218744414351))) (node (node (lf 204807) (lf 102816283967642) (lf 136905641107641) (lf 12885606464)) (node (lf 972878685320454294) (lf 15503777927) (lf 3391803) (lf 16912449637)) (node (lf 127005338427527) (lf 66526963769431) (lf 3219847) (lf 127005338427527)) (node (lf 133603213631667) (lf 1117020815994978472) (lf 12483584058) (lf 133603213631667))) (node (node (lf 112161729912970) (lf 103916399599773) (lf 139104060407996) (lf 1597541)) (node (lf 1286173) (lf 761933) (lf 3342661) (lf 138555109113976)) (node (lf 90068884478223274941366282) (lf 53332555817037) (lf 10201251864) (lf 90068884478223274941366282)) (node (lf 1396146124410372118) (lf 110016382146554406048989228) (lf 917539) (lf 1396146124410372118))) (node (node (lf 12013756563) (lf 21475369016) (lf 3293461) (lf 1876054)) (node (lf 19193389078) (lf 50033618231379) (lf 3244381) (lf 19193389078)) (node (lf 7315365933) (lf 1859683) (lf 10469687324) (lf 7315365933)) (node (lf 35737953542169) (lf 64329148424243) (lf 138550143057966) (lf 35737953542169)))) (node (node (node (lf 873787397950750854) (lf 1531963) (lf 139104933028053) (lf 12482986042)) (node (lf 100065759912082) (lf 1679555) (lf 3457327) (lf 16241279072)) (node (lf 125355869667490) (lf 14564368533) (lf 3539315) (lf 125355869667490)) (node (lf 96768768655502) (lf 6912794663) (lf 827422) (lf 96768768655502))) (node (node (lf 5033385995) (lf 35738222026781) (lf 136904768684216) (lf 15369502784)) (node (lf 50029859676187) (lf 15638143177) (lf 3350935) (lf 133056342933606)) (node (lf 8486322021408760414342) (lf 66526963769369) (lf 3441021) (lf 8486322021408760414342)) (node (lf 1089971177395601554) (lf 130307900334251) (lf 1597603) (lf 1089971177395601554))) (node (node (lf 1204243) (lf 139101174472877) (lf 3293443) (lf 15704342595)) (node (lf 121506840682651) (lf 13758980237) (lf 3162443) (lf 121506840682651)) (node (lf 102815948431499) (lf 68725987057749) (lf 15369175064) (lf 102815948431499)) (node (lf 100617327796375) (lf 139104127393965) (lf 16644333688) (lf 100617327796375))) (node (node (lf 86321931657363) (lf 869298094524989600) (lf 3391773) (lf 16241279062)) (node (lf 12886220956) (lf 133604958691475) (lf 3408225) (lf 12886220956)) (node (lf 15906218155) (lf 8634112179769926238370) (lf 126454307012636) (lf 15906218155)) (node (lf 66524816023577) (lf 1666395090623021106) (lf 13087719478) (lf 66524816023577)))) (node (node (node (lf 4764917767) (lf 1414162721943142426) (lf 2039929) (lf 126456320278586)) (node (lf 10330573028832560988180) (lf 1876169) (lf 3309875) (lf 15436914790)) (node (lf 88859811084653856798556166) (lf 48934106587159) (lf 3252619) (lf 88859811084653856798556166)) (node (lf 864788446912544936) (lf 127558852591782) (lf 917534) (lf 864788446912544936))) (node (node (lf 13624254603) (lf 68723839311925) (lf 1711436585663037500) (lf 133053792796736)) (node (lf 50029859659787) (lf 12175328511995280900106) (lf 3506497) (lf 133056611369066)) (node (lf 860201) (lf 51133398278171) (lf 10200793112) (lf 860201)) (node (lf 4094107701) (lf 129758144512170) (lf 1335386) (lf 4094107701))) (node (node (lf 5570256915) (lf 1135012671898730668) (lf 3482023) (lf 16241942642)) (node (lf 8117414157133615939732) (lf 13624729743) (lf 3424599) (lf 8117414157133615939732)) (node (lf 129205167055019) (lf 105181121531399715324264476) (lf 133051108442136) (lf 129205167055019)) (node (lf 101167352037526) (lf 925799) (lf 11677491246) (lf 101167352037526))) (node (node (lf 1237015) (lf 106115221553312) (lf 3440927) (lf 827482)) (node (lf 417827) (lf 6241820755) (lf 3539297) (lf 417827)) (node (lf 12684992653) (lf 860261) (lf 138548935098396) (lf 12684992653)) (node (lf 136902151184567) (lf 134156727763122) (lf 12214640694) (lf 136902151184567))))) (node (node (node (node (lf 1335431) (lf 136902151184553) (lf 68727597867061) (lf 133053121708086)) (node (lf 47830836371475) (lf 811075) (lf 3195173) (lf 16643981402)) (node (lf 1859747) (lf 7852433429) (lf 3244397) (lf 1859747)) (node (lf 97318524510375) (lf 1941733) (lf 12482723870) (lf 97318524510375))) (node (node (lf 11208417415) (lf 103366643826858) (lf 1693419987324829752) (lf 138550948364346)) (node (lf 828750302635278484) (lf 1630279) (lf 3506487) (lf 16242221170)) (node (lf 127005875314855) (lf 1777753) (lf 3506553) (lf 127005875314855)) (node (lf 92487031301390908245950482) (lf 136904835915945) (lf 12214255651) (lf 92487031301390908245950482))) (node (node (lf 13624500363) (lf 106115557187757) (lf 139104597410012) (lf 1597530)) (node (lf 102265051635858) (lf 630859) (lf 3227973) (lf 16912449648)) (node (lf 15637815465) (lf 1558295504352788506) (lf 105563317338136) (lf 15637815465)) (node (lf 1396146674501828646) (lf 68727060930667) (lf 15435874339) (lf 1396146674501828646))) (node (node (lf 10403111059) (lf 175926223011896) (lf 3293449) (lf 737366)) (node (lf 157232243359766) (lf 794701) (lf 3440987) (lf 157232243359766)) (node (lf 8633913990596238000266) (lf 138553297830044) (lf 102265050841116) (lf 8633913990596238000266)) (node (lf 35737953558553) (lf 925805) (lf 126455514972206) (lf 35737953558553)))) (node (node (node (lf 1597579) (lf 1116998273120780456) (lf 139104933028083) (lf 12482797626)) (node (lf 100615582834835) (lf 1859779) (lf 3326245) (lf 15435874400)) (node (lf 1417379) (lf 14295916693) (lf 3391859) (lf 1417379)) (node (lf 792729753094504590) (lf 7047274535) (lf 704542) (lf 792729753094504590))) (node (node (lf 335897) (lf 1548349) (lf 136905574121688) (lf 12885639232)) (node (lf 972878685320454292) (lf 1035937878814244998) (lf 3506491) (lf 16913309820)) (node (lf 127005875298439) (lf 53332287348761) (lf 3375485) (lf 127005875298439)) (node (lf 133602945163411) (lf 1925227) (lf 12885426211) (lf 133602945163411))) (node (node (lf 11745222795) (lf 139100906021037) (lf 3162371) (lf 1876163)) (node (lf 1279072875734867994) (lf 893005) (lf 3162439) (lf 1279072875734867994)) (node (lf 102816082665643) (lf 68725987057755) (lf 10201284632) (lf 102816082665643)) (node (lf 101717107957927) (lf 139104127639757) (lf 1335408) (lf 101717107957927))) (node (node (lf 14161240211) (lf 106115557171377) (lf 3375385) (lf 15435874390)) (node (lf 157232243359766) (lf 63227757764691) (lf 3277149) (lf 157232243359766)) (node (lf 11879686315) (lf 63229100089443) (lf 10469720092) (lf 11879686315)) (node (lf 66524816023605) (lf 1666395641519816786) (lf 102266795671606) (lf 66524816023605)))) (node (node (node (lf 1105927) (lf 33539064487979) (lf 1117027414004498644) (lf 12483035194)) (node (lf 100065759912070) (lf 1745091) (lf 3522863) (lf 16643981408)) (node (lf 1368103) (lf 16443482325) (lf 3277173) (lf 1368103)) (node (lf 96218677297294) (lf 128108608643239) (lf 1875998) (lf 96218677297294))) (node (node (lf 5033517067) (lf 68723839311931) (lf 2072701) (lf 126456722931776)) (node (lf 50031738724379) (lf 1663051) (lf 3375425) (lf 136354877866086)) (node (lf 1384489) (lf 136903762026649) (lf 3539325) (lf 1384489)) (node (lf 1089973376418857106) (lf 130307900137643) (lf 704547) (lf 1089973376418857106))) (node (node (lf 1812111379) (lf 139101174472861) (lf 3326211) (lf 15705071722)) (node (lf 121508719763613) (lf 15906611405) (lf 3342667) (lf 121508719763613)) (node (lf 129205167038635) (lf 68725987057741) (lf 126454038577176) (lf 129205167038635)) (node (lf 101167352135846) (lf 1067481769849749676) (lf 16912449571) (lf 101167352135846))) (node (node (lf 117108525703317) (lf 106115490054320) (lf 3490077) (lf 16643981398)) (node (lf 12886220952) (lf 116562394103954) (lf 3440993) (lf 12886220952)) (node (lf 12685025453) (lf 8929260084949279064226) (lf 128653330300956) (lf 12685025453)) (node (lf 66524279021593) (lf 134706483716275) (lf 12214517814) (lf 66524279021593)))) (node (node (node (lf 4765048839) (lf 103916399648939) (lf 66528305946681) (lf 128655343566906)) (node (lf 119307280507029) (lf 1745101) (lf 3326259) (lf 15705350250)) (node (lf 100617059377319) (lf 1540279456911474758) (lf 3375481) (lf 100617059377319)) (node (lf 97318457409704) (lf 127008761233574) (lf 16241279006) (lf 97318457409704))) (node (node (lf 10403045515) (lf 35738221912093) (lf 1711436585662906428) (lf 136352327729216)) (node (lf 50031738740763) (lf 15772262603) (lf 3522881) (lf 136355146301546)) (node (lf 11879653543) (lf 51133398212635) (lf 10200834072) (lf 11879653543)) (node (lf 7852204085) (lf 1062978719843958954) (lf 786467) (lf 7852204085))) (node (node (lf 5570453523) (lf 1135011022429847708) (lf 3514795) (lf 16643981379)) (node (lf 8117414157133615939724) (lf 1663119) (lf 3490135) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 139103053717661) (lf 136349643374616) (lf 129204361715851)) (node (lf 100617260679318) (lf 925743) (lf 13087653934) (lf 100617260679318))) (node (node (lf 30238650343447) (lf 1597507) (lf 3473695) (lf 1876058)) (node (lf 811043) (lf 7852433491) (lf 3162467) (lf 811043)) (node (lf 15906349229) (lf 893029) (lf 286750) (lf 15906349229)) (node (lf 101717107875993) (lf 133605831098546) (lf 15369420854) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e35983df0bcd 0x1b3e1ee83e50bd5 0x14e423c45e78bce 0x3a4368c4b708f3) (w 0x1b5629c84b68da7 0x3a236bc6d104d5 0x168431286d9817e 0x10402946db8d0e)) (q (w 0x12fe23084be8dbb 0x117c25e46df84da 0x8a2370c48104da 0x149429146e38162) (w 0xe62373c4bb0dcb 0x149427b46e986e6 0x13ca376c5230dd7 0x1bc607686ef88f2))) (q (q (w 0x13ca379c5390a3d 0x14e425546f58a72 0x1bde174859c8957 0xeea379c6f30941) (w 0x76237cc28b051e 0x50c1d646fb83c2 0x1bfe17486ba8dfb 0x65a241c4610905)) (q (w 0xba434b470182ba 0x4a40ee47038d8a 0xba434247058122 0x1c260d682268e0f) (w 0x1a14385c3510af1 0x1c3e04686d88e1b 0x1c462c1815d0b0d 0x1c4e30b82e90c41)))) (q (q (q (w 0x76238ac08f03b1 0xba431d471780fa 0xf6c1f086b28e33 0x1c7605f80ea8e37) (w 0x1ace35981270c09 0x1c7e08281b10029 0x71a24cc52b0931 0x8dc133472183d2)) (q (w 0x1b8e11786e28e47 0x1122392c07f01d9 0x12da393c17102ea 0x11f407647298956) (w 0x1cb6095839a8e57 0x1b4613586d101d9 0x1cbe298853309e9 0x14ba398c2510451))) (q (q (w 0x13ec27c473388c6 0x129239ac4bd09f3 0x14cc25c473788b6 0x1cee13587398a62) (w 0x13cc39ec53909c5 0x12b629984ac8e7f 0x16f400a474188f6 0x30406185bd8c8e)) (q (w 0x1cf429747438c2a 0x176433280148e8b 0x18ac2d880148ccb 0x170432580148b63) (w 0x18442d680148b83 0x9f40bb825e8b5b 0x1164266462b84f2 0x4523a3c48f0522))))) (q (q (q (q (w 0x117424a4749840a 0x32400580c688bb 0x3262e28014818f 0x108a24ac5390941) (w 0x68c10c45c58dce 0x1d3622f84a68e97 0x111a3a7c4810396 0x13723a8c3870712)) (q (w 0x1d5623e87538a4a 0x14e426c47578646 0x11f23adc51f0eb3 0x1d340e6475d8e6e) (w 0x19c04c475f8902 0x17d42d480148ec3 0x125e23084968b53 0x77a3b1c19904f5))) (q (q (w 0xcb430447658256 0x14c23b3c5fb0bee 0x117c24047698a66 0x12060a1811488bf) (w 0x1a5a26cc6d509b1 0x1dae2fd863103d2 0x92c35785d90e91 0x66408a476d848e)) (q (w 0x1dbe35785d90bda 0x126a3b8c75701cd 0x114e24581a908a6 0x126e3b7819b0bd9) (w 0x16e633685b90229 0x89a336c4c30521 0x11223b7c103020a 0x1d243b9c3870712)))) (q (q (q (w 0x176408a47498ede 0x8143a485d98d5e 0x1dbe1ef86c68e93 0x1164247449b8936) (w 0xfc0cb44598216 0x1b40e78015091f 0x1dd60a7822b044e 0x89a3bbc40f0865)) (q (w 0x1de6123827702de 0x10cc21a83890901 0xe241fd44818202 0x1df612582288ef7) (w 0x8a43bfc043044d 0x1e0e39a826a8f03 0x1e162f1815b0b81 0xf023c3c15d0321))) (q (q (w 0x103c1fd478982ba 0x1e361b983bc8f17 0x136c3c7c53309c9 0x1e4e1b983fe8f23) (w 0x10ba3cac75d01c9 0x14943954797881e 0x1d5c07644a5894a 0x194c1ee865a8e57)) (q (w 0x16741ed859a8f33 0x1e7609581968f37 0x1e7e11b82350af9 0x1e86144828f073d) (w 0x8aa3d1c6e101d9 0x52247c15b091e 0x1a422d2c5a50bbe 0x2d433d47a586de)))))) (q (q (q (q (q (w 0xe241fc47a78ae2 0x56c0c947a98706 0xf4c1df47ab809e 0x4ca1dfc2bf02a6) (w 0xf7435d41338202 0xe2421847ad87c2 0x6ac0ec47af870a 0xf8c2f547b1811e)) (q (w 0xf6c2f447b38d76 0x1a422f4c7b307be 0x19ea3d9c5e307c6 0x1ed62b8869906a6) (w 0x1ede0b8817f0781 0x9b23dcc1110421 0x149428847bb896e 0x14e629c850c8a23))) (q (q (w 0x143c251c5330945 0x1436399850c8f7b 0x14d2399c2e90ce5 0x116e291843f08b6) (w 0x862290c7690a41 0x113a291c2690e52 0x424285358a56 0xcd421147bf8216)) (q (w 0x1f0e20185a08f83 0x143a3e2c22f0451 0x117c072450f8a66 0xc5618a807a8f8f) (w 0x168a3e4c4b704d5 0x113c00047c38f86 0x12840e4444f88a2 0x1bcc213445188c6)))) (q (q (q (w 0x5bc0b344638396 0x1f3611b826a8f97 0x65239dc73b087d 0x9a23e5c1970f96) (w 0x1f3e11484b7045e 0x1f2c0808103032d 0x79c0f4855e8f97 0x1ca6394821a8fa3)) (q (w 0x12c23e9c1e70bdd 0x100c21f446188c2 0x1f060f587c08963 0xdde083838306ed) (w 0x1f5602180450785 0xd8a3ebc1e904d9 0x5740c947d9862e 0x1004117844a8fb7))) (q (q (w 0x1f7e174855a8fbb 0x7223f0c1e90b11 0x100422547958f2a 0x5dc0c947e38692) (w 0x4fc0c947e582e2 0x1fa60d282188fcf 0x109a26ac52b09a9 0x92c22547eb8742)) (q (w 0x1fbe0f5863e8fdb 0x96a3f8c3110549 0x128c272425b82ee 0x1fce08882128947) (w 0x100c3fac3310845 0x10cc0a483aa8fef 0x51c21a47f9885e 0x152c2a080148ff7))))) (q (q (q (q (w 0x429a84c28a83 0x43400a44c38522 0x9e40a28210821b 0x6b4116421184f6) (w 0x1ff6123822a8a6b 0x111a3a3c7470215 0x118410c47ff8626 0xdd61c183749003)) (q (w 0xd9a3c1c78306d5 0x77a1b2c365053e 0xc5c1fc4367835a 0x10bc0a484329007) (w 0x114e229810a900b 0x3a4403c6ef06d5 0x202e04080e89013 0x11ea406c1ad07fd))) (q (q (w 0x128c0e4480f8a66 0x128e17881a50686 0x722408c7410435 0x90c13444a5894a) (w 0x17162e282689027 0x139240ac0f104f1 0xd1436c880f901e 0x7d41364817817e)) (q (w 0x206e05980e89033 0x202c040832f0ead 0x20761a783448eaf 0xdaa3f3c7e7032d) (w 0x207e1a1873f8e7e 0xf0a410c1ad07f5 0x1d3426f48238582 0x8aa412c1c90e9b)))) (q (q (q (w 0x68c0e44827845e 0x20ae3ae81c89053 0x137626e86eb06d5 0x17aa375c4831015) (w 0x3b22f5c5e305d2 0x20be190882d8eaa 0x1dc2157c2af05c5 0x13341484831811a)) (q (w 0x14cc27a836a899b 0xd3c21d85318a62 0x4940ff81dc9067 0x20de1248814906b) (w 0x128241cc2571029 0x12860e4836b0dea 0x1c7a26fc4fb09bd 0x12fc40946f582c2))) (q (q (w 0x1304254483b89fa 0x20f610184328953 0x4ca41fc23b0431 0x21060eb81d9004e) (w 0x1462421c08d01d1 0xa4420584cb09e2 0x211e0a281dc908b 0x10d2424c7530641)) (q (w 0x212e1d3839b0282 0xe9c426c1270735 0x131e2638290909f 0xd02428c4f306d5) (w 0xab41cf473f8e7e 0xe6437e839e90a7 0x215620784468dfb 0xa4242bc1430755))))))) (q (q (q (q (q (q (w 0x106c1fc44cb8996 0x13a627d84e890b3 0xdaa271c6d509c5 0x8bc13b46d59076) (w 0x216e15f82a49077 0x3aa42ec0b10459 0x1396272853308f6 0x75a42fc0b501d5)) (q (w 0x10ca430c1d9004e 0xa3c1bb486383fa 0x2196032807a86ef 0x6da1bac10706e9) (w 0x40409841b7820a 0xbde14682f68263 0x106220bc389082d 0x41c1bc44198712))) (q (q (w 0x6d608281b486f3 0x59a0b1c10302c5 0x40c0b241678206 0xbe614682f882cb) (w 0x6ca09ac1010269 0xe2420d41b3820a 0xb0e14582c28837 0xeaa1ebc38707ad)) (q (w 0xe141d643ab870a 0xf661c383d8875b 0xe8a07dc0fb0299 0xe04205414d86fa) (w 0xaf614182bc8747 0x1022205c3810819 0x3f40d444098702 0x69e07e81a68353)))) (q (q (q (w 0x4721e6c37f0799 0xa04154411d81f2 0x3fe07f83708553 0x1d221b8c0911069) (w 0x43c3ba440d8eda 0x115622a80008e93 0x42a000c4570001 0x121c0854457890a)) (q (w 0x121e244810a890b 0x42a244c48b0215 0x1314148410b891a 0xa4626482908917) (w 0x11c223ac53308e9 0x13ec23b44718a4a 0x11ce260847288ef 0x133a246c52b09fd))) (q (q (w 0x14ac24844c18a56 0x121629684848923 0x121a245c52d0915 0x147426344878a3a) (w 0x12262858488898b 0x119a148c50b0521 0x13c4236446789e2 0x1156278845488db)) (q (w 0x124a263c4f10995 0x12d424f4493896a 0x625a8000893f 0x52080c1010029) (w 0x40c00a4107820e 0x41608280148207 0x52087c10f0029 0x170c00a44b58b66))))) (q (q (q (q (w 0x132e2c080148993 0x52267c5c90029 0x173c00a44f18ba2 0x13fe2ea801489f7) (w 0x45200ac5cb0029 0x3408a4007800e 0x460088114801b 0x3fa08ac5b50229)) (q (w 0x32207fc37b050e 0xa3c1ba40c98c9e 0xde61c1837886eb 0x12d2083c28f020d) (w 0x1934264427f84fe 0x4563278114896b 0x133a264c58d0995 0x197427844cb8ca6))) (q (q (w 0x13c632d84fa899f 0x5227dc66109fd 0x12b410c40158cae 0x142e05b883e89ff) (w 0xfea28ec4830db1 0x1c082452580e2 0x149417b452b801a 0x2fc405452587f2)) (q (w 0x14ce11a82688a5b 0x5922c0c07f0949 0x97c13c45b38086 0x108c3ad83208b6b) (w 0x172604080ec8b87 0x109a27fc4ff08f5 0x2d442145cb8dca 0x174618588028b9f)))) (q (q (q (w 0xc361fd830d07fd 0xf5a2eac08d0949 0x2326c44b02fe 0x193e076808b010e) (w 0xd1232ec24108b1 0xd4c05b84410e8a 0x11e407547458476 0x1b9c213476d896e)) (q (w 0x1c2d246e784da 0xff22d2c00d0022 0x2d4405477585d6 0x1bee0d186fa9007) (w 0x20d623e83311091 0x20ea41fc24b0899 0x2343d1483b83c2 0x170e04185c29093))) (q (q (w 0x10fc28583ed0685 0x136626c826c90cf 0xf62434c2510895 0x20d2435c3c302ea) (w 0x20c19048358102 0x21be011810090db 0x170a438c1a30e2d 0x116c21145c383d6)) (q (w 0xcc4040882e88b7 0x21d6040832090e7 0x147c13487dd0845 0x21de2708759097e) (w 0x21e61e684c70a11 0x108a43dc39307dd 0x206243ec1c907da 0x2cc0754819896e)))))) (q (q (q (q (q (w 0xf2c1e4874690ff 0x9e40bb819e8793 0x134c15443cb84fa 0x193422340018002) (w 0x100421944d3882a 0xd4c05b88668c9b 0x2d41a9834290cf 0x16962f285a49103)) (q (w 0xa922f2c13b0299 0xd021afc35f06c2 0xc443ff4883856e 0x10fc0b683cc8fff) (w 0x141c1e648858876 0x221e17583428a0f 0xeea444c2410215 0x6fc1d1488b86e6))) (q (q (w 0x7721d1c421084e 0x9043a3488d824e 0x10842f28422911f 0x1314276835a8bcb) (w 0x224e120826a9123 0x221244ac531087d 0x3b2442c4c70a12 0xacc1cd489780fa)) (q (w 0x92c11542b3873e 0x226e378836a9133 0x1e0a44ec08d01d9 0xd641b5489f846a) (w 0x228e0da822c9143 0x584452c0c30455 0xeec0ab83d8914f 0x55c11548a98786)))) (q (q (q (w 0x75a456c2471157 0x18403d48af835a 0x9da030c0ad015e 0xac09840af83fa) (w 0x77a458c39b0732 0xc9c21948b3836e 0x22de0f0826c916b 0xa9245cc3a50731)) (q (w 0x9f245dc339066e 0x106421948bd8412 0x23061048434917f 0x230e1e8824f0899) (w 0x89c115806d0369 0x231e0d581de918b 0x23261e882590899 0xe9c465c2010869))) (q (q (w 0x233e11b8782919b 0x23461b586df09f9 0x9a2469c1ad0451 0x91c13b48d5847a) (w 0x219e11d886691af 0x246cc1470755 0xd0c00e803500b6 0x6190831f0682)) (q (w 0x1c9201ac17502c5 0x135415e405b88f2 0x6ec20544d58cda 0xa9246dc3ef07ea) (w 0x3fc46d48dd882a 0x21b6197886c91b7 0xaa2269c4d30549 0x76190831f003a))))) (q (q (q (q (w 0x2212000c2f10001 0x9f2442c43b059e 0x1bb41b548df81e6 0x238624584d08ddb) (w 0x1082471c24b044d 0xf9c1f4843b0a42 0x2c407545218806 0x239e17a82a491cb)) (q (w 0x1022474c1fd04f1 0x1fc2475c4c70a32 0xc0c47542d185a2 0x10441fc41c18382) (w 0x11040e0843a8607 0x1fc6403871c8383 0x3ba476c1b10459 0x1cf400040ef901e))) (q (q (w 0x61b584f30eb2 0x214a477c4c70a31 0xab41ce48f1825e 0x4fc1ce48f3825e) (w 0xef4160816291eb 0x137c28948f78776 0x23ee20083f291f3 0x23f61d3820b0869)) (q (w 0x9aa45cc2ab1171 0xa7c1eb48ff846a 0x240e17883209203 0x1712482c2f1063d) (w 0x1c7c11445c58806 0x2426178882e920f 0x1e44192490b8102 0x81c21a490d8682)))) (q (q (q (w 0x24460bd8448921f 0x10c4489c3130831 0x245e1ac8894922b 0x1bf216ac2d50099) (w 0x1ac08046fd86e6 0xba42fd4919804e 0x182c12885649237 0x181248ec34f06a2)) (q (w 0xd3c467491f85d2 0x24860af83c0919f 0x1e0a44fc351113d 0x56c1154923869e) (w 0x1b561ac86d4924b 0x1812303c3fd0c0d 0x7d4304491b9236 0x24a60ae822c924f))) (q (q (w 0x181a495c3730785 0x2352303c4010806 0x6fc21f48d583de 0x1f320dfc23d04d2) (w 0x9aa394c2370e52 0x2f422a492d845e 0x7b4134492f8172 0x342d441ed8462)) (q (w 0x1812498c5ff0022 0x1812499c60307b6 0xd4440f493587ba 0x24c60038930926f) (w 0x24e6189830907f1 0x24e249dc3770785 0x3d4053493d86e6 0x1f9c09a8196927f)))))))) (q (q (q (q (q (q (q (w 0x250e1ef86049283 0x24d430049458bb6 0x25261a7836a928f 0x1caa4a5c2e10329) (w 0x48c1cd472b8102 0xd1c3c8831e929b 0xe8e47783a2929f 0x8a22ffc5ff1261)) (q (w 0xdcc43548ef8362 0x48c0c8486b9116 0x8ac03682269263 0x1f1e3e384ae92a3) (w 0x254e2ce82e90b25 0x7841f787bd0395 0x1ef621784350802 0xe7c1d0811708c5))) (q (q (w 0x1a408243a18732 0x255e0d983fe92ab 0x772451c15b1145 0x4040cb49598256) (w 0x50c098495b8206 0xeea4aec399073e 0xe7201ac3c3006a 0x11dc067495f856a)) (q (w 0xd8a23bc219095e 0x2586225844905ae 0x1aaa4b1c1a507e5 0x143c1f949658f5e) (w 0x5d40c0804892cf 0x25a60bf83d88093 0x960118025073d 0x116e201833508b5)))) (q (q (q (w 0x11324afc2ab12bd 0x103c292496b87aa 0x11224b7c93912db 0xe1429583d1049e) (w 0x25bc402842f0366 0xfec1fc828d00e2 0xb4c1e1496f881e 0x5742f342d3877a)) (q (w 0x25ce04686d092e3 0x14924bac08d0641 0x210c2ce49779272 0x18ea4bcc6050ce6) (w 0x1d740e3497b87be 0x45c1ef860512f2 0xab40c9839f0bd6 0x2c40228105004a))) (q (q (w 0xf0c0f081a30456 0x1fe41de817b02fe 0x6cc402852b02ae 0xa341fd80710866) (w 0xfe44bb842f070a 0x71e1748630804b 0xa6c292475d8c76 0x17542c94025804a)) (q (w 0xef44b4822a8ff3 0x1c267496985a6 0x1a267c6a7001a 0x14aa4bcc19b0332) (w 0x16b24bec19b0332 0x16b630d800d000e 0x1c08181010321 0x21ba4bfc115001a))))) (q (q (q (q (w 0x21be0c98191007e 0x16b24c0c2f1103d 0xba434645ad8022 0x261608a81029307) (w 0x25fa4c3c95110dd 0x261c115497f8022 0x13224c4c14f130f 0x442cb8007001a)) (q (w 0xc5c20b498b8b2e 0x263e226898d8892 0x1c4c8c0110b61 0x264e31a814f02b6) (w 0x18d4003800d1321 0x4a404881de9323 0xfec186841a932b 0x1bb63768422932f))) (q (q (w 0x266611681710451 0xe6a4cdc373073d 0x5040c8499d86e6 0x2634461499f828a) (w 0xe7a4c6c24f07a2 0x93c46249a1854e 0x269618582f69347 0x269e0cb81530f95)) (q (w 0xef24d4c2e90d45 0x26b60a989ab87a2 0x26be0a787e50455 0x15f216cc2d90099) (w 0x159a4d8c34f06a2 0x19ea4d9c61706a2 0x55411549b58e0e 0x15bc1ac8688936f)))) (q (q (q (w 0xba436249b19362 0x26ee20784489373 0x29a26ec4dd1205 0x154218ac0ad062a) (w 0xb5c1eb49bd85d2 0x6640cd801085af 0x26fe0c4822a87af 0x1dd24e0c15d0785)) (q (w 0x26c43da47758802 0x270e0ae899e8f6b 0xff24e2c20704f9 0x112a4e3c8ef00de) (w 0x65216bc44905ae 0x9c0ca49c9825a 0x27364aa89cb8042 0x160a4e7c1dd03ae))) (q (q (w 0x4bc094859907ca 0x10cc15a885693a3 0x215c21a49d38862 0x274c20c83130536) (w 0x5d40bd819090af 0x654020816693ab 0x2766125827693af 0x27624edc3e10b35)) (q (w 0x11d406749dd840e 0x11d61a78590819f 0xac437449df86d6 0x48c4c549e1856a) (w 0x16741ef8583077e 0x16342cb893d054a 0x2c01a43bf86e6 0x262c09381230366)))))) (q (q (q (q (q (w 0xdcc2c683ff0dea 0x10a41df839a8deb 0xefe155837312ee 0xefc1b9884b1315) (w 0x132415f88e6877f 0xefc0ba81591116 0xaac15685970b1a 0xa9417a84c882b3)) (q (w 0x5641e182d30582 0xab41b985970b1a 0xe9c1cd41598556 0xf4c37a898b077f) (w 0xa9416982bf1116 0x16340ac83f90822 0xaac15683730b2e 0xf3c20d852482b3))) (q (q (w 0xdcc14f82bf1116 0x1bd61ef859c8853 0xf0c0af88e78b06 0xdcc17a84c90582) (w 0x5fc070856285eb 0xf141ec87450302 0xeb445841818b46 0x6523a2c11102a6)) (q (w 0x58c091839b028e 0x6043c687451316 0x1c7c0d7806d0b0e 0xadc16e82c10992) (w 0xc6c209859110d6 0x174418682f507f2 0xaac0ac8429054a 0xdcc2cb858d055a)))) (q (q (q (w 0x58e19885c282b3 0x50c4c5815311cd 0x5643748373073e 0x4b416084c88303) (w 0xe7c2ce83df0b06 0xdcc0c083c302b2 0xa6c20886fc8557 0x21641d282a485eb)) (q (w 0xfe44c583d105ea 0x50c2cb858d00e2 0xef40ac86e9073e 0xaac1b9818105a6) (w 0x262c1e8841a8557 0xfec18682a5074a 0x6041de82d30556 0x564374839f0286))) (q (q (w 0x5662cb858d06e6 0x75a022c0450195 0xcc427d418183fa 0x7f421a42ab8a82) (w 0x1a34196896485eb 0xcb419885508637 0x157c19786968827 0xcd42a644298826)) (q (w 0x7e413e45978cd2 0x165c33b45c38336 0x143421e44298852 0x1a441978558887b) (w 0x66412a82768a1b 0x10602081908dfb 0x7740eb8069036d 0x10602081948e8b))))) (q (q (q (q (w 0x38c226803905b1 0x5642cf403981ba 0xfd216cc59901bb 0x21ae178890311f2) (w 0x22c60a381430329 0x23e619384350851 0xe0c1ba812312fd 0xe1419d842e92ef)) (q (w 0xa7614e83890546 0x8a4115815b12a9 0x124e24984d693c7 0x135e104824904f1) (w 0x279614c829f0675 0x24621bcc28f06f1 0xf416a4919851a 0xb562098596807b))) (q (q (w 0x135a168c28b05a1 0x44295441381e2 0x14ae3d4885889af 0x13522cbc38111d5) (w 0x1ebc4e944d58506 0xf261bf83c88f53 0x25604a8005012d 0x271a04bc11509ad)) (q (w 0x2c45144d78362 0x16b630d85ac90b3 0x9da30dc1291165 0x7e42d247b98f72) (w 0x6dc00281328b4b 0x228e09587a88267 0xace1cd82b30759 0x1322475c5d10a49)))) (q (q (q (w 0xf624e3c051009e 0x256a169c3bd05a6 0x25e4006895b8022 0x25e60cc819b022a) (w 0x1c006801109f5 0x19a24f3c6ab13a7 0x27a634a867b1206 0x27ae33a84030cf1)) (q (w 0x3ca4f6c0670189 0xfc11549ef81aa 0x27ce033822893e3 0x265a2d9c5b30451) (w 0xbc41f749f5835a 0x27e6014809293ef 0x1aac35384030d5d 0x199420184ce93f7))) (q (q (w 0x1c006801109f6 0x4408349fd93f6 0x27fe1c18007001a 0x235a500c0110201) (w 0x12242594a038332 0x12ce0cd82768913 0x2044814a05840e 0x28260ae8986940f)) (q (w 0xa3c14582951151 0x28361bb83bc9417 0x283e3d887050991 0x8b4115824d012d) (w 0x284e01481dc9423 0x6b4457802703b1 0x49404b81d8942b 0x1c244c64a17804e))))))) (q (q (q (q (q (q (w 0x240a50cc24702ae 0x240420b4a1b8662 0x772480c2d7131e 0x106250ec0230042) (w 0xfc3f24a1f835a 0x4a40cb4a21845a 0x288651082269447 0x8b2512c1770081)) (q (w 0x6ac1134a2780ce 0xb4c0bd83bc9453 0x28b609581d69457 0x25a517c7591205) (w 0x28c60ec81dd024e 0x10fa519c21f04ed 0x12c23bac3430eea 0xbd2397c36b0e5e))) (q (q (w 0x66c4984915922a 0xf7c3888583146b 0x16622c1c59d0f36 0x16742c18a3787ba) (w 0x160e123898b042a 0x28e62cf81590b35 0x28ee21889130869 0x28d251ec207074e)) (q (w 0x20c2314a3582ba 0x722231c1eb0662 0x10f41f84a3f834a 0x29064cf89fe887b) (w 0x1502521c20113fd 0x1c2aa800d0022 0x1c00a45558aaa 0x291634f8011001a)))) (q (q (q (w 0x291e0ff811f03b9 0x40a524c14f12a1 0x195a525c011000e 0xf8c358465787c6) (w 0x2cc2b74a4d87ca 0x2946075871d149f 0x10c2529c3e31489 0x2fc5274a55881e)) (q (w 0x23403f854c949f 0x4400385c094af 0x2fc2b14a59801a 0x2d42b34a5b816e) (w 0x161c040861294bb 0x2042fb4a5f8a8a 0x29622fbca570a86 0x1c2654a578d1a))) (q (q (w 0x296634e800d0022 0x72a530c011099d 0x55c4d54a63811a 0x29960ab87089357) (w 0x243a533c1e704d1 0xf6c349490f874e 0x203c4404a698d22 0x20542b887a701d2)) (q (w 0xf943474a6b8cf6 0x258e178896294db 0x146a537c3dd0d25 0x6ec0d38409093e) (w 0xdac20088b4893f 0xe1421748b5887e 0x73c0c84a718712 0xa5c2954a73844e))))) (q (q (q (q (w 0xff2295c28f051a 0x4ac4ea4a75835a 0x29de090819493ab 0x1c7253cc4790e39) (w 0xba43344a7b8906 0x29fe1aa84c694fb 0x133232ec23d0cb9 0x29fa540c35706aa)) (q (w 0xb3c21d4a7f86ae 0x2a0e04881dc859f 0xfac3a24a85825e 0x214e0968852950f) (w 0x288253eca7d0ce5 0x3ac2c74a2182b6 0x476248811c9513 0x612248c04f0325))) (q (q (w 0x48c1df4a8b822e 0x141a546c373077f 0xf843374487890e 0x2a3e15f83c08a0f) (w 0x8dc53cca790f91 0xffc18682f69523 0x2a5608b81cc9527 0x1dd254bc15f0785)) (q (w 0x16e23bac7690f1e 0x275c4984a9984a6 0x86e3e3821a93af 0x8ec059835908ed) (w 0x13fe27f80e888ef 0x1f1e0ca82e1073d 0x3920bcc17901b1 0x1b4c13240e588f2)))) (q (q (q (w 0x2ce11a80b304cb 0x102a067c0cf08f5 0x2fc3b6440b85fe 0x103c2254a9b84da) (w 0x2a7e1ef8672953b 0x2fc10c45e18bc2 0xfc420583f49543 0x1164246851b01fe)) (q (w 0x7940f180ff88ae 0x2a8e1b9896e8817 0x163a038c0710365 0x2fc3ba4aa58bee) (w 0x2fc3a58aa7869e 0x2aa60a983c08e97 0x2aae0b7817b0781 0x2732556c07d0da1))) (q (q (w 0x4ac4ac81d70082 0x1b644388218939b 0x9ac25b84790956 0x1044e744ab817e) (w 0x23624e7c11f10e3 0x23663bb8a55056a 0x295454e82b506bd 0x5244264aaf8eee)) (q (w 0xe9419c8434909b 0x47c3a24ab18406 0x1fc61a787f09567 0x1eb638d87ad0d61) (w 0x159255ac1e904d1 0x8bc3c14ab783d2 0x180409185fe9573 0x68c390860307c2)))))) (q (q (q (q (q (w 0x65408b8ab90452 0x12a40c9814f02ba 0x17c2390c36b09fa 0x120c55dc589113a) (w 0xdac3908abd89fa 0x182444e85a08e43 0xdac27e84830e42 0x2afe22f889c8e43)) (q (w 0x16440f48a63094e 0x25d2560c62f0bf2 0x117c26f8843067a 0x168c0f48a63094e) (w 0x2b041a786410c16 0x2b061a7868689bf 0x1c8426f8ac38d9a 0x108a26fc195022e))) (q (q (w 0x1c8628f82690872 0x292408581370bfd 0x11543c1822f0482 0x3b402a80bd0116) (w 0x17e42c285a901d6 0x120c2fe85a70be6 0xdac27e84bf11aa 0x12fc02887ab0fae)) (q (w 0x120c55d836b09fa 0x1f3a02ac36b09fa 0x22742ea84790346 0x17e42c8845583d2) (w 0x15602a834f0c5e 0x190430584550b45 0x2b041b5405580aa 0x168444e847909e6)))) (q (q (q (w 0x201a22ac6cd0c12 0x2aee44e87cf869e 0x271c33287430b52 0x15406180c100a2) (w 0x277a02ac21508aa 0x12f423c84f9113a 0x2aec31745a9896e 0x277e2d487d70b12)) (q (w 0x7a44244ac19286 0x190430585a3158b 0x2b0622a8ac1158f 0xb9c0f181e5111d) (w 0x223e04687a30da2 0x174c31f86cd0b42 0xca43b3865f0d52 0xbc41f94ac9865a))) (q (q (w 0x7a42d4826c9597 0x2b36241889c8b53 0x18bc1a78abd06d5 0x22c3df45a98b52) (w 0x3b40f980bd0172 0x12fc241826d01d6 0x1e0c27e8241047a 0x16142fc834f06d6)) (q (w 0x17f42d385f30be2 0x42a3dfcac713be 0x1efc22a492f925e 0x794120892e8f7f) (w 0x9b41358843037e 0x13d425f84830ed2 0x2b243df492f89fa 0x2af60a7809693bf))))) (q (q (q (q (w 0x291c09480c91422 0x2c403e81d903ba 0x3263d880eb01da 0xba4563c34f0d09) (w 0x11e42798ac986d6 0x2a2a567c7ab0192 0x1f411581dd0296 0x3ac076822f0162)) (q (w 0x12fc24b848304d6 0x125c27e8ac8892f 0x283a545cacf0bd6 0x416c47ab8f56) (w 0xb661f183e50b36 0x16441a787ab0bd6 0x523d5c57f0b16 0x1eaa568c4cb07c2))) (q (q (w 0x6b431e47ab9516 0x1f41f281d90002 0x16bc56780ed0bd6 0xdac27e84830c52) (w 0x1eac2c4862f069e 0x2409488708f57 0x2b3e17486c69517 0x56c45247ab8f56)) (q (w 0x22940648a0e914b 0x162444b8a468193 0x8bc0bb826b1322 0x13f425f84830192) (w 0x2ab452340c99592 0x30c4528a11045e 0x190435785a302b6 0x1ec438280c90cca)))) (q (q (q (w 0x5ec5068a4c8193 0x7740ce812f02de 0x17ac50a809106e2 0x23540f98888941b) (w 0x11e425b826d04d6 0x28342de80330c9e 0x16ec3438a8114fe 0xd3c3d8867d0c8a)) (q (w 0x6740b78a108c9f 0x13f4327836a833b 0xb62327c5eb092e 0x162c2bf8591069e) (w 0x3242f5864f05b3 0x1f4481457f8f56 0x4fc45781dd0d96 0x283433280c3033a))) (q (q (w 0x168c24b84e10d12 0x17ac3d8857f0d5e 0x1c5a0cec7ab0192 0x120c31e80ed035a) (w 0xdac1f284fd0002 0x18a42d7862f069e 0x17ac0ce86410b12 0x26e2064c7ab0192)) (q (w 0x277c064819d865a 0x117c421457f81ea 0x193e53180b1094e 0x174c354865f111d) (w 0x83e0a2820e8f57 0xca43b387ab0b41 0x193a3d5c7bf065a 0x1540ca84df022e))))))))) (q (q (q (q (q (q (q (q (w 0xcb41078ac10bda 0x1eac366860b0b46 0xcb43df405583c2 0x15fc07a80550c7e) (w 0x12f427c8ac880ab 0x77a107c1e104da 0x44003800d0202 0x2b3a26fc097022a)) (q (w 0x65a107c32d041e 0x1d2409485ed80a2 0x382327c24d029e 0x222650887ab82e6) (w 0x12dc23c80eb0162 0x16844f3824d04da 0x3d40f0820f0d56 0x22261268888911f))) (q (q (w 0x2c407587cf0c5d 0x18fc4c8832d1112 0x223c31a85890c82 0x1540ff80a301ea) (w 0x5c413040558afe 0x29d22bfc229045a 0x11e444e488f85d6 0x8bc13489df896e)) (q (w 0x1fe40d185930452 0x283602881948ff3 0x2c4507c6e11085 0x164c2fd876b0ff2) (w 0x58452647f98c62 0x75c2e08785024e 0x295c0ff83710f62 0x29fe1168229049a)))) (q (q (q (w 0x2b061f982f10cf5 0x22c0184ac98a72 0x904085846701da 0x1a2c04d81f30f92) (w 0x2b2425b88d50b7e 0x68c0d686950806 0x2b2425b826d14fe 0x6b434a84030346)) (q (w 0x143c560446794fe 0x1a54201846708f6 0x1a5c53f81a3035a 0x1452233c6310b26) (w 0xfce17883f3092e 0x68c34a85e30806 0x2440ec8a150e0a 0x2b063b6826c91ab))) (q (q (w 0x19ec46a8ac983c2 0x2c406180c10b82 0x18c42c987f908ce 0x3d402a86990d2e) (w 0x119e0b087b280ab 0x12c43fcc7750d29 0x11ec3b487b50cf6 0x1a640ec807d01d2)) (q (w 0xc9c3c144b18162 0x100439d48d58866 0x22742fc473b91aa 0x22d246ac73b069e) (w 0x11e4279847b0ed2 0xa041428324916b 0x235636b88d495a7 0x272256ac229045e))))) (q (q (q (q (w 0x235402a49c980a2 0x23f44b887ac91ab 0x134433e848492e3 0xc8c00f83950552) (w 0x73407c8971064e 0x227423e87370ea6 0x68c09b808d0456 0x2142242c7af012e)) (q (w 0x22744b88479064e 0x25c242834f09a3 0x90411580550f5e 0x17a2242c22f047a) (w 0x2b5e0a7885182ae 0x8ac02a8ad5090a 0x180a242c8d5045e 0x53c0ab85eb07c6))) (q (q (w 0x1216242891a91ab 0x2b5619482e70999 0xc9c56cca8106d5 0x1c09b897108b2) (w 0x8543a1867d0b76 0x27fc5494adb8f5e 0xc9c1788971099e 0x2b6c1a7836b0686)) (q (w 0x8f456b80c10162 0x1e3c11386d70482 0x2b4c23c84f308f6 0x2c4421847d0ea6) (w 0xb4c2f444cf811a 0x2ac1fb81471396 0x13324e5c433086a 0xb3e1948a81059e)))) (q (q (q (w 0x146c56c83290812 0x1d1a540c67d08b2 0xca42cb843b06fe 0xd3c40e836b058e) (w 0x78c13582411502 0x7241f580f90272 0x133c0d181b5039a 0x1da43c780c1083a)) (q (w 0x13cc25b873708f6 0x11f43a98ad308f2 0x4e604680b11086 0x2b62267c1e504d9) (w 0x16ec2678459059e 0xf9c43c4a818cfa 0xb1c194837f0762 0xd3c40e836b0876))) (q (q (w 0x4e2449c8931502 0xec443c413981a6 0xd0c21d82ed1503 0xba43c78769103a) (w 0xd3c074847b05ce 0x2b6412088b495b3 0x246a56cc34f01d2 0x4e602a84850272)) (q (w 0x1e6c2ce8159146d 0x17ac1f1859a82b3 0x1e6a242c14f02ae 0xc9c16c87118e22) (w 0x2b6e242898b12e2 0x5640da4add842a 0x34c56e822715bf 0xf8c2f54add8182)))))) (q (q (q (q (q (w 0x85456d822a95c3 0x2b8e19380aa95b7 0x1a456d822f0f06 0x16441a78adf00ea) (w 0xc9c491859095b7 0x1214117898b12e2 0x2b7456d822d0452 0x210a09cc13900aa)) (q (w 0xdaa415c08d1056 0x3a4491c343063a 0x12f423c873d09f2 0x17e41a7826d096e) (w 0x2b6e05881a31056 0x6fc17885971125 0x12dc279834315a6 0xb9c3c787690ea6))) (q (q (w 0x210c23d847d08f2 0x6fe1a78329011a 0x283c449c8d50bfd 0x34c0588adb044e) (w 0x12dc046845091ab 0x8bc12682690bfe 0x25c150804c88a3 0x8ac07081730076)) (q (w 0x17fa228c1a308a2 0x8bc126826913be 0x114646a84510452 0x1cf427c89230391) (w 0x9b425b84bd092a 0xd3c24282270346 0x235612680b10b22 0x93446a87ab0455)))) (q (q (q (w 0x28c22885851316 0x15409c81e10416 0x4e624482448147 0xe54122c8e10551) (w 0xdac19182c50696 0x25a228c3271176 0x2422881b51396 0x9ac09c8169002e)) (q (w 0x88c41581cd03c6 0x1ab433182150346 0x1cdc04685d70d5e 0x133c279847d0ea6) (w 0x2c44218479096e 0xf8c36041398c16 0x12260a781570bd6 0x78c263849d0351))) (q (q (w 0x298c0e6834b05e6 0x240c1b58975058a 0x25c419388bb08a2 0x198c10a8489000e) (w 0x2404686af0d5a 0x11f43a98737002e 0x89c421847909e6 0x22dc30580b10272)) (q (w 0x19943448479096e 0x30406880d31086 0x168c06680b10186 0x8bc4b941398c16) (w 0x114224ec22b058b 0x13cc0e68323003e 0x11f423c87370ea6 0xa5444e8327011a))))) (q (q (q (q (w 0x294070803b009a 0x198c244809712e2 0x68c2d186af0d5a 0xa562d1849d043e) (w 0x8a2228c22f0da1 0x168c3448295058a 0x15405181390c16 0x4bc1f286808147)) (q (w 0x24438281dd0bd6 0x2b6209cc7b10b7a 0xc7417386a50b2e 0xdac14182ed05e2) (w 0x13cc11e881d0686 0x11ec23c88b50f1e 0x80c09c834f083a 0x4e647281ad0162))) (q (q (w 0x9fc25a840115b1 0x28404884330e86 0x30c09c81d900fa 0x80c3d882150162) (w 0x55c0978a4c8273 0x1c0ee8a110bd6 0x9fe04883710e0a 0x25a14ac04f0fcd)) (q (w 0x2940ee81431112 0x1ebc21984310142 0x222400340a58406 0xec070448986e2) (w 0xd3c21f403b8456 0x50c55681dc893b 0xec117824d012e 0x10d42448105096b)))) (q (q (q (w 0x287c489829700ee 0x1ec43d781ad014a 0x344c247438406 0x28404884350286) (w 0x8a40ec81d7049a 0x1ebc09c8743045a 0x28c02a82030f62 0x2444e881dc8273)) (q (w 0x1d0e3d880c30992 0xe9c0a381910bcd 0x93410f898b0286 0x10d424484c90076) (w 0x29450f891300ee 0x80c3d887af035a 0x13260a184348077 0x75c12680a11316))) (q (q (w 0x1d0c01d822903b2 0x15405182030272 0x4bc1f286b88077 0x24438281dd0bd6) (w 0x80c3d880c30cca 0x122425a86648273 0x287c4898077086a 0x1ec43d781ad014a)) (q (w 0x176203bc5a30406 0x75c12680a10992 0x4e403b822903b2 0x15405182030076) (w 0x2ac20888648077 0xf4c1e040778866 0x3a418e88808147 0x204c25b84790e7a))))))) (q (q (q (q (q (q (w 0x4e62b285f90daa 0x9041bf8459059d 0x11ec3b488b50876 0xdac19384330802) (w 0x2272167c47909e6 0xc76115822f116a 0x55c0a78ae10aed 0x1ebc268809687a7)) (q (w 0xc762bf831d07a6 0x1ed418e82430e75 0xf4e0d185d4863b 0x10d42008327122d) (w 0xec07a44898862 0x12d61ac85628077 0x23ea264c8071139 0xc9c27384330a22))) (q (q (w 0x2d4178881f0686 0x18e41ed863a8aff 0x1cee57086388ccb 0x1c623a1c1e10ba9) (w 0xf9c243403b8076 0x102415c82bb0876 0xbcc17682f1089e 0xae622b8343068a)) (q (w 0xf9434782ad1335 0x1a5215dc5e30f66 0x10e42f682bb1596 0x73428d81170572) (w 0x1da439b865d0482 0x1b5c00b878f0a1e 0x11ec23e81e503c6 0x3a441585c10cf6)))) (q (q (q (w 0x2c406180c10446 0x23432485bf0d16 0x2a5215cc1a30b26 0x11f415d84398e6e) (w 0x1eca15dc08d113a 0x146e368822f114e 0x13c12687e714ad 0x146e28d88a502b6)) (q (w 0x29a236bc3db0d21 0x26bc52b81210e02 0x146c2e082bb00a2 0x146e0d1808d0362) (w 0x25423d5c3df0d25 0x57453442c5858a 0x17ec0da82c51113 0x164c28d87ab0bd6))) (q (q (w 0x17ec20e82b90bf6 0x1eac44485ea8573 0x34e0698227058b 0x164c06984510451) (w 0x164c07a808d0572 0x17ec34c863100aa 0xbc434a40d38076 0x11ec3c787751102)) (q (w 0x1ed433d87a70b9e 0x170215cc5710d32 0x29fc0ec80c30122 0x1fec43844518f62) (w 0x2844052811f1226 0x1c142e087850186 0x11440d687ab0bd6 0x1ec401d864b0d1a))))) (q (q (q (q (w 0x3d406980550406 0xdac19380768077 0x824074847909e6 0x154046860480ab) (w 0x3140018099036a 0x17ac1ef80b100da 0x22d444e891a80ab 0x1de104822b045e)) (q (w 0x29604b84d11235 0x1ebc10f827702de 0x1dbc02a80770412 0x11f202ac5eb0f6a) (w 0x314074848f0872 0x68c058806d0442 0x8ac139819280ef 0x9ce1ed868481a7))) (q (q (w 0x34c10f897904ed 0x8bc4df827681a7 0x1dc069889d116a 0x3c448d87af011a) (w 0x1543da8acf0412 0x87c0c8405581e2 0x15602a86f681a7 0x1146343832d0991)) (q (w 0x134619688070b9d 0x274a28dc6c50af2 0x13cc1b5832d0636 0xf7c28d431b88f2) (w 0x217a3b7c7b508a2 0x17e41b587858dde 0x1dbc3fdc7670aca 0x13f23b7c7b50bd6)))) (q (q (q (w 0x45c0694889959a 0x1cdc0cd81cd04ee 0x2340d1847d0636 0xcb41b5431b9406) (w 0x1ed418d889c91ab 0x13e446a89e68637 0x72411584a7029e 0xc6c0f0820504e2)) (q (w 0x1ed40d1808d00ee 0x1ed43b787fb01e2 0x167a03bc05501e2 0xcb42ce81590a42) (w 0xc6e2d185a1096a 0x156078805500ee 0x67a03bc3df0d09 0x8bc113827712e2))) (q (q (w 0xc9c1048779116a 0x12d623c84f306d6 0x17ac44e83df0d8e 0x17e425a885e8a43) (w 0x1ed429085650c16 0x9dc0c48978896b 0x259445a822f044e 0x22740c4c209083a)) (q (w 0x62442f4521959e 0x14842b2860b0bf2 0x15425a87b501e2 0x2a020c4c6f701e2) (w 0x1b240e0877502da 0xba4173881d05e2 0x1aa42bd80b51102 0x2b4c1b5832d0652)))))) (q (q (q (q (q (w 0x1e3c3b4875309e6 0x12d623d847d08f2 0x11460468451113a 0x5b41d882cb090d) (w 0x10fc0de813b0792 0x181c21184210876 0x1b9417582ed103a 0x13dc40f873d0ed2)) (q (w 0xdac05a84f309ea 0x1d9c2b286090bf2 0x11442fe85a70be6 0x1344344413b8f6a) (w 0x4ec366857d0c16 0x1540c4831b0f6a 0x87c411405581e2 0x9cc341413b86ee))) (q (q (w 0x15e42bf86c28313 0x6b40d181fb05d2 0x235c0b787fc84e7 0x3c413987068597) (w 0x3408a810084e7 0x28404888c10286 0x1ec40ec81d70ef2 0x1ed413981fb0f5e)) (q (w 0x9ce01d805501e2 0x2d417884e51101 0xcb42bd86c90d0e 0x47c2f3431b86d6) (w 0xb2c04b8a310793 0x3ac03e80b103ba 0xc6c27e848301da 0x2d44c04451835a)))) (q (q (q (w 0x1cf41788880890f 0x13cc33f85730d4e 0x6b43da831b08a2 0x1ed424386888637) (w 0x1b3419686cb0afa 0x3a218dc1ad0636 0x15ec34380b5096a 0x76403e889b065a)) (q (w 0x2022228c31b0f6a 0x1a241968487816a 0x1ed4228857d0d9a 0x9cc18d81d900fa) (w 0xec02a81fb01e2 0x66c06942738dee 0x1ebc04b811f140a 0x6741b540d39406))) (q (q (w 0x66c519819088a3 0x235c55587b2896b 0x24ac34744d19406 0x1ecc08d85c102c2) (w 0x295c25a85e30576 0x45c34a84d10362 0xd140e682f1056e 0x11f43c787371102)) (q (w 0x19ec3d385cf08f6 0x2342b886990f6a 0x1d0c0d185930bf6 0x6c62fd85930346) (w 0x29bc17587930d1d 0xae41178a6914d6 0x29aa15dc08d0d32 0x19ec15c82f1045e))))) (q (q (q (q (w 0xaec34a8699011a 0x9cc0d885930bf6 0x1eca15cc03b01e2 0x295c15dc14f02ae) (w 0xae41028271044e 0xec13980f10362 0xae63d585e284e3 0x259c23d40d381a6)) (q (w 0x100c33d885f05e2 0x68c0fd80d30d2e 0x164c0d686950d32 0x23040a1800c81a7) (w 0x12c4233822c868b 0x1e0452b811f045e 0x1ec40ec80910b82 0x1a5c0fd81d70ef2))) (q (q (w 0x28404885c1068a 0x34c0ec81d70ef2 0x164c13881fb0f62 0x3c4139868d0ae2) (w 0xe9c1ce403b8076 0x2b5c3d780a484e3 0xc9c264891a84e7 0x8ac1a48272868b)) (q (w 0xec07a80d701aa 0x1144497868684e7 0xcb432f86a90ba6 0x56c38f80170f7e) (w 0x35411583490bd6 0x14ac07a803b01ae 0xf7c362401784e6 0x5c2ea81e908cf)))) (q (q (q (w 0x16a200bc2730346 0x9cc00b863f065a 0x12c63b387be802f 0x130a00bc273002e) (w 0x137431744b585ce 0x132631f863d065a 0x174c22a865d15a9 0x7a40f2865f0d52)) (q (w 0x23426486d10baa 0x5c258803b0692 0x128200bc2730346 0x1b34046832d03d2) (w 0x1a1a22ac6410c16 0x12c61b584a1865a 0x68c139801708a9 0x1c4200bc03b0692))) (q (q (w 0x35411582150dea 0x9ce01d80f501ae 0x7a44684017802e 0x8a222ac5a1065a) (w 0x3d4264c0d701aa 0x5e01d801709a3 0x35411583d31125 0x78401d80f501ae)) (q (w 0xd921e9c0170416 0xec1e984e58992 0x17c43b388d087a7 0x78401d83490baa) (w 0xf4e00b83d30346 0x12144c5820b08a9 0xd2406b80d50456 0xf4c2c280f50b12)))))))) (q (q (q (q (q (q (q (w 0x5e01d801709ca 0x18e21e9c317143d 0xdac27e83e3092e 0x25c0a781570bd6) (w 0xc9c05081dd0286 0x80c4b284330862 0x5c1e98349083a 0xec06a80d70456)) (q (w 0x674064801687a7 0x17ac1f186be8193 0x19844f3864f02ae 0x35406b822b041e) (w 0xf4c06481ff0076 0xf8c31c419d802e 0x264c0ab873a841f 0x35c115819d1322))) (q (q (w 0x3240ff803b01aa 0x134407a801707a6 0xd9200bc2730076 0xec00b80c981e2) (w 0x354162822a802f 0x3d401d801701ae 0x15c406981b0802f 0xec064801681a7)) (q (w 0xc4415a833a802f 0x179a01dc4330862 0xd3c26e40c9874e 0x1f44493854281af) (w 0x1f443f78546833b 0x17dc041853c8363 0x47c423819484e7 0x4540068a4a858b)))) (q (q (q (w 0x35454e81b486cb 0x2921e9c2510182 0xf3c02640a590a2 0x2c03a816501c2) (w 0x2a7422681b502ea 0xd2405286f681c3 0x9443b9822b01c2 0x29600b80f507a6)) (q (w 0xdd445d83cf151d 0x295429283a7051e 0x3863d78337081e 0xf4e2e78351100d) (w 0x2962f580a50f55 0xa9405580090ec1 0x115610584350752 0x2414486dd05c5))) (q (q (w 0xf3c1db84551176 0x5d420a816506ca 0x1dcc226844b01a2 0x132411482270f02) (w 0x3406240d184a2 0xa2c42d43b78022 0x34407a43cf8776 0x1b0a052c017014a)) (q (w 0x68c2f583df07e6 0x1c642198401035a 0x1bd4068c2030e0e 0x17ac3d585eb064e) (w 0xd2446443f3814a 0x115627e836b0bd2 0x17ac22a849712f5 0x121451885e6890b))))) (q (q (q (q (w 0x80c3d780d10142 0x5c1f985eb0f56 0x3462f586f5014a 0x10d40ba81430229) (w 0x1e04050844d0206 0x75c43084c9044e 0x5c12880d103b2 0x3d405282030f62)) (q (w 0x3461278a56814b 0x1752052c0a514f9 0x1a1c2fc862f03d2 0x7a436243f38b22) (w 0x2341ef87a3090b 0x17ac272c94309a3 0xbb417382448a43 0xc8419181190236))) (q (q (w 0x11f439b8753039a 0x17c4196808d113a 0x148431986290c7e 0xdaa08dc1a30bd6) (w 0x1b9427c84230fc6 0x7a43eb84bb097a 0x16242c285a1065a 0xfcc00b82510236)) (q (w 0x42a08dc0a50346 0x9ac0f981ef047e 0x46c07a424584da 0x12fc45b84968237) (w 0x125e03b85ea87e7 0x130424582850039 0x17941be85010a06 0xd2c22584010842)))) (q (q (q (w 0x14a41b58349069a 0xf941f984e109fa 0x119c00ec32d07be 0x1bd412885eb092e) (w 0x119e07a85eb12f6 0x46e00b80a50236 0xcb40f482ad0741 0x181436284f1011a)) (q (w 0xf7c4bd86f50bce 0x3040ba8165076a 0x113411482270f02 0x122e2f584c904a2) (w 0x15e430283510a35 0x1326002895c8977 0x3d2280c4bb0b39 0x46c00b80a50916))) (q (q (w 0x122e0ff84de8237 0x76200ec01d0de9 0xd44243448b8916 0x294233811a890f) (w 0x1dac42440a5802e 0xae208dc6310bf6 0xccc25a40a5814a 0x13e4075836b017a)) (q (w 0x12f4044808508f2 0x2163eb87a3096e 0x2262f580a5153d 0x89a052c7551139) (w 0x1a9c53044678b66 0x140e12788aa896b 0x3428dc10103ad 0xd8c3a84521800e)))))) (q (q (q (q (q (w 0x1b1a150c2a10546 0x90c45a42a3958e 0x11d623a85a286c7 0x2122bfc03f0189) (w 0xedc116408583d2 0x25c24543b786ca 0x16a611b89728917 0x16ce30a85f90d12)) (q (w 0x173e10580c90869 0x1b1c05f81bf0fe1 0xf7c2d986210c0a 0x102e119840a8b67) (w 0x16ce2f5841d0b65 0x1a642fd85a90c2d 0x17a22d4c0890b66 0x102a2f1c5e71546))) (q (q (w 0x1a84135826d034a 0x178c36186050b9a 0x11ec23c850f096e 0xf8c03b86210e3a) (w 0x10742f583df07ca 0x29f42d4840b886e 0x16a62f586f50112 0x16842d1832d05b1)) (q (w 0x17960f487a28bc7 0x161c303cac50c49 0x1794343463d8bde 0x134626886f48bcb) (w 0xd34327c34b0e8d 0xdac118823303e6 0x12dc279826b04da 0x18243b3871d08f2)))) (q (q (q (w 0x169c2f985f90b0a 0x164a268c4d10bfa 0x17ac31e84d10236 0x46e0448a7d0b52) (w 0x46c2d4c97b0bd5 0x18f61ef86208237 0x1da32ec0890bd6 0xf7c363823714f2)) (q (w 0x2b2c36146cb8bd6 0x143c22e8185042e 0x12ac08b847b08fe 0x1dc20087450e3a) (w 0xf7c10184330eee 0x120c22a8096830b 0x71403b86b30e3a 0x7641f283df0f5e))) (q (q (w 0x61419380a103ba 0x61610185eb0d96 0x2abc19b828f0a49 0x85e3d78777081e) (w 0x22453e818501e9 0x206a044c65d0236 0x61645a81a30e2e 0x1bd222eca390b31)) (q (w 0x22615c85eb0112 0x9b41b581f30c9d 0x11e425b84f305ce 0x1d1223fc32d0e3a) (w 0x196423f464f824e 0x8c436285cd0d42 0x17ac1ef84ab0466 0x8c40f08a9a8463))))) (q (q (q (q (w 0x197408d823180ee 0x2262f58a7d0112 0xae208dc3490001 0xdf421040898112) (w 0x22447344218702 0x68c3e240898b52 0x1cdc25b81cd04d6 0xb3a23fc47d08f2)) (q (w 0xda41a142cf869e 0x2a8c36182f11206 0x196404682cf0d8e 0x19cc2f385e90b9a) (w 0x1d4c23d878f07be 0x17ac13681e108fa 0x3ac23c84b7099e 0xdac0df86c6859f))) (q (q (w 0x3ac23c84f3083a 0x6f41678604837f 0x12dc2f583df04da 0x9ac24b80eb08f2) (w 0x6f60758479096e 0x2b4c22784650061 0x11fc3a980f90232 0x2c4046889d08fa)) (q (w 0x19cc26780b9017a 0x19ca018c5eb07be 0xc425b8479113a 0x25142f583df0136) (w 0x41a018c497037a 0x6b450a8a930f02 0x229c54284f08137 0x2e63d885e70bd2)))) (q (q (q (w 0x11e425b826b045e 0x17ac1ef820301d6 0x132c0d6813a81f3 0x1f451881d90d62) (w 0x8bc12686d104fe 0x3e405880b90f62 0xf8c01882030f5e 0xc62f583df07ca)) (q (w 0x2e6333808d0bf1 0x19ca07cc5f90bca 0x114208cc3df09ca 0x17ac1f984fd069e) (w 0x17ac1ef84970d8e 0x1dc00e86c48277 0x17ac1ef813b04a2 0xc408c83df0ce6))) (q (q (w 0x2c418e401d8bd6 0x26c4363891b037e 0x182c05a81388063 0x7843d1808d0aca) (w 0x182018c3df0062 0x15e2030c433082a 0x466193891b07a6 0x12dc2b2847910bd)) (q (w 0x4e63d1826d011a 0x4e40f0811900c1 0x2241ef84970062 0xc62f0801d0bd6) (w 0x4662b283510ff5 0x8fc1e9845915a9 0x197c35485d30af6 0x7a40f281e30da2))))))) (q (q (q (q (q (q (w 0x21209cc139011a 0x16dc33b856d06a2 0x46409c86430cd6 0xc600e803101f2) (w 0x5b4121856b10f1 0x100421d843f06fe 0xca417384330d8e 0x2164d8836b064e)) (q (w 0x184193870b06d5 0x17ac1ef83e3010a 0x13f424b80858406 0x3e62f583f30a6e) (w 0xd8c19380610cf1 0x15b41a8885f06d6 0x13f410180f90cce 0x15e2030c5eb07e6))) (q (q (w 0xdcc40640f987be 0xcb436486b70d7e 0xd0c1b582eb05e2 0xf8c07c80b506a2) (w 0xfcc27e84eb07ca 0x91207cc4970bd6 0xccc17384b7098e 0xd4442f836b08f2)) (q (w 0x16dc33386770ada 0x18407c86430cd6 0xc42f583f309fa 0xe6200ec089003a) (w 0xeda018c28f0512 0x9344db4061812e 0xc00280ca81f3 0x179c1b985e88233)))) (q (q (q (w 0x4ee00680ca8273 0x6f63108a910d8d 0x1da09dc0110275 0x29f20dec3df037a) (w 0x102a0dfc01d0b66 0x17aa0dfc1bf003a 0x1b438a41bd837a 0x6f600e81bc848b)) (q (w 0x2ac41d480971081 0x2b213fc2030f5e 0xa94558884103aa 0x1ebc45d8433082a) (w 0xd844b540ad8406 0xd432b42cf84b2 0xd6147800f0516 0xb3c10b80ad0e89))) (q (q (w 0x2b6101811104b2 0x10d4219827f11b9 0x85e10187af1176 0x10d43bb81430e89) (w 0x1d1409382ae84ff 0x1ebc09d827f01c2 0xfc02180450232 0x11610182450196)) (q (w 0x1d1400680070201 0x32e3d7877704fe 0x2952070c0970a41 0x7640ee81b70286) (w 0x43402580db013e 0x1ebc06580e106e2 0x29a025c3610406 0x1140258075011e))))) (q (q (q (q (w 0xd405682170532 0x2240de85eb0406 0x146a01ac1bf003a 0x23fc2b74045820a) (w 0x1da425b84f3010a 0x18f4528847b08f2 0x22401a81bf0bd6 0x17ba01ac01d14fa)) (q (w 0x17ac53e84d10c0e 0x188411885ea8097 0xd402585eb07be 0x299200ec01d14fa) (w 0x9644dd4035849e 0x7415c404b87a2 0x2160ff888c803b 0x22606180c10b81))) (q (q (w 0x27e0ec808f1525 0xe6a056ca1f0865 0x239a065c1490282 0xed4475401d803a) (w 0x163a09dc4490896 0x4c26541bd8bc6 0x2adc2bd41bf801e 0x8c61d38430842f)) (q (w 0x34003801109e1 0x16ec3228746848b 0xd3c34142598cfa 0x5c447b427f8d82) (w 0x1c41fd4299877a 0x45c4d0407187f2 0x7600e85a8863b 0xd921b0c1af0209)))) (q (q (q (w 0x29442c8436382de 0x21fc2bd43698c2a 0xacc00381308733 0x51c09f839a8263) (w 0x2a4a1dbc20504fa 0x4407043f3812e 0x34c0eb40e1822a 0x9e41e5824b027e)) (q (w 0x34e00e81fb106e 0xa64169838706c9 0x3c413d43fb93fe 0x23c080440b8492) (w 0x11960ec81d710c2 0x13c223fc0bf0435 0x34003801107be 0x17ac12a82570542))) (q (q (w 0x27fc0984497803a 0x5ec3c6898e8263 0x179c351813102de 0x20e413d820907be) (w 0x17a400e85eb01e2 0xafc3ec44cf892e 0x5ec555844d0892 0x1da268c277033e)) (q (w 0xf7c3d584e58a02 0x125c26784d10412 0x17a453e801d0bd6 0xfee12983fa892f) (w 0x5ec251878d0d85 0xd3c05f808d02de 0x1a8c302859d0262 0x126c03b86930c42)))))) (q (q (q (q (q (w 0x78410483df0bce 0x3c41fd881504f6 0x17a453e801d0bd6 0x82445a43fb892e) (w 0x23411d881b0976 0x18142bc859d0d8e 0xf7c03b86930c42 0x29f424b83fb0f6a)) (q (w 0x1cca1fdc01d0bd6 0x5dc030449b802e 0x8243d788bd04f2 0x55c3c688c48947) (w 0x104c205813102f6 0x128c25d41318492 0x167433980550262 0xf7c2f380770d46))) (q (q (w 0xfec00e85eb0bd2 0x1562f587ab092e 0x2a7c2e7870d0689 0xf7c10288390dea) (w 0x20e427241318bd6 0x4c42f583df040a 0x1eac53e801d00aa 0x13cc22841318bd6)) (q (w 0x22741a284790b9e 0x18142ce8673069e 0x17ac1ef80770d8e 0x97a02ac13100aa) (w 0x9f413b80f1002e 0x17ac02a87aa8263 0xd1612a80e080ab 0xa841a284d10bd1)))) (q (q (q (w 0x7402a81fb1072 0xfee3778a50868b 0xc9c19685cf0d89 0x15e4042807d090e) (w 0xf7c2f380770b3a 0x1540fd8839068a 0xae439985eb003a 0xe1c14c8a528573)) (q (w 0x205412980e113fe 0x1fc214cc1fb106e 0x15f42b3857b065a 0x189411d874a868b) (w 0xbc419686c90d9a 0x1e3c279834306d6 0x217c23d8479095a 0x22121a2c345016a))) (q (q (w 0xccc553876913d6 0x1c743f881a308f6 0x184c33b84770476 0x15b433c86430cd6) (w 0x12c2199c3e3068a 0xccc30a866707f6 0x26c11787748667 0xf8c442409b835a)) (q (w 0xdac17d809b13d6 0x1e3c3b484f30686 0x2d4075847b08f2 0x19ac32186790ada) (w 0x61204dc6670cee 0x15e431084770476 0x1bdc0fd83df0d8e 0x7402a82990f6a))))) (q (q (q (q (w 0x126c25141858572 0x15415c8299030a 0xa641a24185803a 0x1ed437b8a9f00ee) (w 0xae400e80550532 0x126c1e54185830a 0x7402a81fb030a 0x213c2f341858572)) (q (w 0x189a14cc43107ee 0x13cc228834f1542 0x3b423d8479095a 0xa6437b87330e0e) (w 0x75c3a2807d0346 0x8bc0a3813f03ba 0x3c441b881504fa 0x28413c429983f6))) (q (q (w 0x122417a81dd045e 0x158c0988147027e 0x7ec2c785a3037a 0x22bc2da42fb8222) (w 0x10c40ee89130142 0x7ec0a3813f05ea 0x126c12f43458222 0x7ec1a280af04fa)) (q (w 0xf7c19943458222 0x4c409f81d70636 0xbec3da811103f6 0x1ec404d4131868a) (w 0xd1409882e90666 0x61414c87b505f6 0xae400e805503f6 0x1f40d184fe8137)))) (q (w 0x295c09f81dd03ae 0x185c1178253017e 0x3c441b881504fa 0x68c3fc413183f6) (w 0x1e3c3b4850b10ce 0xc2c23b095a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2332729673507802052770283804704802),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,1053922586415644778),(11,1135009921240342615),(14,12886327449),(18,9187577560622870315190),(24,15571148995),(26,9335147005211651268781),(28,76472675504789026187223188),(29,1121530462466408600),(30,13624508557),(32,96768768655499),(34,7158165463545855164550),(36,8744666513181148037259),(37,9335174031210683146397),(42,12215238809),(45,227052842377241),(48,1026923530921771164),(56,1099011914909302966),(59,737327),(66,1040432130579177622),(68,842259452384034912),(74,12215058583),(75,125356339462312),(77,95667780067375),(79,8966135534505979953305),(81,1058458625931321514),(82,188572083085343),(86,623997043402050974995499638963),(87,1121502422705299632),(89,2398342472748662759446),(92,100061598179351),(99,12483526811),(100,136904835449001),(101,127008761127081),(103,1292583674616979482),(104,1139514622124294240),(105,463044889579910708496557670487),(107,37783175050993312446734358),(110,129208119345182),(112,1026921882392559784),(114,227051231723542),(119,190767348006934),(124,842268248611438731),(125,10994736874783114616842),(127,4125806661722910743014263376384913609589063714),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(133,14905419600110310195234),(134,873791246241448070),(135,873793445264703622),(138,13087637672),(140,12483518599),(141,4482697279447242279554863382151202),(142,14352026281799475060742),(152,58337423011886095955353631),(153,73148498426726920123383975),(154,1035927981128999046),(156,16309313710),(157,9335151513212546416811),(166,1621357445551800360),(172,1990686),(177,4464634531228745654297),(178,1053937981860438154),(179,1053944578930204810),(188,56826044448500371395133588),(192,1121502422369714342),(194,1032479775238059349777269891098),(196,1917018),(206,1116992773347090489),(211,11289920813158069854226),(212,11289920815357093109778),(216,1116998270905163831),(217,102266796662930),(218,133053122240658),(219,133053390676114),(222,1135043452049154078),(223,126456924520550),(224,63140865398124028221031242144504447042),(227,12885827648),(246,1441187618846318617),(263,128655745876015),(264,9150454358654328242328),(267,9150404801458388541468),(269,2213875024314985824278),(280,1121530463137497257),(290,125355869667440),(300,3320792277421350289448),(301,864795044787658908),(306,2398346976348290105366),(312,1121523314097201318),(313,819738700904062999),(319,1135035756072149085),(328,1805998431794724930),(330,96218677321867),(334,16711983256),(336,16980418716),(337,138545982087261),(340,179227241013254),(341,74959009283906837427200087),(343,8486412110995305644166),(345,1117019716348870822),(348,16979968153),(349,102815948431456),(350,1486246156249423882),(353,128656552321162),(354,824254950418858126),(357,869297544769151130),(359,139101979648157),(360,1026942225639629000),(361,1135036313881641130),(362,10201538649),(363,1139544861848338604),(364,4612122915975593320478),(378,1121523865061171383),(379,14228807826),(380,16242073746),(385,1121529913046376658),(390,133605831123122),(394,6789122480837670125714),(398,127008760193063),(431,9335079443521531822237),(432,8965991418767879520390),(433,125356205236392),(434,125355869692072),(435,1094477526070509718),(436,157242646298714),(440,100616656593031),(442,15705358563),(443,16242229475),(444,16242262243),(460,10552654588639411920927),(464,571996609764109550677930729494),(465,62476231120297846563905720427876024386),(469,128108541313192),(470,136355079848104),(475,8523413681683813367961),(479,1121523315976298665),(484,126456119500967),(485,869295894830579872),(486,13429734148749316948012),(487,8707921674062834335944),(489,29319808829440772280672285),(491,1026926829792256147),(492,138554371571884),(505,8966144564794240598162),(516,13724918087124272185396),(518,7121285487298574753916),(523,136355885498580),(524,138554908754132),(525,138555110105300),(528,206716307021912),(532,16644243545),(540,1896107256035295254),(542,37783212025555599678210098),(551,14351864145614343323654),(553,2312442300355490579888528234397714),(554,130573323354602701356539992),(555,14315123789751604543522),(556,15089887040847405711394),(557,309521584070576447955929595929),(558,62679277158430),(559,3514655),(560,3547451),(561,4464580488031405129753),(562,7158165463548002771082),(563,8633923006042299809964),(566,3318037),(568,3449113),(569,3547417),(570,138544975421470),(571,4612122900030191558685),(572,3383583),(575,3357577669831192469526),(576,1121515066820493479),(577,3547423),(578,1116954284601581623),(579,3579078226246335963158),(581,8412539550912639869078),(582,3187043),(583,846779546028261515),(584,96768768688267),(585,2711851),(586,3383607),(588,3186995),(590,14020088509750865256508),(591,36272091640008663909163026),(592,1116946039942357079),(594,252231819058208790),(596,3547447),(597,55617339620467223978008607),(598,3416379),(601,869298094524981417),(602,133052451061874),(607,3547457),(608,3187015),(609,247613398103490317664657686534),(610,1787984033285242946),(611,1824012830304206914),(612,8523413684433464967315),(613,1035908187906162790),(614,1837523629186318402),(617,626472924144776597936163848386),(618,3911160149773751246858),(619,1099011912359174291),(620,23018872888),(622,34760196396652087829258262),(623,1026921331898515606),(625,2842945),(628,3514715),(632,80273610948720),(636,3514721),(637,1116972981198831736),(641,1139539910891774106),(643,15435915350),(646,1053925882802675799),(647,3416435),(648,3449203),(654,1950108670390165526),(657,2398346977999235465242),(658,134156727894228),(661,138555110088899),(662,10551947485560669724697),(664,209463475404888),(665,1441187618846343197),(666,1094477526070542490),(668,3383667),(672,684627416971264024),(682,94569275523096),(703,85772310036623),(704,252231819058208793),(705,106115557187614),(715,36272091640008665385680948),(722,7121276478999942758446),(726,102266125484090),(728,864771402066083904),(732,11544100950),(734,80273610948698),(736,80273610948704),(737,869295345141883040),(738,37783396492985339442855992),(740,157236001497113),(741,1896081970556502072),(744,133605831188693),(746,391843957598208031),(748,138550009200764),(755,1884334),(756,1917102),(757,1425454),(758,96218677297287),(763,100065758928919),(767,100067102228534),(781,73146875099735434166681735),(789,9298028310144627245212),(806,136903694680181),(807,8929264565456276480169),(818,15705047104),(822,1747451636638908482),(871,1425511),(872,35738154688534),(873,176473696845846),(874,4612122915974116999197),(875,15704399968),(876,1288079525166702614),(877,1288165845353037846),(879,29058670648),(880,19260776504),(881,102816283074587),(882,3449209),(883,544992735422586936),(884,1094503917638443206),(885,1950106469487820825),(886,4464634536726975152184),(887,2892063),(888,23689682966),(889,3088695),(890,385054),(891,794654),(892,15839617219),(893,100615380738099),(894,1139516820946280621),(895,15704342625),(896,1058448728514674830),(897,2031736),(898,828762948495417479),(899,794714),(900,1094478076094898346),(902,85769423954013),(903,10551947485560669921311),(905,1523770),(909,1884267),(910,157236270161951),(911,8965991420966902775942),(912,1020159311048953521966351392824),(913,1441220604597854264),(914,157233854013465),(915,139104596893867),(916,562985691508981786),(917,396364600662286361),(918,1044962122311065775),(919,37783396492990289057349692),(920,1139513522008596634),(921,794710),(922,2892097),(923,3449143),(924,3121473),(925,128655746777152),(926,3383643),(927,3579082731499056414794),(928,2580767),(930,1089973376754573478),(932,480377561656164984347566645382),(933,8458542304514273450104985848602655),(934,2810167),(935,1292563883072208918),(936,16980418780),(937,3449175),(938,2810143),(939,3579060201952221806617),(940,3383639),(941,3088727),(942,1572928),(943,1292563332980850710),(945,869298093920985248),(946,1040432131183337622),(947,136351656386614),(948,3416445),(949,1116998272918749241),(950,21542199322),(952,3247018808625449877526),(953,16980418748),(954,1032515441575152628765896966170),(955,1139547611231617208),(956,869297544769192109),(957,133606032556210),(958,1139516821147631770),(959,846779546229497995),(961,436899747295928380),(962,194069909463069),(963,1058448728581857446),(964,1062978718233223343),(965,1139547611231699122),(966,1094504467595583658),(967,3416411),(968,2842967),(970,2066283061724846440470),(971,1139547611231748312),(972,1884355),(973,1916958),(974,1040432130981970062),(975,1134992872366907451),(976,15503745190),(977,35737886253078),(978,1053905541636317280),(979,85768349671451),(980,1121530463070388391),(981,786479),(982,1917158),(983,16711983288),(985,15704899680),(986,16912711773),(987,129206173802669),(988,74960522106096258035064984),(989,27649384504),(990,5050894460773731803735194545209366),(992,13872496542762679066649),(993,1135043453391888414),(995,1040455770549117094),(996,27649384508),(997,8633913992245169733770),(998,175930249584699),(999,1292601819042373720),(1001,6863008486290155315225),(1002,129207784136843),(1005,1058448728581857422),(1006,139102985822269),(1007,10201341976),(1008,864757652734271518),(1010,103915594293390),(1011,96218677321870),(1012,11585073225236054728730),(1013,1693481561116835896),(1014,1139544860908855483),(1017,1116998273120706712),(1018,13872496542762007986201),(1019,113643639274792352479641625),(1022,869297544030929050),(1023,139104060383445),(1024,1950091627960090650),(1025,10551947485558790660121),(1026,136905573990569),(1027,157786428899416),(1029,1288077324264357913),(1030,1094498968359362743),(1031,2842911),(1032,1292566082363932698),(1033,1441220604597829661),(1035,3394610777814538117142),(1036,226507516026905),(1037,1288061931101593622),(1038,12765709902292852490266),(1039,3579082731499056414746),(1040,1099011914909311159),(1041,129207784259723),(1042,1544765462205054998),(1043,102815746965565),(1044,1396214294534086678),(1045,3209985700644520189978),(1046,23018594326),(1047,396364601467592726),(1048,3247018808627060531226),(1049,4612208495364301086808),(1050,10588976081698453446681),(1051,869297544769020057),(1053,106114683740217),(1054,1121530462130856089),(1055,1139540462862344379),(1056,8486331036855090659496),(1057,1288077325875011610),(1058,307044495029306091031446962228),(1060,391848905467682847),(1061,1121523315976634537),(1062,1040455771153162409),(1064,102816015556779),(1065,127008761045127),(1066,1139547611231781084),(1067,76171514204267914326376615),(1068,8929066404873044705419),(1070,102816283967515),(1071,157236269932573),(1072,101167352135815),(1073,1121530462130938039),(1074,116560246309013),(1076,1139544860908806301),(1077,34760233285634986286137366),(1078,12618009843415447429145),(1079,7158129430352400441490),(1080,7158165463547868733606),(1081,544983389170819097),(1082,12617969311018800898073),(1083,103674724075314193145274424),(1085,13651113095330674655303),(1086,7626953570371634206016490371997718),(1087,157234122448925),(1088,12765709898993713274909),(1089,1558357077675171922),(1090,7707625169460437423101979533148226),(1091,1558361475721682970),(1092,194069641224223),(1093,1094504467595583690),(1095,1099011912292032595),(1096,307039356319764441765379588124),(1098,4612208489316651565116),(1099,19194372127),(1100,1139516821147566234),(1102,157236001693727),(1103,3579078226248617910301),(1104,1585335794821431325),(1105,9187577528183787217063),(1106,846779546028187787),(1107,1058449279075721355),(1108,9298217483320551882939),(1110,1058452027854921882),(1111,1094477526137757862),(1112,128104850071694),(1113,8929061901822569136274),(1114,86749614864629408065093692),(1115,21476352065),(1116,136904701657289),(1117,9187505488733100589209),(1118,1121502421899804825),(1119,9298280542512233480376),(1121,1139539913106481325),(1122,1089974476467519658),(1123,842273746773524627),(1124,1139539913106366621),(1125,1121523865061089449),(1126,1121523315305275561),(1127,4612122917624928018491),(1129,1094478076094898330),(1130,1585333595798208599),(1131,869297544769175725),(1132,9335174031210347692209),(1133,61816607172050968150277726847409750098),(1135,869295894964699288),(1137,1139516821147631786),(1139,1425438),(1140,1121502422705299616),(1141,134156727894237),(1142,1094477525197996179),(1143,1094478076094660755),(1144,127008761110663),(1145,127558852468871),(1146,1044962120431968425),(1148,127555698098265),(1150,1121523315305160857),(1151,175926223003677),(1152,9335169527061232976044),(1153,12618090910408166268950),(1154,12618090910408166268998),(1155,73449401725068866288173190),(1156,4243161012903637934102),(1157,4243161012903637934105),(1158,27808651550416138681237526),(1159,1121523315305357481),(1160,1139544858761240749),(1162,76171514204269011489194167),(1164,116009685147786),(1165,1490998),(1166,57128644878783260614418486),(1167,12214607926),(1168,1062978718233125003),(1170,846779546028163211),(1172,1058448728716075162),(1173,1094503917571096746),(1174,21476384833),(1176,1040428282691272873),(1177,15704965174),(1178,12214657078),(1179,3579078226249758515226),(1180,133605831155925),(1181,1090000317876617386),(1182,1094503917571219669),(1183,7084378472408079843476),(1184,8486322025257252274310),(1187,15436529718),(1188,1585335794821455960),(1189,109413219557542),(1190,1044962122311000233),(1191,27506309415048039130251290),(1192,103366643761299),(1193,30),(1194,873796744135131270),(1195,8966135548799832473746),(1196,1040432681274695830),(1197,564559297273519852171732009094),(1199,127008157278374),(1200,1139544860371943580),(1201,111829918476942290041921591),(1202,15369437304),(1204,9298217483319410770074),(1206,1139547611231699156),(1207,9335174031210683580598),(1210,12617969311018801094687),(1211,8634098640380251963559),(1212,1026926829792256142),(1213,12885426223),(1214,68915929924027608517173394),(1215,1026917483809177768),(1217,1876081),(1219,7158183480145401471146),(1220,7158183480145401471149),(1221,11544100894),(1222,9335169527061300076717),(1223,1139547061408858300),(1224,105564660367424),(1226,824256600088977543),(1227,1135043461848514738),(1228,102816283992218),(1229,1094503917571063974),(1230,1094503917638443174),(1231,101716571013289),(1233,9335142475223409205418),(1234,14832787602),(1235,6862977020473640075402),(1236,1876065),(1237,1139539913509134509),(1238,1139539913509036205),(1240,138548934877277),(1241,837755298839748666),(1242,90),(1244,16643981409),(1245,1139547611231781052),(1246,10201473048),(1248,1058470170803527855),(1249,1058448729185837225),(1250,1121502421899878560),(1251,96217066496030),(1252,127005405601927),(1254,8523269561548874842287),(1255,7158165463547868733609),(1258,1067480117562171565),(1259,579425760714622238660811366566),(1260,1139516821147680944),(1261,15704317982),(1262,9335174003719671251113),(1264,1094503917571219657),(1265,58639839069350577686372486),(1266,14564303000),(1267,136350985945208),(1268,1540364119910842390),(1270,85772310077578),(1271,121506840666264),(1272,846779545692528779),(1273,846779546229465235),(1274,9298276039463032807607),(1275,13651113095330339184727),(1276,109411608748178),(1277,1135043461781430389),(1278,9298276038909652959349),(1279,15235121320),(1280,68915929829445968357048454),(1281,869297544769167533),(1282,1121502422705234089),(1283,103367400738063698075312153),(1284,8670843516337842946223),(1285,138554237280443),(1286,96768768655495),(1288,8412557564211637756058),(1289,896317493198766215),(1290,1094477526137757831),(1291,8412544060559849742471),(1292,76473708734137883092770989),(1293,103367622207080622914215958),(1294,101167351849095),(1296,842270998598623371),(1297,824254950485901447),(1298,851276548451647627),(1299,842270998262898835),(1300,846779546565165203),(1301,1135036313881682090),(1302,1040432681274720431),(1303,15237528568874922598422),(1304,8523422683936205406358),(1305,7121285486749288890539),(1306,8671010152272834715817),(1307,15435964446),(1309,1135044011537268920),(1310,9298280542513239957673),(1311,11437499272096421175318),(1312,1022418831984132266),(1313,1121521114201645228),(1314,128654404550762),(1315,824254950418882710),(1316,846779546028318867),(1318,15705358383),(1319,85765866643483),(1320,157240632238111),(1322,1139547611231748280),(1323,11544100960),(1324,126455381295206),(1325,85768014356507),(1326,6862891406993494630427),(1327,102264782405655),(1330,8966176069101918019757),(1331,1441187618913443865),(1332,1917024),(1334,15435825199),(1336,16711983320),(1337,56826413437437686773571754),(1338,1099011913835569335),(1339,792729753027199111),(1341,238050374803487),(1342,86),(1345,828762947891437703),(1346,1040432681274515591),(1347,837770698042949747),(1348,19193839642),(1349,828762948562706567),(1350,9187573052624927580329),(1353,133605830836370),(1355,1058470170803429515),(1356,869298643206905942),(1358,1139547611231649980),(1359,704559),(1361,9335174031210683621558),(1362,100065759379479),(1364,1062978718233125037),(1365,129206173704365),(1367,626472924476817976968210743453),(1369,8929061902373466005673),(1370,1441218405574606903),(1372,851233662061707329),(1373,37782510941183411803840543),(1374,8412557569159909957800),(1375,235851083079711),(1376,35737886253082),(1377,1135043453593067613),(1380,101709187899418),(1381,13651113095329869389874),(1382,238050106335263),(1383,16912449633),(1384,1053968766440915078),(1385,188022327369750),(1392,1425515),(1393,828746454143238233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6160c2847b0e39 0x185c00b80d304f9 0x1ed433481fb030a 0x1a6409885710f4e) (w 0x26c02a85930cf6 0x5e00e82b90bd6 0x2a7200ec03b0895 0x8c202ac40f0076)) (q (w 0x27fc1f9409b8402 0x1c2de40d38022 0x1d12098c011001a 0x61609383a714aa) (w 0x121a118c0f31389 0x19cc2bc82998102 0x60c00b80770ab6 0xbee21482b987be))) (q (q (w 0x2a7c2ad832f0571 0xf7c0c180170dea 0xe7403489f88637 0x51c2f381dd03ae) (w 0x29ec3104333827e 0x1dc0cf8a1908aa 0xd161ef81830bd2 0xd121f9c77301c1)) (q (w 0x10a412b82770666 0x9121a2c183002e 0x147431042458d46 0x2041228a1908aa) (w 0x5c2f480770ab6 0x7e433983df0306 0x60c00b8429068a 0x23221a2c31b07be)))) (q (q (q (w 0xccc1f986c30236 0x1dc2e68659065e 0x156c05786bb00aa 0xf940c181fd153e) (w 0x15612b83df07c6 0x5c02a83450de9 0x1564bd831b0306 0x113208dc67f0261)) (q (w 0xd94471413181aa 0x24ac0ba888a8637 0xf7c1a786c6868b 0xfce23c84f306d6) (w 0xfee38e8a5f01d9 0x60c00b81bd07e6 0x102e0c180170852 0xdac27e848306d1))) (q (q (w 0x20440d43698f6a 0x5c21483688827 0x1c742c743698306 0xcbc16c44518c26) (w 0x11441fd85a30a7a 0x60c00b84fd0906 0x11461a78ace85b3 0xcbc3ef445586d6)) (q (w 0x5c16c873308aa 0x172433342d98306 0x115624185910a9e 0x12260c1801709fa) (w 0xf94191802d0551 0x11f433687530982 0xdac07682cd06aa 0x19f4333832f0102))))) (q (q (q (q (w 0x1644344854f0c8a 0x60c00b82d90912 0xdac17482a2805b 0x7e419982768547) (w 0x199c19782a285b3 0xcbc33c43338a9e 0x3a437a43558ac2 0xd5440e84eb0906)) (q (w 0x774171807d056e 0x4140978a1d055a 0x106414d82970756 0x6b405880c310c6) (w 0xc9c47c84290356 0x67c15187790596 0xccc13b827901e6 0xcce0c18017005a))) (q (q (w 0x60c00b84290545 0x1bda199c33303fa 0x67c16580b101d6 0x106624182770306) (w 0x16e44fa89fd0fe9 0x7842aa89ff13ce 0x19c404085588913 0x3b405888ad07c6)) (q (w 0x7f40de848901d6 0x13dc24186e50832 0x60c00b833309fa 0x60c00b82d9005a) (w 0x94c0bb88de805b 0x60c00b87af01c2 0x94c1b442d9805a 0xfcc36c43338236)))) (q (q (q (w 0x2a642aa85ad0102 0xccc15c842904a6 0xb640dec1bd0852 0xae60168183002e) (w 0xd6419a872f0d4d 0xe242b989651042 0x3842ec855513fe 0x5c15c8249048e)) (q (w 0xae6016822f0306 0x6f60c180170379 0x27d425a87b508b5 0x17642aa89ff13ce) (w 0x7f40de8249048e 0x60c00b82b903c2 0xa8a0dec02d045e 0x199c19780810de2))) (q (q (w 0x60c00b85910a9e 0xd541a788b48573 0xa8e23c84f30546 0xae415183fb0ded) (w 0x1da151c183002e 0x8bc12482a30816 0xa8e0de81f9005a 0x4fc0a388af1229)) (q (w 0x5c11882b983f2 0x444151825f0306 0x160c17d802d037a 0x60c00b82a304be) (w 0xb60de8111005a 0x1e20dec32f0aad 0x1e606c80df0632 0xb602a802d12f5)))))) (q (q (q (q (q (w 0x46a02ac965012d 0x25c3c540d984a6 0x24e41d4833a81bf 0xb2118ca550eee) (w 0x1d5436c426384c6 0x92407942a39206 0xbee15b881685b3 0x189436684770af5)) (q (w 0xcce0c185e68633 0xeac14d82b5117d 0xf0a1aac1fd122a 0x1c500435982c2) (w 0xb5a1b4c00d022a 0x103c3d443899222 0xf8e4d986148753 0x7640ee813f012d))) (q (q (w 0xfce125877313b2 0x9120cfc17b033d 0x215c3a243fb85d2 0xf942ab440b8f5e) (w 0xcb41cc86248833 0x210409987448733 0x116e1ef855a8267 0x11de40d86d90add)) (q (w 0x122609381470735 0x9e417a80a107e5 0x112050c1fb0496 0x19ca022c28b0582) (w 0x19c217ac55b065e 0xcbc30944978a1a 0x714139449b8a8a 0x3e606180f884e7)))) (q (q (q (w 0x612251c06913e5 0x7f448a41858402 0x12ee3d788568963 0xfe21d1c4210745) (w 0xf7434244cf86e6 0x5d41b244d18d02 0xc6e04b831a82eb 0x1a3a272c0b7126d)) (q (w 0xa341fc44ff87ba 0x142e13187aa8a03 0x602286c24713cd 0x1c00680110202) (w 0x107415c811500aa 0x6060bb81fd0f5e 0x1ada15cc17f05a5 0x1476362851b87ba))) (q (q (w 0x412290c11f0f0d 0x4ac15945378356 0x15ce27f86928adb 0x160e309832d0c2d) (w 0x16a60ae8a0b130d 0x16ce09587a11399 0x16d635e83e10d69 0x1eb2283c5070ce1)) (q (w 0x19e22dbc377077a 0x1d8a2dec699065a 0xf8430e45c984a6 0xf842bb45cf8c3e) (w 0xf8434145e18aea 0xdbc21e45e38d02 0xf74310443d8806 0xba434c45e58c3a))))) (q (q (q (q (w 0x18761ee86b88c0f 0x66413b463d8d8e 0x296232ec2530caf 0xf7c2f5466787ba) (w 0xd4e1a987748d4f 0x1a4a358c6670489 0x1ace3628673065a 0x9f235ac5830c49)) (q (w 0x293c2c846bb8336 0x19c4f146bd94b6 0x89a365c0930026 0xd920c3c1d7030e) (w 0x25c0c346dd829e 0x172e1c685ca830f 0xf7431d46f588fa 0xf7426546f78c6e))) (q (q (w 0x1f544b444cb89e2 0xd3c298849c8e17 0x8ac127800c8a63 0x1c561a884dc8e23) (w 0x55638881550019 0x8ac11481ab0205 0x1c5e41187ac8e23 0x1c42373c3e90dcd)) (q (w 0xf8431c471984a2 0x3d4054472f8c6e 0x1d0e11b85308e67 0x1c423a2c11f0321) (w 0x276c2cc4747924a 0x1b403783fe8ec3 0x12b411b874a87ff 0x9a437d82188ec7)))) (q (q (q (w 0x1f2a257c4bd095e 0x1b7237dc12900a2 0x1dbe0ca8197028a 0x2a92327c84d0c9d) (w 0x56c4a0427384e6 0xa3400989568f03 0x1ec0544793851e 0x6c60d885f080f7)) (q (w 0x203c3d8c0bf0685 0x1fc36947bf8db2 0x12e43e646d394ce 0x7a439147638ec6) (w 0x10cc0f087228f8b 0x1d2a219c43f0802 0x66c4e2474b895a 0x1aee10286ba8fa3))) (q (q (w 0x1f5607885c913fe 0x3a23ebc19d04d9 0x200427e474f8e9e 0x1f7e52d82188fb3) (w 0x187e30f83db0c41 0x8a23f1c8a5120d 0x40a114c22b157a 0x1c2446980430182)) (q (w 0x1fc606081068fdf 0x89a138c12304e1 0x1f8c38f80c10206 0x30c3f847e3914a) (w 0x3e607c800c8fe3 0x6423fcc15b0205 0xc5c53a47fb828e 0x7842c048018616))))))) (q (q (q (q (q (q (w 0x51446c48098a9e 0x37e4ff80de902b 0x10e46980430e11 0x77c0f081a30a45) (w 0x65a291c12b12b2 0x6ac0ea81050042 0x20860108a229037 0x1402411ca25091d)) (q (w 0x9cc2c24501851e 0xac50942738bee 0x20e641683248057 0x4d2420c7550649) (w 0x81c4bf40238046 0x3a436c8a5c826b 0x213e12588c4908f 0x277442787730db9))) (q (q (w 0x7c422c46dd8496 0x215e1748694909f 0x24a42dc1451565 0x130a431c0030016) (w 0x130a02ec2fd00ba 0xd0202bc30500ae 0x4a43804305869e 0x130e481862e8683)) (q (w 0x219e2f6804f0209 0x40243cc1ab144d 0x7740ec81290356 0x100c3ad87f49117) (w 0x1004447488d9436 0x224e10081d8911f 0x18c244dc12b073d 0xc7419248a5805a)))) (q (q (q (w 0xc7639b8753039a 0xd1a192c3e10d1d 0x1c4ad480f901e 0x6942ea400d801a) (w 0x22ae20783fc8bab 0x6c2456c7550641 0x211c30a41b1833a 0x1e9c369447788ee)) (q (w 0x1e9e31885fb0aa2 0x21d2423c201139d 0x68c41548758662 0xaf424980fa917f) (w 0xd1c0b580370592 0x13a410e82190f62 0xfd428a851308c2 0x25e40ca40fb817e))) (q (q (w 0x9a4371880a82d7 0x12ca15ec4bf0906 0x61c13b434783f2 0x20da0c3ca03068e) (w 0x6644c34461840a 0xbda249c14f048e 0x5ec2d444b380de 0x642274c17f1356)) (q (w 0x1dda011c1930046 0xfac49d46e39176 0x5ec4dd88c4906f 0x4b42f648c182de) (w 0xff426b89a4825b 0x14453b44d78fda 0xc2e18584b291a3 0x25d451f841f12c5))))) (q (q (q (q (w 0x1d4c27584a9011a 0x107e17884e70a22 0x13c4259c3770e2d 0x4a409589510e12) (w 0x14460ae87ac89cf 0x912273c12b09ce 0x139e08f84e7049e 0x204a46ec11f0489)) (q (w 0x16740ec81e10eda 0x139c36380b10442 0x9342bc82470c76 0x14d42db44e791ba) (w 0x23740bf817109ce 0x196c3a344e78256 0x13c22dbc4e70252 0x4a42db806d0e2e))) (q (q (w 0x139c384812b06ee 0x30406184f08e2f 0x89c0a787168187 0x28a238bc4e7029e) (w 0x25c3bf84f10a22 0x47c09586a30e2e 0x139e09485b709ce 0x139c1b389590965)) (q (w 0x5dc12244b382b6 0x139c288c191133e 0x1d1a259c4b302b6 0xc32d8197007e) (w 0x12ce273815b0966 0x25643d680510e01 0x12cc0d584f109ce 0x1a8c028876e8b6f)))) (q (q (q (w 0x16dc25981ab09e2 0x12ce27381df09ce 0x1caa273c1ff0489 0xe7415386730662) (w 0x524290859d0f5a 0x12cc0e98245028a 0x139e36284e70ab6 0x139e27382010489)) (q (w 0x139c0a78511044d 0x139e25981d303a2 0x65c410803f09e1 0x1f9400645118966) (w 0x13c401f86a30cb6 0x8b4288811f0252 0x1672288c4b310f2 0x6444be863b0da2))) (q (q (w 0x196c117851103aa 0x12cc43c807d0d46 0x65c01f881a8a23 0x89c115803f83aa) (w 0x1446259865b0a22 0x5742738a2d0f59 0x20322dbc511043e 0x22bc095891906ea)) (q (w 0x1b2a38bc15b02ba 0x56c01084f1011e 0x12243d647478966 0x6540eb80970edb) (w 0x1c5c1bc814f0d46 0x1d1c0ae84b309ce 0x1eb2259c5110b6e 0x14440ae84b30256)))))) (q (q (q (q (q (w 0x18940f4860c8967 0x144605a857689cf 0x16de34280bf0c41 0x9f2192c3250d21) (w 0x6060fe88e90302 0x6640a7824714e5 0x1d3451f47179406 0x1d361608a968e8f)) (q (w 0x5740c9813f0e01 0x15fe036857e8eff 0x1b1a409c75910d9 0x27c402946078c0e) (w 0x235c501824702de 0x7443d78021012e 0xe9c050809280a7 0x179c050c111147a))) (q (q (w 0x6b40d5802100a6 0x66c29087ac9037 0x6b402980a11036 0x1eb2029c0210356) (w 0x6b41bc80a1877e 0x6b451d81470a42 0xad4056481b83a2 0x6b451d83ab0536)) (q (w 0x1ebc4118096815b 0xa6e40d81d503a2 0x2b441f289c10bbd 0xeae14581070716) (w 0x7541d587a1037d 0xd8a082c1ab020a 0x2a2c41083790eda 0x28740ea81ad0e02)))) (q (q (q (w 0x6fe0e887af020a 0xf2c0cf813101e5 0x4c612782cb13b2 0xad4165c39d0bcd) (w 0x4140df802903aa 0x10d41d285e68757 0xeae0e881bf0756 0xb8a1e5c7a50d1d)) (q (w 0x6fc2f345df8586 0x140c1af80c48edb 0x21ac33d45039186 0x3a23d2c6950cd2) (w 0x19e62c786790f9e 0x19e443583df0d85 0x1f3e4d88ab88cf3 0x19e40588a110456))) (q (q (w 0x6b40d187a5005a 0x9ac39c849c805b 0x1eac1ef82f4893b 0x1ebc03e8077005a) (w 0x140c0e880910bd6 0xdb41bc89ff02ae 0x1db41cf839d074e 0x6b43d781bf0756)) (q (w 0x240ea81d10356 0x63a016c1050052 0x18b2082c97d1466 0x22ec049418f8986) (w 0x1a541e587a4837f 0xbd617a86928757 0x164a14dc29b0059 0x5c04943cb88ea))))) (q (q (q (q (w 0x14c08280030987 0x754016800f0f5e 0x130a029c1ab03a2 0x7540168003091e) (w 0xa5426141058356 0x41410f822102aa 0x74401687af0006 0xa6c26141058356)) (q (w 0x6ac0168003020a 0x4160b0870a805b 0x774079814301f1 0x17a20aac1fd0302) (w 0x77425d8397020a 0x156c4018672820b 0xf7c03b859d0af2 0x3e40c0c4b708f2))) (q (q (w 0x4140f0814904da 0xa740aa85eb114a 0x41601681ad002e 0x22940aac18104d9) (w 0x78410080f90bd6 0xa740828a3b0962 0x2b2082c1ad002e 0xa543ce8197039e)) (q (w 0x2b6082815b009e 0x8040ee8a310975 0x41601681ad012e 0x6063d782030539) (w 0x17ac09782630b81 0xb41aa80ad03ba 0x4440d581ad03fa 0x242c33d42218e2e)))) (q (q (q (w 0x164c34a85510cd2 0x10a42f582630537 0x8840d68717002e 0x7f44c685e88443) (w 0x44409881ad0e2e 0x4c61108717002e 0xa5c4aa80290595 0x12242f34221882e)) (q (w 0x1fb406a8899076a 0x263c48088a70442 0x4fc0a3805301e6 0x5c13c827707e6) (w 0x1dcc04b834703f2 0x14e09881ad0496 0x17ac0c389830965 0xf1c21e40d58a16))) (q (q (w 0x15b4169869d148a 0x176425a89ff00aa 0x1d1202ac1a3012e 0x6b425980550336) (w 0x61e28585ea80ab 0x354117821f00aa 0xef202ac0530262 0xdbc34f80d582ba)) (q (w 0x108c28f853907e2 0x98c19a869d0b4a 0x15541c283870736 0x27fc52b89e713fa) (w 0x7ec0fc8097096a 0x68c02a81e1039e 0x1560298131035a 0x10740fe89650209)))))))) (q (q (q (q (q (q (q (w 0x14e098805300aa 0x38202ac11f01c1 0x4160fe841d12ca 0x49c2f5826314d9) (w 0x75c3bc805501c2 0x26a4346405580a6 0x89a02ac0550263 0x1c5c4bf836504de)) (q (w 0x98c2d241cf83f2 0x1eca110c1f914ae 0x91c113815704c6 0x14c09881cf0442) (w 0x4c40e785eb00aa 0x382029c05300aa 0x100437640558dfa 0x7ec214805503c2))) (q (q (w 0x1124226834900aa 0x21c202ac773068e 0x73e0cd811f03f2 0x64443886f902cd) (w 0x66c08f81f90082 0x25fc13780e08083 0x95c02082a102cf 0x156029805504aa)) (q (w 0x7e4559850110e1 0x11140b3819b023e 0xfea0b3c38704aa 0x1540298167068e) (w 0x27541e887ac8443 0x1564dc80550442 0x120c2d0852d0d0d 0x1682110c36b09fa)))) (q (q (q (w 0x17244f3426381d2 0x10a4110426f8b86 0x9bc078855f0cee 0x14c3128687069e) (w 0x1352110c0550d9a 0x1efc1f082e705da 0x19dc03e86b7102e 0x11940ec8a2d0066)) (q (w 0xc6407981a303f6 0x8841a786610d52 0x189402a86cd0d0e 0x127a137c5a100a6) (w 0x225402f82ff07da 0x9e611d834f09ca 0x14c21481fb0c55 0x228413c87d8853b))) (q (q (w 0x1b3411d81c5053a 0x14c312857b016e 0x154343822104de 0x9142b68666816f) (w 0x17ac2e185c913fe 0x13f437585b88443 0x262c19a80bf06d6 0x14ac438423b8aaa)) (q (w 0x66c08f81f91566 0x1a8c396866683f3 0x8ec0fd80e1070a 0x16b42ec89ff069e) (w 0x17ac02a80b703f2 0xcb4309423b80a6 0x1ca137c053016e 0x101c179810b08da))))) (q (q (q (q (w 0x21d4017809d080a 0x7842a28a5f0fea 0x334110865d01e2 0x11cc2d5861902d2) (w 0x13dc372875909fa 0xd3c1b584f30c26 0x39a017c5eb0c4e 0xd82085c0b514be)) (q (w 0x8bc3f28775009e 0x42c0fd870504ee 0x2d444082f10c46 0x18440cc802f0ace) (w 0x184c27e848309ea 0x9bc1b584f30e7a 0x2dc11d8627069e 0x161c02985eb00aa))) (q (q (w 0x54c3d6402f80a6 0x44c0b581930256 0xb54403410b8332 0x564089c1fb0e3a) (w 0xf0c3db837704ee 0x4ac0c687ad05be 0x44c3cd41698332 0x6440b8815304ee)) (q (w 0x42c05b819902d2 0x8ec017805508a2 0x54c0c4402f8bd6 0x13440cc812b0322) (w 0x181a05bc183005e 0x8bc32e87b5116a 0x66405781fd0dfa 0x21fc2d1410b816e)))) (q (q (q (w 0x2b8a089c6270afa 0x27c44a886503aa 0x12ec1ba84010822 0x1ed407987b71146) (w 0x644095811305be 0x9f411781710fca 0x7f405786fd0cba 0x2dc085819900a6)) (q (w 0x6440a986d6813f 0x66434984ff0256 0x73c52b409f813e 0x1efa057c09f0c96) (w 0x41205bc2f1069e 0xbc08d4105813e 0x27c2e18183020a 0x7e408d410b815e))) (q (q (w 0x60c0298055005e 0x24a017c0af013e 0x2a2c0ee801301e2 0x1040e7816704be) (w 0x4141a3819b023e 0x27c085802f03fa 0x1d043ef402f80a6 0x15c42c9867b0826)) (q (w 0x10630b85510cd2 0xd92017c02f030d 0x13c4aa40538282 0x27e041832280ab) (w 0xb40ee40af865e 0x21e40b884a2805b 0x14c4ff877a820b 0x5040d6853502e2)))))) (q (q (q (q (q (w 0x158c1a985a28217 0x12e423c80eb0b22 0xd4c23d4113896e 0x15a4317864101d6) (w 0x44e08982690b12 0x40c083828d1019 0x5a638484a302cf 0x7640ef810b11a5)) (q (w 0xb40eb410b835a 0x4960928201005b 0x5ae23c81e90f75 0x5d2021c04302d1) (w 0x103c1fc4169870e 0x35627480d482e3 0xfa006c1150019 0x5dc460403f8446))) (q (q (w 0x176142805c822b 0xc820bac3a706e9 0x2b34294418790ee 0x7e612584d6839f) (w 0x27fa0fdc32d0dd9 0x1f842c241fd849e 0x8ee39a88d48443 0x1672134c1fd0895)) (q (w 0x1dcc18d426f946e 0xfdc0ef42798496 0x17220efc84d0282 0x9443f1427d81e2) (w 0x25340a38930853b 0xb2e22f87248543 0x1d940ec80170425 0x204452842d3805e)))) (q (q (q (w 0x54c01142d5949e 0x1f2c0a8819685cf 0xbc10980e085ff 0x88611085a081c3) (w 0x18ea18cc4e70bdd 0x106a18dc605090a 0x5fc42a43138626 0x514457417f953a)) (q (w 0xc521a3c11f0a42 0x25dc4eb431581ea 0xd4e0cd811106ea 0x189a1aac0b1110d) (w 0x90e3cf85670486 0x65a1b0c8190ac1 0x25540af836f90ce 0x2564516812b011e))) (q (q (w 0xeec0b483c2870f 0x180404685988777 0xc843aa8476878f 0x14f40fa85a087e3) (w 0x58e178816287e7 0xfe6115857f044d 0x185405a8a5b0acd 0x3bc1a140b5949e)) (q (w 0xd0e207880481df 0x12b451f883b0fd1 0xfee23e873708f6 0x12b43f487dd12c5) (w 0x77c0ee44058a1e 0x79c31741df824e 0x49c01644078a9e 0x22bc0a4839c8827))))) (q (q (q (q (w 0xf742ba4417824e 0x22742b2441b8af2 0x1304234443d90be 0xc040dc80730552) (w 0x11f402f8471013a 0x6c19880ed10e6 0x6e0f5807f0b02 0x17e0be81730e11)) (q (w 0x37a0b9ca470915 0x164a06fc34314e2 0x5a0bec5fb1056 0x1c7c49441b98046) (w 0x37e0bf80de8553 0x7e404b881513b9 0x1b8c01d4301881e 0x80c541444b881e))) (q (q (w 0xbc420f87b088a3 0x24f44f082a4883f 0x121601788a488db 0x17aa107c02f041d) (w 0xbc2d8820f0df6 0x6dc4ce86f6841f 0x65431a8363028e 0x16c409485ed00a2)) (q (w 0x18d41b141b7805e 0x28b437b448b805e 0x6540db848b028a 0x16c409485ed00a2) (w 0x17aa0dbc20f005e 0x6de0db820f890a 0x83c1a0c0510681 0x83e01781b70b62)))) (q (q (q (w 0x1cba242c02f0e76 0x122e017837911e2 0x4a4028876f1429 0xbc31a848b091f) (w 0x16c40db820f090a 0xc2405441b7805e 0x166c40585588153 0x202c2ae420f8ce2)) (q (w 0x25a184c59f0cea 0x27dc33544858ea2 0xe041bd867d0d4a 0xc7e196831e86f7) (w 0x1aac4fd834f03f5 0xe0633f868d0d5e 0x17b40ca814f0341 0x68601780510252))) (q (q (w 0xc3c4f6824d01c5 0xd9c4cc82f70616 0x290c53a81ad00be 0x23c4016842b06f2) (w 0x3dc3d6812f11e6 0xbc09281a1002e 0x38202fc003000a 0xde450a84170fe6)) (q (w 0xab447988f1070a 0x17ac5268017005e 0xba425940e180be 0x285443081a30756) (w 0x12da071c07d0852 0x16d42f18507145e 0x7840e8826d1526 0xdd4002807d01c6))))))) (q (q (q (q (q (q (w 0x84c44540e38852 0xc01780e3058a 0x1dcc1c040e38012 0x5cc10f81e10b72) (w 0x2654382837106ce 0x53c09480e30122 0xe14247837881c7 0x17b407188f311e2)) (q (w 0x17c07080510252 0x17e0018005036e 0x19cc361890b0b39 0x17ac38383df0ab6) (w 0x10a414d80170852 0xab44cd8341002e 0x1da070c05f025e 0x2a240d183f505e2))) (q (q (w 0x14e411380b10612 0x12dc1268a1108f2 0x7840ab826d02aa 0x384092802d1486) (w 0x266c478838506da 0x6dc09782ad11e6 0x5c2f58003000a 0xd042f3805f0682)) (q (w 0x281c2d0405f80be 0x19dc36486870abe 0x269c0c0800681c3 0x144094800300be) (w 0x90c3c18040800f 0xba417a40e38f6a 0x90c0718041024b 0x1e401e82e28083)))) (q (q (q (w 0x68c12e81190082 0x75c0158a5501ee 0x1c0a3814510b6 0x269c00281b7005e) (w 0x4a40ca800300be 0x1e094845100a2 0x202c2ad402b802e 0x4e201ec59d0b6e)) (q (w 0x1a9a020c8f1000e 0x2044564079800e 0x16742ad803d05e2 0x1e417a86c30d0a) (w 0x17c53e80410056 0xf6002861a8057 0x1c2f5802b0665 0xae18780a8800f))) (q (q (w 0x42a020c0030df5 0x2034549806f00d6 0xb044904079835a 0xc02787808153) (w 0xe6c0a482b281c7 0x1d6425f872082ab 0x24401e417389c2 0x60615c83bc807b)) (q (w 0x24ac51582df0325 0x1cd439141a186e6 0x6f60de868e836f 0x1f6a0e8c32f0e7d) (w 0xf6c35f421392f2 0x90e02784fa843f 0x5740c08a2b0b51 0x97627c89488303))))) (q (q (q (q (w 0x1c0214dc3350dcd 0x72a15cc0270042 0xcc404f42c583d6 0xc2610181d8813f) (w 0x64e0c982df0785 0x2072185c8570d85 0x23d2198c7cd09c6 0x5dc5204341828e)) (q (w 0x4ac0c88a2d044e 0x18ec01781c68703 0xf6c2ac41c7805e 0xeae11b8432870b) (w 0xb21dec3dd0ab5 0x266c18544178256 0xd2c1a6866c8867 0x122e3a5830a88a3))) (q (q (w 0x1c0a1c2c3850ab5 0x78423e86e50fea 0x29f450482d70802 0x9dc3b98493026a) (w 0x9cc058824b01ce 0x92c504879b005e 0x123e1258a09070a 0x123c3be8a0d0e3d)) (q (w 0x92c4c3815b031a 0x92c3b9805282b7 0x6340ad8194831b 0x92c13b8493130e) (w 0x9dc21b8493081a 0x1b94212415b8496 0x20c43a7847d0722 0x194c200858d01ce)))) (q (q (q (w 0x634111839f03f2 0xaac330828903c2 0xa340b88009001e 0x152c0418013051e) (w 0x92c13b8437081a 0xbc0ad85f514fa 0x267c04b40098162 0x16044e3400f844e)) (q (w 0x240ca877d0346 0x10342a5800f031a 0x9dc0f08773086e 0xbc2fa80130496) (w 0x20ac2c6400982b6 0x8a411380b10346 0x17d40f08111029e 0x9dc0ad8009005e))) (q (q (w 0x26125877314fa 0x240cd819904f1 0xa3c14589c08013 0x25e0cd8278801f) (w 0x1b74462815d1201 0x92c0048097005e 0x25c0a789a2812f 0x268a004c02f0012)) (q (w 0x25e004802f10a2 0x1c9c0b7840f0f71 0x8420adc24b005e 0x92c017827b022a) (w 0x2a740cf87b8822b 0x444125802f107e 0x636004801682e3 0x45400489ef02e1)))))) (q (q (q (q (q (w 0x25c0c6815b0ffa 0xb5c5518300812f 0x92c3b9802f081e 0xd042f34115812e) (w 0x2421a833b0562 0x27740a38145062e 0x10c20adc09704f2 0x9e44ee8145028e)) (q (w 0x179a0adc09702b6 0x119c0b8c3b50736 0xbc462883f0012 0x4fc0a3824b022a) (w 0x25c0ad827913ba 0x2c0b88164831b 0x51c09f818d036a 0x20fc13c88c513ba))) (q (q (w 0x92c017811502b6 0x18020adc0970012 0xbc00485eb07ca 0x5c6017821082cb) (w 0x17aa0c6c15b0496 0x6c395419f8832 0xf942cc86b70037 0x6342f580f3019a)) (q (w 0x2453e815b0852 0x59400485eb0832 0x17ec017891e82cb 0x242c343418d805e) (w 0x24242a7401b8036 0x20c4f4401b8036 0x51c4ce41b58aa2 0xdcc06589d9027e)))) (q (q (q (w 0xc2a04bc09704f2 0x29f42f480970036 0x56c21481650716 0x240c6802f0bee) (w 0x6e4a980f3019a 0x92c00d815b02e1 0x3a2004c009002e 0x694252401b87f6)) (q (w 0x32e0188652812f 0x3ce20283490f7d 0xc2a0adc3490809 0x2a8c46c41659156) (w 0x1c6038830a82e3 0x1b120fcc21f0d89 0x33c421421187ba 0x84435b87650c12))) (q (q (w 0x168403680670162 0xd444a8822f0cee 0x1a1c060857b0d2e 0x33e16f878880db) (w 0x8bc286826b0c7d 0x12dc0e681a3044e 0x84623e84790e6e 0x1682076c0ed0b41)) (q (w 0x143431f822f0da2 0x9e63ce851c8447 0x13ec03681ab0449 0x88c13c804f00a2) (w 0x88e111822a844b 0x182408b821104c5 0x84611180b1044a 0x8442f68243032d))))) (q (q (q (q (w 0x2542108c22300da 0xf5c31f86d1045e 0x14427d86ab0322 0x88e3f385a1052a) (w 0x1824112c08d0ced 0x1f428e89590487 0x88e2d0899f0446 0x734253845f01d9)) (q (w 0x168411681a3044a 0x14427d806d022e 0x47c30482950fce 0x23410840ed8446) (w 0x18242d082238cee 0x3b4036822d0356 0x1244028810e80db 0x8ac4f381770fca))) (q (q (w 0x89603680ed0cc2 0x84403e84df0485 0x21bc07686ab02ee 0x88a108c66100da) (w 0x9e430440ed81da 0x89c1b7818b01da 0x1b4112886f0422 0xc2a036c5a10cc2)) (q (w 0x54c0d040ed91da 0x151c47e896f1322 0x18b4196832f0c7e 0xf4c317418b86e6) (w 0x62c37b41a18ad2 0xcbc2a38017064e 0x18c431685f10342 0x68616f83c08317)))) (q (q (q (w 0x19942c481c70315 0x112c00b820c8317 0x11240bd83d51312 0xa3c4ff81fd04d2) (w 0x1fd208ac1150706 0x13842948875111e 0x84618581ad057a 0xc2a111c78d0615)) (q (w 0xdcc185422587fa 0x98e38f830a8487 0xc2a13cc3eb06f1 0x103c185427b87ee) (w 0xa561f582f88513 0xc2a0d6c1ad0615 0x6bc18542ab8822 0xaf61f58376835f))) (q (q (w 0xc2a16bc3670615 0x174418542f98dd2 0xc36186830a8603 0xc2a18bc5250615) (w 0xfac45943679272 0x96012830a86e7 0xc2a1bbc3eb10b1 0xfac4c6437991de)) (q (w 0xe463c5830a8707 0xc2a1cdc9970615 0x22bc18543d58e12 0xfde4dd830a87af) (w 0x28f21fdc52b0615 0x29d418543fd87d6 0x103652a830a880b 0xc2a207c9570615))))))))) (q (q (q (q (q (q (q (q (w 0x2a74185441194ca 0x10963bb830a8833 0xc2a233caaf0615 0x2a8c185448f9526) (w 0x128e546830a893f 0xc2a0acc1590615 0xfac46241398272 0x4ee09d830a894b)) (q (w 0x102a1a2c3450615 0xfac099440b87d6 0x12c6267830a8267 0xc2a118c2310615) (w 0xfac55943a98752 0x12e61f5864e896b 0xc2a1ffc3ff0615 0x1fbc18544bb8fc6))) (q (q (w 0x12e025830a8983 0xc2a01ac0350615 0x200418544c38f26 0x135e40a830a899f) (w 0xc2a069c0d30615 0x140418544e392da 0x13a63cb830a89cf 0xc2a27bc8d30615)) (q (w 0xfac51d44fb91d6 0x59e0b3830a8a03 0xc2a085c10b0615 0x44c18540438086) (w 0x140e1f589a28227 0xc2a181c3030615 0xa74185417f82fe 0x77e0ef830a853b)))) (q (q (q (w 0xc2a1a1c3430615 0x1d8c1854347868e 0x112e225830a8a0f 0xdea236c46d0615) (w 0xfac070437b87d6 0xf61f5803c81c3 0xc2a06fc0df0615 0x1e418542a98552)) (q (w 0x6d61f581b480f3 0xc2a0b8c1710615 0x454185418b8316 0xde43fc822a822b) (w 0xde6250867a8617 0xfae40582f11069 0x1e8a250c0090c15 0x90c300450b83c2))) (q (q (w 0x24cc1ee85db0302 0x602286c60507be 0xf4c2c3451d8486 0x159c30a86170b06) (w 0x544248452194fa 0xe961d284e882a3 0x32e14983ad0195 0x3fa1d6c15d04f1)) (q (w 0x19344b140ff8466 0x61e1a481868923 0x13660f384d910d9 0x214a274cac30d2d) (w 0xbd21d6c12d075a 0x2822292c49707b6 0x14bc1d5452b801e 0x8ec55a43ab897e))))) (q (q (q (q (w 0x7a419686e68477 0x1ac14a81588a5b 0xc843ad84268a5f 0x16841f9829a8a6b) (w 0x1b6405f880e8537 0x10a406d83f087e7 0x269c0268a7d01ee 0x17c01081190bce)) (q (w 0xbac03e8093000e 0x269448c852f005e 0x1ac17b830f053e 0x41c4aa848e809b) (w 0xa3414a804d0122 0x10cc2ef404d80d6 0x8417b8295053e 0x1ac026839f020e))) (q (q (w 0xdd4247404d9232 0x13c17140db83aa 0x3de0268863002e 0x11c3ce80db032d) (w 0x5c02780f70582 0x1ac14a804d10c6 0xa9c1758838808f 0x11c297807d14fa)) (q (w 0x1362de86cc808f 0xc3206dc3dd0d01 0x17b415c83b90366 0x25417182c3002e) (w 0x8401480270006 0xa7c14a80470132 0x1e8a001c06b05ee 0x862fc862f080e)))) (q (q (q (w 0x9e2fc83f30bdd 0xa92014c92d0eb9 0x4c400840478262 0x25609884d28023) (w 0xd7a07bc1311175 0x4c416841198262 0x756098897e8367 0x28c2146c131142d)) (q (w 0x4c423342958262 0xae609884de854b 0x182161c131079d 0x4c41b240618262) (w 0x8a6098822885a3 0x3207cc13101f1 0x4c4069400d8262 0x4d6098813481a7))) (q (q (w 0xda2171c13106c5 0x4c402942f78262 0x6fe09881be80a7 0x11b2187c1310895) (w 0x4c4109435f8262 0x84e04182c48263 0x592059c08d0165 0x15c04e42c585d6)) (q (w 0xf9422e4057859a 0x2b4a1b1c5eb15c2 0x162c321808d014a 0xa141418304814b) (w 0xd961558046860b 0xc7e1428281063d 0x26ac15082f70565 0x90c28e815d093e)))))) (q (q (q (q (q (w 0xace03e83088543 0x19241828791063d 0xcbc41e8548860b 0xc2605285f3064e) (w 0x98218fc367062d 0xd2413443698fe2 0xc24001873f1126 0xa14141828902ca)) (q (w 0x1e432181ad0c8a 0x9a632480a50be6 0x74448682b30a91 0x19241348663069e) (w 0xa1414182810c86 0x2942f981ad0c8a 0x744182865e83a3 0x9a633186430c8a))) (q (q (w 0x10c24382510ad5 0x162c321805f065a 0x191405285f30c92 0x1f413481d10cbe) (w 0x190c196894e8087 0x10c08580b10c92 0xa0c14081d10cbe 0x191405285f3050a)) (q (w 0x253c05f858a8087 0xa141418281065a 0x192432280430c1e 0x34c16e89a683a3) (w 0x4ac44d83bb0e9a 0x1954134c2430946 0xf7c1ed86510bba 0x196405285f307ba)))) (q (q (q (w 0x190c0e8865f0086 0x19441ee86588087 0xa061ef865883a3 0x2562141c8a70e21) (w 0x2942f9858b112e 0xbc31488b703a2 0xa042ee80a50be6 0xfd428a84bf0906)) (q (w 0x10c14282870346 0x28b403e850a8087 0x18a42c580430eca 0x177405285f3005e) (w 0x402021c1d10502 0x29614b830d035e 0x4061d382010a01 0x209a0e8c4b30c41))) (q (q (w 0x75c0ee826b007e 0x2b0423c81e1096e 0x1e840e3815d01d6 0xa34081403f8256) (w 0x1a62075c16102ae 0x202432e410386d6 0x95c1fe415784fa 0x55c09a827701b2)) (q (w 0x2fc35e83dd0d02 0x8540d2801b0b6e 0x64c0a981d48037 0xb9a06cc4a30486) (w 0x204423b41358222 0x17aa0abc2150d7a 0x1dc0c486810946 0xc2a0eac68507ba))))) (q (q (q (q (w 0x138430f84bf0052 0x20c419180b1017e 0xc9c0ac891b011a 0xa9c1568a2d14fa) (w 0xefc13887a104f6 0x51c21a84310f5a 0xa60ea813f0336 0x1eb4091894b04e1)) (q (w 0xa600b820b0052 0xce407b82bf055d 0x10d408f81210986 0x82c45881950efe) (w 0x48600b80290946 0x270429583690551 0x18f209fc111001e 0x56437b85e50a0e))) (q (q (w 0x128c0ea813f0ae6 0x10042218102827f 0xf143b484f3064e 0x11ec23c84810f52) (w 0x1ed421e87870f12 0x29f4078822f04be 0xbc45e827712a6 0x82c0ea8111027e)) (q (w 0x13c02880290946 0x40e00b812105be 0x4644a982d50bc9 0xed42248447045e) (w 0x6443c384e30296 0xea419b833909ce 0x82c08183430512 0x40e00b80290946)))) (q (q (q (w 0x1bdc2f288cf0c79 0xda411341218ae6 0x144027827b0552 0x3c3bf815d0302) (w 0x10d421883270242 0x40c0cd814709ae 0x44400b80290946 0x9ca014c20b03aa)) (q (w 0xcca081c07d03ba 0x4441ec86f906be 0xcca09fc02913ca 0x8c209fc13f121e) (w 0x81c0c1813f0272 0xed40c8413f8052 0x5c401d85eb088e 0xa24118849f0752))) (q (q (w 0x17920b8c207005e 0x82e0c8814b08fe 0x11fc0a581a10fcd 0x12044f283d90bca) (w 0x4444a982730416 0x8bc0cd820703aa 0x5c42f584a3140a 0xb64017813f0052)) (q (w 0x4fc2f587d1140a 0x5c62f4813f8052 0x5c43e882d91409 0xd4c05041718052) (w 0x28609f81710bd2 0x4fe11881750819 0x257c19d83110129 0xa24273834313ca))))))) (q (q (q (q (q (q (w 0x256014813f0282 0xdd209fc36709c5 0x2561a1813f012a 0x1ffc1da899f0271) (w 0x5c61a1813f012a 0x5c41d481910271 0x135c09f87ff076a 0xa44f2809506be)) (q (w 0x5c61a1828909ce 0x1d720bac1830271 0x5620d0c4b704ce 0x11e42f282730db2) (w 0xed4224822f0342 0x5d42f5899f1386 0xad420681e10402 0x2541af81710676))) (q (q (w 0xa244f284e7027e 0x28401481d50686 0x246c3878158812b 0x5c623c8a7d0bca) (w 0x7540b889c30271 0x10b4273835f004a 0xc8a0bac02913ca 0xa9c3ac8a7d04e6)) (q (w 0xa40ba8375073a 0xc7c0a08149064e 0xf6c3634141885a 0xdac4a4827f0293) (w 0xc9c0a084f314d2 0x19020bac1d5012a 0x270c36741a184da 0x18c434787230c2e)))) (q (q (q (w 0x2540ea81a11292 0x5d41af81e10142 0x139c0a084b709e6 0xa44f28327085a) (w 0x1eb413885e88283 0x179c067877e82eb 0xac40ba835f02e2 0x10ec19d83c50526)) (q (w 0x33e4f284010556 0x3241ba878702e1 0x10c41d381470286 0x13d43b480cf063e) (w 0xc9c1a7894909e6 0x33e0ea80290282 0x1a4c0b8c2710d4d 0x10c4155833b0562))) (q (q (w 0x5040678573074e 0x5c436340cf8052 0x10c4155833b0562 0x2540a080cf074e) (w 0x254067863d0052 0x75c03481be819f 0x26c09381df000e 0xc610083a70062)) (q (w 0x6bc04983c903b9 0xa44f280310402 0x75a04dc0cf000e 0xc4100809b0792) (w 0xc601489e5019e 0x51c3cc88470191 0xc410088cd086a 0x1ae425186c08137))))) (q (q (q (q (w 0xf7c2f583dd07b6 0x1f4c2a240c98d8e 0x13f425f88cf04da 0x128c31c40cf9292) (w 0xf7c2f580cf0c6e 0x1a3a067c3db07ba 0xf6c1ee86910946 0x33c093c7ab0bd6)) (q (w 0x8dc24e40cf8192 0x29f424d832f0a8e 0x33e06480cf024e 0x1a4c31d87430c41) (w 0x100406480cf05ea 0x147436040c9900a 0x17ac1ee83db0d72 0x212a067c6c707be))) (q (q (w 0x33c06441278486 0x28404a80310136 0x114a067c1d50052 0x21b40e482f301fa) (w 0x3f611e808303ce 0x5d407e81270ded 0x1d6428680af054e 0x5b427e84f30952)) (q (w 0x20cc4a4853106fe 0x20142008137065e 0x17aa07ec21514fa 0xf741ef85570a3a) (w 0x156c1ed85590ab6 0x1da421d40fd81fa 0x26c07e80c8824f 0xa405080950062)))) (q (q (q (w 0x10d2067c1d5019e 0x270c0ae84810ff6 0xf7c2f586d70222 0x26c06480cf0d26) (w 0xa405080950062 0x1b9c320402983aa 0x14b427f4031809a 0x1a4c359825c809b)) (q (w 0x9b402684bd0d8e 0x13653e86f703d2 0x19040f480310d8d 0x24cc0ac88891292) (w 0xc60148a7d065a 0x10c1a6834b1089 0x26e121839a812b 0x35406982df0efd))) (q (q (w 0x70c04a40a19382 0xca420488848193 0x11e43b484f31292 0x33e021834f08f6) (w 0x17c06182830bd1 0x8bc32d86050966 0xad40d980a281ab 0x1094393830f06ea)) (q (w 0xa240bf84fb081a 0x54c0bd82228147 0x93406940d981b2 0xec410740fd8982) (w 0x13f424180b1103a 0x101209bc4f30e7a 0x100430f84f706aa 0x110421d822f046e)))))) (q (q (q (q (q (w 0x13d43b484f30e7a 0x100400184048283 0x42c117843f0007 0x13d43b4813709ee) (w 0x4de1a781c70282 0x71c09b87cd0c3d 0xdaa09bc4fd097e 0x4de1a781370a4a)) (q (w 0xb20a0c1bd0cdd 0x50e10088cb0286 0x12ba0b6c6f30845 0x8b20b8c36b09f2) (w 0x231c0ec824d00a6 0x4c00285e90506 0x1c62029c1ab0182 0x2c00980050182))) (q (q (w 0x2e560859c800b 0x1032009c1810f59 0x3061d48391072e 0x5d604781af03b1) (w 0x784017800b0c75 0xbd414c400b82ea 0x15e42ad86930ce6 0x5d6005859d0d0a)) (q (w 0x1b140fa80950fe9 0xdac23e86e50d42 0x202c23c84f31292 0x3040ed41a18ce6) (w 0x5fc1c8806b1486 0x18840f681a102ca 0x25241a486c7000a 0x11e425b84f306d6)))) (q (q (q (w 0x5d433982f51016 0x6bc31d800b0ab6 0x1a4c2ce8685005e 0x25d40d182c4800b) (w 0x8bc19386210432 0xa2420c80df10d2 0xd24386834f0d8e 0x1d4c23d84ad0d0a)) (q (w 0x9b431d400b88fa 0x10940f0820900d7 0x3064218479096e 0x14641e68109019d) (w 0x70426383b10a12 0x304363881d058e 0xdac19382f50652 0x1e3c3b484f30016))) (q (q (w 0x1a84421847b08f2 0x107433986930d0a 0x1430280c18086 0x95c01c40cf8b3a) (w 0xdac4a483490d8e 0x15e4421847909e6 0x15e4078807507a6 0x1a4c06786b307a6)) (q (w 0x19cc00286050d0a 0x19c0bc40398b3a 0xe412980a704ea 0xf4c2bc80f100ea) (w 0x1a1434980cf0d66 0x167433980050c0a 0x25240dd80948073 0x1b94279842306d6))))) (q (q (q (q (w 0x20ac033c47d08f2 0xe40f080759086 0x33c35986c50d42 0x1430286850d26) (w 0x1d201cc59d0ce6 0x1b1430286a10636 0x156c0f58074812b 0x1b1435980950072)) (q (w 0x1a143508673019e 0x1430286930b3a 0x3a40338794800b 0x19e02188908073) (w 0xa42053c0430989 0x10c26340cf8086 0x42602184cc81d3 0x165a0b2c043089d))) (q (q (w 0x10c00041758086 0x5e602183a28003 0x15a0d0c04308a1 0x1e0c31d40438086) (w 0x8bc128824b0e1a 0x133c1a1811480af 0xa244b083110602 0x1aa0d9c0570832)) (q (w 0x6cc15281e10012 0xd241b584fd097e 0x196c36380570832 0xbac44188a880af) (w 0x1ae18b84b1053e 0xaac21d83c50585 0x4e445c806b0802 0xd3c21b85e70bd2)))) (q (q (q (w 0x13d43b484f30e7a 0x1672035c0571292 0x13f42418673113a 0x12cc30280571292) (w 0x1ae349805780d6 0x20d9c1b50cd1 0x1a142e686930e1a 0x1b120dac38b0ce6)) (q (w 0xa5452181e10b8a 0x9340b086c712d2 0x14c14184f104a2 0x17a40da80c301aa) (w 0x18ec25981c50cb6 0x210a029c05f005e 0x24ca06ac08d1082 0x15da0b0c79b011a))) (q (q (w 0x7ac02141b587b6 0x13c3ce82bc8087 0x1b020dec15f0e9a 0x7a443e41498292) (w 0xd341f6881e837f 0x59406781a9017a 0x1cc234846b0932 0x27400c8059060e)) (q (w 0x16c23740598376 0x129c3e081cb00b2 0x1fc2c082cb0a4e 0x242c3394059866a) (w 0x1e202dc59d066a 0x16dc0e8805b0272 0x39a02dc59d017e 0x18ec2ce805b0dc2)))))))) (q (q (q (q (q (q (q (w 0x90c207405b805e 0xd2422683ca80ff 0x5bc0bb822a817b 0x61410084128273) (w 0x51417141018202 0x49a0a2c195032e 0x49e387847b07ce 0x8920c2c327105d)) (q (w 0x13f420084a91052 0x4720cac36b03f6 0x6409e81a1071e 0x147c10988d5084e) (w 0x13843ac84a909e6 0x73204fc1eb013e 0x26f417a411d834a 0x4540b483d4827b))) (q (q (w 0x5a627d81fd0892 0x17aa056c0ad0a6d 0x6ee1ef81a981b2 0x37e06f828902d1) (w 0x7c4391853306b9 0x29c0f6845909da 0x11e416484b70212 0x2041f986d90f7e)) (q (w 0x11e411987c8814f 0x16fc31886d9014e 0x29e2c980810d16 0x11ec0f0850f0921) (w 0x2fc33486d902fa 0xbc2fd81a50b26 0xcac2148327014e 0x164c040867b05e2)))) (q (q (q (w 0x29e0928669027a 0x5043a486cb12b1 0x1a4c1ef83dd0bd6 0x10a40a1864b01a2) (w 0x1ed407740d1864e 0x2b44cc80b10112 0x50c0038a5701a2 0xbc43258429064e)) (q (w 0x4f42c980810cf6 0x49405386170cd2 0x93412387a6815b 0x164c15d84a5045e) (w 0x79c424866881a3 0x2b42fd813d0b26 0x6042f3413d824a 0x241fe8325057a))) (q (q (w 0x34452b813d0c62 0x49405386170852 0x36409a40a7815a 0x502056ca690332) (w 0xf742f5849701b2 0x29c21483df07b6 0x29c01480d305ea 0xe4c07d40a78852)) (q (w 0xb3403340d181aa 0x7d4373867280cf 0x35633b802f0c5a 0x21a40d184011595) (w 0xd24274857b0e62 0x137438a86db0162 0x204241880b0a1e 0x3842d084e109b6))))) (q (q (q (q (w 0x29c06a86970d0e 0xbc40c384dc824b 0x1b9c0a0c685027b 0x1d641b0414383ea) (w 0x7d40538903111a 0x162414d859c82d3 0x71c053814282fb 0x50e09280a701aa)) (q (w 0x1a243fb84550a51 0x19020b4c1f502d2 0x50c0b4862f01ae 0x49405380d5005e) (w 0x494040817c824b 0x49605380d5005e 0x49433d890b0b25 0x160206ac0a701aa))) (q (q (w 0x1cc400481a30362 0x210c36c80b10c4a 0x1374241857b09d2 0x168404184e107a6) (w 0x29c343860901c2 0x29f2070c0d514fa 0x6740b486e70282 0x4961398a7d014e)) (q (w 0x2fc1a784a10bdd 0x16142fc83eb09ba 0x9cc53e81eb0362 0x9c2d580588283) (w 0x14d419f80bf06fa 0xbc426e871507d6 0x17e42ea8614804f 0x1d1c4814027804e)))) (q (q (q (w 0x9c2c285910b0e 0x18cc38a8058804f 0x162431785af0be2 0x175c35680588287) (w 0x1c54446860b02d3 0x1a240e787f682fb 0x58a0bec17d0bf2 0x5f42c285910f86)) (q (w 0x9c10a81430012 0x29c13981250282 0x9e07080d514fa 0x17ec139882d0365) (w 0x35405380270b26 0x35612884c0804f 0x272070c1b71291 0x8640398233109e))) (q (q (w 0x33c08481a708d6 0xbb417982cd0932 0xc840f6836b0342 0x11c43a984b709e6) (w 0x11ec23e8479095a 0x71431286db017e 0xbc31f85d30d52 0x16843438081090e)) (q (w 0x8bc001889480e7 0x13043668ac30216 0x1e402f80d50fe2 0x204243857b00e6) (w 0x1a1c33086770b42 0x1674040805a8007 0x7d405386e714fa 0x7d405386e70d0a)))))) (q (q (q (q (q (w 0x29c0138003038e 0x16e0fa82108007 0xa9c37287eb05f1 0x2fc36c877108fa) (w 0x4262c980738102 0x18c434b81f50cd2 0x1dc2092c67b005e 0x20405f86d90dea)) (q (w 0x506334868f0b26 0x185c0a0812514d1 0x1a5c0fa8027014e 0xc33d802f0c62) (w 0x49402d8592824b 0x18c434b8669004e 0xe82001c02f0006 0x12f43eb405b8486))) (q (q (w 0x49630485a10596 0x161c0a1c0cd00b1 0x17bc2d586190a42 0x16742db809482c7) (w 0x13cc175881282fb 0x5320c3c36b032a 0x5e428283e9071a 0x2524176834d01d2)) (q (w 0x1d4c279832106d6 0x11f423c87570dca 0x17bc2c286d9017e 0x7ac0fb85fd0bf2) (w 0x1d5c2e5860081d3 0x1b6405f807308fa 0x3a42fc85ef0b0a 0xe4372842080e7)))) (q (q (q (w 0x53636c80bf08fa 0x6561c6839508c5 0xd8c2cc8183013e 0x58c0a6859501ba) (w 0x27e53e807301d2 0x72c1b580190085 0x2ec23984a909e6 0x2bc41884e10eb2)) (q (w 0x16c0ca86808033 0x164430a8019054e 0x1cc04f85bb0cfa 0x29f4053827301d2) (w 0x108406487f48033 0x147c04e836b1292 0x13843ac847309e6 0x26e2021c083015e))) (q (q (w 0x6600180270032 0x24cc0b1814d0f35 0x7e40c48a7d01d2 0xc01380a704e6) (w 0x1b9c30240198032 0x1a6c2e3805880e7 0x17ac1b183e5090e 0x11e444e815880b3)) (q (w 0x1cc53e826d096e 0x67401380a7024a 0x90c05040738006 0x27e0b485a2813b) (w 0xb6c04d835904c5 0x26e121805b055a 0x2ba064c4a10be1 0xe6c15381a3104a))))) (q (q (q (q (w 0x7ac041824300b6 0x1b3455d85a0815f 0x29f4304863f0012 0x9cc378858481bb) (w 0xc05380c91292 0x1622064c0730032 0x16bc319818b0286 0x1fc446f40e983d6)) (q (w 0x290406982a90336 0x3a4098849300a2 0x3c07180a102ba 0x20c10a80a700b2) (w 0xa9c02d81eb14fa 0x32404181eb0086 0x29f401380a701ba 0x10e03980190006))) (q (q (w 0xd440748009013d 0x7e40f58187069e 0x29c02189330106 0x8540018a7d004e) (w 0x1342021c0730032 0x29f401380a7015e 0x2400185f90d0e 0x1cc021862f0312)) (q (w 0x4240a040198032 0x7ac53e867b0c2e 0x164a021ca690bf6 0x1662fd8a7d1092) (w 0x18c4004809b0ae5 0x1a5c2fd864b00b2 0x20c0218a69014e 0x6434b85fb03d6)))) (q (q (q (w 0xc53e8027014e 0x6612682288007 0x1514128805f0505 0x120c07386d90162) (w 0x4f4481819d09c2 0x14ec2a6855f0a96 0x9e00180a7090e 0xd340bc83e90ab5)) (q (w 0x13cc190836b05da 0x11f423c86e50ea6 0x352021c4370db2 0x10040b6405980be) (w 0x8ac0d1813b0392 0x6c401c80b10e62 0x151412880590a86 0x152c2a980270086))) (q (q (w 0x14ec2a3854d0abe 0xc053854f090e 0xe63788948804f 0x153c05380270ac2) (w 0x116c2f540278006 0xd244648485096a 0x2fc272881f0a76 0x153417880a70a8a)) (q (w 0x3ac41b40598006 0x17c0d58295008a 0x40c0ec80590706 0x14f403e854b03c2) (w 0x156a02cc2730006 0x29c02c805b8dce 0x16600185470abe 0x1ce1a8823502e1))))))) (q (q (q (q (w 0x154c22b82330955 0x20e0d685450a7e 0x15040978129033d 0x6bc04181650066) (w 0x7cc0f7810303b2 0x1f42af853f03c2 0x14f4045808704e6 0x16c019c0030a9a)) (q (w 0x151c2af80a700b2 0x21ec48240598006 0xd3c17884030002 0x252427985390eb2) (w 0x1e402f87f080b7 0x1b542a2853b0216 0x158402d803301c2 0x9c03e827300b2))) (q (q (w 0x153429f80a70aa2 0x153c29e85470abe 0x6fc19040278006 0x11f437287370ea6) (w 0x56c23d4033913a 0x1c3c05f8043083e 0x29c2a7853d04e6 0xbc2a1855f0a9a)) (q (w 0x9c00485450aa2 0x9cc01c40438006 0x15842a8854f0a7a 0x29c013802f0086) (w 0xe00183850006 0xdac347824314d1 0x13ec0f086df09fa 0xa240bf83490076)))) (w 0x13c003014e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,284757040223120367769810034722),(1,2031768),(2,80821755969562),(3,16711606407),(4,16980123835),(5,47691104951059348665462786344465195034),(6,96218811531406),(7,129205704024239),(8,11544101011),(9,1135033565102694575),(10,1053922586415644778),(11,1425561),(12,6899870508621193519258),(13,5050797889363623033764855094173718),(14,9335174031757284933784),(16,7084369463005573013526),(17,8486322025807343861928),(18,9187577556224219463794),(19,9334831707603103170625),(20,16711491698),(21,959382729845317782),(22,1121499123901980838),(23,1581239),(24,5111746634093761222323255907197019),(25,299616249371394752992642326550),(26,9335110950026084720754),(30,6863013050369298194547),(31,71032915140395265203363866),(32,1053944579668435079),(34,8670884046535197343878),(35,116561924391106),(36,8744666513181148037259),(37,9335174026808475754610),(38,76171477256715673476489271),(41,69822365989269605110906968),(42,7158142941150007386246),(43,75262531866766170179461208),(45,309521584070576447408053084194),(46,247616118444883903609112182790),(47,12550856839),(48,102815881298076),(51,4575242941376037027868),(53,9187320784517354709080),(54,1116995523670524024),(56,1099002566376079474),(57,3712052368799850131093494643793946),(58,164715609117155299606560010449384571658266),(59,737327),(60,124257364795506),(61,65289816399338940839149714),(63,71032915243979706371031154),(66,1040432130579177622),(68,842259452384034912),(74,337592013149150625783680413238704514261018),(75,4243016880121228550166),(78,1058472918575865970),(80,1058470169796796530),(81,76473745605108581929427058),(82,68312167945452498931728498),(83,1245273),(84,129758144094347),(86,75262753533974469072011360),(89,26296534919090934823247901),(90,102265050619931),(91,309519770017737215012013072406),(92,100061598179351),(94,129754989305886),(96,9186992020641219338266),(97,842259452384034928),(99,12483526811),(101,136352529449062),(103,220458792943692),(104,1282437145754741668977888429077720855931510810),(105,11544100978),(107,37783175050993312446734358),(108,9187537021625127247986),(109,15435964506),(111,9335174016364054904946),(113,1035930730847658123),(114,227051231723542),(118,842266599142613106),(119,3394610782210705539094),(121,567633027192194490825643574447325862641686),(123,1121515617918664857),(124,102815612772491),(125,2332739577330310856679650824142879),(126,58639802157844183668277362),(127,276878198151856822737083150989925393887339331652485154),(128,1121523313090568307),(130,842273747243294867),(131,124804368777350),(134,873791246241448070),(135,873793445264703622),(137,623979814806916675208204451866),(138,626472924513706957667308994674),(140,1139532215182966941),(141,11544100954),(142,11437499272096353927190),(144,9298194946629508489304),(147,2535588436701122026115418556915743),(150,127005338452103),(153,69520097645399545927237747),(154,8671005642625155195053),(155,70728912640402654904459355),(156,102816216883354),(158,42039289823015535177171099898522042390),(159,1139547610090774642),(162,101716570980494),(164,16913350780),(166,20106885871129542798751118058454245398),(168,96768768712843),(170,1117019716349010086),(171,5755654399413434179606),(172,933918),(176,128655074975767),(179,56524034345510701504708722),(181,157788039290935),(185,103670001262959567227592760),(186,4427745561524495286324),(190,41209962552544998126055449927325778007),(191,1139547609687761010),(192,1135036313881764015),(194,977328953398386710),(196,1917018),(197,105563586183232),(198,1581110),(199,12618437700773613142038),(201,1058470169058599082),(208,1747451637511463003),(212,9187537021624992546862),(214,102816619585650),(215,100617327632498),(218,128653330358300),(220,8486322025807008301209),(221,9187537021624992546929),(222,1058446529491198067),(227,1499200),(232,100617058910266),(252,16644915320),(267,9150404801458388541468),(269,2213875024314985824278),(271,136355146301553),(272,1116998272918429726),(274,134154512908402),(276,846779546028277914),(285,36573585126071831024336951),(289,129208120270962),(290,11544100976),(300,3320792277421350289448),(301,864795044787658908),(305,7158178972145177116786),(306,2398346976348290105366),(308,75264303281159090401042546),(311,1884190),(312,1121523314097250473),(313,12215058455),(316,15705333875),(317,134705409581170),(318,869290946961055897),(319,1135035756072149085),(324,139104933027954),(334,76471716269595242729095282),(336,8671010148973964288114),(337,34759975017706603835285526),(340,581890458266250536891381235826),(348,100616858042518),(350,15436898419),(359,139101979648157),(360,11544125608),(361,9150625492691120881814),(363,842273746773524594),(369,11879669928),(379,11544101031),(381,7489792475123534782486),(383,8633913992245639692430),(385,1121520566325100658),(393,138555110105305),(394,7084378472408079843474),(396,9150449853955188408377),(398,1042415336882693115867868577814),(399,134155586969714),(402,15705358432),(408,37782510941175713746083866),(416,127006882013353),(418,1058472919582482546),(419,8670811988390866919538),(434,9187582042779671871602),(439,7158142941151282643090),(440,100616656593031),(441,6863013045421294633075),(442,15705358563),(443,6899902034917157068915),(444,136345482371159),(445,24831221861),(448,69823841746828046554751146),(451,581901641088376937585229111430),(452,1139544861848338609),(460,708176662734945034545241186335),(461,1135043460707270770),(466,9335174024612338540658),(469,1072180602568011019820156330043),(470,1040434330004938867),(475,8523413681683813367961),(477,129207784521896),(478,10201391128),(479,1121523315976298665),(483,1035927976699158551),(489,29319808829440772280672285),(490,846779546565165170),(491,842274297670320242),(497,102265051127866),(507,1139547610761625714),(508,846779545692635279),(509,138555109695602),(510,9298280536463375671411),(511,124255217016946),(517,76171514150200526589321331),(520,8670816494190054449266),(523,9187518983037966016687),(525,15436316700),(537,1058472919313989746),(540,1896107256035295254),(559,3514655),(560,869297543762387097),(562,7158165463548002771082),(570,138544975421470),(572,3383583),(579,3579078226246335963158),(580,1040455771018895529),(581,1032479775902164654429017956383),(582,3187043),(585,873804443132747949),(586,3383607),(591,9335174026812368273522),(594,846779546498056307),(597,55617339620467223978008607),(598,3416379),(599,129361814882671981649944602),(602,6863017558368448749683),(604,8523413677836462268531),(605,58639839069350577887559794),(607,3547457),(609,107214867447922),(612,8523413684433464967315),(613,126453636219014),(616,1884250),(618,3911160149773751246858),(620,3579060208551573512217),(622,34760196396652087829258262),(632,80273610948720),(641,9334894774494520754291),(645,101709187899414),(646,1135009922649309238),(647,3416435),(648,8633778846318163386395),(653,136354877866097),(656,837755300718526519),(657,571983612963129057768741756954),(662,4464621025927757307959),(667,7158178974346951868550),(682,94569275523096),(694,9150625516330956480680),(697,1884256),(726,102266125484090),(729,1040432681274704047),(731,102262097829915),(743,128658297012282),(752,128658296766492),(753,15705358426),(754,15436562490),(755,1884334),(756,1917102),(757,1425454),(758,96218677297287),(763,100065758928919),(767,100067102228534),(782,138553901154417),(783,15704997946),(798,16913318012),(811,869298094524981421),(856,15436447912),(857,16643915865),(858,136351924822074),(861,869290946692645017),(873,2398346975798534291481),(875,15704399968),(876,1288079525166702614),(879,29058670648),(883,544997683224911928),(887,2892063),(891,15436611648),(894,1139516820946280621),(895,15704342625),(899,794714),(902,85769423954013),(903,10551947485560669921311),(905,1523770),(909,1884267),(916,562985691508981786),(918,1044962122311065775),(921,7969858216743157285012),(923,3449143),(926,3383643),(937,3449175),(943,1292563332980850710),(944,15705358366),(946,1040432131183337622),(947,136351656386614),(949,1116998272918749241),(952,3247018808625449877526),(959,1058448728514699406),(961,436899747295928380),(962,194069909463069),(964,1062978718233223343),(967,3416411),(972,1884355),(973,1916958),(974,1040432130981970062),(976,15503745190),(977,35737886253078),(979,58035154658990141859135519),(980,1121530463070388391),(982,1917158),(984,12765561280206010277919),(985,15704899680),(986,16912711773),(987,129206173802669),(990,5050894460773731803735194545209366),(994,11806479223652350386231),(995,1040455770549117094),(998,175930249584699),(999,9298010279247604285505),(1002,1022423230030520473),(1010,103915594293390),(1011,96218677321870),(1016,1022419930287661190),(1029,1288077324264357913),(1035,3394610777814538117142),(1038,12765709902292852490266),(1040,824254950485975175),(1041,842269349196906635),(1045,3209985700644520189978),(1047,396364601467592726),(1057,1288077325875011610),(1060,391848905467682847),(1065,127008761045127),(1070,102816283967515),(1101,1040455772025577647),(1102,157236001693727),(1103,3579078226248617910301),(1114,86749614864629408065093692),(1116,136904701657289),(1119,6604326222345617530906),(1124,1139539913106366621),(1128,96768768680071),(1130,1585333595798208599),(1133,61816607172050968150277726847409750098),(1139,1425438),(1150,1121523315305160857),(1151,175926223003677),(1153,12618090910408166268950),(1157,4243161012903637934105),(1159,1121523315305357481),(1165,1490998),(1166,57128644878783260614418486),(1167,12214607926),(1172,1058448728716075162),(1177,15704965174),(1178,12214657078),(1183,7084378472408079843476),(1187,15436529718),(1188,1585335794821455960),(1190,1044962122311000233),(1193,30),(1196,1040432681274695830),(1210,12617969311018801094687),(1221,11544100894),(1228,102816283992218),(1238,1139539913509036205),(1241,837755298839748666),(1242,90),(1248,1058470170803527855),(1252,127005405601927),(1258,1067480117562171565),(1270,85772310077578),(1279,15235121320),(1281,869297544769167533),(1285,138554237280443),(1296,842270998598623371),(1301,1135036313881682090),(1302,1040432681274720431),(1306,8671010152272834715817),(1311,11437499272096421175318),(1314,128654404550762),(1315,824254950418882710),(1316,846779546028318867),(1323,11544100960),(1332,1917024),(1342,86),(1346,1040432681274515591),(1347,837770698042949747),(1364,1062978718233125037),(1365,129206173704365),(1375,235851083079711),(1380,101709187899418),(1392,1425515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb6c02380a50865 0x22e414582bf0582 0xe60038243068a 0x1a4049816f1041) (w 0xee4ac85b3145a 0xc144824f0039 0x440498372803b 0x35c313404385ee)) (q (w 0x1c02140478c2a 0x4042f340438006 0xc0218201096a 0x1dc15186208087) (w 0x29c01d85eb07be 0x173a02cca7d0102 0x4cc4d685e30546 0x2040538059057a))) (q (q (w 0x10a041c11114fa 0xc041840b00b2 0x142c0e340438086 0x2043d181c680b3) (w 0x10e02181e114fa 0xbac0d7842b0449 0xb84417810f073a 0x4ac3d08145009e)) (q (w 0xc00380a70076 0x1a0c09b86c08107 0x9c0418ae10f66 0x29f41c581c70072) (w 0xe6001802901a6 0xdac1a4817f0c79 0x1bbc00180a71292 0x15cc26880810db2)))) (q (q (q (w 0xc01480d30bca 0x10c53e80810072 0x18540f380968073 0x204485862f0bf2) (w 0x187c0dd86208087 0x9c4a486c08107 0x3041ed86390d22 0x1b6405f847909e6)) (q (w 0xc05381891266 0x22e415f8364804f 0x90c1a28071010f 0x130c1c58083004e) (w 0x9e001802901a6 0x28c053812109a1 0x34c2618081004e 0xe40218029041a))) (q (q (w 0x9e00180a714fa 0x40400880930571 0x24a008c003000e 0x16401d4039820a) (w 0x17ac1ef80528087 0xe453e80810086 0xc00380a70022 0x29f448584d08023)) (q (w 0x4601380a70022 0x27fc03082510301 0x9c417087e68087 0x10e0ae84a50086) (w 0x29f4053890b0041 0x32008c0110bee 0x864e082df0efe 0x1c3b2803901a5))))) (q (q (q (q (w 0xe60018029035a 0x6441318177044d 0x62a029c14f1046 0x2c43f8822f0da6) (w 0x10c413d8999044e 0x53c1478053072e 0x11f421c839e80b3 0x68c3b8880b054e)) (q (w 0x20611482270162 0x1e9c0c587b50f05 0x164040822f049a 0x36400e8933025a) (w 0x17dc069820d029e 0x9c053803914fa 0xe600180110052 0x17ac1ef806b00ed))) (q (q (w 0x4401380a70072 0x1f3c2b940398006 0x3f420880350dee 0x1c147837501a6) (w 0xc01480a700f2 0x89c0f388be806b 0x5dc37b850d0162 0x53c00e80230272)) (q (w 0xd453e80d3041a 0xc0088029004e 0x4601c85e70072 0x51416f8aa90f35) (w 0x239c095803b13aa 0x7600181011316 0xbc400e84d90b09 0x163c2c485910b26)))) (q (q (q (w 0x564008826f0022 0x21c01240118022 0xa8c2d6401d868a 0x254c53e80a70012) (w 0x22e2012c02f04e6 0x10541f7833b06da 0x81c1d384310802 0x136c2878025121e)) (q (w 0xc05382f11206 0x96017827314fa 0x9e53e82a30e25 0x1e6c26e83d10179) (w 0x9412a80270b26 0xbc1398a7d014e 0x66408d40258012 0x18542f5801b0336))) (q (q (w 0x942c885f900ee 0xbc13980030012 0x164c23a84dc804b 0x9cc53e80a71216) (w 0x9e0088025005e 0x664249801b008d 0x17e408d80770bd6 0x9c2c886470cf6)) (q (w 0xc053802507fa 0x44017827314fa 0xf6c0028106804b 0x6644e48151017e) (w 0x187c06980ad0dfe 0x127c0ac80710bd2 0xa401782890012 0x132403f40058006)))))) (q (q (q (q (q (w 0x302013c24301b2 0x24cc05686ff07b6 0xc8417580270bd2 0x1dc423e82a70ea6) (w 0x29c04180bf0db2 0xbc1398a7d0006 0x90c505801c804f 0x1bfc1ed8056803b)) (q (w 0x29c00e85e9015a 0x56200ec02f0006 0x14069801d004e 0xc01280290022) (w 0x62403b81a8800b 0x94014800501a6 0x6c2fc40058006 0x1ac40cd826f0546))) (q (q (w 0xc05380210bca 0xbc13982bd14fa 0x4d200dc5e70f5a 0x1eb42f3801b0332) (w 0x6e0028011005e 0x179c0a981990045 0x76069802f0f5a 0x1400880030052)) (q (w 0xa8c2a240058036 0x155408082730086 0xd442b0853b1192 0x15640008349069e) (w 0x156c1ef83db0bd6 0x14fc00180a70a9e 0x1429e854d0aa2 0xef42ab40118716)))) (q (q (q (w 0x4600280110037 0xf6c2f580d90ab1 0x44014855507be 0x6c002855b0006) (w 0x7843734003800a 0x1635a8625150e 0x57401f853710b9 0x6f40e88005075a)) (q (w 0x5c09587a1038e 0xb8c3ce40058006 0x226c3e3814705c2 0x14008c2790e5a) (w 0x1600180170256 0x16c046813d0c4d 0x18342d583190bde 0x29f430a86b50c4a))) (q (q (w 0x9604680328037 0x9423e8753031d 0x1292012c08d113a 0x17e42d38001123a) (w 0x1b41968025004f 0xc00b801b02ba 0x960028a7d0716 0xce359832d043d)) (q (w 0x6240b082f1105e 0x160028a7d004a 0x27fc16f89d51551 0xe1c0ff8155028a) (w 0x9609587a10006 0x9413c84b90ad9 0x8540018017007a 0x1c3c18e847c806b))))) (q (q (q (q (w 0x23401cc1a505e2 0xee53e876706f2 0x694178836d01f5 0x60c3b383790076) (w 0xee53e8003002e 0x18bc01fc52d0d09 0x247c04682a30d0e 0xd453e83af0076)) (q (w 0xa8c0c4403b800a 0xd401d803302c2 0x92002c00514fa 0xc00b8617075a) (w 0x85401e8024806b 0x440018017006a 0x4600180170256 0x1dac33488490bf5))) (q (q (w 0x1600286310022 0x80c095802d150d 0xe5c3de40118006 0x2aaa012c36d022e) (w 0x54c0c8819705be 0x26b45158192805b 0x54c0168025006b 0x17bc178808d0b5a)) (q (w 0xc9c47e8a7d0c2a 0xb7c3f240258006 0x1294021803b8f6e 0x96012803d82ba) (w 0x33c246851711b5 0xd3c26d850f0342 0x44ba834d0696 0x18642d585ef05e2)))) (q (q (q (w 0x9c53e40018c2a 0x9041ad402782ba 0x96413584ef047e 0x78c0f282cd019e) (w 0x63c136836b05de 0x13cc1bd89751206 0x11e42878753096e 0x23444e847b08fa)) (q (w 0xe2c0128001004e 0xebc0088a7d083a 0x401e86168003 0xc00b80050022) (w 0x11f41b6831c8003 0x234178870f01f6 0x4448d4025834a 0x1f3407f826a804f))) (q (q (w 0x144c51f81e303ca 0x19f455f84bd094e 0x694012862f0b76 0xe2c0c18027011a) (w 0x41d78a7d083a 0x60018017000a 0x9fc126851101dd 0x29140a78503094a)) (q (w 0x3ba013ca7d05e2 0xf605880c30e1a 0x93403480650e65 0x13c41228a491332) (w 0x9c1ed803d06ee 0x9e41df88530c3e 0xbc40008933011a 0x5c002801114fa))))))) (q (q (q (q (q (q (w 0x23417881850006 0x4453e80011266 0x6240018017000a 0x9e0008a690002) (w 0x24cc0b080390311 0x9c01cc27914fa 0x5c00280110002 0x1b9c2ce40018006)) (q (w 0x461018416800b 0x472000c00112a5 0x6c2c34027811a 0x182c0d280d08037) (w 0xf605f82f10d72 0x13ac39e83ab0be1 0xd3c05b87b1011a 0xc00b8183007a))) (q (q (w 0xf617883af0002 0x10e00181ff0969 0x3201ac1530069 0x8402183bb05be) (w 0xcb428d86b2801b 0x168411080048087 0x23449a40058b12 0x10c00282a3078e)) (q (w 0x17e40f486e6800b 0x18bc1bc86870d0a 0x29f400d8005008f 0x415e8035001a) (w 0x11ea002c003002e 0x251c387808d01e6 0xbc400680bf007a 0x415e803514fa)))) (q (q (q (w 0x41378003002e 0x9bc04682a28037 0x179400d83271236 0xaf401a800d14fa) (w 0x1400180170002 0x42b9800109a2 0xc00b80350042 0x180a002c001057a)) (q (w 0x1d841e3808d07c2 0x400287ac801b 0x164d980ee8003 0x1200dc18d0001) (w 0xedc2d64005816a 0x1413e80f10faa 0xc00d808d004a 0x453e82f10306))) (q (q (w 0x28d43ea8060800b 0x2400781810926 0x26d2007c0010006 0x161d7800f000a) (w 0x187a007c14f0949 0x14000802f0072 0xbc123800e8037 0xb44252400f8002)) (q (w 0x401780610492 0x48c0cd87c68043 0x9e400d800f0042 0xc00b8001000a) (w 0xb7c1e187ac800b 0x9c0a58117032e 0x11f42568737043a 0x251c42181a508f6))))) (q (q (q (q (w 0xbc53e80b50bca 0x5c00282bd0002 0x1aec358400f8006 0x4007827d01e2) (w 0x3e0018017000a 0x5c15e80090025 0x4002800f0006 0x1d9c44f400192a6)) (q (w 0xcb40a640058aca 0x23fc04682170af6 0x144218479096e 0x1605a8a7d0002) (w 0x15bc34381e90165 0x2cc2b8400f8bf2 0x3c00285fb0ed6 0x1e1446a400594fa))) (q (q (w 0x3e30b8a7d0c4a 0x159c00782690c3d 0x5c000861507c6 0xe1c0da400f8006) (w 0xcb437381e1150a 0x62c53e85790af6 0x5c09587a10002 0x1aa426a40138006)) (q (w 0xdc1d982e50037 0x205c19683290d66 0x148c03e84870436 0x29f4009823506a2) (w 0x400780b50316 0x392010c003002e 0x9ac29184b700fa 0xe1a012c571046a)))) (q (q (q (w 0x1b9c0c4809103c2 0x1a1434383790a46 0x29f40098021046a 0x4ac3d0800f004a) (w 0x5c000818b016a 0x6bc1b7400f8006 0xa451685b305c6 0x4ac3d0800f0406)) (q (w 0x3e0008003002e 0x142f785210c49 0x3c000818b000b 0x8600080828027) (w 0x23fc012c1b50af1 0x24cc4218479096e 0xa406980d90042 0xc00b800f0026))) (q (q (w 0x2d4000818b14fa 0xcb401b801a801f 0x205c10d82c705da 0x4e1a880ef090e) (w 0x12bc039845f0731 0x8d453e801300fa 0x2d420d871b09a2 0x122009c5e50ae6)) (q (w 0x1194054804f0582 0xd401687a904f6 0x80c00087990f5a 0x4c01480d30006) (w 0x4e00180170002 0x62c063800f000a 0x8d40ab40058002 0x4d40a5800d0bc2)))))) (q (q (q (q (q (w 0x3600180170372 0xf0404687b505f5 0x5ec4a387ad07ee 0x1794006825b05c6) (w 0x1401480d309a2 0x62c53e800f0026 0x742002c0c70002 0xc00b861705d2)) (q (w 0x6bc04782d2801b 0x10417f804f021e 0x1e8400080d3005a 0x3e00180170256) (w 0x8bc01983890d31 0xa9c05f87710e52 0x6240a584ab04f6 0xe1c1b784890682))) (q (q (w 0x1f40478a2d0b66 0x3c04281ff06e2 0x71c53e8001001a 0xc00b812b0f42) (w 0x34c02a82fe801b 0xa41348a2d12b2 0x1e840068203000e 0xc00b80010256)) (q (w 0xdbc0af810c800f 0xdc408f808f03ae 0x3600181ff148e 0x132c0228aab02a1) (w 0xc04781d3001f 0x4e3d6802d0252 0x40ec81af001d 0x4c3d6802d0252)))) (q (q (q (w 0x3e00180171592 0x3c2db80bf01b5 0x1e643d6800d01a6 0x1c00180170bca) (w 0x1e00386f70002 0x189435a852d02f9 0x29f430b85ef0c1a 0x1f1a006c001000e)) (q (w 0x3e091894d028e 0x24cc12180350bfe 0x3c06940138002 0x3e0008243006a) (w 0xf6c35f852d0c71 0x4c0078033012a 0x453e8003002e 0x3c36b401b817e))) (q (q (w 0x5c006801b0d26 0x172006c0070006 0xc8c4ba81cb003e 0x5cc1ab80bb092a) (w 0x1f1411d8265096e 0x11a00dc1e9046e 0x360038a7d001a 0x13f44ba833d11a9)) (q (w 0x1ad403a86df09c2 0x183430c86250632 0x29f400086170bde 0xf7429686b6803f) (w 0x10c04a89470dee 0x2fc0068a7d0002 0x1c3a006c007003e 0x18c42fd869702d6))))) (q (q (q (q (w 0x1c53e801f001a 0x235417e8066801b 0x1b7c27084fd12ea 0x1a1c1bc81e90036) (w 0x19ec2fc80b90c2a 0x3431785bb0cfa 0x1c00280cd14fa 0xa404180d2801b)) (q (w 0xe9200dc5e50002 0x5fc167811901ee 0x18ea00fc0010006 0x8dc11c8175024e) (w 0x20742458329058e 0x13cc0a4834f1292 0x1c3c23d84790f1e 0x2fc20e80011266))) (q (q (w 0x7c53481890043 0xc00b80d3001e 0x6c01484c314fa 0x40028007001a) (w 0x12c1ba8070803f 0x182a013c0010512 0x1872016c5f10662 0x1c3c40b800b069e)) (q (w 0x2aac15b802d011a 0x2fc0008021026a 0x34c013857309a2 0x34014801b003e) (w 0xc00b8005000e 0x164a9800114fa 0x9401983d30311 0xbc003ca7d0026)))) (q (q (q (w 0xc00b800f14d2 0x1aec069400b800a 0x2c006c27d01e2 0x1400180170002) (w 0x106c1e989468017 0x2c53e87070086 0x2c2b98005005e 0xc00b8001001a)) (q (w 0x2e0008159000a 0x3600086fd01a5 0x524421822f1169 0x3c00980ad0cae) (w 0x29f405a87b501a6 0x4014800d005e 0x5c002800b0412 0x9f4069400d8006))) (q (q (w 0x72007c0010006 0x2c014800f001a 0xc00b80050002 0x13c0b3400592a6) (w 0xb5c0a28381011e 0x1e40d6805f07ae 0x2e00080030256 0x1400582a1000d)) (q (w 0x1e6c00180170002 0x5c002800b0542 0x12ea003c0010006 0x34c0a7824d025a) (w 0x361c580010196 0x4e156834111a1 0xc4317803f0bf1 0x1e84009829d03f2)))))))) (q (q (q (q (q (w 0x1c150800d0246 0x5c000800b14fa 0x4fa006c0050006 0xa406f8289022a) (w 0x8bc08940138002 0x9ec4cc82270162 0x421a842f03c2 0x18c49f401b829e)) (q (w 0x266451089ed018a 0x9b40f0843104f6 0xc9c1b584fd097e 0xa3c02983970036) (w 0x34c0a7812d0316 0x4c3da80010052 0x3400180170022 0xac181401b800a))) (q (q (w 0x4001809900f6 0x41ff80ec803b 0xc54216831e803f 0x7c04c80f5003a) (w 0x401480d3029e 0x6c0028003002e 0x44069814f025a 0xa40018005002e)) (q (w 0x5200dc001001a 0xa8409680c307b6 0x8a40a7801101f2 0xc00b824d1492) (w 0xa4002801b01a6 0xdd2006c001001a 0x403c83d50076 0x29240624011829e)))) (q (q (q (w 0x38c011813902ee 0x4069814f0022 0x1e41a38374802b 0x1114112401b8002) (w 0x98c3c4826100de 0xb7c1fc810d0552 0xdd40ae877f00a2 0x38c0888001051e)) (q (w 0x1eb200ec0150036 0x400e801f8142 0x340028003002e 0xc00a80168043) (w 0x1342684015800a 0x112400280010a1a 0x934113800104f6 0x440a7806d0042))) (q (q (w 0xc00b8005001a 0x44011817b003e 0x1400680d3029e 0x8e0008003002e) (w 0x7840ac882b0a19 0xa3c13d836f0f52 0x292411480b114fa 0x53c12682270346)) (q (w 0x34c00880230026 0x5c00680010042 0x3400f80050006 0x40018017000a) (w 0x1443f882a88027 0x8e14783750efe 0x4c00d80e3003e 0x4002800d0042))))) (q (q (q (q (w 0x34a006c003002e 0x29a2009c0010032 0xc00b800b0542 0x2e000800d000a) (w 0x7400cc0a10649 0x40028003002e 0x210a00ec00d0016 0x45c0d1808d0ebe)) (q (w 0x442f682270bf6 0x2c4044814f049a 0x19a42c9801314ae 0x460018017000a) (w 0x6c07180230031 0x4005801d0022 0x340028003002e 0x124c10483fa8017))) (q (q (w 0x2400080031406 0x34c0148006801b 0x40018017001a 0x272003c0050016) (w 0x1184007400d8002 0x1c534400f8006 0x14005800f001a 0x2aa003c003002e)) (q (w 0x1bc03182250626 0xe6c1ba892913da 0xfec468810d04c6 0x5401482050336) (w 0xbc000800701c6 0x14005800f0012 0x3002e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h90 h95 h103 h120 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1429,Z2965,Z4044⟩,⟨Z519,(R u34 (R u1 Z1663 1) 34),Z3465,(R Z4127 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2126 34),Z3793,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1121 82),(R u34 (R u18 Z2561 18) 34),(R Z3962 u79 79),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1479,(R (R Z3092 u59 59) u64 64),(R Z4061 u120 120)⟩,⟨Z598,(R u98 Z1740 98),Z3572,(R Z4145 u120 120)⟩,⟨Z949,(R (R Z2193 u47 47) u59 59),Z3859,Z949⟩,⟨(R (R Z1234 u72 72) u120 120),Z2647,(R Z3979 u79 79),(R (R Z1234 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z1515,(R (R Z3201 u61 61) u64 64),Z4078⟩,⟨Z650,(R u103 Z1894 103),Z3620,Z4161⟩,⟨(R u82 Z998 82),(R (R Z2297 u47 47) u61 61),Z3921,(R u82 Z998 82)⟩,⟨(R u18 Z1306 18),(R (R Z2750 u119 119) u125 125),(R Z4000 u112 112),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z434 65),(R Z1552 u90 90),Z3339,Z4100⟩,⟨Z722,(R u111 (R u103 Z2002 103) 111),Z3724,Z722⟩,⟨Z1069,Z2375,Z3939,Z1069⟩,⟨Z1394,(R u63 (R u55 Z2817 55) 63),(R Z4023 u107 107),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1439,Z2989,Z4048⟩,⟨Z529,(R u98 (R u65 Z1689 65) 98),Z3491,(R Z4132 u109 109)⟩,⟨(R u18 Z894 18),(R u98 Z2145 98),Z3816,(R u18 Z894 18)⟩,⟨Z1158,(R u98 (R u82 Z2587 82) 98),(R Z3966 u79 79),Z1158⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1496 u95 95) u125 125),Z3111,Z4065⟩,⟨(R Z613 u68 68),(R (R Z1769 u36 36) u39 39),Z3579,Z4149⟩,⟨Z960,Z2224,Z3864,Z960⟩,⟨Z1260,Z2693,Z3984,Z1260⟩⟩,⟨⟨Z244,Z1529,(R (R Z3225 u125 125) u128 128),(R Z4085 u112 112)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1910 34),Z3637,Z4165⟩,⟨(R u82 Z1011 82),Z2329,Z3926,(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2767,Z4006,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3412,(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u40 (R u8 Z2031 8) 40),Z3739,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1076,(R u40 Z2446 40),Z3946,Z1076⟩,⟨Z1401,(R u55 (R u40 Z2865 40) 55),Z4029,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1444 u90 90),Z2994,Z4052⟩,⟨Z546,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3498,(R Z4136 u112 112)⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),Z3837,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2604,(R (R Z3971 u79 79) u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1501,(R (R Z3119 u123 123) u128 128),(R Z4070 u112 112)⟩,⟨Z618,(R u98 Z1827 98),Z3596,Z4153⟩,⟨Z964,Z2233,Z3874,Z964⟩,⟨Z1280,(R u55 Z2703 55),Z3988,Z1280⟩⟩,⟨⟨(R u103 Z345 103),Z1536,Z3318,Z4091⟩,⟨Z698,(R u98 Z1936 98),Z3644,Z698⟩,⟨Z1052,Z2333,(R Z3931 u112 112),Z1052⟩,⟨Z1370,Z2788,Z4012,Z1370⟩⟩,⟨⟨(R u65 Z452 65),Z1644,Z3434,(R Z4119 u107 107)⟩,⟨Z815,Z2076,Z3756,Z815⟩,⟨(R u82 Z1107 82),Z2511,(R Z3952 u112 112),(R u82 Z1107 82)⟩,⟨Z1411,(R (R Z2934 u59 59) u61 61),Z4035,Z1411⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z1470 u31 31) u61 61),(R Z3016 u90 90),Z4057⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1735 98),Z3553,(R Z4140 u112 112)⟩,⟨Z934,(R u98 Z2161 98),Z3848,Z934⟩,⟨Z1210,(R (R Z2641 u119 119) u123 123),(R Z3975 u79 79),Z1210⟩⟩,⟨⟨(R u65 Z225 65),Z1507,Z3196,Z4074⟩,⟨Z631,Z1861,Z3615,Z4157⟩,⟨(R u18 Z972 18),Z2269,Z3881,(R u18 Z972 18)⟩,⟨(R u18 Z1296 18),Z2745,(R Z3996 u107 107),(R u18 Z1296 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1546,Z3328,(R Z4095 u120 120)⟩,⟨Z718,(R u98 Z1950 98),Z3716,Z718⟩,⟨Z1059,Z2345,Z3935,Z1059⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2805 u120 120),Z4016,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R (R Z1655 u95 95) u128 128),Z3460,(R Z4123 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2116 u107 107) u109 109),Z3762,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1114 82),Z2539,(R Z3957 u120 120),(R u82 Z1114 82)⟩,⟨Z1425,(R (R Z2959 u123 123) u125 125),(R Z4040 u109 109),Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,Z2966,Z4045⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),Z3467,(R Z4128 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2131 34),Z3794,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R u98 (R u82 Z2577 82) 98),(R Z3963 u79 79),Z1129⟩⟩,⟨⟨(R u65 Z126 65),Z1490,(R (R Z3094 u59 59) u64 64),Z4062⟩,⟨Z603,(R u98 Z1742 98),Z3574,(R Z4146 u120 120)⟩,⟨Z950,(R (R Z2195 u47 47) u59 59),Z3860,Z950⟩,⟨Z1235,(R Z2670 u36 36),(R Z3980 u79 79),Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1516,(R Z3203 u64 64),(R Z4081 u107 107)⟩,⟨Z652,(R Z1903 u109 109),Z3632,(R Z4162 u120 120)⟩,⟨(R u82 Z1000 82),(R (R Z2299 u47 47) u61 61),Z3923,(R u82 Z1000 82)⟩,⟨(R u18 Z1308 18),(R (R Z2752 u119 119) u125 125),Z4003,(R u18 Z1308 18)⟩⟩,⟨⟨(R u65 Z437 65),Z1606,Z3341,Z4101⟩,⟨Z723,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3733,Z723⟩,⟨Z1070,(R (R Z2377 u109 109) u112 112),(R Z3940 u79 79),Z1070⟩,⟨Z1395,(R u63 (R u55 Z2821 55) 63),(R Z4025 u112 112),Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1440,Z2990,Z4049⟩,⟨Z530,(R u98 (R u65 Z1692 65) 98),Z3493,(R Z4133 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2148 98),Z3823,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1161,Z2594,(R Z3967 u79 79),Z1161⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1497 u95 95) u125 125),Z3112,Z4066⟩,⟨(R Z615 u68 68),(R u103 Z1778 103),Z3589,Z4150⟩,⟨Z961,Z2227,Z3866,Z961⟩,⟨Z1273,(R Z2696 u120 120),Z3985,Z1273⟩⟩,⟨⟨Z282,Z1530,(R (R Z3226 u125 125) u128 128),(R Z4086 u112 112)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1911 34),Z3639,Z4166⟩,⟨Z1023,Z2330,Z3927,Z1023⟩,⟨(R (R Z1366 u31 31) u59 59),Z2768,Z4008,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3417,(R Z4116 u107 107)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z2064,Z3741,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3947,(R u18 Z1081 18)⟩,⟨Z1404,Z2912,(R Z4030 u120 120),Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1446 u90 90),Z2997,(R Z4054 u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1730 98),Z3525,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z912 82),(R u98 Z2157 98),Z3840,(R u82 Z912 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u55 Z2606 55),(R (R Z3972 u79 79) u112 112),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1502,(R (R Z3120 u123 123) u128 128),Z4071⟩,⟨Z621,(R u98 Z1828 98),Z3602,(R Z4154 u120 120)⟩,⟨Z966,Z2235,Z3875,Z966⟩,⟨(R Z1282 u90 90),(R u55 Z2716 55),Z3991,(R Z1282 u90 90)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1540,Z3324,Z4092⟩,⟨Z700,(R u98 Z1937 98),Z3651,Z700⟩,⟨Z1053,Z2339,Z3932,Z1053⟩,⟨Z1375,Z2789,Z4013,Z1375⟩⟩,⟨⟨(R Z484 u2 2),Z1646,Z3439,(R (R Z4120 u107 107) u120 120)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z2077,Z3758,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R u82 Z1108 82),Z2525,Z3954,(R u82 Z1108 82)⟩,⟨Z1412,(R (R Z2935 u59 59) u61 61),Z4036,Z1412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1471 u31 31) u61 61),(R Z3017 u90 90),Z4058⟩,⟨Z565,(R u98 Z1736 98),Z3559,Z4141⟩,⟨Z935,(R u98 Z2163 98),Z3849,Z935⟩,⟨Z1213,(R (R Z2642 u119 119) u123 123),(R Z3976 u79 79),Z1213⟩⟩,⟨⟨(R u65 Z226 65),Z1510,(R (R Z3198 u61 61) u64 64),(R Z4075 u120 120)⟩,⟨Z632,Z1872,Z3616,(R Z4158 u120 120)⟩,⟨(R u18 Z985 18),(R (R Z2271 u107 107) u112 112),Z3918,(R u18 Z985 18)⟩,⟨(R u18 Z1297 18),(R (R Z2747 u119 119) u125 125),(R Z3997 u109 109),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1547 u90 90),Z3333,(R Z4096 u120 120)⟩,⟨Z719,(R u111 (R u103 Z1995 103) 111),Z3718,Z719⟩,⟨Z1063,Z2354,(R Z3936 u120 120),Z1063⟩,⟨(R Z1391 u123 123),(R u63 (R u55 Z2808 55) 63),Z4017,(R Z1391 u123 123)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R (R Z1656 u95 95) u128 128),Z3462,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2119 34),Z3763,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2551 18) 34),Z3959,(R u82 Z1115 82)⟩,⟨Z1426,(R (R Z2960 u123 123) u125 125),(R Z4041 u112 112),Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1437,Z2977,(R Z4046 u120 120)⟩,⟨Z524,(R u34 (R u1 Z1668 1) 34),Z3488,(R (R Z4129 u109 109) u120 120)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2135 34),Z3799,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u98 (R u82 Z2583 82) 98),(R Z3964 u79 79),(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1494 u95 95),(R Z3095 u59 59),Z4063⟩,⟨Z604,(R u98 (R Z1745 u66 66) 98),Z3575,Z4147⟩,⟨Z951,(R (R Z2196 u47 47) u59 59),Z3861,Z951⟩,⟨Z1248,Z2681,Z3982,Z1248⟩⟩,⟨⟨(R u65 Z238 65),Z1525,Z3221,(R Z4083 u109 109)⟩,⟨(R (R Z666 u79 79) u109 109),Z1905,Z3633,(R Z4163 u120 120)⟩,⟨(R u82 Z1007 82),(R (R Z2300 u47 47) u61 61),Z3924,(R u82 Z1007 82)⟩,⟨Z1341,Z2753,Z4004,Z1341⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z1627 u16 16) u24 24) u31 31),Z3351,Z4102⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u40 Z2025 40),Z3735,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨Z1072,(R (R Z2378 u109 109) u112 112),Z3944,Z1072⟩,⟨Z1399,(R u63 (R u55 Z2824 55) 63),Z4027,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1441 u90 90),Z2991,Z4050⟩,⟨Z531,(R u98 (R u65 Z1694 65) 98),Z3495,(R Z4134 u112 112)⟩,⟨(R u82 Z901 82),(R u98 Z2151 98),Z3833,(R u82 Z901 82)⟩,⟨Z1167,(R u55 Z2600 55),(R Z3968 u79 79),Z1167⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R (R Z1499 u95 95) u125 125),Z3113,(R Z4068 u107 107)⟩,⟨(R Z616 u68 68),(R u103 Z1791 103),Z3591,Z4151⟩,⟨Z962,Z2229,Z3868,Z962⟩,⟨Z1274,(R Z2699 u120 120),Z3986,Z1274⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1534,(R (R Z3227 u125 125) u128 128),Z4089⟩,⟨Z671,(R u40 (R u34 Z1916 34) 40),Z3641,Z4167⟩,⟨Z1046,Z2331,(R Z3929 u107 107),Z1046⟩,⟨(R (R Z1367 u31 31) u59 59),Z2776,(R Z4009 u120 120),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3418,(R Z4117 u107 107)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z2065,Z3745,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),Z2488,(R Z3950 u107 107),(R u18 Z1094 18)⟩,⟨Z1406,Z2922,Z4033,Z1406⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1447,Z3003,(R Z4055 u109 109)⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1731 98),Z3540,(R Z4138 u112 112)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u98 Z2158 98),Z3841,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u55 Z2613 55),(R Z3973 u79 79),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),Z1503,(R (R Z3122 u123 123) u128 128),Z4072⟩,⟨Z622,(R u98 Z1839 98),Z3613,Z4155⟩,⟨Z967,Z2242,Z3876,Z967⟩,⟨(R Z1285 u90 90),Z2733,Z3992,(R Z1285 u90 90)⟩⟩,⟨⟨Z406,Z1541,Z3325,Z4093⟩,⟨Z701,(R u98 Z1938 98),Z3661,Z701⟩,⟨Z1057,Z2341,Z3933,Z1057⟩,⟨Z1381,Z2799,Z4014,Z1381⟩⟩,⟨⟨Z486,(R Z1653 u95 95),Z3452,(R Z4121 u107 107)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z2100,Z3759,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨(R u82 Z1109 82),Z2537,Z3955,(R u82 Z1109 82)⟩,⟨Z1413,(R (R Z2938 u59 59) u61 61),Z4037,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1473 u31 31) u61 61),Z3071,Z4059⟩,⟨(R Z588 u16 16),(R u98 Z1737 98),Z3560,Z4142⟩,⟨Z940,Z2174,Z3854,Z940⟩,⟨(R Z1229 u72 72),(R (R Z2645 u119 119) u123 123),(R (R Z3977 u79 79) u120 120),(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z227 65),Z1513,(R (R Z3199 u61 61) u64 64),Z4076⟩,⟨Z633,(R Z1875 u39 39),Z3618,Z4159⟩,⟨(R u18 (R u4 Z986 4) 18),Z2283,(R Z3919 u79 79),(R u18 (R u4 Z986 4) 18)⟩,⟨(R u18 Z1299 18),(R (R Z2748 u119 119) u125 125),(R Z3998 u109 109),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1548 u90 90),Z3335,Z4098⟩,⟨Z720,(R u103 Z1997 103),Z3719,Z720⟩,⟨Z1064,Z2355,Z3937,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u55 Z2811 55) 63),Z4020,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,(R (R Z1657 u95 95) u128 128),Z3463,(R Z4125 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2122 34),Z3764,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1119 82),(R u34 (R u18 Z2557 18) 34),Z3960,(R u82 Z1119 82)⟩,⟨Z1427,(R (R Z2961 u123 123) u125 125),Z4042,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1438,Z2978,Z4047⟩,⟨Z525,(R u34 (R u1 Z1669 1) 34),Z3489,(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2137 34),Z3813,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1156,(R u98 (R u82 Z2586 82) 98),(R Z3965 u79 79),Z1156⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),Z4064⟩,⟨(R Z612 u68 68),Z1746,Z3578,Z4148⟩,⟨Z952,Z2223,Z3863,Z952⟩,⟨Z1259,Z2682,Z3983,Z1259⟩⟩,⟨⟨(R u65 Z239 65),Z1528,(R (R Z3224 u125 125) u128 128),(R Z4084 u109 109)⟩,⟨(R (R Z667 u79 79) u109 109),(R u40 (R u34 Z1906 34) 40),Z3635,(R Z4164 u120 120)⟩,⟨(R u82 Z1009 82),(R (R Z2302 u47 47) u61 61),Z3925,(R u82 Z1009 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2755,Z4005,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3357,(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u40 (R u8 Z2026 8) 40),Z3737,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨Z1074,(R (R Z2379 u109 109) u112 112),Z3945,Z1074⟩,⟨Z1400,(R u55 (R u40 Z2862 40) 55),Z4028,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1442 u90 90),Z2992,Z4051⟩,⟨Z541,(R u98 (R u65 Z1695 65) 98),Z3496,(R Z4135 u112 112)⟩,⟨(R u82 Z902 82),(R u98 Z2152 98),Z3835,(R u82 Z902 82)⟩,⟨(R Z1176 u95 95),(R u55 Z2601 55),(R (R Z3970 u79 79) u107 107),(R Z1176 u95 95)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1500,(R (R Z3118 u123 123) u128 128),(R Z4069 u109 109)⟩,⟨(R Z617 u68 68),(R Z1796 u107 107),Z3595,Z4152⟩,⟨Z963,Z2230,Z3873,Z963⟩,⟨Z1277,Z2700,Z3987,Z1277⟩⟩,⟨⟨(R u103 Z342 103),Z1535,Z3317,Z4090⟩,⟨(R (R Z695 u6 6) u16 16),(R u40 (R u34 Z1917 34) 40),Z3642,(R (R Z695 u6 6) u16 16)⟩,⟨Z1051,Z2332,(R Z3930 u109 109),Z1051⟩,⟨Z1369,Z2787,(R Z4010 u120 120),Z1369⟩⟩,⟨⟨(R u65 Z450 65),Z1643,Z3432,(R Z4118 u107 107)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z2067,Z3746,(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2499,(R Z3951 u109 109),(R u82 Z1103 82)⟩,⟨Z1407,(R (R Z2933 u59 59) u61 61),Z4034,Z1407⟩⟩⟩,⟨⟨⟨Z88,Z1452,(R Z3015 u90 90),(R Z4056 u112 112)⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1732 98),Z3543,(R Z4139 u112 112)⟩,⟨Z917,(R u98 Z2160 98),Z3847,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2624,(R Z3974 u79 79),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1504,Z3177,Z4073⟩,⟨Z628,Z1852,Z3614,Z4156⟩,⟨Z970,Z2265,Z3879,Z970⟩,⟨(R Z1286 u90 90),Z2736,(R Z3995 u107 107),(R Z1286 u90 90)⟩⟩,⟨⟨(R u1 Z411 1),Z1542,Z3327,Z4094⟩,⟨Z713,(R u98 Z1948 98),Z3670,Z713⟩,⟨Z1058,Z2343,Z3934,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2802 u120 120),Z4015,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z498,(R (R Z1654 u95 95) u128 128),Z3456,(R Z4122 u107 107)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R Z2112 u107 107) u109 109),Z3760,(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨(R u82 Z1113 82),Z2538,Z3956,(R u82 Z1113 82)⟩,⟨Z1414,Z2947,(R Z4039 u107 107),Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1478,Z3087,Z4060⟩,⟨Z595,(R u98 Z1739 98),Z3561,Z4144⟩,⟨Z948,(R (R Z2191 u47 47) u59 59),Z3858,Z948⟩,⟨(R (R Z1231 u72 72) u120 120),(R (R Z2646 u119 119) u123 123),(R Z3978 u79 79),(R (R Z1231 u72 72) u120 120)⟩⟩,⟨⟨(R u65 Z231 65),Z1514,(R (R Z3200 u61 61) u64 64),Z4077⟩,⟨Z634,(R u103 Z1881 103),Z3619,Z4160⟩,⟨(R u82 Z997 82),Z2285,Z3920,(R u82 Z997 82)⟩,⟨(R u18 Z1303 18),(R Z2749 u119 119),(R Z3999 u112 112),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1551 u90 90),Z3337,Z4099⟩,⟨Z721,(R u111 (R u103 Z1999 103) 111),Z3722,Z721⟩,⟨Z1065,Z2374,Z3938,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u55 Z2815 55) 63),Z4021,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z518,Z1659,Z3464,(R Z4126 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2125 34),Z3765,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2560 18) 34),(R Z3961 u79 79),(R u82 Z1120 82)⟩,⟨Z1428,(R (R Z2964 u123 123) u125 125),Z4043,Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
