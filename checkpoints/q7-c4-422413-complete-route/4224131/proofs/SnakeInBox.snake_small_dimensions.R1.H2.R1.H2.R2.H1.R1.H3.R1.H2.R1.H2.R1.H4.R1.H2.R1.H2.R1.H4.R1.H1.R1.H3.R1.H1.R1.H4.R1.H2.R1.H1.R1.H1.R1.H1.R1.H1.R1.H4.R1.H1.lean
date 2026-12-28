import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107044931) (lf 90119) (lf 90119)) (lf 11745452171) (lf 133605092909203) (lf 3457297)) (node (lf 43433863536651) (lf 3825639445) (lf 14832722075) (lf 3490127)) (node (lf 118209782145171) (lf 35738222026781) (lf 108807456308923179341512744) (lf 9664315408)) (node (lf 1288046537603203086) (lf 15638012103) (lf 112434528969722038816768052) (lf 12885426211))) (node (node (node (lf 4765048839) (lf 14362165334) (lf 4765048839) (lf 4765048839)) (lf 11142049619144025096206) (lf 14564368533) (lf 3195173)) (node (lf 6493974569610265067656) (lf 101167352135830) (lf 16980353237) (lf 3473761)) (node (lf 101715094446217) (lf 1581121) (lf 7181262891) (lf 105563317338136)) (node (lf 53328528744465) (lf 6241787981) (lf 136905641238745) (lf 11677769774))) (node (node (node (lf 110511187435657) (lf 16643981413) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 999917878962077846) (lf 3309875)) (node (lf 12013707411) (lf 35737953443865) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 32437673615371) (lf 811075) (lf 1657386792527921232) (lf 102265050841116)) (node (lf 1315106070263562274) (lf 1504246261309063182) (lf 8389501021) (lf 131953610063926))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 16174817457) (lf 136903762043093) (lf 3506497)) (node (lf 17044108140551) (lf 4094124075) (lf 131407277777095) (lf 3506553)) (node (lf 51131384569869) (lf 127007083520135) (lf 7718330451) (lf 12482723870)) (node (lf 126456052375686) (lf 132505178579089) (lf 3187075) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 14362001486) (lf 1204359) (lf 1204359)) (lf 1548459) (lf 6241820755) (lf 3490073)) (node (lf 96216999387275) (lf 7852171285) (lf 122060556353738) (lf 3342675)) (node (lf 963870386017198226) (lf 68723839311901) (lf 132506789404873) (lf 126453501706256)) (node (lf 35736342749213) (lf 15638143177) (lf 139104664576213) (lf 868387))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 1360112928808026126) (lf 1761367) (lf 3162407)) (node (lf 7674638256168252850312) (lf 1515577) (lf 16980353181) (lf 3162467)) (node (lf 119309428072601) (lf 1441187618644951072) (lf 13429788191944845590604) (lf 10201333784)) (node (lf 106113677893785) (lf 6241755149) (lf 136905574121656) (lf 133052584837166))) (node (node (node (lf 1006739467) (lf 133056342933606) (lf 1006739467) (lf 1006739467)) (lf 62125695688721) (lf 66526426882133) (lf 3473719)) (node (lf 12013756563) (lf 94300641405253634983526424) (lf 860261) (lf 3482023)) (node (lf 102814874558603) (lf 1679561) (lf 1657386792259289136) (lf 117658213859356)) (node (lf 30239724199943) (lf 53331750412365) (lf 139104664527069) (lf 105565599039546))) (node (node (lf 10537246859) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3195205)) (node (lf 30238650327059) (lf 11584825526706189451290) (lf 127008828350631) (lf 3391869)) (node (lf 121506840682651) (lf 1646665) (lf 134706483585203) (lf 14362001438)) (node (lf 7046766631) (lf 131955422757008) (lf 3285391) (lf 12885729344)))) (node (node (node (node (lf 1006706695) (lf 868430) (lf 1006706695) (lf 1006706695)) (lf 1450125) (lf 7852499029) (lf 3391773)) (node (lf 95667176464518) (lf 1396146674501828630) (lf 122059885199514) (lf 3490135)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 136355080093896) (lf 136349106503696)) (node (lf 53328528793625) (lf 1663051) (lf 138554908754132) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 16107044960) (lf 11208417415) (lf 11208417415)) (lf 131403519221927) (lf 1540279456911376406) (lf 3162411)) (node (lf 3422724115) (lf 35737953558569) (lf 1827031) (lf 3457383)) (node (lf 7969822186296669536392) (lf 869298094524989600) (lf 16980484301) (lf 131951596797976)) (node (lf 105563922071704) (lf 13758980237) (lf 1024107) (lf 105565330604086))) (node (node (node (lf 5033287691) (lf 16241279082) (lf 5033287691) (lf 5033287691)) (lf 11216124826914795094032) (lf 66526426882121) (lf 3326265)) (node (lf 29139004497941) (lf 136901614297241) (lf 57731273252903) (lf 3277173)) (node (lf 12550627467) (lf 1630279) (lf 1085498367919587504) (lf 10469851164)) (node (lf 88859811084653856798556166) (lf 62128917192783) (lf 139104597410012) (lf 12483035194))) (node (node (lf 1171471) (lf 133603213598867) (lf 977398781112287384) (lf 3342661)) (node (lf 47830836371463) (lf 102816351084699) (lf 1044962122311188646) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 4899528713) (lf 134156727763122) (lf 868382)) (node (lf 3825541129) (lf 47834460741651) (lf 3449251) (lf 133053792796736)))) (node (node (node (node (lf 1543626759) (lf 16912449614) (lf 1543626759) (lf 1543626759)) (lf 1941645) (lf 14832804051) (lf 3473695)) (node (lf 82208726765350394861289480) (lf 101717107957911) (lf 68725987057741) (lf 3293533)) (node (lf 101715631349911) (lf 12953559197) (lf 7315742763) (lf 10200834072)) (node (lf 53328528777241) (lf 13758980235) (lf 1693419988130267224) (lf 11677491246))) (node (node (node (lf 9740205152083657170950) (lf 15435874405) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1071953480082866318) (lf 119311441649815) (lf 3506479)) (node (lf 3422773267) (lf 66524279136297) (lf 1585320401323032608) (lf 3309929)) (node (lf 17044376608787) (lf 106115221553312) (lf 131957436235950) (lf 10469228572)) (node (lf 352291) (lf 14832738445) (lf 876603) (lf 12214599734))) (node (node (node (lf 10403045515) (lf 136355548954736) (lf 10403045515) (lf 10403045515)) (lf 106114751783057) (lf 66526963769417) (lf 3375425)) (node (lf 116558434312338) (lf 136351858475160) (lf 1612345298024710182) (lf 3375481)) (node (lf 51129237069845) (lf 98531217785703672605851654) (lf 1990771) (lf 138548935098396)) (node (lf 127005338427527) (lf 53331750395921) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 43432789811215) (lf 3825639475) (lf 14967087315) (lf 3342667)) (node (lf 118207768879251) (lf 846779546229620890) (lf 66528037642343) (lf 100065222246416)) (node (lf 17044242358287) (lf 5973286921) (lf 68727597867123) (lf 16912449566)) (node (lf 58827831894059) (lf 133605092925651) (lf 3383707) (lf 14362001475))))) (node (node (node (node (node (lf 155655) (lf 16241279043) (lf 155655) (lf 155655)) (lf 12550758539) (lf 16309182611) (lf 3490065)) (node (lf 25840603750407) (lf 7852204085) (lf 14967005387) (lf 3539279)) (node (lf 118209782145159) (lf 68723839311931) (lf 108807751456828358694338600) (lf 117657408552976)) (node (lf 1318945) (lf 13490512009) (lf 112434676543674628493180980) (lf 639011))) (node (node (node (lf 9597689991) (lf 131955757547606) (lf 9597689991) (lf 9597689991)) (lf 1360113478899417126) (lf 16443482325) (lf 3260709)) (node (lf 7674566190327676371080) (lf 828762948696850582) (lf 14832803997) (lf 3490145)) (node (lf 119307280490633) (lf 35738222010417) (lf 1941613) (lf 10201096216)) (node (lf 53330676293657) (lf 7315529805) (lf 136905641238713) (lf 126455514972206))) (node (node (node (lf 109960827576454) (lf 16912449637) (lf 109960827576454) (lf 109960827576454)) (lf 62125695688745) (lf 999917328870719638) (lf 3326259)) (node (lf 10403111059) (lf 66524816023593) (lf 1884387) (lf 3375473)) (node (lf 10404224881745549475850) (lf 696393) (lf 1657386792527921200) (lf 105563585773596)) (node (lf 1368103) (lf 1504246261309030414) (lf 8389369917) (lf 133053121708086))) (node (node (lf 13624500363) (lf 16174686353) (lf 119311441764505) (lf 3522881)) (node (lf 30238650343447) (lf 4094124059) (lf 131407277777063) (lf 3539321)) (node (lf 85837127663781805736280084) (lf 127008023044231) (lf 7718199347) (lf 12885426206)) (node (lf 3288670247) (lf 132505178546321) (lf 3195139) (lf 12885540928)))) (node (node (node (node (lf 1204363) (lf 786510) (lf 1204363) (lf 1204363)) (lf 1400973) (lf 7852433491) (lf 3522841)) (node (lf 96216999387271) (lf 1499191) (lf 122060556353690) (lf 3359063)) (node (lf 963870386017198214) (lf 11658900734477227950108) (lf 136904835915977) (lf 9664544784)) (node (lf 53328528793629) (lf 14564270217) (lf 139104933028053) (lf 16107044899))) (node (node (node (lf 10134610055) (lf 827488) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 48934106488855) (lf 3211559)) (node (lf 7674638256168252833928) (lf 35737953558581) (lf 139103053717661) (lf 3342691)) (node (lf 6789122479188201341064) (lf 106115557171377) (lf 139104396091597) (lf 10201374744)) (node (lf 106113677893777) (lf 14027432139) (lf 136905573990584) (lf 136351119769646))) (node (node (node (lf 1812045835) (lf 136354877866086) (lf 1812045835) (lf 1812045835)) (lf 35737416572945) (lf 53332287348809) (lf 3506487)) (node (lf 14161240211) (lf 94300641436780481642561560) (lf 893029) (lf 3506545)) (node (lf 10537361547) (lf 1745097) (lf 132507192107185) (lf 10469769244)) (node (lf 56628540203047) (lf 62127843434573) (lf 139104664527037) (lf 12482797626))) (node (node (lf 10537279629) (lf 102816619585683) (lf 136903762026649) (lf 3227973)) (node (lf 47830836371475) (lf 103916399648939) (lf 131407143297191) (lf 3416479)) (node (lf 121508719763613) (lf 5436416071) (lf 133605898215603) (lf 786462)) (node (lf 3825606697) (lf 131955422724240) (lf 3293443) (lf 126456722931776)))) (node (node (node (node (lf 1543577607) (lf 16107044942) (lf 1543577607) (lf 1543577607)) (lf 1941681) (lf 6241820693) (lf 3359007)) (node (lf 95667109314694) (lf 1396146674501730326) (lf 1810525) (lf 3539287)) (node (lf 84628054252200188107210760) (lf 12685107357) (lf 136355549880520) (lf 138548129792016)) (node (lf 35736342749201) (lf 58829174317131) (lf 138555110105300) (lf 100067235512366))) (node (node (node (lf 13355901063) (lf 16241279072) (lf 13355901063) (lf 13355901063)) (lf 131403384971431) (lf 1540278906820018198) (lf 3359023)) (node (lf 1812127763) (lf 35737953558553) (lf 53332555800657) (lf 3506535)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 16175194343) (lf 133051108442136)) (node (lf 105563922071696) (lf 14832771277) (lf 1024059) (lf 12214362166))) (node (node (node (lf 2885902347) (lf 16643981418) (lf 2885902347) (lf 2885902347)) (lf 12953460911) (lf 66526426882073) (lf 3391803)) (node (lf 46731190542357) (lf 136902151184537) (lf 1612345848116297798) (lf 3309941)) (node (lf 837755303000948874) (lf 47834058006599) (lf 1085498367919390896) (lf 131951865233436)) (node (lf 88859811120682653817520134) (lf 53331750412305) (lf 139104597409980) (lf 12483076154))) (node (node (lf 17043571204107) (lf 102266796662930) (lf 1117012018962530456) (lf 3162439)) (node (lf 47832447049751) (lf 103366643826858) (lf 1071984270166769830) (lf 9663922192)) (node (lf 8117414157133615939724) (lf 7047094345) (lf 1099011914909499570) (lf 16107044894)) (node (lf 7046897705) (lf 63227757748243) (lf 3482023) (lf 136352327729216)))) (node (node (node (node (lf 2617368583) (lf 14362083414) (lf 2617368583) (lf 2617368583)) (lf 1062952877965000844) (lf 16443416787) (lf 3490079)) (node (lf 82209907429036952849072140) (lf 101717107859607) (lf 53332555702301) (lf 3318163)) (node (lf 119307817394327) (lf 16980123837) (lf 59930564976683) (lf 95667712540696)) (node (lf 35736342732817) (lf 13691871370) (lf 1693419988130267192) (lf 11677581358))) (node (node (node (lf 84122371432583) (lf 868453) (lf 84122371432583) (lf 84122371432583)) (lf 1071953480082833550) (lf 999917878962176198) (lf 3522863)) (node (lf 5570256915) (lf 66524279136281) (lf 1585320401054597152) (lf 3342697)) (node (lf 17044376608779) (lf 581699) (lf 1974385) (lf 10469269532)) (node (lf 417827) (lf 8707854109071898132620) (lf 2072701) (lf 12214640694))) (node (node (node (lf 11476787339) (lf 138554572243056) (lf 11476787339) (lf 11476787339)) (lf 132504104607919) (lf 53332287234073) (lf 3408193)) (node (lf 116558702747794) (lf 136352328261784) (lf 131407277777123) (lf 3424633)) (node (lf 33537051025421) (lf 98531217821732469624815622) (lf 7852679267) (lf 286750)) (node (lf 127005875298439) (lf 62128917192777) (lf 1958111) (lf 133053390143546))) (node (node (lf 43433863553039) (lf 4094074931) (lf 14967087259) (lf 3359055)) (node (lf 100615582834823) (lf 102816283967642) (lf 66527500754985) (lf 102264245534736)) (node (lf 1288047087694594070) (lf 7047028745) (lf 66528306159701) (lf 11677319203)) (node (lf 58827026554891) (lf 16309199059) (lf 3178761) (lf 786499))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981379) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 1089988771796639890) (lf 3375385)) (node (lf 43432789794823) (lf 4094074901) (lf 14967005339) (lf 3162451)) (node (lf 819738705199775878) (lf 35738221977629) (lf 108807751488355205353373736) (lf 9664462864)) (node (lf 18144022470681) (lf 14564335817) (lf 139104933028083) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 133055269191766) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417102) (lf 14832803989) (lf 3309861)) (node (lf 7674638247921714299016) (lf 101167352037526) (lf 16980353229) (lf 3514795)) (node (lf 119309428007061) (lf 1441187618913452064) (lf 68727060930667) (lf 10201186328)) (node (lf 53330676293649) (lf 5436448781) (lf 136905641107641) (lf 11677810734))) (node (node (node (lf 109961364447366) (lf 15435907174) (lf 109961364447366) (lf 109961364447366)) (lf 35737416622097) (lf 1777753) (lf 3359031)) (node (lf 12013723795) (lf 66524816023577) (lf 1982691) (lf 3441009)) (node (lf 102814874558611) (lf 696397) (lf 13577312604388730732592) (lf 10469531676)) (node (lf 30239724216359) (lf 1504245711217672206) (lf 68727329235005) (lf 136351656640566))) (node (node (lf 7453250302387237781643) (lf 132504104607889) (lf 136903762043081) (lf 3547567)) (node (lf 47830836387863) (lf 3959840795) (lf 131407143526599) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 117661167575174) (lf 134706483716307) (lf 548894)) (node (lf 3825541159) (lf 131955422757064) (lf 3227907) (lf 117660629778496)))) (node (node (node (node (lf 9799024774) (lf 827470) (lf 9799024774) (lf 9799024774)) (lf 1941675) (lf 7852466261) (lf 3244315)) (node (lf 79174434898054) (lf 31339772698647) (lf 122060556288154) (lf 3424599)) (node (lf 963870385950048390) (lf 12953559227) (lf 136905372803273) (lf 131951059927056)) (node (lf 18144022437905) (lf 15638012041) (lf 138555110105330) (lf 16241279011))) (node (node (node (lf 11208351879) (lf 15435874400) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 1540279456911474758) (lf 3309863)) (node (lf 1204243) (lf 31339772813337) (lf 139103053652125) (lf 3359079)) (node (lf 7969714099905612644488) (lf 106115557171361) (lf 16980517101) (lf 126454038577176)) (node (lf 106113677861009) (lf 14832738507) (lf 136904768684216) (lf 138550143057966))) (node (node (node (lf 1812062219) (lf 138553901154406) (lf 1812062219) (lf 1812062219)) (lf 62126769446953) (lf 66526963769431) (lf 3522871)) (node (lf 14161436819) (lf 106115288719513) (lf 958565) (lf 3539313)) (node (lf 12550643867) (lf 1745101) (lf 132506789224625) (lf 10469810204)) (node (lf 56628003266567) (lf 53331750412361) (lf 139104664395965) (lf 12482887738))) (node (node (lf 13758603405) (lf 133603213631667) (lf 136903761928345) (lf 3260741)) (node (lf 47832446984211) (lf 103916399648923) (lf 1071984270166999238) (lf 3383707)) (node (lf 6936696433977169445004) (lf 5973286983) (lf 134156727894226) (lf 827422)) (node (lf 3288670217) (lf 1728595) (lf 3326211) (lf 12885770304)))) (node (node (node (node (lf 2617319431) (lf 16241279054) (lf 2617319431) (lf 2617319431)) (lf 1548429) (lf 7852433429) (lf 3408159)) (node (lf 1187857) (lf 1396146124410372118) (lf 68725987057749) (lf 3211609)) (node (lf 84122774184073) (lf 16980091067) (lf 7315742819) (lf 85772107743256)) (node (lf 53328528793617) (lf 58829174300683) (lf 2039929) (lf 102266258800686))) (node (node (node (lf 13356032135) (lf 16643981408) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 119311441748119) (lf 3440943)) (node (lf 3422740499) (lf 66524816023607) (lf 1585320401323098192) (lf 3539303)) (node (lf 7969822190145161560200) (lf 106115490054304) (lf 16175194287) (lf 136349643374616)) (node (lf 105563922038928) (lf 15906513101) (lf 942187) (lf 12214452278))) (node (node (node (lf 5033385995) (lf 16912449642) (lf 5033385995) (lf 5033385995)) (lf 11879702673) (lf 66526963769429) (lf 3277117)) (node (lf 86321931657363) (lf 105565532897432) (lf 1612345848116297766) (lf 3342709)) (node (lf 1286173) (lf 56630687948871) (lf 1085498367650955440) (lf 133051376877596)) (node (lf 100617059360903) (lf 62127843434513) (lf 139104597278908) (lf 126456320278586))) (node (node (lf 17043571204103) (lf 133053122240658) (lf 1117012018962432152) (lf 3211591)) (node (lf 47832446984199) (lf 103366643826842) (lf 1071983720075411622) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 5436416009) (lf 133605831098546) (lf 16241279006)) (node (lf 7046766601) (lf 12470512450370236071954) (lf 3514795) (lf 138551351017536)))) (node (node (node (node (lf 4764852231) (lf 14362124374) (lf 4764852231) (lf 4764852231)) (lf 1433647) (lf 14832836821) (lf 3522847)) (node (lf 82209907429036952849072136) (lf 100617327796375) (lf 68725987057693) (lf 3375457)) (node (lf 101715631349909) (lf 139101174472861) (lf 7181459531) (lf 100065759117336)) (node (lf 53328528777233) (lf 1679437) (lf 1693419988130136120) (lf 117659421818926))) (node (node (node (lf 110510650499207) (lf 16107044965) (lf 110510650499207) (lf 110510650499207)) (lf 1071952929991475342) (lf 8191327264458147414166) (lf 3211569)) (node (lf 5570453523) (lf 35737953542169) (lf 12986944727638820388896) (lf 3309933)) (node (lf 32437673631771) (lf 614467) (lf 62129722499121) (lf 95667980976156)) (node (lf 811043) (lf 44535523106831) (lf 8389566557) (lf 126456051843126))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 132503030849681) (lf 66526963769369) (lf 3440961)) (node (lf 1237015) (lf 1531963) (lf 128108608643271) (lf 3449251)) (node (lf 51131384569883) (lf 127008023060679) (lf 7852679251) (lf 11677319198)) (node (lf 100067236438150) (lf 53331750363153) (lf 1949918) (lf 136351925076026))) (node (node (lf 25840603750411) (lf 7852171315) (lf 14832787659) (lf 3440975)) (node (lf 118207768879239) (lf 1548349) (lf 66528037642313) (lf 105562780467216)) (node (lf 1288047087694594062) (lf 14027399367) (lf 66528306159669) (lf 12214255651)) (node (lf 10994736881380117200906) (lf 16309215443) (lf 3211529) (lf 15435874371))))) (node (node (node (node (node (lf 1138823) (lf 16912449603) (lf 1138823) (lf 1138823)) (lf 1450155) (lf 5973385299) (lf 3424537)) (node (lf 43433863667727) (lf 7852236853) (lf 14966939803) (lf 3277139)) (node (lf 963853893275631750) (lf 68723839311925) (lf 136905372803303) (lf 9664503824)) (node (lf 18144022470673) (lf 15638077641) (lf 136905641320661) (lf 786467))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (lf 1360113478899384334) (lf 16443416725) (lf 3326245)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 14832738461) (lf 3539297)) (node (lf 101715631349897) (lf 1441187618913386528) (lf 13429734148749317144652) (lf 117657945423896)) (node (lf 88521223381137) (lf 7315628109) (lf 136905574121688) (lf 131953073193006))) (node (node (node (lf 1138699) (lf 131956831289446) (lf 1138699) (lf 1138699)) (lf 62126769446959) (lf 53332287348821) (lf 3424567)) (node (lf 14161207443) (lf 94298575369917379513745432) (lf 827491) (lf 3457393)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 10469621788)) (node (lf 56628003282983) (lf 1712209) (lf 14020088509751603462204) (lf 138550679928886))) (node (node (lf 9731940491) (lf 1466419) (lf 119311441666201) (lf 3178821)) (node (lf 47832447000599) (lf 3959775259) (lf 131407143526567) (lf 3219847)) (node (lf 88521223397525) (lf 126457260597382) (lf 134706483716275) (lf 639006)) (node (lf 2751782921) (lf 114912656949392) (lf 3260675) (lf 12885688384)))) (node (node (node (node (lf 1105927) (lf 15435874382) (lf 1105927) (lf 1105927)) (lf 1548465) (lf 5973385237) (lf 3326235)) (node (lf 95667176464522) (lf 1396146674501828646) (lf 120960373571738) (lf 3473751)) (node (lf 1253401) (lf 106115557187741) (lf 131957033582792) (lf 133050571571216)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 136355885498580) (lf 16643981347))) (node (node (node (lf 13355835527) (lf 868448) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 1540279456911474710) (lf 3326247)) (node (lf 1812111379) (lf 66524279136309) (lf 1135028616360984732) (lf 3424615)) (node (lf 7969822190145161576596) (lf 106115288670369) (lf 16175177933) (lf 10201415704)) (node (lf 88521156264080) (lf 15906480331) (lf 1024115) (lf 102266795671606))) (node (node (node (lf 2885804043) (lf 16107044970) (lf 2885804043) (lf 2885804043)) (lf 62126769446929) (lf 53332287348761) (lf 3211577)) (node (lf 7748434236364146507923) (lf 136902151184567) (lf 1892455) (lf 3195253)) (node (lf 12550627475) (lf 14228750536) (lf 1085498367919587536) (lf 126454307012636)) (node (lf 88858040197222780681601030) (lf 62127843434569) (lf 139104127525053) (lf 117660227125306))) (node (node (lf 918820095555379338) (lf 133602945163411) (lf 1117012018962530504) (lf 3293509)) (node (lf 30238650327047) (lf 103916399583387) (lf 1071984270166999206) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 134156727894194) (lf 15435874334)) (node (lf 7046832169) (lf 63227757764691) (lf 3350935) (lf 131954281152576)))) (node (node (node (node (lf 4764803079) (lf 16643981390) (lf 4764803079) (lf 4764803079)) (lf 1941693) (lf 14564368595) (lf 3440927)) (node (lf 44533509398543) (lf 101717107957927) (lf 53332555767837) (lf 3244381)) (node (lf 101715094462613) (lf 139100906021021) (lf 7315742795) (lf 10200793112)) (node (lf 53330676293663) (lf 12175328511995280900106) (lf 66527500640313) (lf 105564793733166))) (node (node (node (lf 7305658333200028598407) (lf 16912449632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1071953480082866342) (lf 122610110881943) (lf 3457327)) (node (lf 5570224147) (lf 31339772715033) (lf 1585320401323098144) (lf 3211625)) (node (lf 1269787) (lf 106115489988768) (lf 16040911023) (lf 138548666662936)) (node (lf 319523) (lf 15906611405) (lf 942139) (lf 117659958689846))) (node (node (node (lf 13624254603) (lf 133057014022256) (lf 13624254603) (lf 13624254603)) (lf 16174686383) (lf 53332287332377) (lf 3350935)) (node (lf 117108525703317) (lf 136352328261814) (lf 1612345848116068390) (lf 3252619)) (node (lf 33537051025429) (lf 47834057990151) (lf 1085497268139327664) (lf 136349911810076)) (node (lf 127005875364007) (lf 62128917192781) (lf 139104060407996) (lf 12483117114))) (node (node (lf 25840603766799) (lf 133053390676114) (lf 1117012018828214424) (lf 3342663)) (node (lf 100615582834835) (lf 103366643761306) (lf 1908841) (lf 95667175669776)) (node (lf 8117414157133615890572) (lf 7047159881) (lf 2007157) (lf 16643981342)) (node (lf 1400875) (lf 14430150867) (lf 3547567) (lf 639043)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 26941189316623) (lf 16443449557) (lf 3178789)) (node (lf 114908697059465) (lf 101167352135846) (lf 12839492372788570325020) (lf 3440993)) (node (lf 119307817394325) (lf 16980091037) (lf 7181459499) (lf 102264782405656)) (node (lf 53330676293661) (lf 6241755211) (lf 1693419987324829752) (lf 11677728814))) (node (node (node (lf 110511187370119) (lf 16241279077) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 999917878962176150) (lf 3277107)) (node (lf 10403094675) (lf 66524816023605) (lf 1859683) (lf 3342701)) (node (lf 32437673615379) (lf 680003) (lf 62129454063665) (lf 100066027552796)) (node (lf 434217) (lf 1504246261309063238) (lf 8389566525) (lf 12214681654))) (node (node (node (lf 11476885643) (lf 138554706460786) (lf 11476885643) (lf 11476885643)) (lf 12953460881) (lf 103972048106303450790821912) (lf 3473729)) (node (lf 17044108140563) (lf 4094124083) (lf 128108608643239) (lf 3473785)) (node (lf 51131384569877) (lf 118210990497927) (lf 7852679219) (lf 12214255646)) (node (lf 126455515504774) (lf 62128917192721) (lf 3162371) (lf 138550948364346))) (node (node (lf 43432789794827) (lf 4094107701) (lf 14832787611) (lf 3457359)) (node (lf 118209782161559) (lf 35738222026805) (lf 66528037642281) (lf 9664225296)) (node (lf 1288047087694561294) (lf 14564270279) (lf 68727597867061) (lf 12482723875)) (node (lf 12550791339) (lf 14430134419) (lf 3326217) (lf 868419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7a431c3fd0875 0x14a2432c7050492 0x93c3cb45298996 0x91c37e48678492) (w 0xefa433c8670dee 0xd04269486987a2 0x6f426a486b8676 0xe141a7486d836e)) (q (w 0x21c603b822490df 0x184a356c6ed0d59 0x21d632c88738dda 0x1b7431a487782f6) (w 0x20b427c883490f3 0x21f6376865890f7 0x2164418845d0e61 0x166c2f986de90ff))) (q (q (w 0x17dc33148818d62 0xca42fa86608cc7 0x4dc17a48838c36 0x221e36e86da910b) (w 0x222e2cd88898cba 0xe1423b488d8652 0x16742fb86e2911f 0x119c1a748918c3a)) (q (w 0x225637686329127 0x1a7a44bc8730db1 0x12ec44cc6db0dba 0x12ea44ec59d1137) (w 0x13e42cc489f832e 0x228e439869c9143 0x1bb436c48a582fe 0x17c436d859c914f)))) (q (q (q (w 0x22a6376869c8db7 0x1bca455c6ad0db1 0x1ac2456c77307be 0x21f431946b18be6) (w 0x229e453864490fb 0x21ba440c88109a9 0x1bb436148af8756 0x22ce1dd834e9163)) (q (w 0x187245ac8990b39 0x22de0be861d8bee 0xbda301c6a50c05 0x89409b88b983ee) (w 0x17e4309863302fa 0x22ee13682a08c27 0x22f607d81d50549 0xca245fc26d05e5))) (q (q (w 0x1b2430c48c1848e 0x3f422048c38c6e 0x231e02c848c918b 0x1c12464c1f90449) (w 0x1522465c1970326 0x1b0c19484bb0b2e 0x322cbc6590d3a 0xad414748cd84e2)) (q (w 0xdf41c28440919f 0x234e461817c91a3 0xbf444248d58452 0x1864192817d110b) (w 0x18dc2fc85f30cb2 0x38c0bf46338c66 0x8342e948d78322 0x75c27748d98412))))) (q (q (q (q (w 0x237623485ac91b7 0x5fa46fc5850ae1 0x238e19388e190ea 0x23963fa830f0fbd) (w 0x239418e83170f91 0x239e18b82f491cb 0x1984474c6a50d45 0x19fa476c4b911d7)) (q (w 0x1a9434048ef8d92 0x191a478c6390d03 0x228c25c45f18be2 0x51c0a5800c91e7) (w 0x194e375865291eb 0xcd447bc20f0671 0xd1c2f7867091f3 0x84c19b48fb8c4e))) (q (q (w 0x224a47ec31b0bae 0x23ac193446388c6 0x18de2f986369127 0x191247fc65f044e) (w 0x229c14949018dda 0x2416444859c9207 0x192a483c9010cb1 0x186c14989098bea)) (q (w 0x1a3636e868c9217 0x243e218890d8c2e 0x1b64345c6ed0d15 0x244e2f886169223) (w 0x24562a485f70d99 0x245e30d89090529 0x8e22fbc5f70c75 0x94c19b49198402)))) (q (q (q (w 0x209a48ec31b1237 0x247e3f287b7056a 0xd3a490c1d7054d 0x11343e24923894a) (w 0x1a72492c7b90f6e 0x1bac37449278d16 0x17d62fa861a8dd3 0x1ee43f382b51069)) (q (w 0x193c37386208c37 0x17a431f49298382 0xd1a2f4c62304d2 0x17bc313492b8cce) (w 0x16411e45ef8382 0x24b62c285aa8c4f 0xc34199820705e5 0x24c618882f4925f))) (q (q (w 0x24ce17a805f05e5 0x3249ac8950d39 0xffc21f4937840a 0x24ee2c2856e9273) (w 0xc9a49ec5490e61 0x1bb433d493f91fe 0xf0c4a0c69d0ddb 0x2134283885a9287)) (q (w 0x251e2c285a6928b 0x1a3a4a4c8ef0c31 0x21e4323494b8d62 0x21e613083368c8f) (w 0x243c0bf494d8636 0x254636e867c929f 0x254e0eb853709e5 0x1d824aac1d70479)))))) (q (q (q (q (q (w 0x16bc2d9877504da 0xc043ac49578ef2 0xc043a749598606 0xc043ed495b8faa) (w 0x13e426b495d8eaa 0x2586441817e92bf 0xbda164c9290591 0x189e2ed82050c4e)) (q (w 0x5fa494c4a702dd 0x14424b1c2271186 0x25962a98551070e 0x1f543b7813d0e9d) (w 0x3dc13582a092cf 0xe141c4855492d3 0x25b62f986c692d7 0x25be3ce844d0f55))) (q (q (w 0x10f24b8c2450651 0xfdc1a7497388c6 0x7dc13382f292eb 0x12f644c84bc92ef) (w 0xc924bcc1ff0471 0x191c114497b8cb2 0x25f637285de8c8f 0x25fe0e080050c3e)) (q (w 0x11742ce41fb83f6 0x260e17e82f49303 0x261642982b50fd9 0x261e112887d064d) (w 0x177e2f085df0009 0x17862fc86450521 0x17e614988a70b3d 0x19644c4c2fd0649)))) (q (q (q (w 0xad439a498b85ea 0x7e43d5498d8566 0xad43cb498f8fba 0xbf445c49918f26) (w 0x264e15d859c9173 0x12f44c0c2bb1301 0x72c26c44bd88ba 0x154c1c383e6932b)) (q (w 0xad419449978aa2 0x19ee458867a9333 0x17ce36385f30cbd 0xbf42ea46c78652) (w 0xad43b148b18aee 0x248e25089229337 0x107c2c7499d8912 0x26864838290933f))) (q (q (w 0x15dc2ea49a3864a 0x53c24549a58926 0x8241078238934f 0x26ae2c785d09353) (w 0x175a4d6c41b0809 0x153a4d7c2fd0a46 0x108c2eb49b18a12 0x1a1637286849367)) (q (w 0x15dc2ce49b58cce 0x26e627b859e936f 0x17524c4c98905e9 0x91438649bb8622) (w 0x87412389bd8f4e 0x26f643389bc937f 0x12424e0c2bb0fe5 0x1b7435749c387fa))))) (q (q (q (q (w 0x240e481859a938b 0x271e01880350885 0xd3a4e4c41d069d 0xe6a4e5c41f0716) (w 0x1841cd49cd875e 0x2746229859c939f 0x166a4e9c4f70b59 0x18dc11249d58aee)) (q (w 0x18ee48a863a93af 0xa4248ac1df054d 0x25f433349d98be2 0x2052333c347000a) (w 0x14dc261497d8ae2 0x27762e6859293b7 0x277e034831902d9 0x15ba4f0c2d90669))) (q (q (w 0x9b415349e3897e 0x279e13682fa93cb 0x7024f4c30d05ed 0xbf42eb48fb91f6) (w 0x27b60e5881e93d7 0x12ea449c893096d 0x1a9436549ef87be 0x27c61fe843e8d97)) (q (w 0x15b2462c4631189 0xfec24589f38846 0x27de22784b693eb 0x27e6221837f087d) (w 0xa444fdc9070651 0x1e4c03b86f893fb 0x17a62f481c093ff 0x10ba2afc27d0abe)))) (q (q (q (w 0x1742500c17b121a 0x12da501c5d5042e 0x124c0bd8a059146 0x122a503c489026e) (w 0x5ea504c491075a 0x9b42ba4a0b81ca 0xe1c1be84f2941b 0x122c4e78488941f)) (q (w 0xa44489817e939f 0x284e18483249423 0xc9250ac5690b1d 0x141c2aa4905920a) (w 0x12ea50cc5db142f 0x28762188a1b924e 0x155250fc1a90669 0x167c11f8a2189ee))) (q (q (w 0xe6a511c2c50652 0x228c25d4a2580c6 0xf4c514c17d144f 0x4f40bd4a2b80f2) (w 0x117444d859e945b 0x113c487489b89f2 0x1a8a517ca0b01ca 0x9b42b746a38d96)) (q (w 0x28c64a083be8d97 0x24243484a338976 0x244c14849098522 0x5ea51bc17b146b) (w 0xf442a04a39944e 0x243e487817a9477 0x3cc3ae4a3d81e6 0x29061e684ba947f))))))) (q (q (q (q (q (q (w 0x2412521c18b0e79 0xc3c50f4a458552 0x19c63388346948f 0x290c0bd4a498792) (w 0x287a525c137029a 0x22a43224a4d863a 0x22a614884b70c8b 0x1a42527c3c70971)) (q (w 0xd9c21d46918d4a 0x294e451817a94a3 0x295635386631425 0x193252bc1ad0671) (w 0x25bc3cf464d8cca 0x10ec019843e94b3 0x297651f829094b7 0x297e2a086a30969))) (q (q (w 0x5f2528ca5b14a1 0xf442a34a619146 0x299622284b694c7 0xa7c150803103bd) (w 0x29a6079817a94cf 0x60c0c5816f0e79 0x19bc34d86d294d7 0x134a536c3470b06)) (q (w 0x1a342174a6f89f2 0x31c1504a718d3e 0x19ae335834694e7 0x13b4277803506c9) (w 0x29de28385a694eb 0x174253cc6610649 0x62c3ae4a7b8b0a 0x29fe4918a7a94fb)))) (q (q (q (w 0x15b2337c66f068d 0x22642cc4a818b26 0x13640f485049507 0x3e438d41e989a6) (w 0x1416222845d087e 0xf04542c9410971 0x5f2544c079150f 0x19fe33f86c90c32)) (q (w 0xd1a545c0790786 0x12ea4dac3f5136a 0x10742444a8d9286 0x2a460a88490951f) (w 0x1e5a549c0e50eb9 0x64450e4a958636 0x3cc1484a9781ca 0x2a6e25085d09533))) (q (q (w 0x1e9a52aca55096d 0xc9254ec7a314de 0x1aba54fc59f1112 0x1e9c54e886912a2) (w 0x254618782f48d5f 0x2a7611f84f70aa1 0x32550c35510d1 0x141c2a74aa3818a)) (q (w 0x2a9e03c817c954b 0xa7a554c2b30651 0x16aa555c2a10062 0x30406d4aad859e) (w 0x270e25889c2955f 0x27724dec3211379 0x132428049dd8846 0x160e26685828a03))))) (q (q (q (q (w 0xe5a1adc33b06b5 0x6e40fe4397867a 0x140e264850283fb 0x9a22c0c4cd0b01) (w 0x6dc0e742698376 0x149e2658526839f 0x74a1fac33f07e9 0x6dc0e841d3836e)) (q (w 0xd6619d835883a3 0x157a0dec1bd0981 0x6e40fd44c1899a 0x157e2f5800483f7) (w 0x122f5c5ed0009 0x179400245e38bc6 0x162f380048bcb 0x7022f3c61f0381))) (q (q (w 0x188c0e045ed8c42 0x70631281c08c3f 0xd1a310c669068d 0x1bac30843478cda) (w 0x181e36e86068c23 0x1822300c6c90c01 0x199430546098d4a 0x188e37286a88c17)) (q (w 0x18a2312c6e50ce5 0x1b9431846298dca 0x199637386ce8c63 0x17b22f1c6e70bc5) (w 0x1b9c31045ed8dce 0x179636b85e48c43 0x12334c6d70cd5 0x1b0430f40058d82)))) (q (q (q (w 0xd1e36083468c3f 0x157a335c69b0d31 0x1a6c337455f8d36 0x17fe32b85fe8cdb) (w 0x18ba307c6570c1d 0x195c321462f8cae 0x194632b86508c87 0x6f22f5c6570bd5)) (q (w 0x28520dec4c70682 0x6ec26046578836 0x19be0ca8a2a8983 0x134a339c191145d) (w 0x112433646999296 0xa64139469b88a2 0x1aa6191859a8d4b 0x154a360c3010649))) (q (q (w 0x31c48a46c9876e 0x82417a46cf8012 0x32c36ec2fb0daf 0x19062af86408dcb) (w 0x167a34dc69b0381 0xa42373c617110e 0x10644f946eb8c9a 0x15bc20d8574922b)) (q (w 0x285633f83c493e7 0x1752515c5330bb9 0x3ac2f54a2f842e 0x29da558c17f01e2) (w 0xc6419b4ab38b0e 0x2ade4b68546956b 0x167a55cc5930ae1 0x13dc444c3291112)))))) (q (q (q (q (q (w 0x2aee2a9854f047e 0x2af627b81c309e5 0xf5433fc67f0781 0x99c4f14abf80f2) (w 0x2b0626f829e93c7 0xa7c561c1db0019 0x175a562c26d02a2 0x14cc2a74ac78622)) (q (w 0x9b436b89e69593 0x2b2e0728a008daf 0xc92566c3630885 0x19ec1df4acf8cc6) (w 0x106c2ea4ad18a82 0x2b5618b85d495a7 0x3256bc0e7085d 0x22c42ce4ad9805a))) (q (q (w 0x2b7636c8adb864a 0x2b7e349868b0cc6 0x149e293866d0d79 0x1af62f686b70a01) (w 0x32570c0c30019 0x122424580c300c2 0x288a571c43f14b6 0x185c43988870cb2)) (q (w 0x2b9e07e800c95cb 0x984574c30d066d 0x2bb61548a1295d7 0x5ea577c2130a9d) (w 0x162c5014af1826e 0x2bd609b848c95e7 0x162c2e84af78722 0x2bee09b8a6895f3)))) (q (q (q (w 0x2bf619485f30a91 0x287a367c0cd0d9d 0xbc2214aff859a 0xc7416683349603) (w 0x65c0c887970e36 0x2c160cf88929607 0xd3a583c1f30a01 0x17aa255c4ab095a)) (q (w 0x7ac2cd4b098176 0xcda585c4ff0a92 0x14242764b0d863a 0xcda587c35d0a66) (w 0x1cf418e8b1184ca 0x6840cc87970dee 0x1cf2589c1830346 0x2c0e0c1818b1606))) (q (q (w 0x2c562a983870aa1 0xf1258bc2650aa9 0x2c661ab84310032 0x2c6e2cf82830b05) (w 0x2c762c483f90ad9 0x1c6a58dcb1b0b31 0xe7c1df4a939526 0x176c4e7439f8742)) (q (w 0x2c860e784d8963f 0xefc02880190bd5 0x2dc1fa40198786 0x1a22591c42d0862) (w 0x10c405b83f50032 0x227c3ae40b7885a 0x2c9e0cf8a94964b 0x2c1e2cc8b070b39))))) (q (q (q (q (w 0x2c92594c6210d6e 0x1a5c24f4b2591d2 0x3f422146698cd2 0x99419c469786c6) (w 0xefc028839684cb 0xec405140518786 0x2b360818acc9657 0x2b8e25883fd15c5)) (q (w 0x29f62548a7d0e79 0x12da596c5ef0d75 0x2cc61928b2f91d6 0x27c2599c4b10bb9) (w 0x76c1534b3581fe 0x14400c8678966f 0x1ea42da87a480a3 0x2cee31681d09673))) (q (q (w 0x2cf627a838109dd 0xebc59fc3150bad 0x18740bd4b418736 0x27943718b4381ba) (w 0x3415481db0b3a 0x123c09b814f158a 0x2c0c2b885771682 0x1752562c75d04da)) (q (w 0x2ca42bb857105da 0x12dc1e683c90812 0x221c34e8a011472 0x1cf430b88730316) (w 0x123c09b814d1496 0x2b143c980f31682 0x1eb426787990f42 0x1e942dc87950b62)))) (q (q (q (w 0x1e744b78b390eba 0xbda581c53b0f56 0x2d160318b29862a 0x1eb45818151091e) (w 0x1e942dc87950b62 0x5345218a389607 0x3cc5a0848f026e 0x16c43d68ac50f26)) (q (w 0x1d743d285b90f2a 0x1eac3ce896f1672 0x290e58187a707a2 0x1e5c4c88a6b1209) (w 0xbf418b831101b6 0xbdc2bb858904da 0x18c02b8a0305f6 0x290c0058151091e))) (q (q (w 0x2ce44b787ab0eba 0x16e43ca85b10f5a 0x9b459b4a438f4a 0x280406e80f30f26) (w 0x53439e875d0316 0x345a0848d026e 0x16e43ca85b10f5a 0x29ae20183ed0f4a)) (q (w 0x1e5c4c8819715bd 0x2b1618882f69323 0x1d74079842f1322 0x123403189e70f26) (w 0x1e743d58a6b02a2 0x1e542d887ad12de 0x290c1f687a50b72 0xc5417a4a6b9672)))))))) (q (q (q (q (q (q (q (w 0xbd259bc26d1607 0xc445a3c5d50ad2 0x1e4c079842f1322 0x29ac242875d166e) (w 0x1e743d58a4307da 0x16c43d68b3912de 0x290e3d285b90f2a 0xaa4535c8b50969)) (q (w 0x1e9c2bb829f07a2 0x2834515857109ce 0x29a25a4c5dd04da 0x4dc3ae818b140a) (w 0x74413482949697 0x2c1c2ce8b0b055e 0x18fc31683f50816 0x142af86890d76))) (q (q (w 0x10c409c83bd0bd6 0x5ec0bf842f1632 0x1bb4345896d110e 0x1a8434f861d0c9a) (w 0x3cc25b86a70d3a 0xe6c023875d0316 0x1e4c5a584910722 0x1eac3bd87991692)) (q (w 0x133c2ac896f0f3a 0x124c2dc87951672 0x1cf44918369094a 0x16c43d68a430952) (w 0x173417a4b0b8f4a 0x157c59d4b198ae2 0x4ec09c82b9010a 0x29a4148817f052a)))) (q (q (q (w 0x99c136879301e6 0x1a9c30e864d1632 0x11ec3ae818b096e 0x1eac3bd87991616) (w 0x2ce4267896f0f3a 0x1cf424985b90f2a 0x16c43d68a430952 0xaa453c4b0b8f4a)) (q (w 0x67c1e8829f164a 0x15bc3cb87a709ce 0x173418885dd1456 0x1cf413682f505fa) (w 0x29c425b4a798952 0x1a2c51f842e94e3 0x1e9c1e884b50d3a 0x11fc53c8a2b0f26))) (q (q (w 0x124c58583ed08f2 0x16e43d687951486 0x25bc3ce87a50b62 0x16e43d24a3f9672) (w 0x283253cc7951487 0x2c9653c8b0b8986 0x1e9259dcb39147e 0xbda5a6c7ad0b62)) (q (w 0xc442eb8b4f841a 0x18745258b4d1322 0x1e4c07984310d26 0x1eac53c875d1676) (w 0x28fc3d1835512de 0x53417a4a798f3a 0x2c161808b049677 0x18c17b85cd0ad9))))) (q (q (q (q (w 0x2d2c24884c30736 0x12a439e8a430f2a 0x2c943c98b4d094a 0x2ce451f8a790926) (w 0x10c2592c79d12de 0x9b4345879301e6 0x1e5425b8b190d3a 0x12a439e8a430316)) (q (w 0x2c9423d875d169a 0x2ce44b78a790926 0x1e7451f87a306aa 0x12345a28b4094f3) (w 0xf3403f8666964b 0x12ec0be839f092e 0x292c0c580eb096e 0x3439e875d001e))) (q (q (w 0x2c9409b8151029a 0x1e843d285b90f2a 0x1874201877b0f32 0x1a7c34788ef0d26) (w 0xd541f6842d0d1a 0x2cdc4c8439f8f46 0x16e43ca8b470622 0xe7c242875d0f4a)) (q (w 0x10b459c87ab169a 0xd544b78a7907da 0xe7e3ce8a3f0f46 0x124c25b8a7d1699) (w 0x10b4346869f073e 0x1e8c1aa8a7907da 0xe7e4b7879d147e 0x25be17a85670ba5)))) (q (q (q (w 0x11024c8c0dd0885 0x9d417d4a3f86c6 0x29e61af84409497 0x130c2ba82ed0bad) (w 0x11dc07e844306c6 0xd241a683af0f5a 0x343d289cf0b62 0x1845218795029e)) (q (w 0xff4571848b0912 0x29f61cf84b11672 0x1b5429483451635 0x7ac14185ef0d7e) (w 0x221c2a488a10b3e 0x297c350869f12da 0x5ea294c4f9096a 0xaec14846bf91e6))) (q (q (w 0x2c96133826d0f26 0x15d42e48ac90985 0x1a9c3268b250ae2 0x37438d8b13096e) (w 0x110c23383850712 0xbda564c4930876 0x17340a889c300c6 0x130c2ba856d119a)) (q (w 0x2c4e1fe835f06ba 0x2c4c21d84451591 0x12c43d58b4d1246 0x2d243c94ac987fa) (w 0x15dc45084bd0f46 0x19344438b250ae2 0x1c6c353869f0332 0x111423380dd096a)))))) (q (q (q (q (q (w 0xf44249843b0886 0x145c28a86ae897b 0x1dec3d0852914be 0x1e9c3d184f907a2) (w 0x2b4428a87a48a53 0x5444e183910d5e 0x13e42948505001a 0xd441af835d0f46)) (q (w 0x248c254873d097a 0x1e9c1e88b4d0b76 0x2ce42ac83fd1592 0x29f42498a430f2a) (w 0xe7e1cf87ab0962 0x101225ec14905ed 0x10b2282c48d0196 0x334372452987da))) (q (q (w 0x1232372c4050d5f 0x2c0658a438736 0xa7a53ec9cf080a 0x22c41924ac984da) (w 0x2b4651282fa9163 0xd3a1cfc39f0f3d 0xcca589c4a70946 0xd40ee4b25859e)) (q (w 0x2d1629585d09683 0x2d062778b4109d9 0xd3a5a4c277054d 0x11841a74b4b8a1a) (w 0x40c51f446188ca 0x13b41bf8a74947f 0x11b4235834e96a3 0x2d56169833896a7)))) (q (q (q (w 0x21be20e83b310dd 0x16b2282c5050911 0xc0c1924b5785a6 0x2d6e0a3848a96b3) (w 0x7a633686b903d1 0x2d7617b80c904e9 0x9ac1534b5f85e6 0x2d8e1e38a1896c3)) (q (w 0x154a5b2c31f0bad 0xe0421d4b67878e 0x2dae201857496d3 0x2db629782630aad) (w 0x1cf25b7c6a30971 0x2b3a593c31f164e 0x141c2614b7185fa 0x2dd651584c296e7))) (q (q (w 0x12225bbc0e302f5 0x29ea5bcc3b7075e 0x148c52f4b7b894a 0x248c3d38a7b07a2) (w 0x111427b83890a0e 0x2dfe1e88a3896fb 0xff42588b7908c1 0x2bd62498af49703)) (q (w 0x248a5c1c26d05e9 0x2b8c1fe84b116d2 0x2a4e2368a9295c7 0x2da62308b8116f5) (w 0x99c1368a5d0f25 0x14c453d4a5d8552 0x10bc5498923069e 0x29742b883ed082e))))) (q (q (q (q (w 0x1a9c34e864d0d16 0x2da43ce8585088a 0x14cc296854e9527 0x12d41e383d10f4e) (w 0x16a42dc87951526 0x1614222879f16fa 0x1e941cf8b39169a 0x28be5178a7a9527)) (q (w 0x16145498b7b8926 0x2a4e1cf8b39169a 0x29ec29588690f4d 0x134c491834f0a3a) (w 0x29742d484f70712 0x23bc35885b90f2a 0x10b4349868f0c9a 0x15b42b783ed082e))) (q (q (w 0x2a4c3d184c306aa 0x16143d28b690f3a 0xe7c59c8445169a 0x1ac05047958f3e) (w 0x2c9c1928a9494bb 0x148c33185d305fa 0xaa425a8a5f0d4e 0x2c9c476832494bf)) (q (w 0x2dba549c2a905fa 0x148c39e8541033e 0x2a4c2ea85d30952 0x113c38d82d30f2e) (w 0xf44571879d14be 0x169c27b85ab0f3e 0x2d3459c87950b0a 0x14b42e9473d873e)))) (q (q (q (w 0xd3c2958a7a94bf 0x15b4549c3fb1246 0x1e9c283850d0986 0x2d342c285a70e7a) (w 0x2dec1cf8b390f2a 0xe7c59c8b4d0b0a 0x1cf61868332873f 0x77a3cac0070209)) (q (w 0x113c56b4a958a0e 0x2b8e579834e95af 0x2bce4918af9069d 0x2ac60be813b1561) (w 0x5fa57cc6a30a8d 0x195c2ec4b2781ba 0x226644c84b68bb3 0x5f259cc24d0bdd))) (q (q (w 0x3cc0bf4b4d826e 0x2dee0d5833496df 0x16025bec2cf0669 0x27225c0c66d0da6) (w 0x3242454b85875a 0x2e2612f8336970f 0x2e2e2008101087d 0xfe45c6c5870ad9)) (q (w 0x100c0a78490971f 0xd241a6846e9723 0x2e4e13882fa88df 0x17542b982ed0915) (w 0x1b4a2b9c58907f6 0x1a8c25d46d38cda 0x113425d4b958a82 0x2d6e2018b5a972f))))))) (q (q (q (q (q (q (w 0x26aa541ca830975 0x15225ccc34d0a56 0xf7c4f78b9b8d46 0x2e7e2bc8904973b) (w 0x1e6a5d0c0e502fd 0x21bc2d3439f873e 0x38c5084ba38ba2 0x2e9e0668404974b)) (q (w 0x14ac2e885a10a9d 0x2eae10985d29753 0x16a45d6c41f0b21 0xf7c57c89ee975f) (w 0x2ec65cd84ba95f3 0x325d9c4bf09a9 0xbda5dac031018e 0x65c3af4bb7840a))) (q (q (w 0x2eee0fb82249773 0x224a52ac49d14a9 0x1f125dec309093a 0x1a9c25c4bbf858a) (w 0x2f0e02f800c9783 0x1eba5e2c8e913dd 0x21c3da4bc78b66 0x11741628b309793)) (q (w 0x21f643e82249663 0x17aa5e5c5b10f7d 0x179a5e6c13f0282 0x9040e04bcf8482) (w 0x2f4e0a682f697a3 0x105e20f84170ad9 0x227a5eac08b0475 0x81c11e4bd7924e)))) (q (q (q (w 0x32c2444bd98476 0x3944a74bdb891a 0x2f7624984b6929f 0x11d25efc9410781) (w 0x2c6a239c4730696 0x97c55a44758da6 0x2c6e13882f48da7 0x222612384f91111)) (q (w 0x22ae2cf88ab09ad 0x2daa5f0c3d10f69 0xbca5f1c00d119a 0x154a5f2c2f70192) (w 0x9b44194be7841e 0x2fa62d985af0fa2 0x122a5f5c19d0e71 0x70c1134bed9246))) (q (q (w 0x17e25f8c5f717df 0x13b427a84f70386 0x2fd612b896497e7 0xf9a31dc63b044d) (w 0xa7417d4bf78756 0x2fee139857497f3 0x110c21f837f06cd 0x2ffe1fe857497fb)) (q (w 0x8e2600c3fd17f5 0x75c1524c038a6a 0x301e0ee84f4980b 0x2d22604c35d069d) (w 0x71c4bf4c0b83be 0x91c55441cd839a 0x3036130873c9553 0x303e1c483810881))))) (q (q (q (q (w 0x304632c8901051d 0x13d2609c5cd0b21 0x123260ac02d005e 0x305e54884050832) (w 0x2fb260cc1cb1059 0x2fb260dc34f07f6 0x2b4e1a584a115a6 0x155260ec3c71441)) (q (w 0x14342a74aef95de 0x30861ea8a8a983f 0x308e03d80870de5 0x308c3b380770e01) (w 0x30961aa83c29847 0x143a613c3d50a91 0xf445ca4c298712 0x306660c87b8972b))) (q (q (w 0xf445efcbdf0975 0x30b6079842e9857 0x1f9c3b181950df9 0x30c60438768985f) (w 0x1f343b3813d0e8d 0x1dcc09e87529867 0x16cc41b4c358fb2 0x12da61cc7d1186f)) (q (w 0x3cc5084c3b893a 0x30fe1fe856c987b 0x1d8a620c3d10781 0x134a621c7e3010e) (w 0x2b1a2b0c42d0ac2 0x782622c5230926 0x311e11c82350a6e 0x2b62624c531139d)))) (q (q (q (w 0x2b6611c823700b2 0x7fc625c2f717ca 0x313e0a78ad8989b 0x163a628c4b10ed1) (w 0x314e2eb85d30846 0x31560ea80fb054d 0x315e2b789f30b25 0x167262cc535046d)) (q (w 0xd543f24c5b9132 0xd4427a4c5d8fd6 0x318613a82f298bf 0x163a631c31516bd) (w 0x8342eb49b39366 0x319e46c842318cb 0x31a632b847f1405 0x14b45fac53517e9))) (q (q (w 0x7fc4d482f698d7 0x16364d9858c98db 0x26ce1e983df1025 0x226a288cc0f0a21) (w 0x14cc4b54c6f87be 0x31be0d08c6e98e3 0x2ff2639c6ed0781 0x28241cd4bfd8a6e)) (q (w 0xf4c25d4c758922 0x1c4c2bc870e98ef 0x31ee1068ac698f3 0x130a63ec05b05ed) (w 0x16142e94c7f8a66 0x320e1aa87b49903 0x53c24880cd05e9 0x10fc52d8104990b)))))) (q (q (q (q (q (w 0x30540ec823a990f 0x22c044800c9913 0xac018823a9917 0xa7c55185db191b) (w 0x248c2eb4c8f854a 0x324e2d887709923 0x32562d48c290b55 0x107c1a5850f0b59)) (q (w 0xe264bcc950b22 0xfaa64cc379002a 0x22721f4c3e90692 0x16d43b843eb889a) (w 0x83410982369937 0xf4425c4c9d8bb6 0x328627c8542993f 0x1040964ca3848e))) (q (q (w 0xc5c5e94ca5835a 0x32a61888332994f 0x25b419389af0a8d 0x12ec35386a10cc6) (w 0x32ae2858922935f 0xf0c1bc80170071 0x32b61e9809d0976 0x15424d8c5331361)) (q (w 0x1da2657c5070a66 0x16d41aa877510c6 0x12e434e86ed0786 0x1d743b8876f1846) (w 0x2c542ed85350a66 0x1bcc39c819d0ece 0x14843b84cb18ed6 0x17dc37682250782)))) (q (q (q (w 0x308c25c86a70d3a 0x32c411f82570eba 0x124c2548739033a 0xe141e3852d0bae) (w 0x1bcc3b3876b06fa 0x7e44c34cb187c6 0x1d743b88c23048a 0x2c543b1819d0a6a)) (q (w 0x83c18d87610e72 0x32c417e8315063e 0xf8c379876b0a5a 0x32c625481ae833b) (w 0x1d84659c5b90ee1 0x6746488315196b 0x1840a9419d8a5a 0x32e62868922996f))) (q (q (w 0x1dd265dc5b50ee9 0x16dc3ba4c9b9936 0x32fe49185d4997b 0xd3a660c3e31245) (w 0x5342454cc387c6 0x23c64788226998b 0x1d82663c5b30ef1 0x124c2eb4cc98b66)) (q (w 0x6760ce85529997 0x1cf2663ccc70ec1 0x114c38f4ccd859e 0xe1c2894ccf8fba) (w 0x334e16785ac99a3 0x335622684530e51 0x335439a844f1069 0x206c22e872699ab))))) (q (q (q (q (w 0x336622e871699af 0xe1c287854d1805 0x335466b88269807 0x1c94227880899ab) (w 0x336e1c680a499af 0x337621d838114a1 0x337e417844f0e5d 0x3386399844f1065)) (q (w 0x94c671c31b0665 0x16e02d823699cb 0xa9414f80c504ed 0x16e02d823a84ef) (w 0x16b25bbc18516ed 0x3352673c43b0702 0x2a8a674c4450b5a 0x33ae17a82f7040a))) (q (q (w 0x122a676c5370bb9 0xc3c19a4cef8926 0x6943b54cf185a6 0x1ed20d2c8cb0de6) (w 0x2f843e048cb87a6 0x33ce0ca87b897c3 0x1d7a67ac3d10975 0xd342384cf399e6)) (q (w 0x108c6094cf78692 0x218e25888629827 0x30ba552c5331549 0x79c64c41a5834a) (w 0x32660d48cf0985f 0x2db254dc5891535 0x176c5fe4b6d87c2 0x339e2328ce697fb)))) (q (q (q (w 0x2a5a5c0c4cd1701 0x67c5de4a97889e 0x15ce2508572977b 0x2420e6c1b70399) (w 0x42a047c08f000e 0x2cc2048c1090012 0x1ec1e141098346 0x164a085c35507a6)) (q (w 0xb6439e4b318622 0x20dc0c5875899e3 0x2c060158b0099f3 0x8d24aac53712a9) (w 0xe542ef4cfb8412 0x33fe4e3823499fb 0x1c4a680c2d90665 0x1d1a681c81907a6))) (q (q (w 0x1d9a682c6f107a6 0xd5426b4d0787a6 0x342e2d988289a13 0x343640c83551099) (w 0x1d9a687c02b0549 0x17c56c4d1186aa 0x13bc59e85129a27 0x345e1a889529a2b)) (q (w 0x218268cc3d10ecd 0x8e268dc84d09f2 0x2cb42814d1d80ba 0x1c141ea880a965b) (w 0x211427c88529a3f 0x676296819c9a43 0x412691c41b087d 0xe340224d258186))))))))) (q (q (q (q (q (q (q (q (w 0x34a60b481ae9a4f 0x1f32695c29705e5 0x9846664d2d86aa 0x10de21b84709a5f) (w 0x315a698c0c305e9 0x14b42eb4d3384da 0x34de226876a9a6b 0x1636296858d14bd)) (q (w 0x13c269cc20d05e5 0x1bc10d4d3b89ee 0x34ae69582349a7b 0x164269fc2530e79) (w 0xf5440a4d418836 0x1e43da4d438e1e 0x195630f86549a8b 0x2f4a6a3c4f90b35))) (q (q (w 0xff452d4bd3861e 0x4ec09c85ea9a93 0x35360a6848c9a97 0x10ca6a7c30d0669) (w 0x54417d4d518d22 0x25a445e800c9aa7 0x355e18982f69aab 0xbea6acc08b0479)) (q (w 0xc41504d5b8186 0x110a6aec26d1592 0x11fc2ea4d5f8962 0xdfc4e44d618cae) (w 0x11da6b1c43f0886 0xd8c2794d6586fe 0x4c26b3c4c313b6 0xb46874d6981f6)))) (q (q (q (w 0xe1c1c285ac9a1f 0x16461368590870f 0x314a6b5c1d50479 0x9243794d6d8426) (w 0x35c608082a09adf 0x33ba6b9c1d7053d 0xf1c1e14cef87da 0x2ebe5d78cd29aeb)) (q (w 0x16b205bc355016d 0x2eb42d64a6594ca 0x39c2fc4d778b52 0xd922fcc2bb08a6) (w 0x18c4e14d798962 0x176c6444d7b80be 0xea40f888fa9913 0x26c04e83290972))) (q (q (w 0x111c30086590d3a 0x19bc30c88730896 0x35f603c83d3154e 0x7c41bc844711f5) (w 0xca444f84b90752 0x196434e809b013a 0xde630c88730c02 0xf9a1d4c1ff17c9)) (q (w 0x35fe2a885550a56 0x360640781cb0f69 0x162c1a7852b1921 0x16d425b88329b07) (w 0xc6c13083329b0b 0x36262c285a89b0f 0xbca6c5c3550ce5 0xc442e94d8d8622))))) (q (q (q (q (w 0x36462da87d69b1f 0x38c3934d938b6e 0x33046584d9581e6 0x174c2d18557066e) (w 0xc6c1308d8705a6 0x14b418d85d70a5a 0x1d8407287ce9963 0x3943db4cc18e3e)) (q (w 0x1c126cacd950e3a 0x8920c6c18d0322 0x72c4b14d97926a 0x1f140e5884a9b33) (w 0x28246b1848a9b37 0x218a6cec4b107fa 0x218a6cfc3810712 0x33726d0c37d070a))) (q (q (w 0x2e1448a886309ba 0x28244e18d9f069e 0x13761fe84b10916 0x368e64f80871149) (w 0x1c140d28245064d 0x21c1e24da58fce 0xa4a6d4c3551b4f 0x13c4bf4dab81e6)) (q (w 0x1daa027c2270446 0x1b1c6514dad8312 0x156c26a46c7848e 0x13542bb89e28ab7) (w 0x17c44e2859b119e 0x91c19349e3910e 0xacc0c783249947 0x36c6167829e9b5f)))) (q (q (q (w 0x258a573c0f915cd 0x16bc4194db3810e 0x12c440d4db5906e 0x91403b89609b6f) (w 0x1dac079881a9b73 0x190c36a4dbb8962 0x26fc43387ee8c87 0x26fe12c833690cf)) (q (w 0x36f61798297046d 0xc346dfc203117d 0x370e13685709b83 0x371615989a11551) (w 0x1da26e3c1d71939 0x65c3b44dc980ee 0x19b26e5c7e51036 0xc1c2f74dcd892a))) (q (q (w 0x374659c86d49b9f 0x19c26e9c1510019 0x29026eac499092a 0x12646e64a4188b2) (w 0x375e4fa834e9b9b 0x88c112801b03a5 0x376600f81d08447 0x2022618cc311011)) (q (w 0x51417a4ddb810e 0x377e268881e9bbb 0x88e2f386290445 0xd926f0c0fb025d) (w 0x378e59e84f5182a 0x29ce1378a730ae9 0x379625c813714c1 0x37526f3c1950ed1)))))) (q (q (q (q (q (w 0x12743a44de98bd6 0x37b6043817c9bd7 0x1d226f7c5070b51 0x124c2444df1827a) (w 0x309e1278c269be7 0x2ad26fac1c30529 0x1c411d4df78352 0x37ee29a85dc9bf3)) (q (w 0x37da6fec1c3046d 0x70c11a4df784a6 0x380607785de9bff 0xf8c5a98ab3069d) (w 0x332a50cca1907c2 0x23a42a384b90a46 0x332e32f866112da 0x32042ea83b716a5))) (q (q (w 0x2082701c5850b56 0xf7c40d4e058b72 0x12a410985d69c0f 0x381670287ce9c13) (w 0x248a705c4550ce1 0x383e2e78e0d962a 0x782708c4790ae1 0x2dcc49d41e1805a)) (q (w 0x21cc0be4b739b12 0x21cc172817a9c27 0x185c16f89d89c2b 0x19624ecc2e302f6) (w 0xe943334e179c2a 0x386e2db88249c33 0x28ba70ec6290bcd 0x12945a94a2f8b0a)))) (q (q (q (w 0x5c270fc5850b56 0x16142ea4e2181aa 0x2c542e485a69c47 0x154a712c50d12d6) (w 0x342c3e74a4f949e 0x25ac1db834e9a17 0xa340bf496b8aa6 0xae40e2828e9c4f)) (q (w 0x38060748e009c53 0x1362715c1cb0529 0x10442c14e2d837a 0x14cc50789b09c5f) (w 0x38ce36885829c63 0x2a271ac23f044d 0x1f42af4e37835a 0x3341394e398106))) (q (q (w 0x38f66ca87689c77 0x9ca4b5c41d12d5 0x89271fc56d0806 0x1a5422f4e419186) (w 0x14bc5a5445f8c42 0x330a297c5530aaa 0x14be297869587c2 0x37444a8bef0549)) (q (w 0x2d2e19388e30cb2 0x2a8a5f7c5b11041 0x301414f805b191a 0x16c6474c8d83ae) (w 0x330e25485d6991f 0x280a721cb151921 0x30a46c44e458926 0xe242554c29925a))))) (q (q (q (q (w 0x12ae4968d891c46 0x26c2723c44513a5 0x37409849b187c6 0xbf424985d49c93) (w 0x39360e184d69c97 0x166c2cf840d0b05 0x37266e48702881b 0x393e28483e30aa9)) (q (w 0x150c249852314f5 0x362422284f71126 0x11b42d64e51925a 0x24b2729c2d10a16) (w 0x274c2a44e55888a 0x395e71c8bd093a7 0x17425b5c26f16d5 0x1aa46504e59935a))) (q (q (w 0x37415246a989f2 0x5fc72ec1c31cb7 0x398618c83349cbf 0x398e3f888cf0f85) (w 0x2064122807b0449 0x16c44304e658fea 0xc92734c8531ccf 0x1fd43e38e6b856a)) (q (w 0x39be12288929cdb 0x9a2738c2b50e7d 0x1e45b746418c82 0x39d65e587c69ce7) (w 0x1fb273bc5bd1209 0x9c0984e798b62 0x21cc133898a9cf7 0x262e15a8b6f187a)))) (q (q (q (w 0xbf473ec1ff05ed 0x1d8c15a8e7f864a 0x198c30e8bcb16de 0x13dc3734e818d4e) (w 0x1d9c2aa82b516de 0xf4c4d987e30f6a 0x1c474084bb078e 0x1f1c4c587789d03)) (q (w 0x262e0388e810fea 0x12ec740c3d3102d 0x1ddc5b788730d3a 0x5344c54e838f8a) (w 0x7024c5c0711d06 0xc94742c2ab0562 0x17bc12583789d0f 0x37546e68e87060e))) (q (q (w 0x21cc34e86590972 0x1ddc740830796de 0x21043c787f310c2 0x11342258925100a) (w 0x10a44bc80711316 0x26624c5c1b30306 0x22e41124999848a 0x198c2fb88b9864e)) (q (w 0x1ed41e984bb0d4e 0x1ec43af824500ee 0x2dbc68384ba9d0f 0x1964330887311d2) (w 0x2dbc1e98a269a0f 0x341c4cc87630fc6 0x5347434e899846 0x1dc7414e879d12))))))) (q (q (q (q (q (q (w 0x23ea743ce870eee 0x25841ec82ab0562 0x1dc744c0f3060e 0x1fcc4308777048a) (w 0x249440288410f1e 0x3a1c226844b088e 0x60c214898b073e 0x2c24616498b8366)) (q (w 0x19c4039807514d2 0xf743fb87830ece 0x1324208849907a6 0x167c2ce84b70976) (w 0x21cc345888711d2 0x196432e86611a0e 0x12ea584c2b50652 0xf4c03c8d07914a))) (q (q (w 0x2c243b187e301e6 0x2062584c23f1796 0xad4079896100f2 0x2c243fa87c70ef2) (w 0x1e440b4b09847e 0x2c243bb8e831d0f 0x1ddc7438e889613 0x21043c787f310c2)) (q (w 0x112c2238925100a 0x262c11f8b09089a 0x355a4c5c1830852 0x70c1104b0983fe) (w 0x37417b82a503ee 0x5f40bf82fd026e 0x198c2fb861d064e 0x13dc2de85988443)))) (q (q (q (w 0x75449b8d569d07 0x3a260a68969191e 0xf1c4d98e830aa9 0x1a9c37184b70976) (w 0x3a241cf82450442 0x75449b4e839926 0x308c1cf823b0472 0x39e44b48e8300e2)) (q (w 0x3a2e12282209d07 0x12ec74486a7073e 0x1ddc40b83d300f2 0x323a741ce830fe6) (w 0x5246ab4e8983aa 0x3a36744800d040a 0x1a9c747cd030975 0xe7c03b82450442))) (q (q (w 0x3a0c3fa87791d1a 0x81425e4e8392d2 0x355a6aacd55097b 0x16bc40a4e91840e) (w 0x3a560a68e909d27 0x16bc3f84e839d06 0x10ac2e188e29d2f 0x205c1e984b90786)) (q (w 0x1dc11086830d4e 0x1ddc746839f048a 0xd442794e99889a 0x218474a8e989d37) (w 0x25a4741844d0fe6 0x262e0c181b31316 0x167419285c5096d 0x221c32c869d0b8b))))) (q (q (q (q (w 0x171274cc61710e6 0x240447486590db2 0x15fc13445c58c96 0xbf431f8b9f120a) (w 0x99c05c82f5000a 0xa4409b804d0036 0x3cc5b78a691b56 0xad474c85c50de6)) (q (w 0x1bfc0c182dd0df2 0x113437e87130dea 0x37445d870e9d3b 0x1a9c30e817f0b5e) (w 0x3a7e2d7870e9177 0x1c342a9820d1aad 0x22ec25d83c707a2 0x1bdc0a687011846))) (q (q (w 0x3a5437bc6f31d1a 0x3a364b481830366 0x1c4c388844d1d3a 0x7fc11b498b9316) (w 0x3a7618982f49d2b 0x3a560a68e95052e 0x3a864f2825710ad 0x75411588f505f5)) (q (w 0x27bc2bc8ea1052e 0x198444388e90b3a 0xaa411f83290cba 0x204a115c1831d2a) (w 0x13dc1e383d315de 0x23a42cf89ef0976 0xca432e8661110e 0x60c115839f048a)))) (q (q (q (w 0x1982115c1b30552 0x95c194885b178a 0x15e61548e95047e 0x216c1e38e910aa9) (w 0x27bc25d813709ee 0x221c474817d0b3e 0x196432e866110e6 0xe7c12280770652)) (q (w 0x113411587790af2 0x8ae0d982a90306 0xc4c6ab820b02e9 0x2bbe0d9814d0af3) (w 0x12dc25c844d1d01 0x262c08e8aee978b 0x12dc0ae83249317 0x17d4474865914d2))) (q (q (w 0x1f0a577c64b1202 0x340a78b930b5e 0x23347314b93856a 0xbec17e8267173e) (w 0x53c0064b9f85ee 0x2e4c2e28b9f1cc7 0x8dc04580890386 0x2e4e12a81ff0472)) (q (w 0x2e4a5cfc5b10ea1 0x82417d4b93889a 0x8fc2aa885a9d03 0x167c19484f70a7e) (w 0x21cc1e388870cb2 0x3a560bd8a390c2e 0x2dbc21883bd0975 0x1984439868b11d2)))))) (q (q (q (q (q (w 0xbf473688190cb2 0x99c74a813705ea 0xad40798aef0522 0x2e4c3e387590ef2) (w 0x69c7348b93889a 0x1fd2736c1831316 0x4ec2af4ea19cf2 0x5fc0be80f101d6)) (q (w 0x18743da80871d47 0x90415f86a70382 0x12745de8a55096e 0x1eec3be87b30e7e) (w 0x18340a14ea5889a 0x1f405c85e58bca 0x1d1439d81c90c1b 0x36ac148817f02f6))) (q (q (w 0x3cc74c85c514aa 0x3a962268ea5056a 0x1d7c39c82b514a9 0x1b72753c44d1d4a) (w 0x3aa6148813704ce 0x3aae0798aef1d2a 0x1f1c3ac8779056a 0x3a9e16e844d1d4e)) (q (w 0x2dbc53481391c71 0xaac3538bd10c3a 0x12745de8a55096e 0x3abe04388169d5b) (w 0x16bc2c04eb196de 0x19b436a83a30b8e 0xac41558bd10bde 0xc9c25c8a130b03)))) (q (q (q (w 0x21cc37486590d3a 0x112c2238eb10c2a 0x1ddc24e83091d5a 0x1e3c43087570f8a) (w 0xe7c75388051082 0x69c0c18ea11cda 0x95411c46d59316 0x3ace10280891cdb)) (q (w 0xbc411c4eb5801a 0x5f406e80710542 0x3ad275bc13702f6 0x2bc275ac8bd12d2) (w 0x16bc3aa4af181ba 0x1b7475dc26d1d73 0x5fc46182289d7b 0x70c06e81f71187))) (q (q (w 0x3afe14f82a105f6 0xe7c3a380871d76 0x346ae8eb89d77 0x25a439c8ebb02a2) (w 0x9b44284ebb9d6a 0x2f42761c6dd1d83 0x1e3441f88030abe 0x37407582a104da)) (q (w 0x5f40bd807d0106 0x5446ae800c9d8b 0x4dc76287751d8f 0x18742d785b11d86) (w 0x295425b82bf0d4e 0x25a475d849d177a 0x3aee2268eb5073e 0x2152762c217169d))))) (q (q (q (q (w 0x3b2e42f8ec98b6a 0xf344a14ecd8dae 0x3b324a1c3531482 0x21c40c4ecf9d76) (w 0x346ae8eca9da3 0x25a475d8ecf02a2 0x9b47578ebe9d77 0x16bc42e4eaf873e)) (q (w 0x1ddc75a8eaf1d9f 0x60c0d38ebb10c2 0x21742da88529d5f 0x3aec7578ec71d6b) (w 0x3abe4b481a70306 0x1b72763c26d1d2d 0x187476382a115e2 0x127422684b70d4e))) (q (q (w 0x2bc63f987f50e86 0x60c36a8eaf0ec6 0x3af236ac98b034e 0x16fc2ce4ebd94aa) (w 0x1a7c3318887064a 0x37a2763c2a90d4e 0x12ec3a3807f079a 0x3c40758ec7096e)) (q (w 0x3af409b817b02fa 0x1d3439d873905ae 0xaa452a8e990e8a 0x3aaa6f4cea1089a) (w 0x1d643fa844d0552 0x3af676285529d57 0x25e43d64ec784c6 0x7bc03881c11c72)))) (q (q (q (w 0x5f42cf8305047e 0x187444383250652 0x201c353869f0cc6 0x5f24bcc7911086) (w 0x155403f84f70dce 0x19c442d85eb04c6 0xf1c40c83cd07a2 0x12dc25d84970936)) (q (w 0x3a5407880eb12f2 0x3aac3e38ecd026e 0x1fd43c887590ef2 0x11346f488071086) (w 0x12433346e78552 0x59407880eb074a 0x1b7409b817b02fa 0x12e416b8ecf04da))) (q (q (w 0x111c439861111d2 0x196432d86610896 0x284c24e830914aa 0x1fcc43087570eee) (w 0x1b9c40288410f1e 0x262c0d386d50552 0x1dc4b140498306 0x24047548a688dab)) (q (w 0x3cc509865910e6 0x1d2c3b587b90c36 0x1b724bcc8370fce 0x374a4c5c83717d2) (w 0x37a64b482a101f6 0x20dc74ac5b1105d 0x1a22024c0491d53 0x2ec1fa81430c1e)))))))) (q (q (q (q (q (q (q (w 0x183e46586f88287 0x232e19d833f0865 0x70c10f823b073d 0x1902755c23f00e2) (w 0x149a320c1bb0172 0x171c25c853d0746 0x308c12288e28a4f 0xbdc0ff839f0e16)) (q (w 0x1efc2d880f30626 0x1e4408453d8b62 0x39045b74ed38e16 0xe7c38587bf048a) (w 0xbdc0fb8ed303fe 0x60c2d8853d05fa 0x92c194453d834e 0x14f276bc2b11dab))) (q (q (w 0x29a229ecc93029a 0xc2a76cc0f3146a 0x309c4a2430b8caa 0x12ec22285ad09ee) (w 0x25b4477869d184a 0x1e45b7861910e6 0x1240c188191a06 0x1f1c3bc81a70e26)) (q (w 0x4742bc453d8a7a 0x325a08ec14d0a7a 0xe7c75b8c0504ae 0x5f40bd807701ba) (w 0x15e229ec26d026e 0x47e16885ab023e 0x47c2c880d70af1 0x474024814d1d3a)))) (q (q (q (w 0x47e03b88e2823b 0x16ac0988587155d 0x20ec3c48eac8af3 0x16c43a887bf0ffe) (w 0x38ac4224655888a 0x185c2f885b10f7e 0x37401984f502f6 0x19542d585790ace)) (q (w 0xec1338d59073e 0xe7c12a8c4e9c57 0x38ac01885790caa 0x32413a82f1026e) (w 0x32413a88cd0076 0x6cc0c181511c57 0x292756c049023a 0x127435f4eb78082))) (q (q (w 0x2942d883c70ea2 0x195409880dd0056 0x2b6401d80db073e 0x4dc2b8800d0b0e) (w 0x16c42d788508cab 0x12140a786551db7 0xbcc10a820f02a2 0x213c0798da28cab)) (q (w 0xe7c29788110f7e 0x149a76ec1ff040e 0x3b72265c5c70996 0xd544ca45c78b62) (w 0x3b8624e87509dbf 0x15c42c385b10b8e 0x171e32a84851db6 0x6cc02481831d5a))))) (q (q (q (q (w 0x25142d64655823a 0x3ab625b8c9f088a 0x13d42d080330af1 0x25122bcc56709de) (w 0x16ac2d4844516fe 0xe7c0e5884d0af2 0xbc414a81c31ab2 0x15e601d813704ce)) (q (w 0xf24223835503d1 0x12dc64f8ead079a 0x210c40385950d7e 0xe7c123885a83d3) (w 0xc9c1078ad90a5e 0xe7a5bfc2f305fa 0x15246acc1ff048e 0x12cc26184cf128a))) (q (q (w 0xd544a24ee389ee 0x3b8c51c843107a2 0x2db442d4ee38b5a 0x16845a98a3907a2) (w 0x7a45bf8ee3088a 0x15d42b884bf0b0e 0x1a342f880f30af2 0x18644b68617138a)) (q (w 0x29a4439869d0cb2 0x347658819026e 0x544242814f03d3 0x1240c186550f8e) (w 0x1d4a2bcc11d0366 0xbf429782f31ab2 0xca41928587047e 0x99c32c85711426)))) (q (q (q (w 0x19565348ed910e6 0x12e4075807f1c31 0x23a40bd817d02ca 0x196c33088730c22) (w 0x3c22584470cb2 0x12741848a551426 0x1ecc39f800d0f6a 0x195432dc7bb0efa)) (q (w 0x4dc0a88485029e 0x19645098eb88cab 0x53c32d8a6910e6 0x195609b865502a2) (w 0x72c42d8caf1099 0x7fc106839f048e 0xc9411f82fd05e6 0x17c432c8dab0652))) (q (q (w 0x3b6430b887304ce 0xaa432a87c714d2 0x4dc02481830af2 0x1de22bcc11d0366) (w 0x15e62bc865b9926 0xe7a5bfc2ab0bcd 0x1c40438d5998da 0x186419189d69c33)) (q (w 0x111c5c0852693af 0x12e425b83cd0792 0x1ba432c869d064e 0x2dba293c61510e6) (w 0x3b8e15585271c32 0x112c2238b810995 0x232c19384b7074a 0x1a3432c869d02ca)))))) (q (q (q (q (q (w 0x185c43986110dd2 0x3cc53486bf0c2a 0x15dc26541658612 0x111422584470b56) (w 0x1a744658327096e 0x21cc374868d0cb2 0x20421d2c6150c2e 0x31b41cf84cb810e)) (q (w 0xc241d28b6f00e2 0x2e0607985b1173e 0x3b9603f80850bc9 0x2e7a773c68b1859) (w 0x15e40c18b81093a 0x5fa774c049023a 0x3ba45e54eeb874a 0x19645098b9e9dd3))) (q (q (w 0x99c07982911202 0x3bbe36e8bcb1ddb 0x4740c18ee90552 0x2d4c2d54ee98af2) (w 0x3ba67748c929de3 0x32ba779c49d0e71 0x206277ac217041e 0x2dba77bcc3d1c32)) (q (w 0x3cc0438a1113ae 0x275c0ff87ac93af 0x99c17e82f703ee 0x327c0e582508f5b) (w 0x17c434e82951d5a 0x238c31e861710e6 0x210c70c85ed16de 0xac415580f30f22)))) (q (q (q (w 0x1b7413387ad1346 0x94640c809501e6 0xd4c22583cd1439 0x1eb474289a28c7b) (w 0x1e4442186dd04ce 0x206431e866d01e6 0x201c12884970936 0x1eb607987591086)) (q (w 0xaa436e82671ded 0x1f1c0c181b30f5a 0x12408e85791dd2 0x35a22bccee90ef2) (w 0x1644213800d0076 0x35a616889690b56 0x3a160e180530451 0x3b0415080fb0019))) (q (q (w 0x16c4168896902a2 0x16c42d78ec30b5e 0x3b06131852e9d5b 0xa942d481db0a1e) (w 0x3ec236846b175a 0x9b40a8800d1ad2 0x37a25d6c2d112d2 0x3b340d98bad05a2)) (q (w 0x12408e85791d5a 0x12e44518b6e8093 0x30f208ec3d300f2 0x12475045799c32) (w 0x35746e986d68093 0x37a62f88df4975b 0x3aa208fc245023d 0x188c71640498092))))) (q (q (q (q (w 0x20b45e781cb06aa 0x20c45098a190556 0x8fc12389c50cb2 0x2dbc471861710e6) (w 0xc243c3882b010e 0x185a311c83301e6 0x1c45b747879bd2 0x37bc2b384ee9057)) (q (w 0x37d64a284f29bd3 0x1c42716c44d096d 0x3b0e5e284b7089a 0x34163ab8d05172d) (w 0x12744308d03172d 0x1c32766cec31a0a 0x26ce4d9870107a2 0x141c40783d30e11))) (q (q (w 0x12dc2228b571366 0xa540e58ee10972 0x185c43985f10d3a 0x308c3df80f316de) (w 0x34fc1cf4ee184ce 0x3b8616985b11dc2 0x13cc0e882491289 0x21341a88357195a)) (q (w 0x30941e181c303ca 0x1804477869d052a 0x21cc2ff862f0be2 0x126c33886170c32) (w 0x18f45b78c3d092e 0x340c0798079023a 0x1d643e387131032 0x99c77088071086)))) (q (q (q (w 0x47440c45ff821e 0x24ba08ec7c70e26 0x6b40d481830bfe 0x2dba2ffc65b05a6) (w 0x16c43df81831da6 0x1c4c7398818928b 0x1a9c30e89450f8e 0x17fc32d81831d9a)) (q (w 0x27a22ffc1ad0352 0x14f44a2c73d040e 0x127425c86a70c3a 0x20543aa870f07a6) (w 0x9b4765826d0b5e 0xb340d681a90306 0xb3449780490bfe 0x251229ec0490bfe))) (q (q (w 0x1134739c66f026e 0x16bc42e88150e1e 0x39cc40c4ed384da 0x3b4c3898861089a) (w 0xe7c49b82fa9ce7 0x5fc0bd8c23026e 0x37476686a70c3a 0x39cc15080fb0542)) (q (w 0x6b40d481830a7a 0x1242ff82cd12d2 0xbcc07d8bc28a7b 0xc344ab82a105ea) (w 0x17fc16689690a7a 0x113442c40498092 0x14f625c84b707be 0x3aa25e1c5071bd1))))))) (q (q (q (q (q (q (w 0x2fa441b40498092 0x17d45b787be9bd3 0x91411286390b62 0x7dc0ff839f00ee) (w 0x3b4e2d8870a9ce7 0x60c750811d1ce6 0x5ac0b482f70926 0x2dba08ec0490366)) (q (w 0xad44544e739d56 0x1f1c43080f3089a 0x1c463648a98fea 0x16c45cf83091dd6) (w 0x132c7754eab81e6 0x16c42498b9f0612 0x124c755839f01e6 0x1efc2d887ed08f6))) (q (q (w 0x4740d381830b62 0x9443e34b9f8092 0x124c0c18b9f0fea 0x946024811d08f6) (w 0xb747528b93073d 0x16bc7714b939d42 0xc2407989a30b62 0x21043ab87c5102e)) (q (w 0x3a844548b93100a 0x4740d3847b04a2 0x99c02484930306 0x11ec36e411d8cb6) (w 0x476024811d04a3 0x7fc10685531379 0x12e419483c7047e 0x192c48088e90cb2)))) (q (q (q (w 0x39d413380f30522 0x3a840b5816905ee 0x12424981830366 0x1f8a454c11d0552) (w 0x99c7768c3d1c32 0x1f1a5cfcbcb1727 0x69c23d8b9f1dee 0x1240c182671152)) (q (w 0x124128811d0552 0x108c2c8411d8cb6 0x1dc74587ec9153 0x12dc35386f70b62) (w 0x81c0ff839f1d96 0x60c16885ab088a 0x22a4135826d0926 0x5ac17b81a7023a))) (q (q (w 0x3a0a37bc04902d2 0x12f400648a9889a 0x1a9c7614b9f917a 0x1c4403b82450442) (w 0x3a0c7464e19889a 0x3a2e0d3811d0306 0x3a2c2268e190fe5 0x69c5cf839f0926)) (q (w 0x60c024811d02d6 0x1c4c454886082d7 0x69c08e818302d6 0x22a61368ece82d7) (w 0x8ac25b8c791169 0x124c0c188a9089a 0x4641548049034e 0x9ac37b826d02d6))))) (q (q (q (q (w 0x2182454ce79023a 0x22a43fa87130456 0x69c37b816b0232 0x47208cc11d04d6) (w 0x4741368ecb1d5a 0x60c7578af082d7 0x5ac08c81b3023a 0x1b9c76788608457)) (q (w 0x9b40c1822b0def 0x5ac08c81b3023a 0x47208cc04904a2 0x124128811912ae) (w 0xb3423d89448233 0x3aa402481190bfe 0x161c21085aa8093 0x5d406080d904ea))) (q (q (w 0x39c4d141198416 0xe24238411d8566 0x5ae2d585a9083a 0x39b2115c0490369) (w 0xe1c66d425183fe 0x16c476e8c928bff 0x15e2454c4a30926 0x1de440c87370566)) (q (w 0x46445487f50f8e 0x4660a682f704ce 0x4622bccbc90ebd 0xc4c11580490306) (w 0x8ae0438c3c8233 0x22a638e8c3d0e2d 0x46602482d50231 0x22d64c68bbf0e39)))) (q (q (q (w 0x27064c689c10e41 0x10a46ca80e70e2d 0x2e7e1de8c3c95e3 0x1f8a5dfc777102e) (w 0x19a42e28763173e 0xe845df859f0992 0x12dc25d836b0812 0x1b64218842f1196)) (q (w 0x192c480869111d2 0x2e7e4e08af10522 0x444217868b0c09 0x5fc77280af0176) (w 0xb146ca8e991416 0x1f1c3af87b50f8a 0x1df43d9871d0f62 0x55408c8cd5173e))) (q (q (w 0x1240c182dd0852 0x46602481b104ce 0x1cdc13685af19c1 0x2e7e0248119089e) (w 0x46413685af0e65 0xaf45e84bbf8092 0x170c6e688e3064a 0x21cc32c869d096e)) (q (w 0x2054043863d02fe 0x16bc401878d107e 0x3a5c1cf826d01ca 0x17925e4c26d12ae) (w 0x10c405d804d003a 0x1a2c505817f085e 0x394353869d0c3a 0x2efc5848bc898f3)))))) (q (q (q (q (q (w 0x2e7c08c8183029a 0x2f26128839e977f 0x18740bf8071010e 0x19a41f7842f0d26) (w 0x18f425b84bb0742 0x6d43bc80e518f2 0x210c403818305ba 0x12439b88190f22)) (q (w 0x2efc08c826d10be 0x5fa08cc155173e 0x2e7e07281b5810e 0x46602481190361) (w 0x1f025dfcd4b0ce1 0x17cc2a14c93848e 0x16744d284b699b7 0x1974330888711d2))) (q (q (w 0xb0c15f81c0934b 0x25c2736c8c11c33 0x91433182210552 0x3a2e13e86409cf3) (w 0x198c30e8e730651 0xc5469c4e738bb6 0x15dc2498c5a9a73 0x3a5e2e98e8d8bae)) (q (w 0x329c254831718c9 0xbda755c1b31d4b 0x3ab61068a0308f6 0x24345b74eaf862a) (w 0x3aba767cc2d1d87 0x8345ae4ee18b0a 0x3b8e770831516bb 0x3202772c5db0092)))) (q (q (q (w 0x39cc6d54ee9862a 0x16d435387c30c9a 0x4c41e382a90972 0x3b745a98041014a) (w 0x108c49182070416 0x174c17b8493094a 0x3b762ed83150bae 0x3bae40885b51029)) (q (w 0x30406280931db9 0x9d4004800b029e 0x3aac0c18ee51dd2 0x215a060c5db0092) (w 0x3b964278edd8b6a 0x3042ed8d390091 0x175c23d82f49def 0x3bdc77dc3151df3))) (q (q (w 0x3062ed80490182 0x3bde3f885b50fd9 0x3bf62ed80491dc2 0x30477e8ee91ded) (w 0x20ba060c5db0092 0x3b8477ec8330b6a 0x3b847748efc9dc3 0x30606085db0092)) (q (w 0x3b8612383d1135d 0x3b8e7718ee91935 0x3b8c77dcd391df5 0x3062ed80490182) (w 0x12e25a7c315169d 0x124c0fb8d979b2e 0x261a771c5d705ee 0x390a77fc24500f6))))) (q (q (q (q (w 0xc545a782f7040e 0xc5469a4f018bb6 0x3c06780847b1e07 0x1be2737c2fd1cdd) (w 0x25f2782c711056a 0x16741f685630aee 0x99c34986e3185a 0x2bbc14982911ce6)) (q (w 0x1d1c07982b5089a 0x158e3b387b5102e 0x25f63e28eb10eed 0xf4455bcab70c31) (w 0x2bbe42c897d048e 0x1f0453482b51121 0x39ce2268ee10ee6 0x21cc5348ee10ee5))) (q (q (w 0x113415a83250cb2 0x3c1e77087c09d63 0x15dc2ea82fd1d62 0x113409b847b1ce6) (w 0xf4466588c09ce7 0x8ac3b94eb1848e 0x892115c2b51d62 0xf442cb8f09912a)) (q (w 0x1d7c3e08087048e 0xbd40fb82670456 0x21c5b7422b85ee 0x19644398ee10ee6) (w 0x3b8622682b5064a 0x8ac17e85cf1e0e 0x148c577844d1ce6 0xf1c13185548b9f)))) (q (q (q (w 0x23a42cf84bb09ee 0xc9432e8661110e 0x2bbe22685db056a 0x173a783c5b50f85) (w 0x3a941cf85630a5a 0x238c24989ea9e17 0x21c07982471b46 0x27ae3e2877710b2)) (q (w 0x3b841928493165d 0x26ba597c44d056a 0x91c1e888930926 0x8ac17e8b2f0f82) (w 0x158c4f5844d1ce6 0xa544d88d9a8457 0x3be42eb82671246 0x185c2f883150f8a))) (q (q (w 0x1f143bb897d01e6 0x3a5c17e8aee92fb 0x16624d7c44d056a 0x17dc4438225153a) (w 0xbdc353869f03ee 0x124c23d8577096e 0xc542ed85d70ba6 0x26bc3af808713d7)) (q (w 0x8ac2b1897d089a 0x3a941cf81831e16 0x11d40df8500953b 0x1adc583855d0b06) (w 0xf241a386210da2 0x12dc204835507a2 0x1a7461684310976 0x185c43988870d1a)))))))))) (w 0x3cc5b78943089a 0x1f8c62187f30f62 0x2a743f487e10ec6 0x2a761cf85bb0306))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(12,8296332496021207130562548075782162),(36,76171108290306255799656535),(39,411077715929208769426107760378294489464838),(40,55497418957532510145617503549334413330),(45,1071953480082833547),(71,11678122127),(72,117659959230615),(91,465561775529117575319551556915063255744546),(96,5050872170602126458702038836650071),(132,4464548965583463874585),(133,100949106403997718168330257),(140,5111756546983619623356987679187031),(142,26296534923593984359268377),(143,19647258389713345988182033),(161,34457485285851971472023562),(178,93547067322744540695497999902986719993756970301759514),(181,9187577548526832779416),(198,79167052046361),(206,1139543212849233950),(210,12886081569),(218,10551893420373096783894),(222,194621209395299),(224,1819509228529057826),(230,255045873673483133110011969546),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912192706764806),(240,126456052375695),(244,6957799543822971199369416017227751390889971383183494152888207388407234591),(253,2170465435547780508135207559380998),(254,1342130966965346314),(272,71948258538071699694848073926311141390),(273,50180425894264476946820393908146864162),(277,23112760259409809184782282990378169364583039754272),(296,1071959527396614286),(306,1085473625417711761),(308,11289920815357093109778),(315,1089973376754573478),(356,297135834677153679077911314456),(387,93545240256115678594438766042168089456201226023739406),(389,307039355139028688265290203164),(419,14794739153262386675778),(428,12027736546106405347334),(429,12027736550504451858438),(444,214768032062890090241803503869556212477074084810858510),(451,136903225057464),(459,1486246156249423882),(463,1425454),(466,3200495887801377142246114803043629214499864598),(468,103366643802259),(500,16107839632),(501,36574286124864631130751008),(506,1522279351851835410),(518,931043344219167655751412285492),(523,133605831155925),(539,8228225254555254980759),(559,2434136767347830231678982132613144),(560,136903762043084),(561,119311441690777),(567,136354006221005),(569,136354006220952),(570,511805285337479959051515661745160391819330),(597,9335174031207529119901),(606,846779546028187787),(608,526953045662433298),(613,58277270642703),(622,133606300901530),(640,13282160193960348811304),(641,13282196222757367775272),(642,8929224051753341321418),(648,9150634525731852050582),(659,1759398427981363153936576447091311341595365783907120611360),(660,1540347076943732806),(663,9187564047073665220753),(670,871584749912597875665628561425),(685,13208395741161340067878),(687,14942159955973048975366),(688,886468435529128895567408848966),(689,5030589757975016158255146003341344),(697,9335147000266197999803),(700,100059182391311),(704,19083155613149738475282599925326104287671187353715767102529570),(705,13724936101522781667380),(710,1139547061408899260),(712,9298262511619103187123),(715,1020099166546597742856454406176),(738,770036487831918451533405421600),(739,102444611662075221638757086007321081977320164357542318318058471455),(743,23112760259409975338281756102685521499373527490592),(748,76473708738656327737770163),(751,14351864145614343323654),(752,1860017436120989718),(753,14499438098204019736582),(754,163425615864559321056148537350),(755,1747451634491129890),(756,282280554242613596177530372114),(757,15089733908562725388294),(758,1769969632627982370),(759,1842027226665910306),(760,3449143),(761,3023169),(762,3514655),(763,3547439),(764,4464580488031405129753),(767,616564566909531805778621612172),(768,3481873),(769,3514641),(771,3449113),(772,3514649),(773,3547417),(774,10967307471266657888348481116073746438),(775,819734303528853558),(776,3416349),(777,1022595298862544476828044877838),(781,1116998272918749241),(782,3547423),(783,1805998429646946338),(784,14499591248083033849922),(785,12505353757414158968916231766376130708980004018966234430431261),(786,3187015),(787,8228094636420488282251),(788,3186983),(791,3350823),(792,3186987),(793,750248187656341085507639566350),(795,3481903),(797,34155991687194967395319822),(798,3579060206902842753046),(800,282270278373146871828672757766),(801,3055923),(802,2892087),(803,1400645325454360590),(806,3547447),(808,3350841),(809,3416379),(810,1526543671817708335157922511481810588680532163180443729951),(811,136355885244595),(813,2064414),(817,3547457),(818,3219829),(819,2028448957264014187361744988487686),(820,307039356319737415769300418588),(821,3318109),(822,14942313105852063088706),(823,3579064710499651502097),(824,15052993570294320398402),(825,3579060201952221806617),(829,3023183),(831,24181431311140196295327758),(832,3514703),(834,3187027),(837,3383639),(838,3449175),(840,3514711),(842,132505379938449),(843,8523395679382683197575),(844,1544791853705740358),(845,2454419176951518759556780883509282),(849,3023201),(850,837771247530205330),(852,7627097171416228316220263823319101),(854,3383655),(855,14161502355),(856,3481959),(862,277330306866276256178634031138),(863,29319845686869884500394006),(864,11806208973589243494429),(867,299615645646426766220542205984),(868,8892402621749313249456),(869,1099011914909311159),(871,1035943925054292115),(873,106113610784913),(874,14508844000472858901004305),(875,133603213631642),(877,1896081971361808440),(878,12550815898),(882,1089988771796639931),(883,2810231494671271647079897777500562661321662496),(884,3416445),(885,1950089428668399638),(886,3383631),(891,2810231495336818648194129616516286893794189344),(926,106115422945456),(963,1292624905967648790),(970,819738705199775883),(982,1544941850855478236823438399861644489485310597635699376159),(1045,10552181672741024563231),(1073,133605160050886),(1074,783705507583754289),(1075,8855301942176215605295),(1076,12322934001327489499206),(1077,196819561537603),(1078,196819561537571),(1079,14832836817),(1080,11142049619144025038865),(1081,3383583),(1082,2629919),(1083,1445673074652561430),(1084,132504104698016),(1085,1117019159009239136),(1086,1445681871819456526),(1087,1117024659184681049),(1088,36574286156398625823326246),(1089,1292568830941724704),(1090,102816283074587),(1091,3449209),(1092,299615645461891771489036132384),(1093,1445722008624889912),(1094,36574286156377732283760672),(1095,1117012018828288152),(1096,1292599621294161976),(1097,29319845722916825407553568),(1098,3383599),(1099,3088671),(1100,1697910392007360544),(1101,299615645461932312132019552281),(1102,36574286124865180886564896),(1103,12986944725439260139551),(1104,13872496542763753201752),(1105,2892063),(1106,1589788262728384526),(1107,3088695),(1108,450656116691009473866453155854),(1109,36573843430029008950460454),(1110,1080943081916342302),(1111,119311240405195),(1112,96723400612527874823880736),(1113,71334740879533037279838348),(1114,1116992773347090489),(1115,1950076232918056974),(1116,6491118845475226862268143154495502),(1117,58655978580222543880742335894519939086),(1118,828762948495417479),(1119,1094478076094898346),(1120,11806425149669892284448),(1121,14206428078128464511811598),(1122,8191322754810400415879),(1123,999920077112467595),(1124,11142315338119512449038),(1125,188022327369750),(1126,1094477525801844870),(1127,11437526296992653131814),(1128,999917328803635350),(1129,1364608281359892494),(1130,14206428078128464511844366),(1131,10551974489564368805902),(1132,16980541611),(1133,8781695141208057634991),(1134,1121523864993988761),(1135,1139547611231568050),(1136,1445673074652528654),(1137,19647258394216945615552526),(1138,851266649557827642),(1139,1139513522008596634),(1140,3514721),(1141,2892097),(1142,1445708812874547232),(1143,3481935),(1144,1508732266602610702),(1145,1292586425543950368),(1146,10537361542),(1147,106115557163168),(1148,12953518240),(1149,247613398103517356856889901090),(1150,139102986444960),(1151,1445681871819423758),(1152,3383607),(1153,36574286156372784414244886),(1154,36574286084320138514333728),(1155,2629943),(1156,1544765462205054998),(1157,1292563883072208918),(1158,2810143),(1159,26599578080260235488083990),(1160,3088727),(1161,2547999),(1162,133605831188693),(1163,1292563332980850710),(1164,1071953480082636939),(1165,106115489980576),(1166,139101174358176),(1167,9150548936445525671993),(1168,1040432131183337622),(1169,16980353224),(1170,1117010367546597430),(1171,2892119),(1172,7563885732483294199948),(1173,14315123807345938333762),(1174,1139547611231617208),(1175,106115422945458),(1176,1139516821147631770),(1177,103366643826827),(1178,2892079),(1179,842269349062525062),(1180,999917878961684627),(1181,1139547611231699122),(1182,111230030526305587991805976),(1183,19647258394225192422604814),(1184,2892111),(1185,36573585103549435377614862),(1186,106115422945434),(1187,1139547611231748312),(1188,2744607),(1189,2941271),(1190,139104395731104),(1191,26599578080260235488075790),(1192,869297544366366874),(1193,1044962120432017583),(1194,1040432130981970062),(1195,138550747488286),(1196,1134992872366907451),(1197,8486340029205837258813),(1198,8929061886975671803965),(1199,13208413754460270542886),(1200,19647110820264355939139598),(1201,14508844000472858901004302),(1202,9150670558927857172656),(1203,1035930179346415643),(1204,842274297670213779),(1205,8892402621749917253808),(1206,3481969),(1207,76473524271219437389439130),(1208,11806208971939372072977),(1209,67103316034431699526033558),(1210,118211661627592),(1211,103366642786347),(1212,5111781296415045738977725579452448),(1213,1855518784631537696),(1214,2821381867769889972224858013162346558530117664),(1215,247607957051741242705001398278),(1216,13872496542762679066649),(1217,102816283836477),(1218,1116998267818156087),(1219,19647258394225192691040270),(1220,96720965453179301778620448),(1221,1135009922716745824),(1222,1116976274834137143),(1223,9150422825756194070571),(1224,999917328870719511),(1225,13872496542762075086873),(1226,13208332681418425950255),(1227,8892402629995381784720),(1228,96718529974000387191210001),(1229,864757652734271518),(1230,1139532765609935048),(1231,136355885498585),(1232,1445686270402904086),(1233,19647258430258388293386262),(1234,794833976715825522382461141024),(1235,999920077649698963),(1236,130854568714382),(1237,9335169527061367455956),(1238,1103514963975757970),(1239,344405803104563577162947339555938956140576),(1240,1085497268072161425),(1241,131951059804241),(1242,282280555201983913344918634514),(1243,1693488158186602552),(1244,1693481561116835896),(1245,1139544860908855483),(1246,1080959577744744497),(1247,869298093920878737),(1248,1116998270905163831),(1249,133605092835482),(1250,3449191),(1251,999917328870465671),(1252,121510599164104),(1253,134704738697353),(1254,15906463882),(1255,122060556353740),(1256,13872496542762007986201),(1257,111230362855973273595412528),(1258,1693488158186733624),(1259,14456956925470291855008006375962050591),(1260,18438295717155610491609110),(1261,16040878255),(1262,136355885326525),(1263,7121163874714264961163),(1264,9150454358654328242328),(1265,8539496118570289373311757392994342),(1266,1094477526070509718),(1267,1094477526070542490),(1268,106115422830746),(1269,344405803104563589856668445510093838221326),(1270,8486466091509342396455),(1271,12987016787981636993041),(1272,1094496769738989718),(1273,133605831123122),(1274,1094498969164882074),(1275,12986944727638752886809),(1276,999917328870744214),(1277,1400655221998616608),(1278,19647110851799450076315670),(1279,6715398548333900587023),(1280,26599578134303431016529942),(1281,16980541660),(1282,1292586425544015904),(1283,4503214927883643511930915215630358),(1284,122059885224090),(1285,10551929440923711389721),(1286,1094498968359362743),(1287,1071983718934585510),(1288,16926990841650492131688462),(1289,11806479192865420607517),(1290,23879015370781403396653070),(1291,9187564047074940551344),(1292,616567590700032063271412637841),(1293,1544788004408262688),(1294,29319698144468883111936022),(1295,869298094524833945),(1296,1085498366040080489),(1297,62480206769723252257225476491819876377),(1298,13691871403),(1299,1292586425275514912),(1300,29319698112917294823981070),(1301,16175128798),(1302,10551803340134145040406),(1303,139104933011676),(1304,1589814654229102662),(1305,29319698112943136233275424),(1306,1292563883072307222),(1307,16926990841650492131721238),(1308,29319698112917294823981078),(1309,13577312604388730871887),(1310,26599578080272879938953242),(1311,8523395679932774801543),(1312,12987052816778052313120),(1313,999920077246775434),(1314,55917283791708376690819104),(1315,869297544769020057),(1316,1010189298781407367250928271426),(1317,8929066404872709161106),(1318,1139516820946133145),(1319,871582634219252620298099064864),(1320,8486502191785355919560),(1321,1589788262728417302),(1322,37782510927659966457446429),(1323,869295894964674705),(1324,1117010367009726510),(1325,999917878962176135),(1326,6493974576207536177288),(1327,139104597450940),(1328,1589788262728417294),(1329,13577312604388260962352),(1330,106394659649572349860872224),(1331,1035929081647349934),(1332,10551929453568162258970),(1333,36574286124867380446887992),(1334,2515308503280075497729613917339700),(1335,13208413754460270772294),(1336,29319845722928921511723030),(1337,1094498966614499475),(1338,8781695141208057888968),(1339,1121530463808970968),(1340,8191327264457543041159),(1341,1139547611231781084),(1342,8929224051753341321420),(1343,1139547611231781064),(1344,9298276039463033012434),(1345,36574286156395326617550880),(1346,1508759207657734176),(1347,29319845686895725909377038),(1348,240188175867049786649616834577),(1349,24181431293125797785845777),(1350,29319698112943135964528654),(1351,999918428583772362),(1352,999914579554689163),(1353,9335174031211086110920),(1354,9187564044322335940742),(1355,3579060207452397232153),(1356,11437373169657520209951),(1357,139104530301141),(1358,344406965915311824530400676847216195543127),(1359,36573843362462369485094944),(1360,100949475365906288218857546),(1361,98416425255046),(1362,1121528814205984976),(1363,10551893412126692425745),(1364,96718234826095207838384153),(1365,101167352135815),(1366,1121530462130938039),(1367,116560246309013),(1368,8296213655892576140887563882962958),(1369,9187573055923462799573),(1370,106114684551325),(1371,1292595222710714416),(1372,9298276039462093471922),(1373,4888650045273050160963861810184224),(1374,1071983718195601447),(1375,34155069322960886986653713),(1376,8597223194669492920498),(1377,1040432130444902538),(1378,1139516821147566234),(1379,1139540462862344379),(1380,1094477526137757862),(1381,26599578134303431016529945),(1382,8523395679382683443335),(1383,1950094376806318112),(1384,918845936964616346),(1385,1139532765811146906),(1386,1139544860908806301),(1387,12618009843415447429145),(1388,8781442908838840983698),(1389,7626978369070845925781767211909152),(1390,8357145114802306061043868258205728),(1391,849303339624973870246088081440),(1392,85222285721734),(1393,1139547609688015048),(1394,5821648315285725622554399351242777),(1395,118207768879242),(1396,106115422879904),(1397,132504104689824),(1398,11806749441829015650333),(1400,819738700904062999),(1401,1139547610761756872),(1402,122059347435547),(1403,122060555247643),(1404,34156139337730741036646417),(1405,10552235715936553009183),(1406,34155991687204313848217632),(1407,869298094457725081),(1408,999917328870269063),(1409,139100771729562),(1410,29319845722916825340444701),(1411,931039717331005828323848421448),(1412,102816082534554),(1413,1094501167382618295),(1414,1139516820409286813),(1415,1085494518957662409),(1416,1085473625686147217),(1417,14832697501),(1418,1085498367919333552),(1419,8892402627796627103889),(1420,76473524203656097062863002),(1421,1094478076094660755),(1422,1139544311555875029),(1423,131406405189836),(1424,7261830577983853547571568783458310),(1425,103375628089503363965288518),(1426,1121502422705299632),(1427,1288112508703596558),(1428,139100771664026),(1429,62871706699349633019265160),(1430,297137347494842340577020018722),(1432,9150688559029829476539),(1433,1949911),(1434,8966117537701804040345),(1435,1139544308938367130),(1436,123616834470152191827386402),(1437,103366643826845),(1438,1071983720075436198),(1439,139104060407995),(1440,8781695141208057626798),(1441,1950141653927059482),(1442,1139544862318362829),(1443,76473524199153047258488986),(1444,8929061901822569136274),(1445,3732416472773544201412099336036366),(1446,1288114707726852110),(1447,139104127246490),(1448,8781695141208057913558),(1449,136903761952921),(1450,1121502421899804825),(1451,1121523865061171353),(1452,11806479192865622130720),(1453,1094496770006950035),(1454,8929291588153753649331),(1455,1089974476467519658),(1456,842273746773524627),(1457,9187564043226112720977),(1458,139104060407965),(1459,1085498367919128657),(1460,1139547611231625431),(1461,133605830877331),(1462,132506722082961),(1463,10551929453568162258958),(1464,1950162546862784544),(1465,9335174031211085889714),(1466,16175096030),(1467,10551785325185745502233),(1468,130307027779789),(1469,869298094524833937),(1470,1121502422705299616),(1471,117269494144199087408611362),(1472,186345662662267598224596444607070392456511994638630943),(1473,1094478076094898330),(1474,121510599155912),(1475,999920077649633427),(1476,106115489857681),(1477,8966117537701804040339),(1478,1121529913046376658),(1479,1121529913046393045),(1480,1094496768799236243),(1481,2654050046557274773657993037447710585970229279),(1482,34156139369260888915304480),(1483,12987052816778589241376),(1484,9335169527061703000269),(1485,1589832797848731696),(1486,34155991763778151360233489),(1487,86441406191725022686732313),(1488,10551929440923711381518),(1489,9335174031760506552529),(1490,16926990841650492131713038),(1491,1089988771796639923),(1492,626472924403076050965243756749),(1493,139104597016753),(1494,1094477526137757842),(1495,76171514204269011489194167),(1496,34155991763778153507848224),(1497,1612413468148555814),(1498,116009685147786),(1499,846779546028163211),(1500,819708462857895969),(1501,1360181098931675150),(1502,4612122915974116933661),(1503,16617053857906804222867422093791944710),(1504,1945608371512672288),(1505,616567590700063592867387826342),(1506,106394622148047674540294161),(1507,102266796220470),(1508,1071959525383323694),(1509,12214837302),(1510,123615100291544634567647238),(1511,117269494144196338226946082),(1512,122105197422654854925770786),(1513,106115422830749),(1514,8781442908838572466311),(1515,12654903332112488210463),(1516,130853629116558),(1517,122060556288147),(1518,1585388571379564576),(1519,29319698112943136232964110),(1520,1080963972637270070),(1521,1094498966815457414),(1522,103366643761299),(1523,1085498367919390909),(1524,100617327452256),(1525,702614870398582801),(1526,1139532765609918618),(1527,14362320982),(1528,1950150451093954574),(1529,4827785482278861670450123736801302),(1530,1117025214578606255),(1531,114912589840528),(1532,6899906535768877908119),(1533,8966135548799832473746),(1534,8818512056613516525702),(1535,133605831139506),(1536,8966135551548611543186),(1537,8597218681173656813710),(1538,1040432681274695830),(1539,71939609680754869359984774),(1540,1040449725651321031),(1541,599232499111764944048062873734),(1542,132504104689848),(1543,1049460773398061206),(1544,1445686270402904102),(1545,134706416558269),(1546,1071983720074961031),(1547,599230082293228958457462407307),(1548,1035927976296177703),(1549,9335146998065966678170),(1550,1085498363892015185),(1551,9187564047075276095689),(1552,34155069304946488477171729),(1553,9664061455),(1554,12322888959833724805134),(1555,13577312602188029632529),(1556,9335174031211019157688),(1557,34155733468823776722681870),(1558,12617969311018801094687),(1559,1188999232510689289),(1560,117653515919375),(1561,102265051004955),(1562,1080966175620202523),(1563,16912220219),(1564,16912957536),(1565,12987070831177165439005),(1566,26296202859679909463449614),(1567,134156727894231),(1568,12322934001327489499150),(1569,105557411618831),(1570,1139516821147066461),(1571,6715407572583371096198),(1572,1139541012752597202),(1573,8781496958631842013354),(1574,1071960077957988527),(1575,8781492448984833540251),(1576,14965981214),(1577,1139547061408858300),(1578,824256600088977543),(1579,1135043461848514738),(1580,1085464278964977830),(1581,36574286124867380446691360),(1582,8486466149785069477952),(1583,1071983720075149383),(1584,8929070911221921038482),(1585,1139543759182545066),(1586,139102986404011),(1587,139102516641963),(1588,1139547059328016539),(1589,1139547061341700271),(1590,1071959527396688014),(1591,36574175471427282584936465),(1592,1085494518353567920),(1593,1860030631871332366),(1594,122059884806282),(1595,12986944725439192760337),(1596,58653970381476050490533055638718873625),(1597,1139531664957333675),(1598,846779544618786955),(1599,16175194339),(1600,1139547611231781052),(1601,819711762869313590),(1602,999910180568653971),(1603,67103352950441142543122578),(1604,8523413698176957669511),(1605,96217066512527),(1606,8781690611767021273263),(1607,71939314343690258917744806),(1608,139104060244156),(1609,8855256846250518388783),(1610,1121530463741853880),(1611,9298280542513844240568),(1612,1121502422637977753),(1613,1982494),(1614,130307094601894),(1615,12987016787981905813536),(1616,13577348635934797389872),(1617,11806425149670160719904),(1618,65289410719586457463455889),(1619,139100771664029),(1620,1139516821147680944),(1621,1139547610560651485),(1622,3925385817382702699704222881551757502893400078),(1623,1121528814205984944),(1624,139104932995265),(1625,483358),(1626,1523742),(1627,914332989407846546),(1628,1139547611097538781),(1629,16241221662),(1630,16240828446),(1631,139104597115068),(1632,963872585039691799),(1633,139104060145821),(1634,999920077649698973),(1635,16912957470),(1636,12483272734),(1637,794833976715789493584905240608),(1638,1121502422638190768),(1639,9150422813659485626426),(1640,136355549880529),(1641,1121523865061171383),(1642,136353804386393),(1643,963853889651286094),(1644,684613670324084766),(1645,1445717610041507888),(1646,8597218688323234226386),(1647,83569997979735),(1648,1089954680358510679),(1649,139101174431920),(1650,139101174431919),(1651,9187478466036227449016),(1652,1044952773643403353),(1653,6936818041062713122950),(1654,15503966383),(1655,122056126210131),(1656,9150454358104572559512),(1657,100059182276625),(1658,12987016787981637378080),(1659,119311374590104),(1660,1134992876326101023),(1661,851277098341679246),(1662,963149692244623915106269544454),(1663,549710364953938369084457599111),(1664,9150454358654328373400),(1665,1134986279256858705),(1666,871584746813756543213689372700),(1667,29319698112917294823948302),(1668,13208337187767973437478),(1669,138552827920470),(1670,1135033558256771143),(1671,101167351849095),(1672,56630687883294),(1673,8781442908837834277003),(1674,9150666055327894225062),(1675,1044962119425318983),(1676,62128917192734),(1677,9298276032309361516649),(1678,8781564506578871468171),(1679,79172421288017),(1680,1117019159009247337),(1681,9039904513996642492566),(1682,819740354534367366),(1683,128103306305670),(1684,995384038738034832),(1685,465521978879489530049099808910),(1686,837726161378795578),(1687,1121528811319943351),(1688,846779546229465235),(1689,9298276039463032807607),(1690,139104395952316),(1691,66526426882078),(1692,139104127246514),(1693,1040455772025438313),(1694,584369360696268334558463787146),(1695,106115422945455),(1696,138554908754131),(1697,1089950282312196177),(1698,819684821075894287),(1699,13872496542763753201720),(1700,1094496769738989703),(1701,123615100178952994481725446),(1702,999920077112828061),(1703,106115422945440),(1704,1932092074401251350),(1705,102816283967627),(1706,56826413432934087078944921),(1707,102815746990234),(1708,1071959525987303470),(1709,842270998262898835),(1710,1094477526137757831),(1711,118211594469526),(1712,9335169510015715664027),(1713,8191349782456284315798),(1714,1117012018828206232),(1715,8560311685525890449543),(1716,5111783779548679231942298262708362),(1717,8781474434036232470663),(1718,1139547061408465073),(1719,648580472037040158),(1720,968375087236792467),(1721,1040432681274720431),(1722,1504317179809021966),(1723,1135044011537268920),(1724,122608969900166),(1725,133605092581515),(1726,9135466937891663127740337780236323776850680823825),(1727,76473450493253091390259344),(1728,1035927975088218151),(1729,9335174032310597648572),(1730,12987597757831394820128),(1731,139104395731128),(1732,1139547611231748280),(1733,31133418915283601272815641),(1734,1139516821147631786),(1735,1139544861982597307),(1736,12483190842),(1737,1523827),(1738,963870386016215063),(1739,240188175866910160218432471054),(1740,255032272593907155633241767950),(1741,9150620988537844391975),(1742,133605092442262),(1743,133606300901577),(1744,133605092892873),(1745,279803768724178316658479456278),(1746,11806780977473848311855),(1747,12322780866295170981919),(1748,100949106358957323512569887),(1749,11437373169657520111647),(1750,52780920479773),(1751,11806208974138932191257),(1752,1121502422369714342),(1753,23878056036510077672480790),(1754,16913416288),(1755,14966063190),(1756,19647110815760756311769105),(1757,122601989398551),(1758,589316285113278448538756702378),(1759,1094478076094898315),(1760,1094480824873967755),(1761,1099011913835569335),(1762,279794095952431733781381193750),(1763,1067480120246591663),(1764,963849490866233359),(1765,117660629778465),(1766,122408351372412926619615298),(1767,123617277192009961460531234),(1768,112736502093620529255030818),(1769,102814740267142),(1770,123315045737123898500644930),(1771,8966135555398110347418),(1772,10847144907794660253719),(1773,963817602411651087),(1774,846779546229514387),(1775,8486466101956783431719),(1776,65288783485255803557019783),(1777,8781690634858845749391),(1778,46849454592792328503812110),(1779,963823652342865937),(1780,138550747488352),(1781,7895909093815544946774),(1782,10551893420373096783898),(1783,1121530463808970936),(1784,7895909072372517560347),(1785,122059885199453),(1786,5111783786199394620848090802684006),(1787,106114617417881),(1788,1071953480082833423),(1789,16175055023),(1790,1071953480082866215),(1791,792729753094307879),(1792,117570471175457090184601610),(1793,9335174031207529119897),(1794,14362820694),(1795,963832448436281361),(1796,139100838830237),(1797,1010195645752699359689353789506),(1798,9335137999664952615088),(1799,9335137999663945719984),(1800,1099011914708263090),(1801,1860004240370647054),(1802,15237276345301798739990),(1803,11843075435739241242646),(1804,14905514202092173467682),(1805,133055268962363),(1806,1328616869145673762),(1807,9335174031209743712409),(1808,66497856775238581778325651),(1809,1139547611231649980),(1810,76473745654672369569570992),(1811,86440299278989811010232334),(1812,11437526291494759424041),(1813,102444611441393618704832964407661605370913419225611655439901261855),(1814,12987052816778924843040),(1815,13724936101522781741108),(1816,1085497268072161446),(1817,14757953769650516557876),(1818,1360184397399375886),(1819,62871263855890825760325768),(1820,122406174417886809864421391),(1821,116010960470195),(1822,963870386016665623),(1823,9003105606937009897651),(1824,1292559484488859662),(1825,9335137999664952344752),(1826,16980541533),(1827,136901546549337),(1828,7969822186296535220247),(1829,139104596238397),(1830,1612380482799722566),(1831,8892402627246401388689),(1832,500937685993909801965683738732813122666528),(1833,1121523314298642585),(1834,1139547611231354969),(1835,16616688747293212372292601788047179791),(1836,76473487377727443424665746),(1837,101167352037399),(1838,101167350997015),(1839,86444985328445285539766286),(1840,106115221422237),(1841,102814740201606),(1842,91283197404676953634848785),(1843,138555109081195),(1844,16913465464),(1845,11806461178467179749408),(1846,8194885798074592952549515871928352),(1847,467970654695596660736403963921),(1848,6715317470896962609180),(1849,2821370975742290093179573525895367086607556640),(1850,16912924726),(1851,309521583258879161472656015392),(1852,8782746403266620561577615816794126),(1853,65288783413194361027068039),(1854,103366643802266),(1855,96720965439668502896508960),(1856,103916399640730),(1857,1544941102567041347708904939311636689752907393509708005393),(1858,11142585547498675355659),(1859,1116958680366063631),(1860,71939314343690258917744775),(1861,289712426013869455805281026054),(1862,5132056291676682331617078377119776),(1863,106394769933687039560712224),(1864,102816216752282),(1865,16241369166),(1866,1024096),(1868,710615365946220198338247458848),(1869,1071984270166507591),(1870,102816283861146),(1871,133050571661328),(1872,16913006656),(1873,8215084017477969459191774877818894),(1874,16980074653),(1875,343044174182441825628034254182837467340832),(1876,2064480),(1877,1139516271391678608),(1878,9335151509913206227131),(1879,1139544862049951931),(1880,5131915129334377348525698933186592),(1881,1071959527396614283),(1882,16644980856),(1883,62871559003796005113151628),(1884,133051376967708),(1885,23021304831202132518694143608712323893893498675232),(1886,8892402614601078145178),(1887,3793266213132243371059007497429006),(1888,1121528814340046993),(1889,12654858277971051143182),(1890,15906332826),(1891,8892402614601077964945),(1892,16912449651),(1893,16913416316),(1894,871585959133831136440144814112),(1895,26599578134316075467399182),(1896,1134975278972657679),(1897,9664700432),(1898,11806208971938969419793),(1899,11806208971389213605905),(1900,26296202859679909463449626),(1901,1982589),(1902,133057014005867),(1903,108202661326189092844003375),(1905,344404971363421421651615620782007716675598),(1906,16242311280),(1907,15237406969485557424159),(1908,1139547611231781051),(1909,1982542),(1910,3630937594128047933723079474413599),(1911,31074396186304113646315324758395453471),(1912,1121530461325557913),(1913,702630267856855070),(1914,136905372786877),(1915,16241918016),(1916,9335115473417257050290),(1917,139103187722418),(1918,1982560),(1919,23878683284360327426474001),(1920,139104395976891),(1921,139104395952315),(1922,9150404794861318774800),(1923,133053121650742),(1924,1860013037537542158),(1925,344406966199342311263959756324333194584096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf4577cd391df1 0x99c4398659064a 0x21c0798a1116de 0x1f9c40587b90c36) (w 0x3a940d98a9d0ed6 0x176c02481830182 0x18c4e640c1873e 0x175c4d6848f139b)) (q (w 0xc5c0a685d51c46 0x298a54ecca70952 0x8843664b2f848e 0x3a5e0438247165e) (w 0x4c407d82031545 0xb445a9834f0082 0x129421182f701b6 0x175c2e98ef908f6))) (q (q (w 0xb444b48a9d1dc3 0x391c25d4ef98852 0x19844b688e90a92 0x91c1e883270cbe) (w 0x16b468785fe9c8f 0x5445a98ae3001a 0x864298821308f6 0x3c361688969169e)) (q (w 0x3b82787c26d1df9 0xc5416889691e1a 0xb444b48a9d0366 0x176c02484290182) (w 0x9b45a78c529dc3 0x3c3618a8b4f85ea 0x3401d8d0f0149 0x22fc2c7834b07ca)))) (q (q (q (w 0x3c0c10c85310426 0x175c2ea8969041a 0x3c465a7847b02a2 0x3afa789caab0019) (w 0x16d44224f15810e 0xc547884f179092 0x3a940d985db0092 0x3042ed80491dc2)) (q (w 0x204c363880e9e23 0x1fca78cc7e3102e 0x3b941e88eb107d6 0x20c4363882c87d7) (w 0x3c641f587e7106a 0x22fc14b84c51a2a 0x15dc291820d1a72 0x11ec2ea85d71e06))) (q (q (w 0xfae15485db169e 0x3b8478886c7862a 0x1240c1839f0182 0x1a8c64f40c18bb6) (w 0x109c06d46a3965e 0x2e6c64f40bf817e 0x2fbc4144b9b87a2 0x304770c4b117df)) (q (w 0x2e6e1238b9a9e23 0x208a213c427155d 0x365a78cc2470a5e 0x365e1cf89b310ce) (w 0x2c542a983b307cd 0xf1c76388229e37 0x5f425c8c9f026e 0x1964330887311d2))))) (q (q (q (q (w 0x1d2424e80871426 0x1f9440488290ed2 0xc2442d4ec78bb6 0x23ac4604f1d8ea6) (w 0x389c1134f1f993e 0x198c2fb861d12e2 0xdb422f4e27848a 0x117e2d7882486db)) (q (w 0x1a9c17b861d1699 0x26cc6cb84b903ee 0x3c863368bd0969b 0x4ec07783c90ccd) (w 0x5f40bf84b90272 0x115422c887311d2 0x127452a86590cc2 0x247c3a480871426))) (q (q (w 0x1edc4148769104e 0x20743c287e51012 0x1cec7904f238ff2 0x3aac788473b8e9a) (w 0xf4c7138bc08e9b 0xb0c15f830a9783 0x3c863318971064e 0x1962792c4b10fc9)) (q (w 0x17dc02746138c26 0x1a9c07480ef051a 0x13e1e884b91b46 0x175c0be8523156d) (w 0xc9c027849302ba 0x3ac466582ab0562 0x13e12383d1010e 0xd4427b84f3103d)))) (q (q (q (w 0xf0c2a481c30396 0x2254376896d044e 0xbf419386590cbe 0x208c1e88247009e) (w 0x1da43a480871e02 0x1e143f288090f6e 0xa362ed87f9103a 0x36dc0d381830962)) (q (w 0x98c7068f02956f 0xca2665c5db0a5a 0xf2470546138c26 0x12e425b8d4b1c17) (w 0x21cc474817d1482 0x390a706c6590cc2 0x332c4114e438bb6 0x20743fc804f1d63))) (q (q (w 0x3c9e1cf87b70f0a 0x327c1d38517072d 0x19c21d3cb2f1882 0x12da794c49b092e) (w 0x3ca4705c4b91c16 0x5f452080ef1a96 0x198443988e902fe 0x3c9c17e83250cb2)) (q (w 0x247c3b48749010e 0x1f9440487b7104e 0x1fe440e87851036 0x2adc3a64f27873e) (w 0x1d36060839f1e22 0x12e255bce7b03bd 0x2eb422f4e7b8926 0x2eb616889691052)))))) (q (q (q (q (q (w 0x148c2eb847b1dc5 0x391c74b824705fa 0x2eb4780882307a2 0x1f944048769010e) (w 0x3041cf81831036 0x2eb6258874d05a2 0xb0c0fb8dcf1dfd 0x91403d861305ee)) (q (w 0x290425c8dd50626 0x1da40a68e790d4e 0x1e1440e87f90306 0x202403d881b07a6) (w 0x3a5e38187e50366 0x2fc63538bf10549 0x1d3474b8eab1051 0x3041cf8bad104e))) (q (q (w 0x1a9c5208e0a9d2f 0xaa416182210bde 0x21c17e83050c26 0x225400f82268443) (w 0xc9c47186591c1a 0x2082110c0870442 0x91c7584e0d8b6a 0x1fe40c182211d57)) (q (w 0x69c3a48785103a 0x3ca2758c39f0ed2 0x21cc2f7869d1482 0x574309817d0586) (w 0x3b8e04382fd060a 0x4ec00f85eb1e51 0x5f41138a410166 0x1984439889511d2)))) (q (q (q (w 0x3b8c19388e30cb2 0x1a745204ee3810e 0x2f440be866d10e6 0x126c043830502ba) (w 0x3aac7714eff892e 0x1d243b48bef1d62 0x20244138e97034e 0x20743c2881b0fca)) (q (w 0xe7c3a681830ff2 0x3c82060cbad0182 0x12c4060474d848a 0x2eb6079811e8183) (w 0x1c143e88e978606 0xde2755c8370f72 0x3a5c40c4eb18556 0x3a5e3da87cd0e02))) (q (q (w 0x3cc1e9863d060d 0x1f2c3e986fb0fbe 0x47a183c7af0efe 0x18dc3898e6505c2) (w 0x3cc5b786190b66 0x16cc3e34e659846 0x308c74b83071cca 0x36e2183ce051d56)) (q (w 0x2dbc1e982451d62 0x1f2c3e986fb01e6 0x1ebc3e887cd0efe 0xb841124e659846) (w 0x1c2c122811f1d2f 0x2dbc30c85b90c6e 0x1efa755cc2301e6 0x3c467558eb18b72))))) (q (q (q (q (w 0x38140c18e659cca 0x3c86060839f196a 0x23c60e588f11849 0x21cc1d2865915d9) (w 0x1274184817f0b62 0x1f7c3a080f3010e 0x2bb63d787cd0ec2 0x2152795c5b31031)) (q (w 0x3cbe2d98f2d8b72 0x141c5324aed95da 0xaa42f787d51e52 0x258c4b081c50396) (w 0x29963e987cb0efe 0x72c25c8b630fa9 0xc8c2f78dab1e52 0x1f64532823f0482))) (q (q (w 0x1dfc17e8305009e 0x3cc31e87d30f96 0x21cc34e86170be2 0x2922027c08716de) (w 0x3ca425b84b9088e 0xc9412082ab0bde 0x196434e804f11c6 0x3cc5b7863d10e6)) (q (w 0x1f2c3e98741010e 0x1ebc3e687610efe 0x29962dc8810809f 0x2d8e17082df13ad) (w 0xd5451e8e5510a1 0x214450c88449cab 0x1d4409e8e55109e 0xc9411f82470552)))) (q (q (q (w 0x21cc32c8b6311c6 0x21c5b785b90b6e 0x286665980f314ca 0x2bb40278e559d62) (w 0x3cc60d3839f0306 0x1ee43e88a191e5d 0x69c1cf81831e62 0x3cc60608e051e42)) (q (w 0x167461680bd0981 0x185c12088870d1a 0xad45b78961187a 0x1f343ee8087089a) (w 0xad44294f3381e6 0x16e44398659064a 0x158c0438b6f16c6 0x38544bd4b639e66))) (q (q (w 0x1f440438c3d13b2 0x3cc5b1880b0c36 0xafc2f78f2892f7 0x1a7419284b70586) (w 0x250c0be88730cb2 0x1cfc0438301027a 0x1ed43d787c5124a 0x1eec3be87b30f72)) (q (w 0x69c65a8e0512f6 0xe7c0c18f311e42 0x16e43f6497b8182 0x3044bd8b638f92) (w 0x38562d887d692f7 0x111408d8bf1113d 0x36466c887da97e3 0x16ac70a87df0b0a))))))) (q (q (q (q (q (q (w 0xf4c12282d117e2 0x1bec4bd87cd00f6 0x3043b080c1073e 0xf0c5588a4897e3) (w 0x18e421585f50d02 0x112c04382271b66 0x14bc3ec4a49888e 0x70c524823f048e)) (q (w 0x16ac496858b04ee 0xb441cf85db088a 0x29263e987cb0efe 0x227c25b83cd1e51) (w 0x3c862fa88e91562 0x89c18281e50591 0x18e433083270652 0x1f540e18d089e63))) (q (q (w 0x24b427b850704ee 0x1f5279ac2d10b5a 0x37bc27b856d1766 0x36442c28d891526) (w 0x46c23682a50386 0x3cc412387d91e6a 0x1f7c5248f210d66 0xa2c0c1810f1c2a)) (q (w 0x1f2c3bf82d10b2a 0x21c0d387410fa6 0x2fc43e6839f0ec2 0x2ece4bd80c11c0a) (w 0x16ac286831f1b05 0x35f25f8c2d10b5a 0x16cc3894d8385c6 0x2d2c0438f2a9b23)))) (q (q (q (w 0x20fc6c14e1592b2 0x2054387878d1006 0x16dc17e82ff1c46 0x280a6c1cc231696) (w 0x2fc42368d7f0b42 0x12a46c1823f137a 0xb440c185db0366 0x25ec5d98f2f073e)) (q (w 0x29fa5f8c0c11c0a 0x11b45a988130a56 0x16dc40a892d1ca2 0xc04193865f12da) (w 0x25726bfc2d10e8e 0x2d2c2db82fd1c06 0x25761688d7f010e 0x12da6bfc08714c9))) (q (q (w 0x21cc222869d1c8a 0x215c0be892d0b0a 0xb440c18d83986a 0x124c5d48ef09c07) (w 0x111444f84b7078e 0x60c2ed892d0b0a 0x21cc34e885105a2 0x5f409e87509753)) (q (w 0x16e47018ba91c8b 0x25741238d7f0b6e 0x60c7978bf1034e 0x2ecc4bd80c1073e) (w 0x2fc618f8d349753 0x2ea65d98ba91965 0x1f445d9c5b9105d 0x2ea60608ba91c07))))) (q (q (q (q (w 0x261c32c82e71c25 0xdac5914e13864e 0x39462f586891e52 0x89c0bf82a91cb9) (w 0x198c2fb861d12e2 0x1bec1e9889f0d4e 0x60c5de8741034e 0x18747514e5d810e)) (q (w 0xafc3538bd11d47 0x1d0424e8a55096e 0x397412286fb034e 0x1f4c3e5877f0306) (w 0x1a9a72ec087089a 0xf4c0aa889f0e9a 0x1dfc0c186fb0366 0x229425b474d8fa6))) (q (q (w 0xa9479480dd114b 0xaa416181c30bde 0xc9c1948227060a 0xd543768d749de3) (w 0x13dc280869d0aaa 0x17b42cf84b70d6e 0x176c18283231dfe 0x21c79086e11286)) (q (w 0x904123823f089a 0x12dc75186a69aeb 0x2f442f78f291d47 0x1f646ba8325057e) (w 0x18e477882470482 0x69c3a08f210cc2 0x21c4a18e5d0e9a 0x1f2c3e987cd089a)))) (q (q (q (w 0x38140c187dd0efe 0x186431b8e968e9b 0x3974171817c9cbb 0x60c7098c231cbb) (w 0x16e43854e979846 0x1d3474b82451dff 0x3041cf897b1752 0x1d1c0438e5c9d2f)) (q (w 0x16dc7284f2f8602 0x28b444f849701d6 0x20343a3844d160a 0x1f440b87f70f06) (w 0x23a47098083010e 0x196433088730d16 0x1d42728cf2f064e 0x3cd61808f2f8b72))) (q (q (w 0x2c8a79bc5b910a5 0x2f44342866d0676 0x13242cc4f39979e 0x4f41744f3b899a) (w 0x3cec79c81b90376 0x20444a18751092e 0x12dc44f82bf0742 0x1a3432c869d064a)) (q (w 0x185c4398653110e 0x16e4722844d0c2a 0x3cd46bf8f370b6e 0x1d3474b81a71ca2) (w 0x304702839f0306 0x3047018ba912f6 0x3045b180c1196a 0x70c15482a48183)))))) (q (q (q (q (q (w 0x1964174c2270652 0x194e30c88730c6e 0x16b2060c4b10181 0x1eec164474d8a0e) (w 0x25ee0cb8b4a8593 0xbda5a5c077048a 0x186417e86371776 0x1ed40798b6f023e)) (q (w 0x1c041228c23032e 0x3afc1368e929753 0xb444b48a9d1032 0x2eee1cf814d032e) (w 0xf1c2cf8e911441 0x27bc44f82a91026 0x205c752844d1d06 0x39e435386e31776))) (q (q (w 0x308c380814d1752 0x65c1cf85db1012 0x19b422384b69443 0x7041ec83dd1e52) (w 0xc1415883790bde 0x21cc08f8db90d3a 0x1ed45b7824501e6 0x203461187010e8e)) (q (w 0x65c40487f70f06 0x2eee510839f1753 0x17f41ee81f10071 0x3c42f1809b0132) (w 0x184c09c815b0276 0x17d417e817d02fe 0x2667988b4b0c06 0x56e2ef81f10bcd)))) (q (q (q (w 0x43c2ca82d10131 0x1e0c3fb88090516 0x65c1cf8245101a 0x18dc32c8ef08133) (w 0x3ca4558861910e6 0x2f14226889f07ba 0x39e43538099102e 0x308c3808747048a)) (q (w 0x20243fb8783101a 0x65c1cf8a211776 0x7c65ae8d388133 0x12ce22284b313a5) (w 0x17f671181f10bad 0x81c006803b0141 0x1ac17b8b1b0406 0x170c73b49d38626))) (q (q (w 0x20642d888109443 0x12a47108a9c96bb 0x2eee0a68b5d062e 0xaac0b281371701) (w 0x16540cb85db0552 0x5962d885af093a 0x21cc53481370db9 0xc944d1865904ce)) (q (w 0x65c40c830902ca 0x2e063a387b501e6 0x388c2eb82751a71 0x21cc32c832705fa) (w 0x4dc23d814f14d2 0x3baa5e2c7b5032e 0x91c5e28ec51dd2 0x2eec5c08ccb1026))))) (q (q (q (q (w 0x26440480c1073e 0xa44041860c9703 0x3a642e2817f14d2 0xad40aa8ea51032) (w 0x2e0440b8563089a 0x1fdc3c187b501e6 0xb740cb839f1012 0x171610182f68ac7)) (q (w 0x1ac0b9460d862a 0x208475d88529703 0x10845574bbb8bb6 0x2aac210c1330256) (w 0x2825e2c03b01f6 0x34e66ab806b040e 0x3886749826d1d39 0x34e601d8d0f1a71))) (q (q (w 0x3a9440c814d1c41 0x205c36386e69c43 0x1b1e2ed8bc505a2 0x2d725e2c1511cc5) (w 0x25a40068bc50c1a 0x158c4048e210d8e 0x3041cf81970132 0x3c3452a88189c8b)) (q (w 0xaa41688817089a 0x1d1c3638bc51c8a 0x2642b188091c42 0x2660cb839f0182) (w 0xdb61e1836d113d 0xc4c17b820b02d9 0x53400680d50ac7 0x388618985c48d8f)))) (q (q (q (w 0x2c545a646c78d8e 0x81c0b984931626 0xc4c76282f70416 0x1c425a6c14d0bb6) (w 0x2eb60cb87c5175a 0x2d32722c2b51879 0xe7c04381970182 0x65c5a64e518132)) (q (w 0x2aa5a6c39f010e 0x5cc1038b13070e 0xec189806b05ee 0x1b1e0a686c7029a) (w 0x21cc0be80530bc9 0xc9c07880eb0cb2 0x39de0cb898711c6 0x91c2978c3d0f81))) (q (q (w 0x184c06b8267040e 0xc4c2b182f505ee 0x3a0e04381970bb6 0x184c06b82071e31) (w 0x3a0c189856305ee 0x65c2ed86c70552 0x1b1e0a6839f010e 0xb42618a0f0155)) (q (w 0x274c540834f0076 0x81c23c84a7119a 0x5cc06b80d504ea 0x158c71082f505ee) (w 0x5342ed831300d6 0x170c2df8c5a93a7 0x1546d44a0f8646 0x5fc0e980b30bca)))))))) (q (q (q (q (q (q (q (w 0x1874376822902fa 0x12dc353869d0bee 0x2f445e78dcd0c52 0x2412741c087032e) (w 0x149a2bfc2bf0afe 0x2f442d785b11b9a 0xaac420878f10c2 0x19644658325056a)) (q (w 0x238c30b88730d1a 0x65c0798b6f0c7a 0x14c45b4527810e 0x18c425b81fd0d4e) (w 0x2f445e78e831b9a 0x22920fec087032e 0x2f440fe8dcd01e2 0x274a0fec087032e))) (q (q (w 0x30472886c71d4a 0x388400646318132 0x24c09180a08d8f 0x158c71082071ad2) (w 0xb4469c8d5700d6 0x2296043897a8247 0x3c5454e81231699 0xe7c0cb82d112d2)) (q (w 0x3a7c3894123829a 0x388469c800c916f 0x16bc42b497b92d2 0x2840498c1512ca) (w 0x158c7108121098a 0x158e2ed806b1d8a 0x3b1458a8b1302e5 0x91c2b1885b00d6)))) (q (q (q (w 0xbd4309826d047e 0xaa404381970bb6 0xe7c0a68ea512f6 0x18c40918e510626) (w 0x1bc2091c0990182 0x170c0f282c91782 0x89c13f81b90612 0x65c3098225064e)) (q (w 0xc241d242c9810e 0x1be437880f3093a 0xbf41644563832e 0x16c42b18245064e) (w 0x186431b8595032e 0xc9a164c8730cb2 0x9144b8837904fe 0x340c40387911086))) (q (q (w 0x196404381970e26 0xc542fe437990e6 0x11ec0be82c906f2 0x158e0cb8087026e) (w 0x91425c88e91e61 0x1cfc37c860f093a 0xb245b787bb0efa 0xb262ca8087032e)) (q (w 0x183c04d81610971 0x180c474873f0df2 0x8944c3863913ae 0x3af20b0c087032e) (w 0x17f42528e2507ce 0x8fc12289bd0e26 0xbdc13381f702c2 0xf9e1cf85db05ea))))) (q (q (q (q (w 0x3cc318c3150f8d 0x25ee17e819711c6 0x25ec12283150e25 0xb24043856307ce) (w 0x7dc0b042c9873e 0x58617a82f704ce 0xde2164c10f0591 0xbf437885fd0612)) (q (w 0x21cc32c832512e2 0x65c09b847b02fa 0x127447643e7810e 0x2e4c39f860f1426) (w 0x158e0cb85db0dba 0x99c1228c3d0df1 0x274e0cb82f50c26 0x196437c887316dd))) (q (q (w 0xbf44bd8325048a 0xaa41f3856313a6 0xe7c04381970592 0x126c24b836c8593) (w 0x389c5e086830d4e 0x1c0c3db874907a6 0x43c16487f9103a 0x2641cf8087032e)) (q (w 0x171a164c5950246 0xdb60cb85db1c56 0x17f40f4c1e90f8d 0x544242847b0bb6) (w 0x7a21f3c197029e 0x54424281970bb6 0xdb41f38315029e 0x7a6164812302a2)))) (q (q (q (w 0x3bb42d881650ea1 0x59617a8bcb032e 0x126424a82ab0e75 0xe944658325093a) (w 0x21cc2d8868d0cb2 0x2dbc31e88e30c2e 0x2f2c043819701e6 0x3b920b2c16505fa)) (q (w 0x176c7628c810a5e 0x91c3d685fd0942 0x3cc4eb88e3047e 0x99c04381970bb6) (w 0xdb617b81f705ea 0x3b146408f070f7d 0xdb61b683a58f8e 0x65c2ed87ad0f8d))) (q (q (w 0x7a40b2836d062a 0xb240918099073e 0x21341068cae82cb 0x36ac13381cb05e6) (w 0x195478e87c7187a 0x230417e823f0bfa 0x17c432c83250652 0x11ec0be861710e6)) (q (w 0x7a60cb85db026e 0xe921b6c1971ddd 0x21c17a8267187a 0x21cc5b78630874b) (w 0x65c17e83250cb2 0xaa40f4836d074a 0xe7c043819702ca 0x59616481230132)))))) (q (q (q (q (q (w 0x12e420783cd0b01 0x1a740b18327096e 0x21cc30886e90cb2 0x21c0cb817d0c2a) (w 0x245a0f4c49d0612 0x157c133817f0392 0x4e409d86dd1c02 0x7042f381e9026e)) (q (w 0x20a476382b10556 0x1e143db8749051a 0xb240b287f9103a 0x26404381970b2a) (w 0x173a0b2c123073e 0x7261cf85d71e06 0x7a60cb8e6b1759 0x11ec0f482fd0391))) (q (q (w 0x21cc34e8ecd0cb2 0xe7c043813702fa 0x249433741c9832e 0x72609b81c90df2) (w 0x149c3ab830910c1 0xa360cb85db1d4e 0x3c2c11589af12f9 0xa360cb839f051a)) (q (w 0xf1c785823f0aa5 0x227c7538e731dc6 0x1cfc49287c5096e 0xa343dd877d0f66) (w 0x5f4439869d0392 0x21c0cb85db026e 0x5940918099073e 0x1c1c6ba87108393)))) (q (q (q (w 0x341412289bd0dea 0x1a7446588b903d2 0x21cc34686370cb2 0x3cc5b786170c32) (w 0x7a61cf8087032e 0x9140b08ee31cdd 0x1cfc37c89250f8a 0x7a43dd877d0f66)) (q (w 0x8aa0b0c197073e 0x1f147538f0b13d6 0x7240b0828d124a 0xe7c04381970bb6) (w 0x5860b281230132 0x1c0c1228ee31781 0x3c8c41387491e4e 0x1fe440e87850f6e))) (q (q (w 0x21c0cb816502c2 0x586091839f0132 0x2aac15280270841 0xc245a5416581f6) (w 0x7a66e985c48393 0x19458a8bf70aa5 0x85c1078215137a 0x7a417e82eb114a)) (q (w 0x3c5404785db001a 0x23e0cb839f1ba6 0x2620f4c60d0019 0xb440b28969011e) (w 0x23e060812302c2 0x3b2a115c9691ba5 0xb26136828d9db6 0xb440b2822b1e2a))))) (q (q (q (q (w 0x3b1477c436d832e 0x23c115836d062a 0xe7c06082d102ca 0x23e0b081230132) (w 0x2182115c1650455 0xaa437387571426 0x19642ed8ecd0456 0x4dc0be88730d3a)) (q (w 0xbf41f5436d832e 0xdb411582a9064a 0x4dc0be88730cb2 0xe7c04381970182) (w 0x39e445d87128457 0xdb60cb8ecd0d4e 0xdb475d8e671775 0xe7c04381970bb6))) (q (q (w 0x2640918161011e 0x1a9c73c88b686db 0x9b437b81971d9a 0x65c2ed836d0dba) (w 0x23c115839f010e 0xdb604c812302c2 0xdb21d2cf210cc1 0x264047822b1e1a)) (q (w 0x20a2047c1610246 0x3c54136860d08be 0x25a40b2800d02a2 0x882115c19705a2) (w 0x4ca110c1971dc6 0x332c381436d888a 0x88412382451046 0x1d24115882717de)))) (q (q (q (w 0x23c3fc881d0f0a 0x30404c812302c2 0xbf410d408f873e 0x216c2d987d88133) (w 0x58679587cc8247 0xac0864221811e 0x2052115c1330146 0x121413988df0b6e)) (q (w 0x2e021f3c7cd028e 0x3c441f383eb863e 0x30411087cd0952 0x23c7028197073e) (w 0x4cc1dd8b5287cf 0x28c055802b0426 0x153442d43bb8076 0x8fc19384b30b86))) (q (q (w 0x16b4099802b0142 0xf1c25c889f088a 0xeee01d81970776 0x12e429785c310b5) (w 0x2ac0bb83c701ae 0xca4192823f05fa 0xec1dd82a91182 0x1ac0cb85db001a)) (q (w 0xd3c28685ac8777 0x3041dd440f96a6 0x18644b6848708f6 0x5f4439869d0cb2) (w 0x52c0a38087026e 0x23c1f38197060e 0x2dbc64943bb873e 0x65c331861d064e))))))) (q (q (q (q (q (q (w 0xac1b6889e8843 0xec05580a1078e 0x10402e88b286db 0x4ca22fc0ab014e) (w 0xeac2228065013e 0xf1c1c383e5113e 0xdb4086800d08be 0x82406b84210d4e)) (q (w 0x5bc17e8217041e 0x8aa032c06b02e6 0x2c4c5a98041070e 0x35c297409f894e) (w 0x5cc0b78065041e 0x19603585db013e 0x83c58985ff0b59 0x24a40b6816f16a6))) (q (q (w 0x2400580d50126 0x5fa032c06b00ca 0x23a41e1889f0856 0x19841e388730dda) (w 0x48419280ab0cb2 0x5cc0b782fd041e 0x27e154806b032e 0x128c78f8ec10245)) (q (w 0x194154809f0926 0xe7c04381970bb6 0x65c06083070776 0x23c70283e7073e) (w 0x27e0cb8e6480cb 0x148c2968b2f1dc9 0x9cc46f831f0bae 0x12140be861912da)))) (q (q (q (w 0x21c0cb8137028e 0x27c1f584a9073e 0x3041f380650952 0x1960478e05073e) (w 0xd2c06b80430269 0x3782021cb53081e 0x2d4c207804301ae 0x35c0b7404385a2)) (q (w 0x16cc3e6409f8946 0x299c14e8132821b 0x162c1a78e53071a 0xb445a985ad0b56) (w 0x5be29885d6826b 0x9da115c31f095a 0xc7c11581350956 0x304110813585a2))) (q (q (w 0x194a110c065011e 0x51c0be800d01f6 0xc1e0cb81370296 0x341c680fb0265) (w 0x5cc06b8069069e 0xb843ec436d82e2 0xeee1cf8d971736 0x124c0b880d506d9)) (q (w 0x229417e83070776 0x10c2d6886709ee 0x21c168819716a6 0x16cc37d4043873e) (w 0x5f4122837906db 0x21c0cb8137060e 0xeee6c886fa86f3 0xf9e1cf82fd1696))))) (q (q (q (q (w 0xde4253806d02e5 0xb441f3839f0086 0xec68780a08087 0x51c183800d047e) (w 0x213a036c06b0296 0x2e6c31b87d91192 0x5cc0bf84930c32 0x4cc11f820f01ba)) (q (w 0xd3c02083870156 0x2d4c2d684f7081e 0xe7c04382d1032e 0x14bc091430780d6) (w 0x5cc17e820f1c8e 0x1b404f8307094e 0x21c16881970bb6 0x4d4021806b073e))) (q (q (w 0x381406080650442 0x2bb41cf4043811e 0x2ea2032ce05032e 0x65c3e687b51432) (w 0x19bc2158a8a80db 0x183c180813d023e 0x65c755873f0df2 0x194036804f1caa)) (q (w 0x23c7028197073e 0x7243a0404f8086 0x3642032c7df0df6 0xe7c03289591696) (w 0x2a542c3827680cb 0x14bc23585ad0b56 0x8fc036c2d10bb6 0xc2472388a50fb2)))) (q (q (q (w 0xe7c0cb87df0e82 0x1b442d409f85a2 0x3854723823f0b66 0x1940b0809f12b2) (w 0x1961688197073e 0x23a46be815d0971 0xf4c5a58f31060a 0x1f3437d8741048a)) (q (w 0x65c3bf87cb0fa6 0x9da036cc230516 0x2c546578a7f03be 0x27e16885db0a5a) (w 0x1b44ae823f137a 0x16540cb839f021e 0x27c3ec406d85a2 0x3c84798823f048e))) (q (q (w 0x1f343a080871492 0x43c3bf87cb0fa6 0x1b41458595032e 0x65c6c1406d873e) (w 0x35fc2db809f048e 0x194036895d047e 0x10c02782d102ca 0x38140cb839f0182)) (q (w 0x3ccc3d74043811e 0x385c4d1404f832e 0x214c15a89d9064a 0x3ac40cb80f30b72) (w 0x13e702839f009e 0x214a032c9a50651 0x2c9c174406d931e 0x1a9c33185f70c3a)))))) (q (q (q (q (q (w 0x2ef473b85c3096e 0x283a04fc087032e 0x3a8a08fc44d032e 0x65c0fe8bd1093a) (w 0x16c42bf8241010e 0x1134145809f023e 0x27e0cb80871286 0x198c2fb8ef10615)) (q (w 0x14b43ec411f832e 0x227c24983d10bae 0xb0c08f86a7096e 0x65c17e8065057e) (w 0x21c3e987cb0efe 0xe94193411f8fbe 0x250c226811f1cee 0x1f4c04f8197010e))) (q (q (w 0x34d208fc77f0f96 0xbf46ba87410952 0x1f4c3e5877f032e 0x48e12387d90fbe) (w 0x3ac1528e850abd 0x5f40bf80dd01e2 0x166209ac5f70c3a 0x155433684f70822)) (q (w 0x12dc44f83c70792 0x2f4409a86a70dc6 0x11342ed82a9057e 0x8fc0cb80871286) (w 0x167c60e889e82bb 0x1974330888711d2 0x1f64091815d064a 0x27c08f823f048e)))) (q (q (q (w 0x1f4c3e687dd089a 0x65c2ed877f0f96 0x47e0cb8e5c813f 0x48e1cf8f37013d) (w 0x2994043811f1c25 0x19a208fc197073e 0x12da0aec3c90822 0x221c34e859d1c5e)) (q (w 0xb8c0be861710e6 0x210c30f86d10b6e 0x5f20b2c44d0f22 0x175417185771122) (w 0xc0c19181650952 0x65c17e8f3505fe 0x5960438241089a 0x10442168355160d))) (q (q (w 0xf24794849f0812 0x1a9c371889f096e 0x19ac09a86b70d26 0xafc5e885ed0bde) (w 0x904123844d0552 0x4d60cb80871286 0x3c8444f815d096d 0xc94482866111d2)) (q (w 0x21c4a1844d026a 0x1e243ff883b032e 0x29940b285b90b66 0x13c04f8123023e) (w 0xe7c0478e050086 0xa3c4bb82288087 0x185c30c85f10c6e 0x10e2588042809f))))) (q (q (q (q (w 0x3c4a047c26b1bb9 0x2f0c262409f9266 0x72c416850709de 0x91c14a88310386) (w 0x20d447182a90be2 0x39144eb8c3d0c2e 0x21c2ed80f316de 0x20da08fc1f704ce)) (q (w 0x47c3dc8be91d4a 0x206c1cf82f505ee 0x10c189814d1016 0x7dc7118c60823f) (w 0x22e4112847b029e 0x4d62968e428247 0x48c11f82471062 0x1c1466588308247))) (q (q (w 0x20d430d89991182 0x186431b839f0246 0x1ee45b788730cb2 0x188c6d241238086) (w 0x20dc2d785b10612 0x21cc32c812312f2 0xe7c04387b916de 0x1832091c0430e96)) (q (w 0x3c3c577415d82a2 0x5963a58309106e 0x7264b48f0f013d 0x5f466581371315) (w 0x91443988310e0a 0xc943098659048e 0x48c0b281c90552 0x48e1cf80870086)))) (q (q (q (w 0x47c09183151d51 0x47e021881b1016 0x3aa2091c6470529 0x47c0c4874b1d4a) (w 0x10e0218e030086 0x10a08fc5910b55 0x59632d80438962 0x32020e4c5db1bc5)) (q (w 0x1920fec5851d5e 0x113415a8739033e 0x32ea032c7771d4a 0x1da4032877103fa) (w 0x7f61dc80a280cb 0xf02032c0650ebd 0x10c03242218a42 0x19602181650ec2))) (q (q (w 0x1dc465d826d15dd 0x130a174c65b04ef 0x10c17442ff9586 0x12c402180650ec2) (w 0x176c0ce865a80cb 0x6761238773047e 0xba6376868b016d 0x192181c5bd0b39)) (q (w 0x196021875d033a 0x213a0cec1cb1a11 0x167a183c85b0b62 0x23c2185c2b5089a) (w 0xc8e3798c2307a6 0xde640885251025 0x205a1c3ce710ead 0x1d821d2c7b5056a))))))))) (q (q (q (q (q (q (q (q (w 0x5940328043062a 0x1940218cb280cb 0x5960cf874680cb 0x15ba1f3cb15069d) (w 0x1daa1f5c56d1c76 0x192a021c04300ca 0x15b414a83ed1aa2 0x19649d858504ce)) (q (w 0x1d0c218818b1d85 0x1943f98ea5089a 0x1f8c62180f318ba 0x1fd43f884b10fca) (w 0x16e42d885b50f92 0x72c3b187ed0986 0x25ba032c7970fd6 0x62c09b8743062e))) (q (q (w 0x1f9a207c17f0302 0x19602187b100ca 0xf4c2a982630df9 0x2d1a210c5db078e) (w 0x10ae2428479062a 0x1f243f885850ada 0x117e02185b90b6a 0x1f940798eaf081d)) (q (w 0x1f2426285850962 0x8a455e8a3a881f 0xf0c290851706a2 0x25b431b88ef1882) (w 0x1fbc1e8840f0c32 0x117c2dc87c91e02 0x1d8c3d887e70bb6 0x310c3f187ed00ca)))) (q (q (q (w 0x2a2207c0430f2e 0x305401381c31c6a 0x1bf42ed8c0709ea 0x12ec1a883c707a6) (w 0x1a3431b869d0862 0x2dbc30b861910e6 0x1f2475287430316 0x1e5c62187e30b72)) (q (w 0x11343d8876301e6 0x1f9c3f984b10fca 0x140405e8e288153 0x11d434386b707ea) (w 0x125c22fc3470c42 0x12ec25b83d10792 0x17c4346869d085e 0x2dbc30b8873110e))) (q (q (w 0x3a943a1818b0c7a 0x13142ac85b90f92 0x1f94079844d0152 0x16ec20787f30962) (w 0x1f9c3f087e90182 0x19426787630f62 0x1e5c62187e30fda 0x124c24740658086)) (q (w 0x16c43fa40a98722 0x10c3f680650183 0x103e133829480cb 0x199a243c1c318bd) (w 0x159c2d443ef87de 0x127e0c58742892b 0x1f22251c923145d 0x9b477d44a78b66))))) (q (q (q (q (w 0x19477b85b90f92 0x1082032c0430fda 0x10861e887ef0a5a 0x10c3f680650181) (w 0x1960c587408087 0x12ae3b38c250edd 0x364c3ed85b910a1 0x32a41038b5e895b)) (q (w 0x13be02184ad0622 0x1d7c3b483230edd 0x149e70688248647 0x314a297c4b11045) (w 0x16320f8c31103e2 0x7c4256454d8636 0x7c602184ef05a6 0x3b22277c4b11a15))) (q (q (w 0x16c442f45638b5e 0x7c42b1457f90a2 0x5f20f8c1f10afe 0x214a2b1c18b027a) (w 0x15fe42a884f1962 0x21e22c0c58507d5 0x158a2c8c1a9063a 0x20443b88751010e)) (q (w 0xc6c19a45638fae 0x1ebc5b787608b87 0x1c2a2e3c5630b72 0x1bea2e7c8450216) (w 0x173c2dc87d50216 0x173e53287cc8217 0x171c30c88ef0216 0x42e61184b11c0a)))) (q (q (q (w 0x16444a68183035a 0x6a425488fc8b23 0x62c09e8a388bfb 0x1d4407983d1089a) (w 0x1efc42788530ee2 0x113450e45ff8fae 0x3cc1aa818b07a2 0x1d043ec87dd0ec2)) (q (w 0x17fc2dc87af0faa 0x12c470285fd0b9e 0x130c2c0839f0b22 0x1f722c0c04303e2) (w 0xb4c49645919e6e 0x17fe222844d0b22 0x184e0c581950de1 0x26cc3098a270b8d))) (q (q (w 0x2e22311ccb51846 0x253431186318636 0x191e2ff85fd073e 0x232c218836b08bd) (w 0xe8424b80f3185a 0x12ec25b8d050c1e 0x17c4346869d1e76 0x185c4398591110e)) (q (w 0x188c2e3853b1962 0x191c0c181ad1846 0x12c470285ff196a 0x15641cf80430bfa) (w 0x160426785bb03e2 0x81c23d89e888bf 0x1606188833711fa 0x9842968f1b1e05)))))) (q (q (q (q (q (w 0x88411245fd8bb6 0x1a742fb86ed0443 0x11ec563460f8d4e 0x32a4323c9450426) (w 0x3b12329c45f0086 0x19566c7856d090a 0x22741e1844d1bbd 0x8a46cd8d810b36)) (q (w 0x7dc2fb86ed110e 0x2b14353869d0d3e 0x12c4249847b0972 0x5f425587688cd3) (w 0x1a9c34e861d0dda 0x19ae6b787728957 0x5f461e89ed009d 0x1d9c3358322809f))) (q (q (w 0x12ac25d8925009e 0x19a45638ec5026e 0x19542bb8aef04ce 0x308c18884c30962) (w 0x3ab46c7404f9366 0x24d411443238622 0x86c24981f70972 0x19aa10dc311158e)) (q (w 0x17dc30e822702fa 0x15042cd88588957 0x4dc25586cd0dc6 0x1bc10d85231d8a) (w 0x70c0ee8349000e 0x2d0468a84f70a26 0x2bbc19185770ace 0xaa4169832f009e)))) (q (q (q (w 0x308c2fe89b30ca6 0x16040c181a9035a 0xc440f8839f0bb6 0xcda027c04308be) (w 0x9842fe806f835a 0x9845aa421b8622 0x3b3445185c68647 0x117e47c8042865f)) (q (w 0x158c25d85b119f1 0x1b8c370861d11d2 0x164465a844d0b3e 0xf1c27b84b11c0a) (w 0xc6410b85530aa2 0x117c1548261066e 0xe7c02185db0646 0x16cc3eb4323809e))) (q (q (w 0x3bd4085445f8b62 0x60c16982610666 0x10c19181ad0352 0xcbc702410b873e) (w 0x42c197cc230962 0xc8c0c181a9035a 0x42e027839f0086 0x1f7a191ceff0df5)) (q (w 0x158c255c5b90b62 0x17f621786930c3a 0xb4c19a820f16a9 0x398402146538086) (w 0x5b423d81768cab 0x121423c81728cd3 0x35c06a82731572 0x195419582110cd2))))) (q (q (q (q (w 0x1de2195c043156a 0x3ac43d7465599f2 0x10c46688e9a8cd3 0x7740498691014e) (w 0xa44004800b0c96 0xfb42b8826704e6 0x113433480f30bfa 0xfac2618591196a)) (q (w 0xfae154839f0bb6 0x13cc00584c317f5 0x8c0ee83650126 0x144c1f280a70156) (w 0x164c20d834b069a 0x24e70285db07d6 0xe7c2c8844d0c45 0xce410a809287cb))) (q (q (w 0x97c70283e5066e 0x10c702832b07ca 0x13c085865303e2 0x1f640fc884e8127) (w 0x24e258809283e3 0x12e412485c10e25 0x25b434e85490a82 0xc1c2e3861910e6)) (q (w 0x2d5c27b8c231366 0x12c47028623088a 0x60c0d481ad065e 0xe7c021810b0126) (w 0x1247704093809e 0x8561698d4e8217 0x184c5f78a611d99 0x4dc0a684b10cb6)))) (q (q (q (w 0x97c1038c2305ee 0x10c5748215061a 0x42c0278093073e 0x13e2ed804f0126) (w 0x380a049c5b90fa1 0x16c441b4215809e 0x13c41780430b02 0x23bc110432b842a)) (q (w 0x36ec0bf86190c6e 0x86c4188d1f10ca 0x8543dc882f1016 0x308c027876b0306) (w 0xe7c021832b035a 0x8860248db68437 0x13c10a832b0436 0xb342e1404f8bb6))) (q (q (w 0x113409e866e842b 0x1dc438588210ea2 0x12c43eb881110a6 0x13c1668ce28437) (w 0xcae02182610086 0x25b434e84b3193d 0x4f430c88730cde 0x1d442b1821b0492)) (q (w 0x204442787710e16 0x183c25d421b8fae 0x1bec3e782490bfe 0x12b42dc87cd0fb2) (w 0xcac4d981830436 0xe7c10a81ad1846 0x13c02182cd149a 0x39ec2eb42158962))))))) (q (q (q (q (q (q (w 0x9960d682648437 0x12ac3eb85b310a9 0x1bca10ac2150657 0x1d82197c61317d6) (w 0x1cf21f2c7cd010e 0x10c0278261059a 0x57455143eb842a 0x25a4188809f01f6)) (q (w 0x327c3b9409f859a 0x2b1c0be84930ece 0x84c2fa88e9026e 0x70c1138639128a) (w 0x6b4611809f054a 0x32a419a823f0306 0x13c166839f0622 0x27e1f582150086))) (q (q (w 0x144e16681ad1a9d 0x1d24404849d1b45 0x37407f88231052 0x160625887028a83) (w 0xb342ed810b0671 0x10c18682148217 0x3fc2a087688b83 0x5f477987788a83)) (q (w 0x17d447481370972 0x70c1138639128a 0xcd40248541054a 0xcbc085823f0b82) (w 0x27c28989b31846 0x176c10a8a4707d6 0x10c02782cd073e 0xce2085ce03013f)))) (q (q (q (w 0x10c2ed8ca90442 0x10c16688f8842b 0x88432380488443 0x42c10a84b11036) (w 0x176c02782cd013e 0x62c51640438086 0x13e2d987d08093 0x1d2a04fc49d193d)) (q (w 0x16cc3a0410b830e 0x8866f887ce842b 0x1c821f5c30d1711 0x1c5a289c1970322) (w 0x2e222a0c1970346 0x97c37745c18356 0x6ba2e3c1950322 0x62c38a45fd84be))) (q (q (w 0x66439c45ff8322 0x2f722ffc5ff0e2e 0x16e43e646138d3a 0x191e1e88a268c47) (w 0x1b9e4088653973e 0x21c1e8813d1451 0x1c5439887250e3e 0x1bde1108dec8dd3)) (q (w 0xcca39dc25f0665 0x10c18d83350bfa 0xd54423475d843a 0x204c31186e68f5b) (w 0x1f642dc884e8c47 0x188e31186530dcf 0x1f6e10e80430dd2 0x4d63ed82610269))))) (q (q (q (q (w 0x2e5439a84f90e59 0x3b9468a8eeb0ca6 0x175c78184c50a46 0x2bbc23d829704da) (w 0x33542ed8135169e 0xb3c18d821d0086 0x9b429341358eba 0x14b441147db95de)) (q (w 0x12ec24983d10bae 0x5f4439869d096e 0x202404387db0442 0xb3c66a831b026a) (w 0x4d610e80430eba 0x886392845d102d 0x9da09ac4b10269 0x1d8213bccb50636))) (q (q (w 0x4d413b475d997a 0x4d610e80430bfe 0x23f23edc9b31139 0x17542bb87db0356) (w 0x194c42c47db863a 0x1f6c66a8735104e 0x173c10e804319aa 0x12a475285d70a5a)) (q (w 0x9844cb47db863a 0x176c11585c10a5a 0x11743ee422b863a 0xb3c25887da90bf) (w 0x89a3edc1350552 0x219e2fb861d1cbe 0x8ac10989b30435 0xcd40d586a7063a)))) (q (q (q (w 0x308c433831d0666 0xcd419981ab047e 0x86e09a831d0fb6 0x86c0c185c7066d) (w 0x4d418e821d0086 0x97c379413584ee 0x86e0c181a1066e 0x1a9c30e8b9f1e49)) (q (w 0x12ec2278f248457 0x144c39084210456 0x1d8c3f1821d0086 0x26cc25d4135826a) (w 0x9de27c87ea8457 0x1bba210c5c10de5 0x217c38f47db8b82 0x21e6258880890bf))) (q (q (w 0x224639b8b9f0ef1 0x1c7c3bf87cb18f1 0x187444885b30ec2 0x308c0bf48a58d4e) (w 0x1d9c39280e50b82 0x554353861d114a 0x22962e0871082ab 0x221c2e083031a05)) (q (w 0x22943ed8b9f0c2e 0x12ec15483d30842 0xb3c2778155096e 0x5560b0821d0086) (w 0x1da2181c4b119a9 0x108643c84b10dee 0x13be2588deb1051 0x12dc353861d0841)))))) (q (q (q (q (q (w 0x2e7c38f46f789de 0x187444885b30ec2 0x30cc50547db8d4e 0x1f6c3b388a58e4a) (w 0xc0c37b86a70c3a 0x1c52459c21d0086 0x224424e8ef3173e 0x1d5a45bc21d0086)) (q (w 0x127410a48b9893a 0x2062255c4ab10aa 0x12da45dc747093a 0x55445984ab8956) (w 0xb3c10e80430606 0x171c10d871682ab 0x55410dc183066e 0x31420aac21d0086))) (q (q (w 0x2e8439245c790ce 0x308c2e387db0ece 0x87402186a70c3a 0xf4c2c048c9847e) (w 0xf4c1b6458190f2 0x24ce00183f49253 0xcd40d589290219 0x10c18184bb1a06)) (q (w 0xcd40d58183043a 0x12cc130852e9253 0x160436684bb0972 0x12ce611823f0b8e) (w 0x12ec297c2611365 0x13dc4d9893c8b8f 0x171c2278ce904c2 0x87402188670d9a)))) (q (q (q (w 0x31da2e3c429047e 0x1c5c3798767089e 0x308c49484b30b8e 0x6ac464821d0086) (w 0x55419983350306 0x216c24e87528967 0x12dc37488bb0ca6 0x1dcc7798c9e8b8f)) (q (w 0x17f2374c7790ece 0x55419a83330966 0x25120aac21d0086 0x87402181af029a) (w 0x12ce19a81550e76 0x17f639b844f1051 0x53413085db1d79 0xb3c11585811d9a))) (q (q (w 0x2182115c4bb078e 0x2c5c42d45819172 0x167c2ce84f70b7a 0x22dc30b88870b02) (w 0x170427788bb07a2 0x12ec25b83c70456 0x87402185db0606 0x12cc16782a902aa)) (q (w 0x12ce2d8872e8457 0x255c7758b9f1122 0xbd413684b10a4e 0x1c9407288788b03) (w 0x17060be817b010e 0x10c2c081370cb6 0x8ac353861d043a 0x874021821b02aa))))) (q (q (q (q (w 0x335c45d84b682ab 0x12ec5b385c68437 0x87402185db0dee 0x1c5404f87308457) (w 0x208c2778c9e813f 0x27e2fe809f089e 0xd3c24e85871d71 0x2c541e383e10972)) (q (w 0x86c2fe809f0aa6 0x87402185db0962 0x6bc1158445155a 0x27e10e80430672) (w 0x1de43748ef3149d 0x1c7a04fc5db013e 0x22945cf8715027a 0x18742108cc70b82))) (q (q (w 0x874021809f0d4e 0x55410b820f0632 0x22cc18184aa813f 0x86e18c821d0086) (w 0x5541868155013e 0xb3c186821a813f 0x17fa04fc155013e 0x874021809f0632)) (q (w 0xf4443f409f82aa 0x55625b84b90442 0x6860ca81a10e2d 0x68437981910ddd) (w 0x8ae1bc88188437 0x4d404f84a70fe9 0x113c5028b9e86f3 0x1c8425887e50fc6)))) (q (q (q (w 0x87402187630a26 0x1086105817287c3 0x1f9417a82f70232 0x1d0c2588313029a) (w 0x1fd42ed8493093a 0x129e0f181d28233 0x4d404f811907c1 0x3746d1409f86f2)) (q (w 0x4d612f852e8233 0x4d418c81ab066d 0x4341e9821506da 0x43210ac49d0976) (w 0x854086c10f0fb6 0x64436986f2842b 0x8540c185ff0342 0x43425b41a1821e))) (q (q (w 0x644664410d8342 0x28ac686410d821a 0x21c329894f10b6 0x1de40d0c1911032) (w 0x26cc683410d821a 0x194c42b42159846 0xdb62278191102a 0xb3c1bcc26d125d)) (q (w 0xc8404f810c87c3 0xc6c711410d889e 0x1f62255c58502d6 0xdb42db87cd0ca6) (w 0x43c0868d870956 0xb3c22784290322 0x644515862289df 0x14be190809f089e)))))))) (q (q (q (q (q (w 0x14e22c0c355129d 0x177410e852f1b0e 0x17060868321013e 0x175c4e884931131) (w 0xc6c52f852d0aee 0x14bc29c844f0b22 0x64410e85c10552 0xc8404f85dd09de)) (q (w 0x330c0d7410d821a 0xcd4199825f0426 0x177463f8d3289df 0x204432983068a5f) (w 0x113c0c881a10b62 0x1706190809f0a5e 0x17022e3c02b13c9 0xdb22e0c10d07c2))) (q (q (w 0x21c2c046238b5e 0x16bc40a88490b03 0x27c0d086231456 0x170422781910642) (w 0x12dc2498c7a8343 0x4dc50588730d3a 0x64413688bf05ea 0x15322d7c311089e)) (q (w 0x194c427454d9962 0x6441b685b51dd6 0x6842d7854d089e 0xc44277410d821a) (w 0x1f542dc88448343 0xbd45698ba686db 0x16be0a684a9198a 0x29441a785a116d9)))) (q (q (q (w 0x273a2e0cce7171e 0x17042c989dd069a 0x23e41998319035e 0x342c61f83fd04c2) (w 0x5522e0ca2b0986 0x4dc249817b1146 0x139c2ba41558912 0x1252329cdb10c47)) (q (w 0x1384431449589b6 0x13ac22144e199a6 0x10e427844eb854a 0x30fc27085a1053a) (w 0x12561fe8653092a 0x1242270c623053d 0x1074257415582aa 0x168622282150356))) (q (q (w 0x218c1ae84e51bad 0xe6403089cf0b42 0x138455188f902aa 0x2b3427580dd092a) (w 0x177429c8d0b07fa 0x1386190809f043a 0x5fc0bd80871865 0x188e20b8a808b43)) (q (w 0x164c1a68423139d 0x4342e084e08ca7 0xc8404f810f0322 0x184547847689c3) (w 0x110c21f800d06ba 0x9bc14c8acd1b3a 0x194c2b685710986 0x13841678d0b07fa))))) (q (q (q (q (w 0x4340878321013e 0x170618c8b7a89c3 0x5d2274c4e90885 0x1b4a034c31900d2) (w 0xd3423b41758356 0x208c66a8cf48ca7 0x21cc081869d1012 0x4dc061817b001a)) (q (w 0x14bc1868dc105ea 0xf8613680dd07c2 0xb3c69984e70985 0x14be13682a113ca) (w 0x321f0c5dd07c2 0x1382369c1010206 0x43c190809f07c2 0x281a1f0c10d0322))) (q (q (w 0x2eba270ca090732 0x21c61546e9859e 0x2d2401a8c0a8def 0xf8414640358d9e) (w 0x1b3e1e88d0687c3 0x208c4048715810e 0x1f6e29c85dc8e77 0x219e34e83d318e5)) (q (w 0x361c14c8bff1c09 0xc8404f85dd18fe 0x155c4688c9090f3 0x209c288852d04c2) (w 0x297a288ccb10636 0xc6c154852d1d1a 0x14cc43c85111b0e 0x1446190809f0bba)))) (q (q (w 0x14b443cc47f158d 0x9b41888a0d05ea 0x27c2ee8c7f0a22 0x4340c8854d0642) (w 0x32c42c8451187c2 0x9b463f8bfe90ff 0x335443f854d0bba 0x27c658851108ba)) (w 0x14461f0810f0642 0x138c25584950549 0x4959b12 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(12,8296332496021207130562548075782162),(26,599232500034174211926862971030),(33,14966702233),(36,10551974491763392094230),(39,12483272800),(40,55497418957532510145617503549334413330),(45,1071953480082833547),(50,6862891410292029530143),(52,8117436673482283974795),(54,1116994973847191595),(55,869298093987930257),(71,846779546565058707),(72,117659959230615),(73,12483125344),(76,1062946280492335165),(79,1004403328727646255),(84,115459056443467),(91,465561775529117575319551556915063255744546),(95,134700644655253),(96,138551350878272),(132,4464548965583463874585),(133,702614320642777105),(134,58337422741633831140581401),(140,373892047597671681192955740191),(142,26296534923593984359268377),(143,623997043402050974995499638963),(145,16624574905800796888285198),(154,106114751144017),(161,34457485285851971472023562),(170,41210936197346121962327582546363408406),(173,2028404385679464256615426952339462),(174,16980074635),(176,16912957518),(178,702614873418768417),(181,9187577548526832779416),(183,139102986543292),(186,12953297041),(198,79167052046361),(206,108202698242195238399959087),(208,1139516821147680920),(210,12886081569),(218,10551893420373096783894),(222,194621209395299),(224,1819509228529057826),(228,8523413698179507732623),(230,255045873673483133110011969546),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912192706764806),(240,126456052375695),(244,1139513520397893766),(248,1080966172666880043),(253,2170465435547780508135207559380998),(254,66800826302568819349110920),(266,594254743765553351509401657366),(269,83572548182049),(272,1116976276981882958),(273,50180425894264476946820393908146864162),(277,138554572120142),(296,1071959527396614286),(306,1085473625417654417),(308,11289920815357093109778),(315,8486367031562886520896),(326,2064626),(356,138551015956659),(372,68623707732133345900019043124610875426),(383,1022417731935420554),(385,136354408366169),(387,16913399920),(389,113643491624268673533354039),(401,12483428368),(405,2064570),(407,85771571437601),(419,14794739153262386675778),(428,12027736546106405347334),(429,12027736550504451858438),(438,15436562534),(444,1094480824873975991),(451,9150404801458388541468),(459,1486246156249423882),(463,1425454),(466,1116992768381034553),(467,4103816289604221638392339583088330153618685962),(468,103366643802259),(477,138550948528144),(496,76169447903146151170531353),(498,102258474082319),(499,8892402629995918885040),(500,16107839632),(501,106115422748817),(503,156546505898354161178027518096747805097990),(506,1522279351851835410),(518,931043344219167655751412285492),(519,1396214294466838550),(523,133605831155925),(528,8117414163181131243674),(531,134702188167317),(533,1139544311354515643),(539,8228225254555254980759),(559,1523837),(560,136903762043084),(561,119311441690777),(567,136354006221005),(569,136354006220952),(570,511805285337479959051515661745160391819330),(579,1071983720074371111),(586,5132066197314498862329139012493464),(591,7084252339176946802719),(593,139104933011656),(595,10847144912193310744582),(597,76473745663666372805591192),(598,1982650),(601,10201571352),(606,846779546028187787),(608,526953045662433298),(613,58277270642703),(622,133606300901530),(624,4503214928789747580831528391008278),(628,69823841904471627846181014),(629,591805162435817274344616681622),(631,1139516821214789784),(640,13282160193960348811304),(641,13282196222757367775272),(642,8929224051753341321418),(648,72844901899205920940089369),(649,864774697848676383),(659,16242098262),(660,1540347076943732806),(663,76171292829807887213060246),(670,871584749912597875665628561425),(672,83569393803297),(678,139104463233217),(685,13208395741161340067878),(687,14942159955973048975366),(688,886468435529128895567408848966),(689,10552375365461575737391),(697,9335147000266197999803),(700,100059182391311),(703,869262905857409130),(704,255042247670909137507758366745),(705,13724936101522781667380),(710,1139547061408899260),(712,16644522104),(715,1020099166546597742856454406176),(720,86445058993828788485480470),(727,76473487314673748361568413),(736,106115221397649),(737,139101174431904),(738,103366643630219),(739,8965959893569615552647),(743,1523790),(748,76473708738656327737770163),(751,14351864145614343323654),(752,1860017436120989718),(753,14499438098204019736582),(754,163425615864559321056148537350),(755,1747451634491129890),(756,282280554242613596177530372114),(757,15089733908562725388294),(758,1769969632627982370),(759,1842027226665910306),(760,3449143),(761,3023169),(762,3514655),(763,3547439),(764,4464580488031405129753),(766,9298122867041077305433),(767,85772108308513),(768,3481873),(769,3514641),(771,3449113),(772,3514649),(773,3547417),(774,139100771532939),(775,106691651544554202632413198),(776,3416349),(777,1855604549021794336),(781,1116998272918749241),(782,3547423),(783,1805998429646946338),(784,14499591248083033849922),(785,9298276039463033053394),(786,3187015),(787,8228094636420488282251),(788,3186983),(791,3350823),(792,139101174235281),(793,750248187656341085507639566350),(795,3481903),(797,34155991687194967395319822),(798,3579060206902842753046),(800,282270278373146871828672757766),(801,3055923),(802,2892087),(803,10588940058399395668000),(806,3547447),(808,3350841),(809,1117012018358452376),(810,138548935098401),(811,136355885244595),(813,2064414),(817,3547457),(818,3219829),(819,2028448957264014187361744988487686),(820,12483739702),(821,1080943078694838302),(822,14942313105852063088706),(823,3579064710499651502097),(824,15052993570294320398402),(825,3579060201952221806617),(829,3023183),(831,24181431311140196295327758),(832,3514703),(834,3187027),(837,3383639),(838,3449175),(840,3514711),(842,132505379938449),(843,8523395679382683197575),(844,1544791853705740358),(845,2454419176951518759556780883509282),(849,279807093454708262015361998880),(850,837771247530205330),(852,7627097171416228316220263823319101),(854,3383655),(855,14161502355),(856,3481959),(862,277330306866276256178634031138),(863,29319845686869884500394006),(864,11806208973589243494429),(867,842259452317024390),(868,8892402621749313249456),(869,1099011914909311159),(871,279803768576604355822398652430),(873,118209782145162),(874,14508844000472858901004305),(875,133603213631642),(877,1896081971361808440),(878,12550815898),(882,1089988771796639931),(883,16107651184),(884,9298280542513307066551),(885,1950089428668399638),(886,3383631),(891,279803768576604378913216659487),(906,279803768576604364068803043350),(925,4868308172532913184452136126373910),(926,106115422945456),(934,1121528813870317752),(942,16241868830),(963,1292624905967648790),(970,819738705199775883),(982,8855473044873370263623),(1005,131956832190638),(1045,10552181672741024563231),(1071,9150422813660022513722),(1073,133605160050886),(1074,783705507583754289),(1075,13023838208638473871374),(1076,12322934001327489499206),(1077,196819561537603),(1078,196819561537571),(1079,14832836817),(1080,11142049619144025038865),(1081,3383583),(1082,2629919),(1083,1445673074652561430),(1084,9335115466820522827931),(1085,1117019159009239136),(1086,1445681871819456526),(1087,1139543209829417080),(1088,36574286156398625823326246),(1089,1292568830941724704),(1090,102816283074587),(1091,3449209),(1092,299615645461891771489036132384),(1093,1445722008624889912),(1094,36574286156377732283760672),(1095,1117012018828288152),(1097,29319845722916825407553568),(1098,3383599),(1099,3088671),(1101,299615645461932312132019552281),(1102,36574286124865180886564896),(1103,12986944725439260139551),(1104,13872496542763753201752),(1105,2892063),(1107,3088695),(1108,450656116691009473866453155854),(1109,36573843430029008950460454),(1110,1080943081916342302),(1111,119311240405195),(1112,96723400612527874823880736),(1114,1116992773347090489),(1118,828762948495417479),(1119,1094478076094898346),(1120,11806425149669892284448),(1121,14206428078128464511811598),(1122,8191322754810400415879),(1123,999920077112467595),(1125,188022327369750),(1126,1094477525801844870),(1127,11437526296992653131814),(1128,999917328803635350),(1129,1364608281359892494),(1130,14206428078128464511844366),(1131,10551974489564368805902),(1132,16980541611),(1133,8781695141208057634991),(1134,1121523864993988761),(1135,1139547611231568050),(1136,1445673074652528654),(1137,19647258394216945615552526),(1138,851266649557827642),(1139,1139513522008596634),(1140,3514721),(1141,2892097),(1142,1445708812874547232),(1143,3481935),(1144,255041945181199821217651351566),(1145,1292586425543950368),(1146,10537361542),(1147,106115557163168),(1148,12953518240),(1149,247613398103517356856889901090),(1150,139102986444960),(1151,1445681871819423758),(1152,3383607),(1153,36574286156372784414244886),(1154,36574286084320138514333728),(1155,2629943),(1156,1544765462205054998),(1157,1292563883072208918),(1158,2810143),(1159,26599578080260235488083990),(1160,3088727),(1161,2547999),(1162,133605831188693),(1163,1292563332980850710),(1164,1071953480082636939),(1165,106115489980576),(1166,139101174358176),(1167,9150548936445525671993),(1168,1040432131183337622),(1169,16980353224),(1170,1117010367546597430),(1171,2892119),(1173,14315123807345938333762),(1174,1139547611231617208),(1175,106115422945458),(1176,1139516821147631770),(1177,1522279351851835399),(1179,842269349062525062),(1180,999917878961684627),(1181,1139547611231699122),(1183,19647258394225192422604814),(1184,2892111),(1187,1139547611231748312),(1188,2744607),(1189,2941271),(1190,139104395731104),(1191,26599578080260235488075790),(1192,869297544366366874),(1193,1044962120432017583),(1194,1040432130981970062),(1197,8486340029205837258813),(1199,13208413754460270542886),(1200,19647110820264355939139598),(1201,14508844000472858901004302),(1202,9150670558927857172656),(1203,1035930179346415643),(1204,842274297670213779),(1205,8892402621749917253808),(1206,3481969),(1208,11806208971939372072977),(1209,67103316034431699526033558),(1210,118211661627592),(1215,247607957051741242705001398278),(1216,13872496542762679066649),(1217,102816283836477),(1218,1116998267818156087),(1219,19647258394225192691040270),(1220,96720965453179301778620448),(1222,1116976274834137143),(1224,999917328870719511),(1225,13872496542762075086873),(1226,13208332681418425950255),(1228,96718529974000387191210001),(1229,864757652734271518),(1230,1139532765609935048),(1231,136355885498585),(1232,1445686270402904086),(1233,19647258430258388293386262),(1235,999920077649698963),(1236,130854568714382),(1237,9335169527061367455956),(1238,1103514963975757970),(1240,1085497268072161425),(1241,131951059804241),(1242,282280555201983913344918634514),(1243,1693488158186602552),(1244,1693481561116835896),(1245,1139544860908855483),(1247,869298093920878737),(1248,1116998270905163831),(1249,133605092835482),(1250,3449191),(1251,999917328870465671),(1252,121510599164104),(1253,134704738697353),(1254,15906463915),(1255,122060556353740),(1256,13872496542762007986201),(1258,1693488158186733624),(1261,16040878255),(1262,136355885326525),(1263,7121163874714264961163),(1264,9150454358654328242328),(1265,8539496118570289373311757392994342),(1266,1094477526070509718),(1267,1094477526070542490),(1268,106115422830746),(1271,12987016787981636993041),(1272,1094496769738989718),(1273,133605831123122),(1274,1094498969164882074),(1275,12986944727638752886809),(1276,999917328870744214),(1277,1400655221998616608),(1278,19647110851799450076315670),(1279,6715398548333900587023),(1280,26599578134303431016529942),(1281,16980541660),(1282,1292586425544015904),(1284,122059885224090),(1285,10551929440923711389721),(1286,1094498968359362743),(1288,16926990841650492131688462),(1289,11806479192865420607517),(1290,23879015370781403396653070),(1291,9187564047074940551344),(1293,1544788004408262688),(1294,29319698144468883111936022),(1295,869298094524833945),(1296,37783396393906147640672288),(1297,62480206769723252257225476491819876377),(1298,13691871403),(1299,1292586425275514912),(1300,29319698112917294823981070),(1301,16175128798),(1302,10551803340134145040406),(1303,139104933011676),(1304,1589814654229102662),(1305,29319698112943136233275424),(1306,1292563883072307222),(1307,16926990841650492131721238),(1308,29319698112917294823981078),(1309,13577312604388730871887),(1310,26599578080272879938953242),(1311,8523395679932774801543),(1312,12987052816778052313120),(1313,999920077246775434),(1314,55917283791708376690819104),(1315,869297544769020057),(1317,8929066404872709161106),(1320,8486502191785355919560),(1321,1589788262728417302),(1322,37782510927659966457446429),(1323,869295894964674705),(1324,1117010367009726510),(1325,999917878962176135),(1326,6493974576207536177288),(1327,139104597450940),(1329,13577312604388260962352),(1331,1035929081647349934),(1332,10551929453568162258970),(1333,36574286124867380446887992),(1334,2515308503280075497729613917339700),(1335,13208413754460270772294),(1336,29319845722928921511723030),(1337,1094498966614499475),(1338,8781695141208057888968),(1339,1121530463808970968),(1340,8191327264457543041159),(1341,1139547611231781084),(1342,8929224051753341321420),(1343,1139547611231781064),(1344,9298276039463033012434),(1345,36574286156395326617550880),(1346,1508759207657734176),(1347,29319845686895725909377038),(1348,240188175867049786649616834577),(1349,24181431293125797785845777),(1350,29319698112943135964528654),(1352,999914579554689163),(1353,9335174031211086110920),(1355,3579060207452397232153),(1356,11437373169657520209951),(1357,139104530301141),(1359,36573843362462369485094944),(1360,100949475365906288218857546),(1361,98416425255046),(1362,1121528814205984976),(1363,10551893412126692425745),(1364,96718234826095207838384153),(1367,116560246309013),(1368,8296213655892576140887563882962958),(1369,9187573055923462799573),(1370,106114684551325),(1371,569517706854719653708798541972),(1373,4888650045273050160963861810184224),(1375,34155069322960886986653713),(1376,8597223194669492920498),(1377,1040432130444902538),(1378,1139516821147566234),(1379,1139540462862344379),(1380,1094477526137757862),(1381,26599578134303431016529945),(1383,1950094376806318112),(1384,918845936964616346),(1385,1139532765811146906),(1386,1139544860908806301),(1387,12618009843415447429145),(1388,8781442908838840983698),(1389,7626978369070845925781767211909152),(1390,8357145114802306061043868258205728),(1391,849303339624973870246088081440),(1392,85222285721734),(1393,1139547609688015048),(1394,5821648315285725622554399351242777),(1395,118207768879242),(1396,106115422879904),(1397,132504104689824),(1399,1139533313889231026),(1400,819738700904062999),(1401,1139547610761756872),(1402,122059347435547),(1403,122060555247643),(1404,34156139337730741036646417),(1405,10552235715936553009183),(1406,34155991687204313848217632),(1407,869298094457725081),(1408,999917328870269063),(1409,139100771729562),(1410,29319845722916825340444701),(1412,102816082534554),(1413,1094501167382618295),(1414,1139516820409286813),(1415,1085494518957662409),(1416,1085473625686147217),(1417,14832697501),(1418,1085498367919333552),(1419,8892402627796627103889),(1420,76473524203656097062863002),(1421,1094478076094660755),(1422,1139544311555875029),(1423,131406405189836),(1424,7261830577983853547571568783458310),(1425,103375628089503363965288518),(1426,1121502422705299632),(1428,139100771664026),(1429,62871706699349633019265160),(1430,297137347494842340577020018722),(1431,111225344855148633803726895),(1432,9150688559029829476539),(1433,1949911),(1434,8966117537701804040345),(1435,1139544308938367130),(1436,123616834470152191827386402),(1437,103366643826845),(1438,1071983720075436198),(1439,139104060407995),(1440,8781695141208057626798),(1441,1950141653927059482),(1442,1139544862318362829),(1443,76473524199153047258488986),(1444,8929061901822569136274),(1448,8781695141208057913558),(1449,136903761952921),(1450,1121502421899804825),(1451,1121523865061171353),(1452,11806479192865622130720),(1453,1094496770006950035),(1454,2064462),(1455,1089974476467519658),(1456,842273746773524627),(1457,12886425664),(1458,139104060407965),(1460,1139547611231625431),(1461,133605830877331),(1463,10551929453568162258958),(1464,1950162546862784544),(1465,9335174031211085889714),(1466,16175096030),(1467,10551785325185745502233),(1468,130307027779789),(1470,1121502422705299616),(1471,117269494144199087408611362),(1473,1094478076094898330),(1474,121510599155912),(1475,999920077649633427),(1476,106115489857681),(1477,8966117537701804040339),(1478,1121529913046376658),(1480,1094496768799236243),(1482,34156139369260888915304480),(1483,12987052816778589241376),(1484,9335169527061703000269),(1486,34155991763778151360233489),(1487,86441406191725022686732313),(1489,9335174031760506552529),(1490,16926990841650492131713038),(1493,139104597016753),(1496,34155991763778153507848224),(1497,786491),(1498,116009685147786),(1499,846779546028163211),(1500,819708462857895969),(1502,4612122915974116933661),(1503,16617053857906804222867422093791944710),(1506,12550627462),(1507,102266796220470),(1508,1071959525383323694),(1510,123615100291544634567647238),(1512,122105197422654854925770786),(1513,106115422830749),(1514,8781442908838572466311),(1515,12654903332112488210463),(1516,130853629116558),(1517,122060556288147),(1518,1585388571379564576),(1519,29319698112943136232964110),(1520,1080963972637270070),(1521,1094498966815457414),(1522,103366643761299),(1523,1085498367919390909),(1524,100617327452256),(1526,1139532765609918618),(1527,16913186902),(1528,139104395952285),(1529,4827785482278861670450123736801302),(1530,1117025214578606255),(1531,114912589840528),(1532,6899906535768877908119),(1533,8966135548799832473746),(1534,8818512056613516525702),(1535,133605831139506),(1536,8966135551548611543186),(1537,8597218681173656813710),(1538,1040432681274695830),(1539,71939609680754869359984774),(1540,1040449725651321031),(1542,132504104689848),(1543,1049460773398061206),(1544,1445686270402904102),(1545,134706416558269),(1547,599230082293228958457462407307),(1548,1035927976296177703),(1549,9335146998065966678170),(1551,9187564047075276095689),(1552,34155069304946488477171729),(1553,9664061455),(1554,12322888959833724805134),(1555,13577312602188029632529),(1556,9335174031211019157688),(1557,34155733468823776722681870),(1558,12617969311018801094687),(1559,1188999232510689289),(1560,117653515919375),(1561,102265051004955),(1562,1080966175620202523),(1563,16912220219),(1564,16912957536),(1565,12987070831177165439005),(1566,26296202859679909463449614),(1567,134156727894231),(1568,12322934001327489499150),(1569,105557411618831),(1570,1139516821147066461),(1571,6715407572583371096198),(1572,1139541012752597202),(1573,8781496958631842013354),(1574,1071960077957988527),(1575,8781492448984833540251),(1577,1139547061408858300),(1578,824256600088977543),(1579,1135043461848514738),(1580,1085464278964977830),(1581,36574286124867380446691360),(1582,8486466149785069477952),(1585,1139543759182545066),(1586,139102986404011),(1587,139102516641963),(1588,1139547059328016539),(1589,1139547061341700271),(1590,1071959527396688014),(1591,36574175471427282584936465),(1592,1085494518353567920),(1594,122059884806282),(1597,1139531664957333675),(1598,846779544618786955),(1599,16175194339),(1600,1139547611231781052),(1601,819711762869313590),(1602,999910180568653971),(1603,67103352950441142543122578),(1604,8523413698176957669511),(1605,96217066512527),(1606,8781690611767021273263),(1607,71939314343690258917744806),(1610,1121530463741853880),(1611,9298280542513844240568),(1612,1121502422637977753),(1613,1982494),(1614,130307094601894),(1615,12987016787981905813536),(1616,13577348635934797389872),(1617,11806425149670160719904),(1618,65289410719586457463455889),(1619,139100771664029),(1620,1139516821147680944),(1621,1139547610560651485),(1622,3925385817382702699704222881551757502893400078),(1623,1121528814205984944),(1624,139104932995265),(1626,1523742),(1627,914332989407846546),(1628,1139547611097538781),(1629,16241221662),(1631,139104597115068),(1632,963872585039691799),(1634,999920077649698973),(1635,16912957470),(1637,1139543211842691217),(1638,1121502422638190768),(1639,9150422813659485626426),(1641,1121523865061171383),(1642,136353804386393),(1643,963853889651286094),(1644,684613670324084766),(1645,1445717610041507888),(1646,8597218688323234226386),(1647,83569997979735),(1648,1089954680358510679),(1649,139101174431920),(1650,139101174431919),(1653,6936818041062713122950),(1654,15503966383),(1655,122056126210131),(1656,9150454358104572559512),(1657,100059182276625),(1658,12987016787981637378080),(1659,119311374590104),(1660,1134992876326101023),(1661,851277098341679246),(1662,963149692244623915106269544454),(1663,549710364953938369084457599111),(1664,9150454358654328373400),(1665,1134986279256858705),(1670,1135033558256771143),(1671,101167351849095),(1672,56630687883294),(1673,8781442908837834277003),(1674,9150666055327894225062),(1675,1044962119425318983),(1676,62128917192734),(1677,9298276032309361516649),(1678,8781564506578871468171),(1679,79172421288017),(1680,1117019159009247337),(1681,9039904513996642492566),(1682,819740354534367366),(1683,128103306305670),(1684,995384038738034832),(1685,465521978879489530049099808910),(1686,837726161378795578),(1687,1121528811319943351),(1688,846779546229465235),(1689,9298276039463032807607),(1690,139104395952316),(1691,66526426882078),(1693,1040455772025438313),(1694,584369360696268334558463787146),(1695,106115422945455),(1696,138554908754131),(1697,1089950282312196177),(1698,819684821075894287),(1699,13872496542763753201720),(1700,1094496769738989703),(1701,123615100178952994481725446),(1702,999920077112828061),(1703,106115422945440),(1705,102816283967627),(1706,56826413432934087078944921),(1708,1071959525987303470),(1709,842270998262898835),(1710,1094477526137757831),(1711,118211594469526),(1712,9335169510015715664027),(1713,8191349782456284315798),(1714,1117012018828206232),(1715,8560311685525890449543),(1717,8781474434036232470663),(1718,1139547061408465073),(1720,968375087236792467),(1721,1040432681274720431),(1723,1135044011537268920),(1724,122608969900166),(1725,133605092581515),(1728,1035927975088218151),(1730,12987597757831394820128),(1731,139104395731128),(1732,1139547611231748280),(1733,31133418915283601272815641),(1734,1139516821147631786),(1735,1139544861982597307),(1738,963870386016215063),(1740,255032272593907155633241767950),(1741,9150620988537844391975),(1742,133605092442262),(1743,133606300901577),(1744,133605092892873),(1745,279803768724178316658479456278),(1747,12322780866295170981919),(1748,100949106358957323512569887),(1749,11437373169657520111647),(1750,52780920479773),(1751,11806208974138932191257),(1752,1121502422369714342),(1753,23878056036510077672480790),(1754,16913416288),(1756,19647110815760756311769105),(1757,122601989398551),(1758,589316285113278448538756702378),(1759,1094478076094898315),(1760,1094480824873967755),(1761,1099011913835569335),(1762,279794095952431733781381193750),(1763,1067480120246591663),(1764,963849490866233359),(1765,117660629778465),(1767,123617277192009961460531234),(1768,112736502093620529255030818),(1769,102814740267142),(1770,123315045737123898500644930),(1772,10847144907794660253719),(1773,963817602411651087),(1777,8781690634858845749391),(1778,46849454592792328503812110),(1779,963823652342865937),(1780,138550747488352),(1783,1121530463808970936),(1785,122059885199453),(1786,5111783786199394620848090802684006),(1787,106114617417881),(1788,1071953480082833423),(1789,16175055023),(1790,1071953480082866215),(1791,792729753094307879),(1792,117570471175457090184601610),(1793,1523808),(1794,14362820694),(1795,963832448436281361),(1796,139100838830237),(1797,67797767492822911137718506662618742816),(1798,14362239062),(1799,9335137999663945719984),(1800,1099011914708263090),(1804,14905514202092173467682),(1805,133055268962363),(1806,1328616869145673762),(1807,9335174031209743712409),(1809,1139547611231649980),(1812,11437526291494759424041),(1814,12987052816778924843040),(1816,1085497268072161446),(1817,14757953769650516557876),(1819,62871263855890825760325768),(1820,122406174417886809864421391),(1822,963870386016665623),(1823,9003105606937009897651),(1824,1292559484488859662),(1825,9335137998564568301744),(1828,7969822186296535220247),(1829,139104596238397),(1830,1612380482799722566),(1831,8892402627246401388689),(1833,1121523314298642585),(1835,16616688747293212372292601788047179791),(1836,76473487377727443424665746),(1837,101167352037399),(1841,102814740201606),(1843,138555109081195),(1844,16913465464),(1845,11806461178467179749408),(1846,8194885798074592952549515871928352),(1850,16912924726),(1853,1585388571379499040),(1854,103366643802266),(1855,96720965439668502896508960),(1856,103916399640730),(1859,1116958680366063631),(1860,71939314343690258917744775),(1861,289712426013869455805281026054),(1863,106394769933687039560712224),(1866,1024096),(1872,16913006656),(1876,2064480),(1879,1139544862049951931),(1881,1071959527396614283),(1882,16644980856),(1883,62871559003796005113151628),(1888,1121528814340046993),(1895,26599578134316075467399182),(1896,1134975278972657679),(1897,9664700432),(1898,11806208971938969419793),(1899,11806208971389213605905),(1900,26296202859679909463449626),(1901,1982589),(1902,133057014005867),(1903,108202661326189092844003375),(1906,16242311280),(1907,15237406969485557424159),(1908,1139547611231781051),(1909,1982542),(1915,16241918016),(1917,139103187722418),(1918,1982560),(1921,139104395952315),(1922,9150404794861318774800),(1924,1860013037537542158),(1927,102816619585632),(1931,16242229350),(1934,9298239962829606625341),(1935,279803768724178326555694850080),(1940,123314123386407213708361757),(1942,16912449595),(1943,10469466140),(1949,206716307021912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa277c31b09dd 0x368405244eb87fa 0x18402e8c1b1396 0x10ec2b8825f00ce) (w 0x1394369815509c2 0x3742ee8bff07fa 0x37414c873b042a 0x13bc1678321013e)) (q (w 0x8a42538224842b 0x1a9c2af85f70c5a 0xf4437b84bb072a 0x37c07081f9010e) (w 0x1cec3e788211012 0x6443c287f91046 0x139458e847681c3 0xff421f844306fe))) (q (q (w 0x13bc167821501c2 0x644087828b099e 0x27c2ee8511021a 0x14e2070c3e10642) (w 0x177428881f9843a 0x3860708321013e 0x85621f8d650885 0x27c2ee84950b21)) (q (w 0xb3c2c844958642 0x125622e810f092a 0x38424a81f90bb9 0x14441f08321013e) (w 0x348c2c740e1895a 0x1abc10a4495933e 0x279440481db001a 0x5ec0be80dd010e)))) (q (q (q (w 0x124c25b86a70c3a 0x8346338ac71902 0x17c09b8321013e 0xc4445f826d05ea) (w 0x2e2c51f800c894f 0x129c640844519aa 0x43c10e8539041a 0xc8404f85dd0322)) (q (w 0x22fc13682f500be 0x384288810d0622 0xb3c27744a787c2 0x13be6b185d489c3) (w 0x35842938511892a 0x8341798ac50532 0x35b46298ca90a62 0xc8404f831109c2))) (q (q (w 0xf84070810d021e 0x43665a80e1894e 0x196a1f0cd190ee5 0x130c69944a781c2) (w 0x4340d084a689c3 0x60c44e473b821e 0x23641038577066e 0xf443bb8311117e)) (q (w 0x32ec51587730ece 0x83443c48918ee2 0x9b445f8a0d05ea 0x130c65d88798622) (w 0x1ddc22e87711122 0x129c39d82a9059e 0xc8404f80e1021a 0x43618c8a1e81c3))))) (q (q (q (q (w 0x2132253cc230449 0x1cba39dc7d50b66 0x2bfc448c71f0b72 0x226619580e1063a) (w 0x30a2452c0e11121 0x142c25148b3859a 0xb346c488b30947 0x13ae07f84ea9167)) (q (w 0x229443f88b30b21 0xb346c3487f8656 0x13aa45bc32b114a 0x191a275c5dd059a) (w 0x213c2b18811089a 0x1bea2b1c5b91c0a 0x8fc1248339035a 0xf4422684bb0c1e))) (q (q (w 0x1f5c3e683e50f9e 0x226427585630fb2 0xc8404f88a5059a 0xce2275c8b710fe) (w 0x9245ce456384be 0x87427585388c8f 0x22dc190809f0bba 0x13ac0c188f889d7)) (q (w 0x13ae25688a5059a 0x21fe1668d871165 0x384259c4b30e6d 0xb341bc828c9133) (w 0x89244cc4eb1132 0x124c6f248a591a6 0x308c1038ac7158a 0x27c51582131366)))) (q (q (q (w 0xcd40c18ca90642 0x22ce27588990622 0x8744598c0d0fb5 0x97c2758321013e) (w 0x22ce44c84eb1952 0x1cc409b82491149 0x21e463f82f503ee 0xc442ee826d117e)) (q (w 0x16d439948b780ee 0x27c0ca88b71173 0x2264275872f0642 0x22de07088b3059a) (w 0x124c392811913c9 0x130c3988ac709ce 0x22fc43c8c7f041a 0x17fc45c83110bba))) (q (q (w 0x1cbc45b86ef02ea 0x27c44c88b3059a 0x46627580e10642 0x1c5c16683791935) (w 0x38607084eb0232 0x205a08cccdf1041 0x35221bcc71100f6 0xa2c57844eb8962)) (q (w 0x226629b88da8ddf 0x3a22459c5331c9d 0x31469848b78bb6 0x232629b8c8c9177) (w 0x2cb2469c5db191d 0x64c6dc48db8992 0x16be18b85ae91f3 0x11d2494c48105ed)))))) (q (q (q (q (q (w 0x67c52a44759e76 0x24f61e983c0926b 0x290a4a1c3d31849 0x31d42028419069a) (w 0x251623f8d62880b 0x19ee2a4867b1849 0x25424abc0e11b69 0x3847544951829a)) (q (w 0x2576688876e92b3 0x1c4a4b7cd2d0fa9 0x3843b549779da6 0x25ee0708efc92f3) (w 0xc44629820d1589 0x262e2db87d092fb 0x282a4c7c5b70df5 0x3354394859d112e))) (q (q (w 0x15dc49782a9059a 0x22fc17a88d9026e 0x206c41a831104da 0x25e40c1882f0126) (w 0x225e070895912f6 0x122c244826f196d 0x21fc25549798aea 0x225c167897b12b2)) (q (w 0x21fe4778c248957 0x1d6244bcccf0f9d 0x28b24cbc779030a 0x262c41949a5830a) (w 0x26be6b683369317 0x255c18d84ab12ae 0x26f418d8b7c937b 0x22fa4dec4ab12ae)))) (q (q (q (w 0xf5461249d3840e 0x27660708c3893af 0x26f4255833713a6 0x27ae0708e0293a7) (w 0x1f42465c8cb0ff1 0xc344ec49ed81c2 0x114c39749d393a6 0x81c19b4a079042)) (q (w 0x286618888bf141f 0x274c4de84ab13d6 0x31e0638c748957 0x6ba4dec26b0019) (w 0x5440a6800d0116 0x7fc1d48d2b05ee 0x1f3c22687d093a7 0x1c14085876a8f9f))) (q (q (w 0x276c62b410b865e 0x1774136839f065f 0x20dc2268828943f 0x12ac50f832a947f) (w 0xc6448d4a1f851a 0x29260c2874a9237 0xa324abc957073d 0x293619584c31a66)) (q (w 0x27b62d989ed073d 0x40c0808dc10019 0x1222297c5dd0a5e 0x14bc4f64a4f87fa) (w 0x38441b8a1f051a 0x14be5268ced073e 0x2a024ecc9d9073d 0x27b61fe8979122a))))) (q (q (q (q (w 0x144250fc4ab073d 0x8346c682991ac2 0x314c6b6873d0a62 0x1632288c31112fa) (w 0x130c43c497d8622 0x25f629787db12fa 0xb344e94a5584a6 0x14bc1888a551952)) (q (w 0x14bc18889af12fa 0x274e0ff88be935f 0x14bc188897d135e 0x20c24d7c4ad12fb) (w 0x295642c8823089a 0x298642e85b70fb9 0x29842268e1b0f9d 0xf4450e498b9316))) (q (q (w 0x1f443e68a6586aa 0x2044532882e951f 0x3392547ca8f0b72 0x2a3c0728891059a) (w 0x60c7028cb506da 0x1f3c3ee4a958dce 0x2a76226882e8f9f 0x1f3c2c88e050b72)) (q (w 0x16e45034a95952a 0x14ba44bc8970b22 0x2a563ed897d152a 0x14bc54a891d0fb5) (w 0x124c0d58978952b 0x60c25d84b71366 0x166437088e91c06 0xff461f84f90aee)))) (q (q (q (w 0x130c4be859106da 0x25f437389af152a 0x25e629787db123a 0x2ffc21f829919c9) (w 0x2a5426189af07fa 0x25e4222852f0fb6 0x11d644384748fb7 0x25f44bcc9eb073d)) (q (w 0x28ca3edc7db1bf6 0x17bc33883510726 0x13f42be857b09e2 0x227414b84f709fe) (w 0xaa46c683d1172a 0x29643cf879b0f52 0x1dec3cc87a70f4a 0x32a410687ab0f42))) (q (q (w 0x314c6b684ab0a46 0x14bc18884c50a22 0x159422144ab8fb6 0x287c43c84e50da6) (w 0x22fc17a805f11b2 0xc442ee84ab04da 0x25e40c1852f0fb6 0xcdc50c8d6c80bf)) (q (w 0x17c4bc84ab8622 0x28ac3ed8ced0a5e 0x6544f7405f8fb6 0x14461378d7089ff) (w 0x1d8a297c2c51111 0x167a2bdc5130a82 0x198c44388c104ee 0x9de25d86a70d3e))))))) (q (q (q (q (q (q (w 0x2792197c26d065d 0x31743f1477b83be 0x3dc0ef8b608f43 0x16fc2de88928f4b) (w 0x1b2c2e6848c8fb7 0xbd417d84c300c6 0x21e61e887e28d97 0x324bcc1ff05f5)) (q (w 0x23e18b84bd011e 0x1b2a25ec2051aa5 0x21cc0bf46cb84da 0x91c1e880870b2e) (w 0xb1438b87250b2f 0x203a4bec0dd1112 0x25f64be876f0b2e 0x344d7c26b1605))) (q (q (w 0x1c5c2cb82209433 0x261a110c0dd08ba 0xbec17a81f705fa 0x287e0ef82a48b2f) (w 0xbd252cc60d1499 0x10443364a95937a 0x1a744508e6d096e 0xf5c1ed88870cb2)) (q (w 0x5ec51c861710e6 0x293452c8a189557 0x310c3674a59978a 0x1d8c22e86cf8fc6) (w 0x25f2556c0dd0e42 0xe7c02f8aad0442 0x124c538422181ba 0x25f6248848d07da)))) (q (q (q (w 0x38141b6844d151d 0x296406e822101fe 0x29c62db87f08443 0x2ec4556c3d10b9d) (w 0x12b255cc4f9048e 0x381421f8abd87fa 0xe7c55c8445089a 0x12a44ad88929573)) (q (w 0x1bdc4074acd8926 0x2b342468aed8722 0x16dc4244af1848e 0x1134702843f07fa) (w 0x1f543b78af1088a 0x17c1108b631572 0x88652c839f149a 0x2ae65b181971969))) (q (q (w 0x88652c805f0442 0x38e432780df058d 0x18740e085ed02fa 0x28e435382830486) (w 0x12ec54182771762 0x1e043f487e110f2 0x1c82121c7eb09f2 0x113422e8e05166a)) (q (w 0x1fc43b18243088a 0x4dc1cf828b0b6e 0x10fc70242438f92 0x1d0a13bc445089a) (w 0x90c3b1818b0296 0xb1e24f87628507 0x90c141800d028e 0x1c8c55587168487))))) (q (q (q (q (w 0x2224162872b0e32 0x21cc30984888507 0x32d4500817b07da 0x37414180ff1c0a) (w 0x4dc44482a9143e 0xe7c52c824300c2 0x203a141c22100be 0x1964439817d010e)) (q (w 0xa0c3b7895b064e 0x90c0a58247026e 0x88402f839f14b2 0x127e07f88908507) (w 0x10fc22083fd0069 0x113422e8e05093e 0xd652c8283088a 0xc9c24b84750cb9))) (q (q (w 0x1d1c2db8301160a 0xa0e27c87cd0fee 0xf6c14181470019 0x13e45d883d107ae) (w 0x1dba141c2470b76 0x345668bdb15da 0xa0e1cf82470506 0x2b8413b80cb0019)) (q (w 0x88412180350506 0xd602f8a4d14b2 0x65c0cf814b0e71 0x29641108243006a) (w 0x51c39c428380be 0x65c0cf8283001a 0x29641108243006a 0x2964373403580be)))) (q (q (q (w 0x21c4094035806a 0x327c59c8f288443 0xa0e1028b288487 0xca41438dd10819) (w 0xaa41edc59b064a 0x131c5a482a50ab2 0x21b44af8a6f0386 0xafc2f3447589f2)) (q (w 0x167c2ef82c3093f 0x221c435886d1e76 0x13e434e869f0d5a 0x184e55684ba898f) (w 0x2a3c07880eb098d 0x110a327c613008e 0x3fc23a8351157a 0xb143278e051122))) (q (q (w 0x2c2dd84f90b3e 0x1a7435686a70cc6 0xdb4309869f110e 0x9da23acb63196a) (w 0x381444880ff157a 0xa0c23a844d08ba 0xa0e01a8a4d00be 0x2d8a1fcc3f90ae1)) (q (w 0x131c309447582a2 0x2a3c65a80f101d6 0x3fc0aa44c79c0a 0x12b41fe8bfd01ba) (w 0x54403085dd196a 0x131a0aac283006a 0x11d40aa8e05089a 0xa0c0a8804700be)))))) (q (q (q (q (q (w 0x556141815106da 0x12b2141c8b90e5d 0x1f3223ac4c316d6 0x286423a44c78b6e) (w 0x193e0aa8a4d001a 0x70c15484bf1101 0xa9c15085750aee 0x1c6627c84ad0ae2)) (q (w 0x15c415085771489 0x16dc0a3884912b6 0x9dc38c87eb0faa 0x32406180cb029e) (w 0x17c0aa864f001a 0x67c0cb873882ab 0x23e04782c7858e 0x2ae2327c4a90915))) (q (q (w 0x293402f8155011e 0x18343734035806a 0x23c50c86e6811f 0x1b9a047c035149a) (w 0xd601a808f178a 0x2e2c067812505b5 0x40413784010a22 0x3ad436584e0811f)) (q (w 0x9ac74040cf8b22 0xd4067800d152a 0x327c4a08aa082ab 0x12442498391102e) (w 0x55453084030916 0x216441380cf001a 0x3ad2067c0351096 0x21720aac2f504da)))) (q (q (q (w 0x122c42983fd0b6a 0x1b2e306828c8a23 0x91c3d5820513ce 0x327c3538663064e) (w 0x55417e85110926 0xa320aac591102e 0x2982047ca19011e 0x34080808f1b3a)) (q (w 0x1fcc42c80cf02aa 0x16445e2805f006a 0x65c3bb408f806a 0xd43f9808f019f) (w 0xb0c76a403580be 0x18c0058c16811f 0x5565db8a948203 0x40654a810105ed))) (q (q (w 0x2862288c3c70aad 0x1c66256828d0c1a 0x10c2395c4e10655 0xaa41aa81df1cb6) (w 0x1a7c34588870b3a 0xdb422684b70d3a 0x168422e8a0490d7 0x37407f8cb51122)) (q (w 0x173c4358e051b3a 0x15b424984a90aee 0x2cdc1cf84c30916 0x10b41aa85ce8b43) (w 0x124c25b869d0d16 0x36a465a486b891a 0xd54216868f11de 0x21ac1c8839f0b9e))))) (q (q (q (q (w 0xdb41f683fd1c0a 0x3814226872b166e 0x1cac59b85a107fa 0x168601a8dfb0e32) (w 0x1c6668685b312dd 0x1cae3fa849d0e85 0x21ae2568bc50b41 0x37ca436cdd30b41)) (q (w 0x1a7421684b707da 0x5f430b88730d1a 0x4dc0308cb5010e 0xdb42e78355001a) (w 0xe7c702844d0b42 0x32c2ba486d90da 0x5ec65a40cb8192 0x220625b86a70c3a))) (q (q (w 0x3fc440845d1121 0x124c2528d6301ba 0x1840a5848913da 0x21b41fe8a0d001a) (w 0x21ac26180cb026e 0x3fe01a8dfb0b42 0x13822d0c41d14a1 0x1386163826d11ce)) (q (w 0x1f22363c6c7058d 0x3fc363886b94e2 0x65c3ae486d80be 0x3fc363886d1103) (w 0x1e942bd46c780be 0x3fc363886b0f4b 0x1b1c3d2888100be 0x2ae2363c05f01fe)))) (q (q (q (w 0x17c07f86c709c2 0x3fc02f82c711ea 0xfba07fc0351bf6 0x7fc11e43ef87e6) (w 0xfe62c483f887e7 0x305a270c2531231 0x1222363c00b02a2 0xfdc52847a58732)) (q (w 0xd341d7850490d7 0xe640a8848c8a0b 0x230412388fe90db 0x22261ff89a69103) (w 0x38f23d2c7a5139d 0x302443146ef8dde 0x239e1be843a9173 0x1ec248cc9c10f61))) (q (q (w 0x1d8c62187eb1b32 0xbc01584409283 0x64c0c486f08883 0x257e03c871292b7) (w 0x86c394818d0ed5 0x20bc0cb87ec8437 0x21da4e0c771134f 0x12e24f6cdaf01c6)) (q (w 0x1ee1e9807b10ce 0x219e1e988f3154d 0x1a92364c3b30d91 0x38c6d146a5818a) (w 0x14dc2764a058322 0x287e1af88c49433 0xb1c3f38dad0e95 0x293612e823a948b)))))))) (q (q (q (q (q (q (q (w 0x22ca52cc90b02f5 0x40c53c48b384ba 0x29c6130855694c3 0x29e60c189bf0435) (w 0x1f8a547c1ab137d 0x22d4194416582ca 0x29c62968a70952b 0x2f52544c3d31511)) (q (w 0x76427a4aab83b2 0x6d2556c53706c6 0x1dcc3988ab981c6 0x6545444abd8f82) (w 0x8fc17e8c4a9513 0xad44f14acd864a 0x106620c85a093c7 0x25822d0c90b0369))) (q (q (w 0x3282485c079049e 0x181c32e45158a2a 0x2bc607185a095db 0x66e39c819b0de5) (w 0x202a566cacd0651 0x226c397416582ca 0x33c41a489b908a 0x2bfe5dc87b8819f)) (q (w 0x33c2578c1cb15e1 0x297a582c3111756 0x21d46514b07862a 0x66e4ad819a964f) (w 0x1d7a4adc02b1ad5 0x10b2377cd950dde 0xc3413946998d32 0x21c4a74b298666)))) (q (q (q (w 0x2cd64868432965b 0x1d9a59bc3550865 0x2d2640487b5187a 0x207c3b78c3d0f79) (w 0x1edc6cc881e9697 0xc445af4b4d8ed2 0x1e40bf4b4f83fe 0x2d9e46d854896c3)) (q (w 0x33b25b6c1c312c5 0x116c3384b7b8962 0x23ac25d445788ae 0x8fc464839e88b7) (w 0xc9c65183250552 0x150c28d83969703 0xf141e783cb0a06 0x74c00083570786))) (q (q (w 0x179c33c86bb0c52 0x18dc47782250bde 0x18640f2827f12da 0x2e7c6d988e312c2) (w 0x6123808701ca 0x25820e9c2c10bdd 0x21d40be439780e2 0xf3e0d880a08797)) (q (w 0x272314c0870785 0x2fe411a46bb87be 0x310243ac20502a2 0x65c3ba48e39292) (w 0x2e4e720817e971f 0x442b4b9b80ee 0x9fc16082228003 0x198c2fb8329064e))))) (q (q (q (q (w 0x104c05786668447 0x230457681108583 0x12c009815a8ccf 0x26c04e817d0166) (w 0x4e13f807702fe 0x14c00f81e512fd 0x5f411382250166 0x9fc30e85f702fe)) (q (w 0x12e2998a16803f 0x12a04dc52d17cd 0x236a025caa50426 0x7c193409d83e6) (w 0x5ea00fc6630652 0x2be06f8111015e 0x45406b86950145 0x1c3c0ba87548167))) (q (q (w 0x1fc43ba81950316 0x344a06fc833171e 0xf4422d41158016 0x196445889d082b7) (w 0xb1430b8873110e 0x221c32c8ada88b7 0x2b7250bc61710e6 0xe2c0224adb8cb2)) (q (w 0xa241eb8a6c808b 0x12dc27e87db0822 0x23a42cf859d0976 0x199c32e8661110e) (w 0xa2612382c51182 0x9a227ec3d11519 0x280a2c1c5830c86 0x12da20fc41f083a)))) (q (q (q (w 0x17c46d5464388ba 0x92443846678c2e 0x84c23d85d68fb7 0x176c18a8c4b05ee) (w 0x1fc2438c28d03fe 0x62c0cb8755161a 0x21c42564a6d8306 0x1c54296885690e3)) (q (w 0x1ccc670851301ca 0x1dd4419804301c2 0x1ea42588815104a 0x9ac6ad451390e2) (w 0x9ac1788404951b 0x31e0a780c695bb 0x354a576c05d1521 0x7544de4b0d84da))) (q (q (w 0x13d25c7c2a50542 0x27c3f34ba18a6e 0xa542438432813f 0x2e9e2ed85f10d1a) (w 0x3b6221bc043086d 0x22d448c4ba9827a 0x286650c839e9233 0x169a5d6c899073d)) (q (w 0x2ec653b8baf99ba 0x273a5dbc5a3071d 0x4dc50a4bb98a56 0x2eee2448bed0722) (w 0x2f062bd818f0fcd 0x14b42d38cb90ba1 0x14d412b8c4c9787 0x2f0c2c28eea9797)))))) (q (q (q (q (q (w 0x2f3e227897c9787 0x280a5eaceaf14fd 0x251a5edc50b1246 0x27b2251ceeb0946) (w 0xdf427649ed831e 0xe943f1437d94ea 0x114c072842e94eb 0x2fae2ed8d1497cf)) (q (w 0x22145fcc18f1415 0x63c331861d064a 0xc940c48746910b 0x16b2604c2fd0626) (w 0x176c2858b3d052e 0x1da46e4817c967b 0x60c1f58e049817 0x379c40d4c159b96))) (q (q (w 0x224a60acc150e06 0x534702489385fa 0x208c13180aa982f 0xca429f84ba9837) (w 0x221c32c869d0b3e 0x381229fc61710e6 0x3c7a584cc171612 0x17140064c1d8552)) (q (w 0xc4c035816d01aa 0x30a60d38c171c0a 0xc4c628c06b02d9 0x317e0d38c171c0a) (w 0x124c4118da31011 0x317c03581730166 0x1da440d8c1501ba 0x305c3ce8e050626)))) (q (q (q (w 0x1f92059c1a71612 0x4cc4118809183a 0x124c437869504be 0x1ac0b980a30142) (w 0x31440d38c1501ae 0x206c614803b0166 0x305c3ce8e050626 0x3142050c1a71612)) (q (w 0x2ce7028313034e 0x2c261e383d11835 0x91c05586951045 0x12e4353801f047e) (w 0x22c3ce88091612 0x1fe43c2881d0076 0x32584c071182a 0x5d43f28b0918fa))) (q (q (w 0x35403581730926 0x28460b80b301ae 0x69c40d83130ed2 0x109406d40a19c0a) (w 0x35e18782f68167 0x148c2928ee91051 0x109466d8328884b 0x169c2d584f70552)) (q (w 0x94c6254425982a 0x11c2292c1ff061a 0x1c44704b098086 0x23860ff8251159a) (w 0xc5460bc5b11051 0xc4460b4c1b9042 0x306e60d8e04983b 0x1da43778a3516ed))))) (q (q (q (q (w 0x1d2451ac7270f6e 0xb4c0b4813704ce 0xcdc17b82f30552 0x388c5d588d90666) (w 0x20842d888290b0a 0x5aa614cc1b1c0a 0x31462c2892d16a6 0x31442128b5305a9)) (q (w 0x16147118c81076e 0x91c41085b11052 0x38143ce8c290fca 0x32045f744259836) (w 0x7fc56c8c298426 0x109429b8e7d0752 0x1492212ce051836 0x33c260dce050a6e))) (q (q (w 0x18dc0fb8225047e 0x5fc13386191b1a 0x1c9c37782bb174a 0x381441387b7182a) (w 0x3102628c7690f3a 0x2e6c30c852111de 0x2e6e124808702fe 0x18dc2a385190fb5)) (q (w 0x3106124861912da 0x1a044748e291959 0x18d431c85f10c06 0x7dc13385fb044a) (w 0x4ec56282f51c02 0x2e6c620817d026e 0x1d2438189b30492 0x43c0d481ad1036)))) (q (q (q (w 0x1da4404808718a2 0x1edc60a87f90f0a 0xc4441088270a76 0x109460d879d1c0a) (w 0x381c6204b9b97de 0x1e7409b87691816 0xfac48e82f70e06 0xc445cd8337040e)) (q (w 0x2fbc4108e05182a 0x2304043887c9737 0x7fc1cf487d848e 0x30540fb887d1837) (w 0x21cc553487d9012 0x2b3412a86590e06 0x314660a85371896 0x1e7446080870795))) (q (q (w 0x21f417b813718a2 0x381418a8809182a 0x2e6c48f87e517de 0x2bf2212c769084a) (w 0x209c48f84f91c0e 0x1f9412787e5182a 0x9546fe89e290fb 0x13e456687030cba)) (q (w 0x3054413891f10fa 0x7fc212881f0f6e 0x38142ed85250fca 0x8e40f0823690fb) (w 0x7841078c2883c3 0x109470281ff10fa 0x30c43ce487d8bb6 0x2b365a9892c93c7))))))) (q (q (q (q (q (q (w 0x2d340be813b1c01 0x30543fc87850ed2 0x1d242f38afd8f6e 0x18e439385f50142) (w 0x89c15982b10556 0x20743f282471102 0x72c2678c150f0a 0x20222f3c79d0f6e)) (q (w 0x32a4414849d140a 0x1c9c3778b4d047e 0x6ac0d687690e92 0x38142f38d4f1036) (w 0x1e743db84cf182a 0xdec01c45e793c6 0xf7c35d863b03ea 0x92411386390c06))) (q (q (w 0x17d457e85fb1036 0x3bc0e582270c72 0x9244f18b4d01c6 0x133c3ce85e70e06) (w 0xe63b487b7182a 0x220449f8e070025 0xe43a48a470fca 0x38143b48b4d0dde)) (q (w 0x30543fc8785103a 0x18e42fa8603099e 0x179c3818249044e 0x278c3ce87b70396) (w 0xacc56687268027 0xe63f287b7123e 0x30542498c9f1035 0x207c21285268bcf)))) (q (q (q (w 0x179c40440138026 0x24fe1ef84b88c07 0x206c27f8c2f0d75 0x14c0718e010bf6) (w 0x302c47c87db1102 0x1fe43c287691b92 0x225443982470f6e 0x23a432f86010cb2)) (q (w 0x4c15488c10cc2 0x13fe3818c150f3a 0x352c33c83a71011 0x5f411280ef00a6) (w 0x91c3fc878512c2 0x1964376889510e6 0x1984474865f12da 0x206c6ed8c151182))) (q (q (w 0x4c15487b70e92 0x13fc05087690f3a 0x1bbc0da880880a7 0x1964439876900a6) (w 0xaa43ce8c151182 0x6b41f540538026 0x924703863a8143 0x209c3818dc909f2)) (q (w 0x2022112c2d30142 0x72c11286ef0b42 0x1edc60a8425103e 0x1f9400982a90f3a) (w 0x4e2938e0500a6 0x81c1098c8116bd 0x4e009876880a7 0x198c192827b0bd1))))) (q (q (q (q (w 0x934260859b0dc6 0x25b428a84d4844b 0xca432c865f0d5a 0x24ec41384f9044a) (w 0x1e1440e8267016a 0x388a05ac825182a 0xc9417e82d70c06 0x192c48088e90cb2)) (q (w 0x89615487e5182a 0x89414780b50525 0x208426185b11052 0x1f9416e87b70552) (w 0x38144128425103e 0x16c405a8828844b 0xa4c40f88210986 0x209a05ac2dd051e))) (q (q (w 0x388c29185770d52 0x20242f385d70baa 0xbf441085b11052 0x23a432c86d9064a) (w 0x1924325890112da 0x207c4128c15016a 0x206c2918b94816b 0x129422284f714f6)) (q (w 0x20a401c892d1b12 0x247c40488210b62 0x20942128225016a 0x1f9470287b7182a) (w 0x13dc61340b59c1a 0x24fc6228546844b 0x244c553424d87be 0x36341338809051e)))) (q (q (q (w 0x94c19982a903fe 0x20a460a8e7d026e 0xe9e41085b10ed2 0x29641efc1371cf9) (w 0x1da40d682a90dde 0x305412c89bf0666 0x2d470280130f6e 0x13041d387028983)) (q (w 0x2d470280130f6e 0x2d44108e05183a 0xb4c6348488816b 0xaa44148a350bce) (w 0x21f412983330b62 0xe440a687490a4e 0x22c3818809157e 0x4c13380c9001a))) (q (q (w 0x1a7402c88211c0a 0x4dc038817d10e6 0xbca1d3cc150ed2 0x4c1d384c183fe) (w 0x130470243a79c0a 0x94c11a44d58026 0x4c26a84ff85e2 0xe9c05a81c31c0a)) (q (w 0x307470280131cfa 0x206a05ac8211c0a 0x175c1d3c5231476 0xc9417e88090bce) (w 0x16c441487e5182a 0x166c36f896d016a 0x20242f385d50aee 0x1f9460a832505fa)))))) (q (q (q (q (q (w 0x207c27c85b11052 0x135605a8527084a 0x20242f383a70ba1 0x221c4b6859b0aee) (w 0x20a426a865d0cbe 0x109440f84f90b62 0x221c1ed43a78a4e 0xe9c353869f0cc6)) (q (w 0x30543c2881d09f2 0x207c2da85b10fca 0xe9e05a8527084a 0x11fc35386631cfd) (w 0x15b44048a2f0bce 0x30541d388270b0a 0x130c2d888290fca 0x4c05a8527084a))) (q (q (w 0x129451740139c0a 0x4c154891f0072 0x2d429385b11052 0x7bc35e40139042) (w 0x8fc27b888c8073 0x2efa05ac5530a9e 0x1ec43380ef0726 0x116441088090b42)) (q (w 0x207c62d81cb08aa 0x1d243b4881b1456 0x6a402184930e06 0x15dc3ce82a9035a) (w 0x2bac6c382d9158e 0x20742968a5f1796 0x1edc60a87f90f0a 0x32c44138e050622)))) (q (q (q (w 0x15c21d3c0131046 0x123a1edc9bb08fe 0x3bc6a54425968e 0x266222ac17d02fe) (w 0x1a54381881b11da 0x175c05a8493078e 0x11fc2ba40b5982a 0x1a542ab445985ea)) (q (w 0x166c11f870309ee 0x196436c832912e2 0x1164133828f1202 0x14cc63f881f0396) (w 0x1e74413891f016a 0x32042eb85770b12 0xc542968a5f1796 0x4c41187b7182a))) (q (q (w 0xe9c3f28e050a4e 0x2d602185dc8027 0x4e4108013182d 0xe9e223844b0ce1) (w 0x111e32c86d91445 0x10b4205855d1645 0xff413a44d58d12 0xfc4028451587fe)) (q (w 0x1a2c174842d068a 0x12ec34e85b90dda 0xa144bf405186aa 0x2bc08881ed0022) (w 0x7b60bf81130652 0xc9c192824b093d 0xf641ee892a8497 0x122465b848a850b))))) (q (q (q (q (w 0x2a8c02c8234868b 0x374a1eec0fb053a 0xfc60ea815517ca 0x5541f882051cc5) (w 0xfc6183831503aa 0x3b9224fc20f046d 0x14921f8c3f113ca 0x7b419245e78bb6)) (q (w 0x63c43b832483db 0xbec3b982fd026e 0xa6415480dd05e6 0xb3c3f781ff07e2) (w 0x3b922fdc2d10e62 0x17ec24f8315065e 0xa6c14c81ff05e6 0xcbe14f829b87e2))) (q (q (w 0xbec19781d51ba5 0x3b92197c3f1151a 0x20c2197c32f04da 0x2ed4585449f832e) (w 0x3b741028ac903ae 0xcbc42783f10536 0x1f7415a87c88537 0x1dd406f8b6e865f)) (q (w 0xad446043f18f86 0x17ee3e187f110ba 0x2592300ca990ed5 0x23dc5be46038a5a) (w 0x7fc1868dbc8c77 0x19c62ed8d3f04a6 0x10c4219840707e9 0x17ce2f98b2e880f)))) (q (q (q (w 0x19e645282e3130d 0xb8417383cb064d 0xb8612380870cf2 0x31d2173c3ab1655) (w 0xf2e005814f0d5e 0xbd41038ccd04e9 0x76c69d467985ee 0xd444b68b5f0a8a)) (q (w 0x2a2c30c81f70a36 0x4dc55f8aa7114a 0x1314428800d0cf2 0x146e3d48249010e) (w 0x146c2a2c1510b89 0x146e40a870f1a86 0x1ccc56384931409 0x2d7c50781ad041a))) (q (q (w 0x146c41980e10f86 0x12b418887750796 0x37c67687a9102a 0x10ba28dccb110ae) (w 0x17cc65146799436 0x1a262548d4c8be7 0x287a354c03f0261 0x7c35346bb8692)) (q (w 0x1af60438247193e 0x1b7e15980e312c1 0x1c0e15a89fb119d 0x1d26159818f1749) (w 0x4ac097838b1391 0x4dc0fb88a48257 0x5b23b4c59705e6 0x2c9c0be4145828a))))))))) (q (q (q (q (q (q (q (q (w 0x165c3b4813705fa 0x15dc62d4769848e 0x1e763458ad68f0b 0xa4a3dbc0e31b89) (w 0x207e071881d8566 0x91403b88ff12e1 0xd4e1a98b669047 0x2aa43bc39115e9)) (q (w 0x2cd45b7487d835a 0x300c052488181e6 0x21bc4b5488d9a4e 0xe7c0708de891db) (w 0x23241078cea91ef 0x47a47fc0590056 0x35dc287834b0712 0x316208fc29904da))) (q (q (w 0xa6447f811f04ae 0x1c5208fc205053a 0x81c4ad42058322 0xa642ed89bd116e) (w 0x23fe0c88b2c916f 0x1ea4670891f86aa 0x1dd44198733104a 0x2f043b547a99092)) (q (w 0x158c2bdc57b0e52 0x2cb22b1c1830436 0x17f441487371a1a 0x1602424c8370ef2) (w 0x3c5c293828319be 0x1ea41cf85b51936 0xa6407d8563116e 0x158e13689bd0206)))) (q (q (q (w 0x158e2b1826d1dd5 0x1dd439980011049 0x63c6883f102a 0x176c2b184c509e9) (w 0x26f4019829d04da 0xa0c6c58eea8ac7 0x4dc64d8f170a4e 0x175a40aca2b080a)) (q (w 0x248c1768ae30a0a 0x1314278850b080a 0x1774164881503f2 0x3ec14e826b04da) (w 0x26f42b180330206 0x19cc77e429d9e1e 0x149c1418eeb06aa 0x101464d81371e2e))) (q (q (w 0x9ac13685dd0a6e 0xe7c2b1810301f6 0x29214ec9bd053a 0x4dc20242c98416) (w 0x11845a981068a0b 0x544306811e8ac7 0x83c43a411f853a 0x1c0a88155023e)) (q (w 0x41a08fc39f053a 0x2a42083c0430962 0x151414e4815886a 0x1fbc78e83268a8b) (w 0x25b432c8543104b 0x1fd243ac61910e6 0x1b1a45bc85b048e 0xe241d68437102a))))) (q (q (q (q (w 0x16ac2d48563083a 0x350220ec0071826 0x122c2b185ab0c1a 0x1074003810710da) (w 0x47c10e854505da 0x9b41358299053a 0x6d44a48da6820f 0xa6668f8830823f)) (q (w 0x9b44ab429d9366 0x2e543cd441d8ce2 0x1e9c3d1845d09f2 0x10c3d5879f0e36) (w 0x13140c18d1512f6 0xb3c62985230956 0x19c418685db052e 0x10c0d0826d0a9a))) (q (q (w 0x2bba0d0c41d0ce2 0xe7c4ac81a1061a 0x176c59941a18ce2 0x33941548784883b) (w 0xb3420e8cd514f2 0x174c2eb849319ca 0x10de23c856c883b 0x1a220ec31b0839)) (q (w 0x15bc4f985c901b2 0x130c0058115095a 0x24742ed8253035e 0x94c1068239011a) (w 0x11d400640698bb6 0x75411c80690112 0x371c10682cd052e 0x10746728253193a)))) (q (q (q (w 0x1642034c1a10bb6 0x30ea034c0690342 0x1a419540d99146 0x339419540698342) (w 0x1a603481a1059e 0x4563e8831b186d 0x1a60d080691c05 0xe7c07081a11c05)) (q (w 0x5ec3b9441d80d2 0x11d6331861d1182 0x2acc6f7846b05a9 0xb562998ec10b0e) (w 0x272235c3d50785 0x39c21844ab86e6 0x107402f4545889e 0x21944b1876a8ac7))) (q (q (w 0x16145d5460d9062 0xe7c070880a8ce3 0x68402f82cf1a7e 0x41c15246c78b9e) (w 0x1e6e1678db10e37 0xb3c64b84e30dd1 0x14b422c85d689c7 0x2062374c26d062a)) (q (w 0x31fc40886e90b62 0xb42e346e98bba 0x2a3410488ba805b 0x1e7e45d800c8b8f) (w 0x32c4ed84e70ef5 0x242e382a70dae 0x76c29c47a384da 0x374c13682a70bba)))))) (q (q (q (q (q (w 0x1b5c2ee87a30dd2 0x1e8c0ea8bc48f47 0x1e8e13682a70dae 0x30245e282a91ab9) (w 0x6240bd88730cb2 0x4dc3f187470ece 0x1b1c13683130dba 0x274c3d3c7a301ba)) (q (w 0x63c4418bf8902b 0x1d9c3928809048e 0x20541cf88130fc6 0x357407d81030552) (w 0x2e0c6df81370f3e 0x1b1c37487a30f4e 0x11d40bd87628dd3 0x1ba477544758c3a))) (q (q (w 0x118453081e88dd3 0x175a0f4c5db069e 0x129424683af875e 0x9ac0f447a78bb6) (w 0xbdc2c788d883d3 0x2e0c14685db15a6 0x4040038adc8b1f 0x2b4c3d3858f03d2)) (q (w 0xbdc5c182f5051a 0xb4439941018bb6 0xd5429c8673171e 0x149c64d81371dd6) (w 0x3c5c0808151020e 0xe7c0008ef683d3 0x133c29b851b1ca6 0xd3c2ca828b03d2)))) (q (q (q (w 0xa3441985db01be 0xb445a986a883d3 0x163e3d48eea8a37 0x16bc1528aaf156d) (w 0x41c02182d116a6 0x12b4146858f0d53 0x177418a81e88b1f 0x12b414688711bf6)) (q (w 0x124c12388928f4f 0x28ac53e885703d2 0x149c67084ad0bba 0x163c72982830346) (w 0xe7c0708ef7069e 0x2cf20f4c8330f4e 0x142c0f485db16a2 0xd3c26287a70b1e))) (q (q (w 0xdf460f800083d3 0xa2c2ca85db0a26 0x22641cf8e53099e 0x146411140018a16) (w 0x91c64f86a30d4e 0x28ac53e88570926 0x38477b81a30002 0x22647758283073e)) (q (w 0x1314267850b1ca6 0xd3c428883f0f1a 0x6145828d1066 0x8fc0e181ff0469) (w 0x145c28e854709b2 0x25b46128aa100e2 0x1a7435086ed0d5a 0x215c29c83d1193e))))) (q (q (q (q (w 0x37c25685dd10a2 0x149c78b8eeb06aa 0x4dc33982828447 0x299c0808c9b05a2) (w 0x17741118535062a 0x3bac1aa84ad051a 0x29f424985271e2e 0x7a600081e91066)) (q (w 0xe7c1418ce11659 0x3bdc1aa8c9b0a82 0x68477588710086 0x12b40008f1703d2) (w 0x23fa000c8330a4e 0xd5464d828319c2 0xe7c4198eeb0086 0xaa465487f083d3))) (q (q (w 0x185c2f88293103e 0x88e4b1817f047e 0x29f22c7c88b1181 0x106e5cc89cf0836) (w 0x12b23d3c2ef189d 0x17523d4c28d1e06 0x285c5344809862a 0x37ea40ac44d056a)) (q (w 0x383c22d486590e2 0xa0c77b8c53173e 0x107428985271936 0xa3477584b10086) (w 0x17742ca8865073e 0x32bc0f48f1688b7 0x177425885130a4e 0x20ca289c865051a)))) (q (q (q (w 0x116c42e4883889a 0x2c0a22dc0df0a26 0x144e24586af04ea 0x318c28982ef0b19) (w 0xa34256845b0a27 0x222e0438eea8d5f 0x3bc33b81cb06b5 0xfc422a83c30452)) (q (w 0x18743768521036a 0x1a9c34e807b0bee 0xf1c34a84b90e1e 0x37c3e188030f1a) (w 0x383c2c6407b810e 0x15521adc28d0d5e 0x20cc3aa8bc300f6 0x12a447683690a1a))) (q (q (w 0x34d424989230942 0x21941cf845b1936 0xc54146835b10a2 0x253a1adc28d095a) (w 0x29b41118f17090e 0xa0c37781e9010e 0x149c64d883319c2 0xd6c77584b10086)) (q (w 0xa34262845b0f86 0xd6e432839f095a 0x3c5c4a784871b65 0x7a4043819101ca) (w 0x326c4198ce10506 0x3bac25880430a4e 0x17740f4c39f098a 0xd6e432835b047e))))))) (q (q (q (q (q (q (w 0x1134439869d1b09 0xfc641980df07e2 0x115624988831b09 0xf2c0808a611ba5) (w 0x116e1ad84ad0bb6 0x1ec5af82070aad 0x169c60985c908b6 0xda428688330eaa)) (q (w 0x129449184a908c2 0x214425687a90926 0x3bac432839f051a 0x107c435407b9936) (w 0x14cc2ed807b0696 0x2eea03dc28d06b6 0x37c491852d1cb2 0x72c07985a088b7))) (q (q (w 0x42d687c30552 0x116c1a4834b0a1a 0x176c1e580df051a 0xe7c64d8087095a) (w 0x1ec293835510ca 0xd6c2998f171dd6 0x11b42528bba88b7 0x1604372873316a6)) (q (w 0xd5422d8445083e 0x12b4146807b0a4e 0x14cc78b85db01be 0xd6c7758c9b010e) (w 0x5f203dc865073e 0x3fc30e80070a0a 0x124c22a83f10d4e 0xd241a58a7d1066)))) (q (q (q (w 0xf2c06f853310a2 0x326c04384ad0bb6 0x21941cf835b1dd6 0xfc6293807b10ba) (w 0xfc4491841b1011 0xd6c2ed828d095a 0x25d44e743f180f6 0x155a20fc9231732)) (q (w 0x11146c2445b8a5a 0x7c4d586a70926 0xe2422d823f0a96 0x1e340818a6111a2) (w 0x37c428883f1006 0xe7c7758c9b010e 0xfc420f834b10ca 0x1ec02f8ef7051a))) (q (q (w 0x14cc07f835b0bb6 0x176c03d883310ba 0x144c256450586b6 0xa341ad85db00f6) (w 0x17ac70545138a0a 0x18e407780e911d2 0x292c0fb82291186 0x200c3c6804702a2)) (q (w 0x152e3e18087107e 0x231414180e30445 0x124c2a5800d06be 0x14143e181cb0a26) (w 0x107c1a483691066 0x21c03d885d07e2 0x3c5c77583cb1936 0xd6c2ed853301be))))) (q (q (q (q (w 0x12b41468865073e 0x1fc4050870e80f7 0x88c12382490e66 0x287c009422392c6) (w 0x38c079873306b7 0xd6a1f8c28b0692 0x368c251435b8692 0x3614419885d088a)) (q (w 0x2144146849308aa 0x10a453e807b10ae 0x107e1a5834901be 0x17ec15d89d51609) (w 0xa0c27b850b10ba 0xa34262835b09e2 0x37c03d8857095a 0x107c78b83610516))) (q (q (w 0x221c32c869d1e2e 0x185c43981c30396 0x37c42b817f0446 0xa34256807b07e2) (w 0xd6e22688a08447 0x318a111c88b0445 0xa2c14683f183fe 0x88e2568223073e)) (q (w 0x1afa20fc20d18c5 0x1c1e88405026e 0x147453744a38012 0xd441b08a331e2e) (w 0x754038803f006e 0x3941cf817d0e66 0x128c35e813701ba 0x1e34775840507a2)))) (q (q (q (w 0x1ec42b883f1006 0x17c77b8009000e 0x1874419844d0926 0x115434e86ad0d4e) (w 0xd24000885d0a4e 0x37c11187c30696 0xd2c1a48a7d10a2 0x22c637870e8003)) (q (w 0x75455680371e2e 0x40c03d8857098a 0x3c5c0ed84f086c3 0xb141b0839f0a5e) (w 0x217402f88331dee 0xa0c22284610716 0x40c50f8a61181e 0x88c3e1800106be))) (q (q (w 0x37c03d8857098a 0x5ba000c7750692 0xa340008923062a 0x26b45014223895a) (w 0x241a789cf07ee 0x88c14680011246 0x88e04387688003 0x341b0c14f135d)) (q (w 0x4256828d02ba 0xfde1e5800c8717 0x12b2202cc111181 0x400683cb8796) (w 0x165c043877488ab 0x2c13a8001178a 0xe2c06f8eeb048e 0xfdc256807b10ae)))))) (q (q (q (q (q (w 0x11521c5c4ad0002 0xe2c3f88ac50406 0x12b40008bc5051a 0x45e286ca8407) (w 0x2c0c146438b895a 0xe2c006848b019a 0xfde2568001178a 0x10cc1c98019074d)) (q (w 0x1bb434583bf085a 0xf4464f83ed0d3a 0x3c5c7758c7506aa 0x20fc401878d0a6e) (w 0x37c03d885710a2 0x80c1cf84ad178a 0x41c5800d015a 0x149c2ee88330926))) (q (q (w 0xffc63a401987ee 0x342568bc50032 0x12b2000c0010716 0x81200cc0010bce) (w 0xe7c021828319c2 0x6843e180f30032 0x3bac03d8857095a 0x20cc64d84b10a4e)) (q (w 0x91c0f440198002 0x176c03d8857073e 0x21c400c8ef70002 0x162c65f40018002) (w 0x327c42740198696 0x1ee2ea8a5f0926 0x14342ab82630e15 0x12e442783c707a6)))) (q (q (q (w 0x124c49185c9193e 0x14b4531884e815b 0x1ec05685d70a46 0x12b41468315105e) (w 0x1b3435380010b6a 0x37e2498e2c80f7 0x16d414685d5105e 0x9742aa41e98002)) (q (w 0x1cbc20d85db0086 0xb1427b884f0e16 0xf1c1e883d30926 0x12ec25b859d0b32) (w 0x1a9c214828d089a 0x42da88530dc6 0x7a441782038aee 0x42da88530d4e))) (q (q (w 0xef41f7842c840b 0x3ca4558807f010a 0x113425d84b70792 0x1964439882f1482) (w 0xbf418b83270ea2 0x1e2441d84ad051a 0x214c35386930ffe 0x81400085b500f6)) (q (w 0x1af41cf420580f6 0x3c5c2eb88990926 0x151c27b84f90a46 0x20ec14684c50a92) (w 0x42da87ff0f12 0xe4e043801e8717 0xa341c5858d109d 0x214c15a87bf05fa))))) (q (q (q (q (w 0xc9c19480010b6a 0x1a844b682050cc6 0x13dc1aa85608717 0x97446485551e2e) (w 0xf4c427870b0a6a 0x1ab41c583c707a2 0xe7c154869d0d16 0x20ec3c487ff0726)) (q (w 0x214c15a87bf089a 0x198c19480010b6a 0x25a449b438b840a 0x14d412e88bd1896) (w 0xf441e9884f0e16 0xaa4226838b0976 0xe4c1cf832705fa 0x1cbc41d87890ffe))) (q (q (w 0x214c15a87bf058a 0x16d410286630652 0x16d441784ad0002 0xbf41ef438b8002) (w 0x5745c743df895a 0x5ec3df80dd07df 0xe7c15483df14d2 0x18741c98329064e)) (q (w 0x20ec25682050cc6 0x42da87ff0f12 0x2c945a74205851a 0x1e41cf870b04b2) (w 0xc4400085b5010e 0xe7a1efc4ad051a 0x2c943cd85dd0462 0x1ea1fbc41d01c2)))) (q (q (q (w 0xfdc3df8b6f0c3a 0x1fb4188882f07be 0x42da84ad040a 0x7fc5af407b851a) (w 0x1bc3854205895a 0x1c5412487ed0232 0x3cc102839f048e 0x1ec11f884f0f7e)) (q (w 0x42da8429105e 0xbcc1ee813080df 0x31340ff80410202 0x16b446484ad0a1e) (w 0x355406d420585a2 0xd5450e8445040a 0xb4446489691e2e 0x16d4146882f0032))) (q (q (w 0x552102c4ad0002 0x4dc78b81011556 0x46454b8a3906aa 0x10a441782050506) (w 0x1c2c123839f095a 0x1bc5928ef7049e 0x16d403d884f047e 0xb441f741558002)) (q (w 0x55406e80e50e5e 0x2c9477b8247073e 0x213c256828d00de 0x1ec11f80010b6a) (w 0x1ee38d829e80df 0x20420aac5811e2d 0x14a2102c0e3036a 0x132c0be424986aa)))))))) (q (q (q (q (q (q (w 0xa3418a84ac87bb 0x185c44389d087bf 0xb145658a0b0aba 0x42da8283140e) (w 0xfbe2938c9b026e 0x2fc252851b1245 0x83446c85d718a6 0x340a682f301f6)) (q (w 0xfde17a8151029e 0x1ba408c81db02a9 0x11fc6b182a70a4e 0x7fc2eb839f094a) (w 0x53c00682f3041a 0xa0c17a8c9b02a2 0x42da83df07ee 0xc920aac28d095a))) (q (q (w 0x27dc1ffc11102be 0x1ec41781190552 0x214c30386590d3a 0x149c1f7861710e6) (w 0x374081803102f6 0x1d441fb828302aa 0x5340a8800d1936 0xa3417a8137029e)) (q (w 0x12b41ef80010b6a 0x17741f781008063 0x12b4081810710a6 0xc41ef80010b6a) (w 0x55608085dc820f 0x13ba1fbc3df095a 0xfbc6b0849516f2 0xa344298c5307ee)))) (q (q (q (w 0xc41ef80010b6a 0x12944a243ef820e 0xd3c2308a608837 0x115600c841b02de) (w 0xffc79482bd03a5 0x196434e836b13ee 0x21cc3398a390c0e 0x282c41781190c2e)) (q (w 0x1d4422a852701ca 0x40409b814d1936 0xa0c08383ef0bba 0x1ffc3c4883b051a) (w 0x12b41ef80010b6a 0x1aa4252816e820f 0x6403d8b8f03b6 0x156a00cc0fb000e))) (q (q (w 0x3c5c42788a109f2 0xa940e181db0b1a 0x214c07d83df051a 0x271444380010b6a) (w 0x74e1aa881082df 0x41c154801902dd 0xa341ef84ad0062 0x4bc01d81b282df)) (q (w 0x7a4213899f0262 0x64429816f0d3e 0xf7c00085b50552 0x41c07d80310642) (w 0xa3425685af0a4e 0x1c2c01d80a4825f 0x8fc04b8071078e 0x1a7c194817d0976))))) (q (q (q (q (w 0xe7a04bc65d0c2e 0x70401b8e3903aa 0xca40be81ef00e2 0x3ac01f86630c3a) (w 0x280449186a706a2 0x15f42ea81e9085a 0x16742cf85770aba 0x86404b88870d1a)) (q (w 0x20ec146885318a6 0x42da87ff0f12 0x6204bc0fb07be 0x4bc04b801985a2) (w 0xf7c00085b5105e 0xc41fb8137020e 0x25e14684ad0a4e 0x20bc226801910a5))) (q (q (w 0x16d4256828d012e 0x41c01883df0002 0x115424a40198a4e 0x326c00c841b0baa) (w 0xa3408380fb07ee 0x5440aa401987be 0xc41358019001a 0x2b0a00cc3df095a)) (q (w 0x4041b0853902a2 0x32c459285dd0462 0x12b4146805f0f36 0x269c64d403187be) (w 0x16d40188ef70032 0xc620f80198002 0x12b414683df0bae 0x29401d81b0812f)))) (q (q (q (w 0xc425640a7814e 0xd7c4b94031851a 0x38c079872f0026 0x4c2080c7bf01ba) (w 0x46401f8c53176e 0xfe22285d3087a 0x143442982b50b35 0x13dc77583d1109e)) (q (w 0x1efc01f8025071e 0xc42e980bf0aee 0x221c35f83c707be 0x1a7425b84450c2e) (w 0x11fc080817b10e6 0x54400684a51246 0x62409b8019029e 0x12b464d814d0ea2))) (q (q (w 0xa3404b882f0926 0x80a01fc0010b6a 0xd7c2938eeb015a 0x21cc30e869d007e) (w 0xc42e9810102f6 0x1294491847f105e 0x1d440068189012e 0x53c0a681511936)) (q (w 0x16d4256828d026e 0xbd400c83df0002 0xf2c13a84ad07be 0xe6c64240318032) (w 0x129417a82750016 0xf7c00c828d012e 0xf44408403f895a 0x4042a686bf109e)))))) (q (q (q (w 0x54423f8c9b001a 0x60c01f8137029e 0x248c4178b5f141e 0x1fb404b8493094a) (w 0x12b414680190062 0x661ef80010b6a 0x15fc018c3d100dd 0x1d442ca8cb10316)) (q (w 0xa3456384a918a6 0x3bac1ef84ad1db6 0x20bc64d84b10a4e 0xfe00085b50032) (w 0x25e256841f0519 0x81c721403f807e 0x2b4018884e815b 0x175c23d8c5305ee))) (q (q (w 0xfc4d380970063 0x3bac1ef84ad051a 0x20bc64d84b10a4e 0xfe00085b50032) (w 0x3bac1ef80310519 0x269c41784b10a4e 0x16d4256803f0342 0xc600c8c9b0002)) (q (w 0x35b41238c4d073d 0x213c1e8806f0716 0x3bac2ed83df051a 0x3bdc41784b10a4e) (w 0x12b401f81a1134e 0x6464d80010b6a 0x6018828d0a5a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,242),(2,14794586003383372562438),(9,14362787926),(15,71946493676246668789299004826024402958),(22,1094477526070321287),(26,74962256289212361784475745),(28,277330306866276256178634104866),(33,14966702233),(34,119307213283462),(36,10551974491763392094230),(37,136905372786896),(39,12483272800),(40,1271282688770091462077457424766480533688680471),(41,9335174000970892230833),(45,1071953480082833547),(47,136354341593271),(50,6862891410292029530143),(52,122608500007087),(54,1116994973847191595),(61,1121499123901980838),(71,11806461178465904492561),(72,117659959230615),(73,12483125344),(76,1062946280492335165),(77,1139543212849496253),(78,36271648864101102483046434),(79,1004408282301333551),(80,106115422691473),(83,515041091276016251770177159303),(84,115459056443467),(87,708186330525489717430808944659),(89,121506505072786),(90,15973335193),(91,465561775529117575319551556915063255744546),(96,138551350878272),(99,999901931748089994),(101,133605830647955),(103,136347495440417),(107,869297543829495962),(108,10588994101594923728925),(111,12987503189936136970272),(112,106115153797167),(127,74961887318280646809296993),(132,4464548965583463874585),(133,10470162465),(134,106115221397657),(138,106115557179488),(140,117657945587801),(142,26296534923593984359268377),(143,23879015370789649801011222),(145,16624574905800796888285198),(149,66800678634040638034854036),(154,106114751144017),(161,34457485285851971472023562),(162,56826413324833400558870668),(173,11843318655411645177888),(174,16980074635),(176,16912957518),(178,105563585888289),(181,9187577548526832779416),(186,12953297041),(198,79167052046361),(205,85771571175457),(206,108202698242195238399959087),(208,122608500039863),(210,12886081569),(218,10551893420373096783894),(222,194621209395299),(224,1819509228529057826),(228,8523413698179507732623),(230,255045873673483133110011969546),(231,10846928735012546469894),(232,10847144907794660253702),(233,58281029197895),(240,8781686107067412504746),(246,239478555724302879372056982676053456799775627191435274),(248,1080966172666880043),(252,131957436235823),(253,2170465435547780508135207559380998),(254,66800826302568819349110920),(258,86442107059913432592801817),(266,74961592138866218084008086),(269,10201727009),(272,1080925486374445071),(273,463043376061025054576750100511),(274,13577853039091116417041),(277,138554572120142),(289,32154296149512646441001482581962825534671677554717),(292,12618523262569463603279),(293,7870367244415686452791706793541649),(294,61151627840742612990354422816785563665),(296,1071959527396614286),(306,1085473625417654417),(308,11289920815357093109778),(315,67103131458874879391834201),(322,117269494288329120636485649),(324,1349350272047792569611518550783156927389179926),(332,131951059796049),(333,1080966727188471920),(334,16107307089),(352,16617236399593237087901235419493253126),(355,105563586043937),(356,7674638262215566803080),(362,75264598474125005643235473),(368,34155069282443334821085215),(371,7564079388915934544008),(372,68623707732133345900019043124610875426),(383,1022417731935420554),(385,136354408366169),(387,16913399920),(389,113643491624268673533354039),(401,12483428368),(405,2064570),(407,9150449853946866901047),(418,8191345276106266869906),(419,14794739153262386675778),(425,4103500470843171170172292024082191338051010594),(428,12027736546106405347334),(429,113643491678320666228826199),(438,15436562534),(444,1116971880478531599),(446,8781695141208057888977),(451,9150404801458388541468),(457,71946493708433412669367604883407241247),(459,43221496380180544797007894),(463,1425454),(466,1116992768381034553),(467,123314123386405015691821122),(468,103366643802259),(471,1139531665762771132),(477,138550948528144),(487,475422173577717847109814812808),(493,76473561196214090435281051),(494,10552015017563035787290),(496,131947905556510),(498,102258474082319),(499,8892402629995918885040),(500,16107839632),(501,106115422748817),(504,1139543759182545071),(505,1071959527396786318),(506,1522279351851835410),(508,1139544310817661106),(514,279794095989347741577211330592),(515,103375628089502813068115986),(518,931043344219167655751412285492),(519,1396214294466838550),(523,133605831155925),(524,8486502194534135013576),(526,14966857911),(528,8117414163181131243674),(530,76473524199148099456163994),(531,134702188167317),(533,1139544311354515643),(539,1099011914909606109),(544,999917878961627271),(547,8356949515742184425547805761994777),(555,123314123386405014953541657),(556,8966135554847280685234),(557,1139543212446843056),(559,1523837),(560,136903762043084),(561,119311441690777),(565,12322933991431280402446),(567,136354006221005),(569,136354006220952),(570,1072128616654118147537395466262),(579,1071983720074371111),(591,1080925487582421023),(595,1360166255524700202),(597,36271648864106050285371426),(601,16912678936),(606,102816284008587),(608,103366643826863),(611,12483190862),(613,58277270642703),(618,15054083459546891345990),(622,133606300901530),(624,1071962825931473035),(625,623997044361407796205868998823),(628,69823841904471627846181014),(629,133605160050823),(638,34155733468823776454246414),(639,58337570684929976759967886),(640,13282160193960348811304),(641,13282196222757367775272),(648,1085497268139065425),(650,118211661447347),(658,130854837248175),(670,871584749912597875665628561425),(671,710614156725252678529719926816),(672,83569393803297),(674,12618009843414642122777),(687,14942159955973048975366),(689,16644579511),(697,9335147000266197999803),(700,100059182391311),(701,12886147105),(705,307044495029234019142147137554),(711,299616552525263421529146122272),(712,16644522104),(720,195611453197918226425913270294),(736,106115221397649),(737,139101174431904),(738,103366643630219),(739,102816619356307),(743,1523790),(748,76473708738656327737770163),(751,14351864145614343323654),(752,1860017436120989718),(753,14499438098204019736582),(754,163425615864559321056148537350),(755,122608500039855),(756,282280554242613596177530372114),(758,1769969632627982370),(759,1842027226665910306),(760,3449143),(761,279807093454649707523289243680),(762,3514655),(763,3547439),(764,4464580488031405129753),(766,9298122867041077305433),(767,85772108308513),(768,11437413719096663924786),(769,9335169526511745941680),(771,3449113),(772,3514649),(773,3547417),(774,4868209151534943706761883082211342),(775,106691651544554202632413198),(776,3416349),(777,12987345559551132500000),(781,1116998272918749241),(782,3547423),(783,1805998429646946338),(784,14499591248083033849922),(785,9298276039463033053394),(786,3187015),(787,8228094636420488282251),(788,12322785372643577421855),(791,3350823),(792,139101174235281),(793,750248187656341085507639566350),(795,3481903),(797,1121502422436864160),(798,3579060206902842753046),(800,282270278373146871828672757766),(801,12987052816778924392473),(802,2892087),(803,34155991763778151293124625),(806,3547447),(807,1139532765609566362),(808,3350841),(809,1117012018358452376),(810,138548935098401),(811,136355885244595),(813,2064414),(817,3547457),(818,3219829),(819,10588822942266880737311),(820,12483739702),(821,1080943078694838302),(822,14942313105852063088706),(823,3579064710499651502097),(824,1139547611231387825),(825,3579060201952221806617),(828,29319698144469983294652438),(829,279805884750227058823260405774),(831,24181431311140196295327758),(832,3514703),(834,3187027),(836,1139532765072941213),(837,3383639),(838,3449175),(840,3514711),(842,132505379938449),(843,8523395679382683197575),(844,31435871780660690543067206),(845,2454419176951518759556780883509282),(849,279807093454708262015361998880),(850,102266997989527),(854,3383655),(856,3481959),(861,999917328266371207),(862,153824247165833033334017361607349995044895),(863,29319845686869884500394006),(864,11806208973589243494429),(867,12953509966),(868,1085498366912733360),(871,3894502447669697258207946639400982),(873,118209782145162),(874,14508844000472858901004305),(875,133603213631642),(877,1896081971361808440),(878,12550815898),(879,19647073926776208520060942),(883,16107651184),(885,1950089428668399638),(886,3383631),(887,117659959230487),(891,279803768576604378913216659487),(897,36572404367797585294180384),(906,279803768576604364068803043350),(908,1135033562417520711),(917,9298023790046486437952),(925,138553901662310),(926,106115422945456),(932,2398324455051618361358),(934,1121528813870317752),(942,16241868830),(948,463043376060961994285355622414),(957,73450729886136376067539078),(962,74051171000361621958098976),(963,1292624905967648790),(970,819738705199775883),(974,15237447501882203758617),(975,846779544417419398),(976,1035945574924869696),(977,8966117521756737683534),(978,122060556353675),(979,8781501462231469383835),(982,8855473044873370263623),(987,279794095952431733781381242905),(999,1117010367815032890),(1005,11142342353119804121105),(1028,139104597278907),(1034,42041297796421577016290080999682072602),(1038,11437274089914821189654),(1039,11437274089914821238809),(1041,19647110815764054913835025),(1042,792357796324581029851909455904),(1045,10552181672741024563231),(1060,623991300930350578592775528480),(1071,9150422813660022513722),(1073,133605160050886),(1075,29319845682366284873023505),(1076,12322934001327489499206),(1078,999920077314154635),(1079,14832836817),(1081,3383583),(1082,5821675550570462672554387705298976),(1083,122052032421915),(1084,864753257372328000),(1085,1117019159009239136),(1086,62871263855890825760309384),(1087,15680196381248863199246),(1088,26297162157928485549760526),(1090,1072112597870639041122626953241),(1091,3449209),(1092,999920077985243283),(1094,38718430767252305288160497218077425798),(1095,1117012018828288152),(1096,12483493912),(1098,3383599),(1099,1117010367815549017),(1101,4665330579186002438049520207462432),(1102,36574286124865180886564896),(1103,12986944725439260139551),(1106,14508844018487257410519054),(1107,3088695),(1108,450656116691009473866453155854),(1109,36573843430029008950460454),(1110,1080943081916342302),(1111,119311240405195),(1112,96723400612527874823880736),(1113,1085494517279613073),(1114,1116992773347090489),(1115,9298239982621621100591),(1116,8966158070098450612428),(1118,828762948495417479),(1119,1094478076094898346),(1120,11806425149669892284448),(1121,14206428078128464511811598),(1123,999920077112467595),(1124,1040432681274704047),(1125,188030850195478),(1126,1094477525801844870),(1127,11437526296992653131814),(1128,999917328803635350),(1129,8228076619823022727334),(1130,14206428078128464511844366),(1131,10551974489564368805902),(1132,16980541611),(1133,36271648864101102147403810),(1134,1121523864993988761),(1135,1139547611231568050),(1136,4827676528139644749808424494293014),(1137,10588940058398791647246),(1138,851266649557827642),(1139,8191327264458147504329),(1140,3514721),(1141,2892097),(1142,1085498366912831664),(1143,3481935),(1144,255041945181199821217651351566),(1145,1292586425543950368),(1146,10537361542),(1147,1135013221251834030),(1148,2398328957001978265617),(1149,247613398103517356856889901090),(1150,139102986444960),(1152,3383607),(1153,36574286156372784414244886),(1154,36574286084320138514333728),(1155,2629943),(1156,1544765462205054998),(1157,279798327561762279809043578897),(1158,2810143),(1159,26599578080260235488083990),(1160,3088727),(1161,2547999),(1162,133605831188693),(1163,1292563332980850710),(1164,1116998272919207993),(1165,106114617442461),(1166,139101174358176),(1167,255044967790932804961032200217),(1168,1040432131183337622),(1169,16980353224),(1170,1117010367546597430),(1171,2892119),(1172,995407130697097386),(1173,14315123807345938333762),(1174,1139547611231617208),(1175,106115422945458),(1176,1139516821147631770),(1177,1522279351851835399),(1178,4612122915974116999197),(1179,842269349062525062),(1180,999917878961684627),(1181,1139547611231699122),(1182,12322861933837510909966),(1184,569510453225519528251844984854),(1185,100949106403997718168084494),(1187,1139547611231748312),(1189,2941271),(1190,139104395731104),(1191,26599578080260235488075790),(1192,106115422896285),(1193,1044962120432017583),(1194,1040432130981970062),(1198,126449676247070),(1199,9297807599670978142223),(1200,19647110820264355939139598),(1203,1035930179346415643),(1206,3481969),(1207,1035930174715650106),(1211,16912613392),(1212,102816284008602),(1214,549706433878633453079281008662),(1215,247607957051741242705001398278),(1216,13872496542762679066649),(1217,102816283836477),(1218,1116998267818156087),(1220,96720965453179301778620448),(1221,1117025762857664601),(1222,1116976274834137143),(1223,102264246001680),(1224,999917328870719511),(1225,13872496542762075086873),(1226,13208332681418425950255),(1227,1134992876326101017),(1229,864757652734271518),(1230,1139532765609935048),(1232,1445686270402904086),(1233,19647258430258388293386262),(1234,10551803339584254976022),(1235,105560230076447),(1236,130854568714382),(1240,1085497268072161425),(1242,282280555201983913344918634514),(1243,1693488158186602552),(1244,1693481561116835896),(1245,1139544860908855483),(1247,869298093920878737),(1248,12885770273),(1249,133605092835482),(1250,3449191),(1251,999917328870465671),(1253,134704738697353),(1254,15906463915),(1255,122060556353740),(1256,13872496542762007986201),(1257,1094478076094898351),(1259,100949475365900790123339790),(1260,1135013221453193390),(1261,16040878255),(1262,136355885326525),(1263,7121163874714264961163),(1264,9150454358654328242328),(1266,1094477526070509718),(1267,1094477526070542490),(1268,106115422830746),(1269,106115355828271),(1270,2398346975798534291481),(1271,12987016787981636993041),(1272,1094496769738989718),(1274,1094498969164882074),(1275,12986944727638752886809),(1276,999917328870744214),(1278,19647110851799450076315670),(1279,6715398548333900587023),(1280,26599578134303431016529942),(1281,16980541660),(1284,122059885224090),(1285,10551929440923711389721),(1286,1094498968359362743),(1287,106115489947808),(1288,16926990841650492131688462),(1289,11806479192865420607517),(1290,23879015370781403396653070),(1291,710654055225011279457386168352),(1292,1044962122311188526),(1294,29319698144468883111936022),(1296,37783396393906147640672288),(1298,13691871403),(1299,1292586425275514912),(1300,29319698112917294823981070),(1301,16175128798),(1302,10551803340134145040406),(1303,139104933011676),(1304,1589814654229102662),(1305,29319698112943136233275424),(1307,16926990841650492131721238),(1308,29319698112917294823981078),(1309,13577312604388730871887),(1310,26599578080272879938953242),(1311,1135024762164027481),(1313,999920077246775434),(1314,12886179873),(1316,702614320642777113),(1318,8892402596457726746766),(1319,1094496770007425226),(1320,8486502191785355919560),(1321,1589788262728417302),(1322,1117024663345430617),(1323,869295894964674705),(1324,16926990787607296603275286),(1325,999917878962176135),(1326,6493974576207536177288),(1327,139104597450940),(1330,279805582297415733729370046486),(1332,10551929453568162258970),(1333,36574286124867380446887992),(1335,13208413754460270772294),(1336,1139543212446843073),(1337,1094498966614499475),(1338,1116998272918601785),(1339,1121530463808970968),(1341,1139547611231781084),(1343,1139547611231781064),(1344,9298276039463033012434),(1345,36574286156395326617550880),(1346,1508759207657734176),(1347,29319845686895725909377038),(1348,3579082724901046706193),(1349,24181431293125797785845777),(1350,842273747041968275),(1351,869298093920854161),(1352,999914579554689163),(1353,9335174031211086110920),(1354,96723215973969593341706272),(1355,3579060207452397232153),(1356,11437373169657520209951),(1357,139104530301141),(1358,66527567749207),(1359,36573843362462369485094944),(1360,100949475365906288218857546),(1361,98416425255046),(1362,1121528814205984976),(1364,96718234826095207838384153),(1365,8781690607368437637255),(1367,116560246309013),(1370,106114684551325),(1372,86441110935733452277014553),(1373,4888650045273050160963861810184224),(1374,708174244735713846544371671072),(1376,8597223194669492920498),(1378,1139516821147566234),(1379,1139540462862344379),(1381,26599578134303431016529945),(1382,9335174031208602861721),(1383,1950094376806318112),(1384,918845936964616346),(1386,1139544860908806301),(1387,12618009843415447429145),(1388,8781442908838840983698),(1389,1020139065046356348182167224352),(1391,849303339624973870246088081440),(1392,85222285721734),(1394,5821648315285725622554399351242777),(1395,118207768879242),(1396,106115422879904),(1397,132504104689824),(1398,999914578547695755),(1399,1139533313889231026),(1400,255039526444008785631066185753),(1401,1139547610761756872),(1403,122060555247643),(1404,34156139337730741036646417),(1405,10552235715936553009183),(1407,100059920646177),(1408,999917328870269063),(1409,139100771729562),(1410,76473708774670279739097240),(1411,139104597450939),(1412,8228225255655572308142),(1414,1094477526070542475),(1415,1085494518957662409),(1416,1085473625686147217),(1417,14832697501),(1418,1085498367919333552),(1419,8892402627796627103889),(1420,76473524203656097062863002),(1421,1094478076094660755),(1422,1139544311555875029),(1423,131406405189836),(1424,7261830577983853547571568783458310),(1425,103375628089503363965288518),(1426,1121502422705299632),(1428,7121271974850895151250),(1432,9150688559029829476539),(1433,1949911),(1434,1292580927314640918),(1435,12618036865013211848726),(1436,123616834470152191827386402),(1437,103366643826845),(1439,139104060407995),(1440,8781695141208057626798),(1441,1950141653927059482),(1442,1139544862318362829),(1444,64684246315537051739750414),(1445,569517102317698549896393785358),(1448,8781695141208057913558),(1449,136903761952921),(1450,1121502421899804825),(1451,1121523865061171353),(1452,11806479192865622130720),(1453,1094496770006950035),(1454,2064462),(1456,10551893412126692392977),(1457,12886425664),(1458,139104060407965),(1460,1139547611231625431),(1461,133605830877331),(1462,50474424068028620913950734),(1463,10551929453568162258958),(1464,1950162546862784544),(1465,9335174031211085889714),(1466,16175096030),(1467,10551785325185745502233),(1468,130307027779789),(1469,15503909039),(1471,117269494144199087408611362),(1472,96722588789153246367678496),(1473,1094478076094898330),(1474,121510599155912),(1475,999920077649633427),(1476,106115489857681),(1477,8966117537701804040339),(1478,1121529913046376658),(1480,1094496768799236243),(1481,14508844018487257410486286),(1482,34156139369260888915304480),(1483,12987052816778589241376),(1486,34155991763778151360233489),(1487,86441406191725022686732313),(1488,1040455772025512102),(1489,9335174031760506552529),(1490,16926990841650492131713038),(1491,8539466439748039542110470267093014),(1492,215419400557778545337688121373),(1493,139104597016753),(1494,1044962122311065646),(1495,75264635318068610969821394),(1496,75264635367608206870896850),(1497,786491),(1498,116009685147786),(1500,9335137999114257268946),(1501,42041338606387068421567555897875750926),(1502,4612122915974116933661),(1506,12550627462),(1507,102266796220470),(1508,1071959525383323694),(1509,132503769145519),(1510,123615100291544634567647238),(1511,549706433878633452525834149910),(1512,122105197422654854925770786),(1513,106115422830749),(1514,76473745668185917364961467),(1515,12654903332112488210463),(1516,130853629116558),(1517,1139547611298865383),(1518,1585388571379564576),(1519,29319698112943136232964110),(1520,1080963972637270070),(1521,1094498966815457414),(1522,103366643761299),(1523,12618117929806504124441),(1524,100617327452256),(1525,9150666051479267958950),(1526,1139532765609918618),(1528,139104395952285),(1529,4827785482278861670450123736801302),(1530,1117025214578606255),(1531,114912589840528),(1532,10551929459065653248025),(1533,8966135548799832473746),(1534,8818512056613516525702),(1535,133605831139506),(1536,8966135551548611543186),(1538,1040432681274695830),(1539,71939609680754869359984774),(1542,132504104689848),(1546,14362001441),(1548,1035927976296177703),(1549,12550758446),(1552,34155069304946488477171729),(1553,9664061455),(1554,12322888959833724805134),(1557,34155733468823776722681870),(1558,12617969311018801094687),(1561,102265051004955),(1562,1080966175620202523),(1564,16912957536),(1565,12987070831177165439005),(1566,26296202859679909463449614),(1567,134156727894231),(1568,86744597003439445391958033),(1569,105557411618831),(1571,6715407572583371096198),(1572,1139541012752597202),(1574,1071960077957988527),(1575,8781492448984833540251),(1578,824256600088977543),(1579,1135043461848514738),(1581,36574286124867380446691360),(1582,8486466149785069477952),(1586,139102986404011),(1589,1139547061341700271),(1590,1071959527396688014),(1592,1085494518353567920),(1594,122059884806282),(1597,1139531664957333675),(1599,16175194339),(1600,1139547611231781052),(1601,819711762869313590),(1603,67103352950441142543122578),(1604,8523413698176957669511),(1605,96217066512527),(1610,1121530463741853880),(1611,9298280542513844240568),(1612,1121502422637977753),(1615,12987016787981905813536),(1617,11806425149670160719904),(1618,65289410719586457463455889),(1619,139100771664029),(1620,1139516821147680944),(1621,1139547610560651485),(1624,139104932995265),(1626,1523742),(1631,139104597115068),(1632,963872585039691799),(1634,999920077649698973),(1635,16912957470),(1637,1139543211842691217),(1638,1121502422638190768),(1641,1121523865061171383),(1642,136353804386393),(1643,963853889651286094),(1644,684613670324084766),(1649,139101174431920),(1650,139101174431919),(1654,15503966383),(1655,122056126210131),(1657,100059182276625),(1658,12987016787981637378080),(1659,119311374590104),(1660,1134992876326101023),(1661,851277098341679246),(1662,963149692244623915106269544454),(1663,549710364953938369084457599111),(1664,9150454358654328373400),(1665,1134986279256858705),(1670,1135033558256771143),(1671,101167351849095),(1675,1044962119425318983),(1677,9298276032309361516649),(1678,8781564506578871468171),(1680,1117019159009247337),(1682,819740354534367366),(1684,995384038738034832),(1687,1121528811319943351),(1691,66526426882078),(1694,584369360696268334558463787146),(1695,106115422945455),(1698,819684821075894287),(1699,13872496542763753201720),(1701,123615100178952994481725446),(1702,999920077112828061),(1708,1071959525987303470),(1710,1094477526137757831),(1711,118211594469526),(1713,8191349782456284315798),(1715,8560311685525890449543),(1721,1040432681274720431),(1724,122608969900166),(1725,133605092581515),(1728,1035927975088218151),(1731,139104395731128),(1732,1139547611231748280),(1734,1139516821147631786),(1735,1139544861982597307),(1741,9150620988537844391975),(1742,133605092442262),(1743,133606300901577),(1744,133605092892873),(1745,279803768724178316658479456278),(1747,12322780866295170981919),(1748,100949106358957323512569887),(1749,11437373169657520111647),(1751,11806208974138932191257),(1752,1121502422369714342),(1753,23878056036510077672480790),(1757,122601989398551),(1759,1094478076094898315),(1761,1099011913835569335),(1762,279794095952431733781381193750),(1763,1067480120246591663),(1767,123617277192009961460531234),(1769,102814740267142),(1770,123315045737123898500644930),(1772,10847144907794660253719),(1777,8781690634858845749391),(1783,1121530463808970936),(1786,5111783786199394620848090802684006),(1787,106114617417881),(1788,1071953480082833423),(1789,16175055023),(1791,792729753094307879),(1793,1523808),(1794,14362820694),(1796,139100838830237),(1800,1099011914708263090),(1804,14905514202092173467682),(1806,1328616869145673762),(1807,9335174031209743712409),(1809,1139547611231649980),(1814,12987052816778924843040),(1816,1085497268072161446),(1817,14757953769650516557876),(1819,62871263855890825760325768),(1823,9003105606937009897651),(1828,7969822186296535220247),(1829,139104596238397),(1830,1612380482799722566),(1835,16616688747293212372292601788047179791),(1843,138555109081195),(1844,16913465464),(1845,11806461178467179749408),(1850,16912924726),(1853,1585388571379499040),(1854,103366643802266),(1859,1116958680366063631),(1861,289712426013869455805281026054),(1863,106394769933687039560712224),(1866,1024096),(1872,16913006656),(1876,2064480),(1879,1139544862049951931),(1881,1071959527396614283),(1883,62871559003796005113151628),(1895,26599578134316075467399182),(1896,1134975278972657679),(1899,11806208971389213605905),(1900,26296202859679909463449626),(1903,108202661326189092844003375),(1907,15237406969485557424159),(1917,139103187722418),(1921,139104395952315),(1922,9150404794861318774800),(1924,1860013037537542158),(1940,123314123386407213708361757),(1942,16912449595),(1943,10469466140),(1949,206716307021912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7200cc0e1105d 0x624192865910e6 0xc418687ec8063 0x343b88d5d0552) (w 0x5340a8814f0ea2 0x279c09b839f05fa 0x8d2018c0010412 0x3401681d5041e)) (q (w 0x41778151029e 0xc600086d70062 0x1d4201fc00113a6 0x215432c814d1426) (w 0x2fe40c78c8110e6 0x4dc00087ed05b6 0x208400c872f0552 0x1e7c3b8810301f6))) (q (q (w 0x660008dbf1706 0x283c043818311a9 0x8a2037c1f70d8e 0x132c31940978996) (w 0x1fb415489a7012e 0x7dc5c1813700de 0x83400c89e50386 0xc401f839f117e)) (q (w 0xa8200cc7710002 0x36fc00c8d5d0f3e 0x1e7a00cc0010062 0x171c00640319b7e) (w 0xc61048030807f 0x2c340008d5d0542 0x46ae82a1007e 0xc9418687f4807f)))) (q (q (q (w 0x61450588730cb2 0x196c3ac88290e6e 0xaa400c85b1062a 0x3ec0a682fd007e) (w 0x2a3409b8dd30206 0x1be00088bf13ce 0xe7c47c83cf0e25 0xca411f820b03fe)) (q (w 0x401682a90fea 0x25e39b89970cb6 0x2b616781a100bd 0x282c4398659012e) (w 0x20a439b814d132e 0x37400c85b10cb6 0x3ec081806f007e 0xb6a012c137004a))) (q (q (w 0x25e07d803f015a 0x9404b820d1901 0x1b74037800105de 0x96000806f0062) (w 0x121416888490f45 0x130c5068c5717fe 0x7540ed8189073e 0x1d64006865b0fea)) (q (w 0x5340a8814f015a 0x279401f80190b62 0x6600080250dae 0x11fc18a8c65117d) (w 0x5440a782ff141a 0x401289e50dae 0x2ecc3e740198032 0x962ca8e05089a))))) (q (q (q (q (w 0x2ffc1fe84e90985 0x1dfc3e585e48063 0x13401fc01102ae 0x2bc089811105c6) (w 0x1874305832502fe 0x280421786930cc6 0x1792037c0e5031e 0x13400881570efe)) (q (w 0x2bc089811105c6 0x1874305817b02fe 0x16442ce89050dc6 0xcfc2b885770b0a) (w 0x4072806f07da 0x6465a818f0656 0x25e25882148023 0x44402382e3007d))) (q (q (w 0x1b4c0bd817f0226 0x182c057809701ba 0x167448286e30c3a 0x15c42bb85850b22) (w 0x4470283fd07f2 0xcac0008b63031e 0xaa400c8891196a 0x11e1678562807f)) (q (w 0x341ae89230f49 0x2e2c27588630986 0x45ff83fd0962 0x130a056c0190656) (w 0x24ec2c2894717b6 0xfc22280ad112e 0x641958001008e 0x24ec56084c2807f)))) (q (q (q (w 0xcac00080479b12 0x4205fc03f0032 0x381444b8011858a 0x158c5b185911122) (w 0x1b9a080c019017e 0x8fc464839f1182 0x167437186630652 0x130c2b884450aee)) (q (w 0x4045ff83fd015a 0x158c5b1818f058a 0x32d400080bf0b22 0x2fe01f80191122) (w 0x38145ff84b116e9 0x224405f80010022 0x2b444b40118032 0x2d8a080c019088a))) (q (q (w 0x164408080110ac6 0xfc05f8b730032 0x4600c832b0002 0xcac00082d1008d) (w 0x15c201fc0110032 0x10a023c58907f6 0x91c0f840bf9ae6 0x1772080c229044e)) (q (w 0x4405f829f09ce 0x65c04941078986 0x9da049cb63134e 0x2fb41a289050186) (w 0x15dc2b282fd063e 0xd3c29885d10bae 0x2b4012412f9246 0x6401f8591088a)))))) (q (q (q (q (q (w 0xa1c3c58038815b 0xca4192859f1182 0x24843318887073e 0x12dc06e86a70d3e) (w 0x11f42498e0512fa 0x15c450183fd08fe 0x2b426784cd0aee 0x4bc1b484c31456)) (q (w 0x2d8c65a80931c06 0x41c1548011059a 0xcac01f8591008e 0x273a0aac0010032) (w 0x316c2498a030aca 0x24c097834902aa 0xaa41668b631c06 0x2b465a803f0b22))) (q (q (w 0xcac02381070022 0x8f2056c0010032 0x16c100823f072e 0x315406e80f7001a) (w 0x176c02181d71242 0xb345b18093015a 0x32d426181070552 0x1552056c0190022)) (q (w 0xf1c37384f704ae 0x1b6425d8cf50b32 0x15bc2bb868b0d3a 0x16440128e030bb6) (w 0x440218bff007e 0x6400080ad0b9e 0xd54490836c820f 0x41c217842d01ba)))) (q (q (q (w 0x4402180250b9e 0x15d41f6803f0b22 0x40568bff1c0a 0x3fc70141078032) (w 0x16440088c551242 0x12da097c019007e 0x1a740be83c510ee 0x1a3c345861d11de)) (q (w 0x380c012842d0d26 0xfb42c8836d06aa 0x2b45ff8e050aea 0x32d4043803f0002) (w 0x41c097839f0032 0x5f457b83c482ab 0x1a4c347861d11de 0x14cc276416f885a))) (q (q (w 0x33d42cc86e709ee 0x1b9a0c2c69d0db2 0x12341c886f71456 0x614439817d026e) (w 0x626043816f06a2 0x70c0d989b10201 0x1a9c151812b0bee 0x2cc62d84b70552)) (q (w 0x129449184a90b92 0x380c01281890926 0xcac5b585910022 0x15d41f6856f0aee) (w 0x40568bff1c0a 0x21c01f805f16c6 0x4bc1cf8019196a 0x37402fc155020e))))) (q (q (q (q (w 0x173a059c0190b9e 0x2eb202fc01900be 0x6140da83650702 0x10bc349868b0c3a) (w 0x173c701802501fe 0x40607d8e050b22 0x381470180250cf1 0x2cc080805e8257)) (q (w 0xfc0088cb5020e 0x15bc2bb801917fe 0x4056857507da 0x442b180928023) (w 0x4600c8cb5007e 0xcac00cca2f0001 0xcac0238000807f 0xc8c0ca8cb4808f))) (q (q (w 0x2b6501832a80bf 0x1b64059c3ed1dcd 0xcc4154859d139e 0x15dc2e58cb50126) (w 0x3684009844d015a 0x41da8213069e 0x164470186690306 0xc6c04940ad8656)) (q (w 0xcac2eb8cb50656 0x24c65a40ad815a 0xfc02380ac8203 0x3cbc3a0403f8022) (w 0x2b60c58cb4808f 0x2b402384a9007d 0x26fa01fce030656 0x11c1918043063a)))) (q (q (q (w 0x6440c581951122 0xfc65a80938126 0xfe19581831c06 0x60c65a80931c05) (w 0x4840bb40938656 0x97c10c85c110fa 0xcac254831d0bae 0x2b402381830202)) (q (w 0x64465a405f80be 0xfc701805f1122 0x17e18b8b3a807f 0x17c08586311489) (w 0x1bf2083c03f0306 0x66c3a18763030e 0x1d440c5882e825f 0x55632d86550b62))) (q (q (w 0x41c01f82f5029a 0x6141878154830b 0x20da01fc107007e 0x1fd432d8155832e) (w 0x61e01f8107030b 0x16c408389a70cb5 0x1fd201fc03f030e 0x41e4d385b102aa)) (q (w 0x15b20aac4b1149d 0x12c444441878b0a 0x66e29b8aaa8313 0x1b7a063c00b018d) (w 0x64c411418f831e 0x7a60ca886683b7 0xe20f7c34b0831 0x83c02940398992))))))) (q (q (q (q (q (q (w 0x7c60cb86bc80a7 0xa22101c1971029 0x165407f420988ba 0x64e0c9890a81ff) (w 0x110c105c3630985 0x12c41fe8bff04d7 0x29a40bd801301ba 0x9d601f80110002)) (q (w 0x20ba13bc46909d5 0xa2622282839876 0x93c1cf819b0e15 0x8fc3a68307048e) (w 0xfb40e98432851b 0xa3426188450aea 0x9dc00980f30512 0xc9415482b510a6))) (q (q (w 0x1a3432c869d064e 0x1cbc13a861710e6 0x1d443df830913da 0x4400087ed10aa) (w 0x340a68137007e 0xa261958151029e 0x15d41f68d0d0865 0x185c34680010986)) (q (w 0x5440a7800d04ea 0x1f1c07981370656 0x4414485b1051b 0x93c0178df4853f) (w 0x66c29b87130476 0xbe267823f03b2 0x91445b82d50e25 0x4414f802f073e)))) (q (q (q (w 0xcac0a8814f001a 0x414485b10fea 0x146476888a4805f 0x2c8a14fc5b110ea) (w 0x140c1a1836f06ee 0x30b41d388368547 0x74414a8269017a 0x152443a829f0746)) (q (w 0x133c3a683070546 0x4dc16e80010ab2 0x5440a7800d001e 0x185c34685f1100e) (w 0x3cc2ca861912da 0x1a1c31f85ef0552 0x17b435b862b0c3e 0x5343ac8327060a))) (q (q (w 0xac43c888430656 0x1fd443986590652 0x44146429f8b62 0x28e41b58f28851b) (w 0x11144878837096e 0xac42f7828d053e 0xbc1938329060a 0xfc13b801301e6)) (q (w 0x5343ac88070fea 0x1a7432c88430f22 0x16c43e3827510e6 0x53c00680110512) (w 0x409b832b02a2 0x11140588110851b 0x4c31f84eb04d2 0xc140f1802f0c3e))))) (q (q (q (q (w 0x207c07182910652 0xa3439b82b31b5e 0xb7401f80010ab2 0x1e440a687590fea) (w 0x185c2f886071086 0x1f1c13a88730cb2 0x3400882890b62 0x4dc1958151029e)) (q (w 0x15c422289b6805f 0x742146c3fd09d6 0x11442688039048e 0x103405e8c2d0866) (w 0x18fc368862b04d2 0x3b640f1861f0bda 0xa3400980f31b56 0xad41948325060a))) (q (q (w 0x1a3432c802f10c2 0x185c43988870be2 0x1f1c3c8884304ea 0xa242d887f50eb2) (w 0xfc00085590022 0x3c0a6813705ba 0xcac0a8814f001a 0x21842148a3e805f)) (q (w 0x140438a835884d3 0x2f414a84d103a2 0x1ae4343862507ea 0x19b41a3892b0c5e) (w 0x12dc24d84091e52 0x7cc41b80bd86de 0x15c42bb85990b3a 0x9a4217890f07da)))) (q (q (q (w 0xfc000855910c2 0x1a742f88887001e 0x185c34688cb10e6 0x5440a7800d04ea) (w 0x1d6421480f3026e 0x9a6421832b029a 0x79c1b880d111f5 0x44c088849b0812)) (q (w 0x17f42a28ad713ee 0x10a446582d30e6e 0x36ac49788430f22 0x17c430380f3007e) (w 0x21cc34e86170d1a 0x5440a7800d04ea 0xcac0a68759026e 0x79e41b802f04d2))) (q (q (w 0xbc0f382a9125d 0x24bc19541e78656 0x46461d4269805e 0xfc13482d3105e) (w 0x21cc34e8429005e 0x5440a7800d04ea 0x79c2d88751026e 0x214a017c32b029a)) (q (w 0x1d440178283153a 0x21cc34e81e70b62 0x53409b803f04ea 0xcac0a8814f001a) (w 0x123c1a68a24805f 0xbd417d89dd1662 0x167400d8e8a83cf 0x9a60268dab1532)))))) (q (q (q (q (q (w 0x2dba144c39110d1 0xcaa14fc5e5009a 0x39d401782a38dba 0x1a74141402f8022) (w 0x2dec261428390e6 0xa0a166c00117fe 0x342758275088a 0x5440a6814f0ea2)) (q (w 0xcac01f82a3026e 0x4401780131cea 0xc1a141c8550002 0x206451588370e2a) (w 0xd8c222844301ba 0x5440a7800d09d6 0x16c416682a3073e 0xff45ff84c30506))) (q (q (w 0x401780130962 0x196c008832b007e 0x10540588582805f 0x264c088829104fa) (w 0x182c22980e70576 0x1a2c36c86930c9a 0x17545ee8e0284fb 0xa8e237839a8507)) (q (w 0xdcc0e087cb0cd9 0xb7c13d83a10822 0x16742cf81b703c6 0xa4c14884b71e76) (w 0x1a2c326869d0db2 0x10a4095842f0d26 0x16e43e9412b889a 0x4ac19442cd9076)))) (q (q (q (w 0x10bc3498663064a 0x1f2a095c44d056a 0xb7e3ff82d58b72 0xba177cadf085d) (w 0x2c44da42ff8032 0x444148854506e2 0x182c326868b0226 0xe8420486e30db2)) (q (w 0x15dc44e8c5b0b3a 0x15642c885710576 0xb7c166803f0002 0x113c008866901ce) (w 0x387c17f40b187da 0xcfe017800105a6 0x9f4172864d1531 0x2c46168acb0d26))) (q (q (w 0x16ec01f80010ab2 0x32d40088669005e 0x1e145d5427d8b2a 0xc6c47e83370926) (w 0xaa4701802f007e 0xc6c33883368697 0x11341a5434d8002 0x380c017834d0b22)) (q (w 0x11fc23e897c8697 0xfc00085710baa 0x5aa1a6c44d005e 0x42c282ff067e) (w 0xaec13e433f805e 0xbc1a585c284fb 0xc445078d8c8697 0xbd21a5c02f0696))))) (q (q (q (q (w 0xf9a1b0c31107b6 0xd961308c7f0d92 0x248a1b5c44d18b5 0x4a409383e9071e) (w 0x136c27282d9035a 0x44654847b0bba 0x130c2c282f50696 0xd842c485c906ca)) (q (w 0x31ec01783110002 0x49e0178d8d040e 0xc44093845918f5 0x49e000802f1b1a) (w 0xdac2bb8e110699 0x3cc01f80010b22 0x124c0088669196a 0xcb415481271c06))) (q (q (w 0x11e45e741298696 0x15c4448847f08fa 0x4094858505a6 0x19a465a80f3007e) (w 0x49c0178e030022 0x134403b81d08253 0x18b414a85990646 0x157c3208577035a)) (q (w 0xabc15c85711122 0x1dfc1f680b1003a 0x10c409d813904d2 0x29a45b78a2d185a) (w 0x1874326868b110e 0x12dc353869d0d3e 0x4a419f8591089a 0x124c2548e03008e)))) (q (q (q (w 0xbc01f80010ab2 0x3cc16f834b0852 0x440938669196a 0x3cc5b085ce8163) (w 0x7cc49980bc8253 0x125c14286850b3a 0x30b421884b70976 0x17c4346869d0b32)) (q (w 0x4a430b8873110e 0x6b40d48323008e 0xb7c16680010ab2 0x19a205ec44d01e6) (w 0x1644226801104fa 0x4a609380b105fe 0x1d424b85df0509 0x1a745b784b70976))) (q (q (w 0x1a4c345877f0c3a 0x10bc09e813b0272 0x2f209dc0f31402 0x4ec1f685710aee) (w 0x6b40d48323008e 0x422681291122 0x44334834b007e 0x164465a82df059a)) (q (w 0x380c09380b105fe 0x114c03740b1824e 0xfb40958e0280df 0x19a465a80f3007e) (w 0x2f60588b630022 0x25fa093c4290049 0x13400e81b704f6 0x30b421881e30176)))))))) (q (q (q (q (q (q (q (w 0x29a45b782930522 0x1874326868b0652 0x167437186d90cc6 0x15c42bb8127120a) (w 0xfc00082b5017a 0x2c45b182df059a 0x443348cb501e6 0x380c30986e6817b)) (q (w 0xbf419282a91bde 0x1a2c331869d0506 0x1614079842f0d26 0x85c53f41278002) (w 0x11144a3850b197e 0x15c426183ed024e 0x2f42c8893b0b0a 0x43348cb516c6))) (q (q (w 0x2c4017803f0022 0x11fc10682f8817b 0x161418a85d51902 0x49e05e802f0002) (w 0xbc2ea847f05e9 0x4a605e802f062a 0x120c24283150849 0x4ee21585dc8257)) (q (w 0xc9c19281eb16fd 0x4e417a85df05fa 0x198c30e8a69026e 0x10cc440869300fe) (w 0x4ec29b884b06aa 0x21043c7880507da 0x3c02f875701e6 0x205c20184bd001a)))) (q (q (q (w 0xbe40b380da80ff 0x7dc18a81310266 0x168446182d7131a 0x21c0e18bb5004e) (w 0x1da442c4027800e 0x9c60340db8a66 0xd5442580db09ea 0xfb4043888106a2)) (q (w 0xe7c3e280f30fe6 0x4a42b2807f102e 0x1f143f9840307f6 0x422281270eee) (w 0x2c4017803f0022 0x395c1cf4027817a 0xc9c19282ab00fe 0xbd43ab82fd0272))) (q (q (w 0x198c30e8b6f00be 0x30b45008693026e 0x20143c7884101e6 0x43bb87c50fe6) (w 0x2c4017803f0022 0x9e01383ed017a 0x280433181371311 0x1fe61680f30d26)) (q (w 0x1fc3e082230f69 0x1ec46218ece81b7 0xedc64040db81b6 0x142c18a834f0baa) (w 0x49c01341298b0a 0x49e5bc8b3e804f 0x15c42c4834f017a 0x401780271246))))) (q (q (q (q (w 0xc9c11f87a68263 0x21cc39a86590086 0x176c09b8a6913da 0x238c0bf413b85fa) (w 0xbc18a80bc82cf 0xbc05e813115de 0x4ec568848e8263 0x2f401f8aef0b9a)) (q (w 0x1fcc00887c50eee 0x9c46f85710162 0xe7a09dc02f0002 0x124c676883503e2) (w 0x1ddc42c813b139e 0x1e3c40280b10fe6 0x130c01788df1082 0xd2400080270aea))) (q (q (w 0x8fc5b6413b8262 0xe7c58a8e31010e 0xd244e78dfb0b92 0x7ce23d8b1883d7) (w 0x4ec63f81eb1e06 0x1f1407980bd007e 0x237c2b887770022 0x9c2ba84c3005e)) (q (w 0x237c40b81310002 0x9e000802f004e 0x4c6249836b0ed5 0xd3c05e85db024d) (w 0x42b8802f0b12 0x340a786dc824f 0x8fc12786f90336 0x33d43538663064e)))) (q (q (q (w 0x15d4261803f0022 0x12f4013844d0002 0x3c0c3e0413b817a 0x49c15a80b50276) (w 0x2f4058861b1232 0x9c2ca8011005e 0x28e409b89788277 0x113478187ef07a2)) (q (w 0x1ec407980b503d7 0x2464093803f0276 0xbc05e80b10c36 0x4ee01385950022) (w 0x2d213ec99b0ebd 0x9f409d82fd0982 0x2f405880111232 0x2d609380270b2a))) (q (q (w 0xe7c371861d0369 0x3cc22681eb0b3a 0xe209dc7b10fce 0x1674192837704f6) (w 0x91c44386590b36 0x30f430b8873036e 0x21c0da85a112c2 0x238438241eb81e6)) (q (w 0x10a42268a550326 0x2bea141c0f30b2a 0xbf437182f50c3a 0x3c0c14189050b3a) (w 0xa0e26781eb073e 0x1f04142c52b1575 0x1ee444e83c707a2 0x10a409d8283124a)))))) (q (q (q (q (q (w 0xa141f0413b8b2a 0x1dac226889d078e 0x49c05a813b0ec6 0x2c401f8011069e) (w 0x16242ba84c30aee 0xbc05e80270ae2 0x3bec4e740b58002 0xbc05e80b50692)) (q (w 0x7c415f8038816b 0x1ecc3be87b10726 0x221c5b78f3b0b32 0x21c353869f0c3a) (w 0x186c13e844d1c5a 0x7ac3f340398b2a 0xe4098836b0f72 0x7cc1b48ced073e))) (q (q (w 0x133c05a84931246 0x15c42bb85750986 0xbc01f80110002 0xe601380bd0162) (w 0x2cda05ac8eb1c59 0x2c0c05e412781e6 0x4c601c802f08fe 0xc9426682870d35)) (q (w 0x16840e281b703d6 0x3cc0da88730cb2 0x71622687e68277 0x193436c826916dd) (w 0x2804349868b0c3a 0x15643f081c5085e 0x71607982dd0002 0x10cc316835503a1)))) (q (q (q (w 0x1a2c2af81bf1b56 0x6ec05c86411202 0xbf419289a30cb2 0x134042813705ea) (w 0xb740da8b6f14d2 0x132420640b981e6 0x74431586650c42 0x9ec1a7839d0276)) (q (w 0xc94010835503c6 0x36ac54c84330652 0x221c2f8868d0cb2 0x16ec05c861710e6) (w 0x1fc228844901e6 0x71403f844d0ff6 0x2c4017803f0ab2 0xfec1f68027017a))) (q (q (w 0x2492010c0010072 0x2b7c216413b8852 0x22c20dfc5950276 0xf44353889d0cc6) (w 0xf1c44e41c599ea 0x14cc2958abb0aee 0x1ec40e287c1168a 0x33b406d839e83e3)) (q (w 0x7c43dc40db9456 0x1ef42ca8429124a 0x1ec41a781bf06aa 0xbc01f80110042) (w 0xfec1f680270162 0x8609880010072 0xd543de812b01b5 0xfc0008adf085a))))) (q (q (q (q (w 0xfb401380bd005e 0x443d881310072 0x10a400889250162 0x295206dc0270b2a) (w 0x70c2468beb10f6 0x36ac2cd839b026e 0x193436c84bd14d2 0x1a4c345839f0c3a)) (q (w 0xfc4408433010e 0xfb42ca80bd0852 0x841a481310072 0x9c22680db01e6) (w 0x21ec0f58a18837f 0x165421487e714aa 0xd541a884f7089a 0x2e8405c8c5c83d7))) (q (q (w 0x70c30e81b5073e 0x7ac2cd89030dc6 0x15940df833b06a2 0x42ac8a030aee) (w 0x2c4214802f007e 0xe41f68027017a 0x6fe06d80f30262 0x142427685651011)) (q (w 0xd54416853303d7 0x187405c41f186a2 0x7c43fd84330d26 0xfc2ac81bf0fce) (w 0xfb405e80b1005e 0x8409880010072 0x9c22680db01e6 0x9a403f87e08043)))) (q (q (q (w 0x187432686d916de 0x30b450086930d16 0x156406d80f30042 0xb74058803f0002) (w 0xe41f68027017a 0x1dcc0e2876a8043 0x7ac1a7407f8ec6 0x14cc34a8abb0a56)) (q (w 0x1a9c5b885d48173 0xf4c44e84bb0aee 0x1fc3b580b90de6 0x1a2c216835112ba) (w 0x1d8c1fd83ed15b6 0xbc01f80211a6e 0xe401380bd0162 0x4ea010c1310002))) (q (q (w 0x33f203fc595056a 0x92c1e080f101d6 0x18744c186ed16c2 0x4dc353869d0cc6) (w 0x1e41e9866f113e 0x1654782807f0f72 0xad43dd877d0f66 0x154c10c80a680ff)) (q (w 0x12f429a825d001a 0x5bc0388087073e 0x1a5451587bd06aa 0x2e61fd840307da) (w 0xe7c04382470c1d 0x10b41aa87bd19da 0xf4467a869d0d16 0x1ee402f80b90f82))))))) (q (q (q (q (q (q (w 0x4c413e87bf00fe 0x401f80bd07da 0xad401780390162 0x4ac00880270042) (w 0xe400080bd0262 0x10a415a8925005e 0x4401380210b2a 0x6d44bc839e80ff)) (q (w 0x280434981370c3a 0x3cc3f3844d185a 0x8413e807f0f62 0xfc008803907da) (w 0x8601380bd0162 0xe601080b10fc5 0x84013844d1015 0x190413d890480ff))) (q (q (w 0x742b8804d0aee 0x10c41f68b6f1532 0x2b7c1778a171202 0x42ac820315b6) (w 0x2f416e802f007e 0xe9440580f3004e 0x165400887b50fee 0x1fc01c8021004e)) (q (w 0x8400887b480ff 0x13400d86408163 0x29a46d58a99060a 0x1874326832516de) (w 0x1d1c71686a70cc6 0x2c415a87f71016 0xe403f84930952 0xbc01f80010ab2)))) (q (q (q (w 0x8401380bd05ba 0x9e48388ce8037 0x6e010801b0ecd 0x862bb83fd0ae1) (w 0x4c36c80398b3a 0x1fe00080110036 0x133c058c4c317fd 0x18ac147821f03a2)) (q (w 0x4c2ac85ed0bd2 0x2e600080110036 0x6c00980b10001 0xc411d40b18022) (w 0xe7c05885370962 0x3bc03880b90482 0x5ec0be80dd01d2 0x8fc03f88731202))) (q (q (w 0xfc1928329060a 0x4008801b0026 0x1974443803880ff 0x4400d801300fe) (w 0x2f146ce40398002 0x1fe13a817b01ba 0x1f4c79d86e30c3a 0x6c009803f0072)) (q (w 0x241201cc0010022 0x4c01f83010042 0x8600080110036 0x53c058c3630019) (w 0x3746ce844302a2 0x1674371861d02f6 0x2ffc2b884c30aee 0xe43d784b107fa))))) (q (q (q (q (w 0x6c009803f0042 0x2b8201cc0010022 0x22e45f6899d0732 0x218c21f84c306ba) (w 0x12c41fe8bff09d6 0x6c009802f07f2 0x37e205cc0010022 0x111405c40bd847e)) (q (w 0x9d400640398072 0x36742fa8151029e 0x16e406e864b0efe 0x1df43c48a59119e) (w 0xfc01c81bb036e 0x4008801b0026 0x62434b800c8073 0x119c231892310da))) (q (q (w 0xff45ff80b90986 0x246415a86690962 0x4400d8013005e 0x36e19085950002) (w 0x367422181510161 0x11d2058c3fd0962 0xc31581d116ea 0xa440f185e90bda)) (q (w 0x193425883210526 0x2c2001c76d0eb6 0xc06e8d9d029e 0x133c5ff85590ebe) (w 0xc143318329196a 0x842ce89050dc6 0x15c426184450aee 0xfc1fe8bff0172)))) (q (q (q (w 0x4008801b0026 0x32001c0db0072 0x12a45ad80218f4a 0x19a465a804704ea) (w 0x4c1fe84b1005e 0xe600080110036 0x17c39c807f0e7d 0x1674371861d0072)) (q (w 0x2e42b884450aee 0x4c017803f07fa 0x36c00080110036 0xb6449740038006) (w 0x139450784430236 0xfe42ee8b311b1a 0x2ffc26180b90962 0x6c00983fd0ae2))) (q (q (w 0xe601780010022 0x221c57389190519 0x9d41b186170886 0x1d8c0a8814f001a) (w 0x130c1fe84b105ea 0x400d801317fe 0x442ca80390f62 0x246436d407f8006)) (q (w 0x110c13a80fd0c2e 0x6242728763001a 0x1fc2e68b330f4a 0x2ffc26184b1005e) (w 0x15c42bb80b9088a 0x400d801307fa 0x442ca80390f62 0x30c0a9407f8006)))))) (q (q (q (q (q (w 0xc742e687a50916 0xebc58f40b18962 0x316a06dc3fd02aa 0x118c70188910576) (w 0x2c406d8493094a 0x2d8c2ee84e50886 0x11142bb807f0cd2 0x2ffc05c85710986)) (q (w 0xfc00184b107fa 0x4400d8013005e 0x88c42c40038002 0x28ac1cf8777102e) (w 0x164401c87f319da 0xff45ff88df0986 0x4c017803f0962 0x1fe00080110036))) (q (q (w 0x55c19240038006 0x182c01c81110fce 0x380c3a587290cc6 0xfc2ce8c5b0dc6) (w 0x111432788df00fe 0x122c2498d9d01ba 0x12c45048463005e 0x15dc05c8003026e)) (q (w 0x6c00983fd0ae2 0x224201cc0010022 0x24640f386690576 0x237c2b884630072) (w 0xff405c807f1412 0x4c00181370962 0x4008802f0036 0x4620e8dfa8007)))) (q (q (q (w 0xbe12989a9066d 0x158a01cc95f0ef1 0xc6c592403f999a 0x19c4000407f8ac6) (w 0x1fe03f85630636 0x20dc2b18be91b61 0x2c603f839f01c2 0x18ea05cc07f11ed)) (q (w 0x3a62b182cf0306 0x36cc11f803f009d 0xa8406e876b01d2 0x20dc05881c30172) (w 0xb3c363839f01c2 0x2c92027c07f0ac6 0xb3c687825319f6 0x3140068563009e))) (q (q (w 0x158c1678db1054a 0x158c1678a728173 0x130c05c81d5001a 0x325c027806919da) (w 0x1fc027806919da 0xcaa027c563059e 0x3743bd406980fe 0x3846118c970c1a)) (q (w 0x13c003807f073e 0xb3c034807b0386 0xb3c0348d3f0ac6 0x1c0ef40b98ac6) (w 0x158c167807b009e 0x1ec12c803e80f7 0x554238407b8172 0x2941c2886f115e))))) (q (q (q (q (w 0x19c4468cd3008a 0x325c27085870466 0x224003807f192a 0x96419c81ad009e) (w 0x11605c8563059e 0x22402282010469 0x276405c804f04b2 0x1382022c07f00f6)) (q (w 0x1c0ef8231045e 0x36c412988f680cf 0x1140c1833900ce 0x13c03f8563059e) (w 0x2c412988c8808b 0x1160228563059e 0x1fc0d084e30bb9 0x11401f820f1b7e))) (q (q (w 0xfe034804f0ac6 0x1164f585631a5e 0xfc0228011073d 0x17fc52487288023) (w 0x1dac3218776807f 0x10041388574808b 0x24005808c809f 0x97c09a829880cf)) (q (w 0x10c10d40698e7a 0x60c0b98a4480f7 0x2c606787f280ff 0x1eba05cc27d0eed) (w 0xad442c40cf865e 0x1ea070c7c10fde 0x1ee0c181751236 0x1c12074c2210ee5)))) (q (q (q (w 0x46e0c680ef96c2 0x268a095c3550859 0x240456d4131856a 0x4ee46782b5026b) (w 0x15242a183d10455 0x5be3d6881282a7 0x6263de80f30edd 0x6363d785b70f85)) (q (w 0x196434e8243064d 0x1f54124856c8343 0x23b46388c7f0f9a 0x1a2c19486c1047e) (w 0x11c353869d0cc6 0x381425481a313ee 0x11945b18e031122 0x251c154844508da))) (q (q (w 0x46c485851962 0x1f1a0d1c50d0926 0x1c6434c41bf978e 0x39465a41c58e76) (w 0x27dc34e868b085e 0xff46b141d1889e 0x124c35281d11c0a 0x2b449183490006)) (q (w 0x7460008e03008e 0x16146c48d9f02d5 0xe7c5cf8cb483ab 0x1a9c30e8ced0b9e) (w 0x358c2618e0513ee 0x1a940e883ed030e 0xd24249889103aa 0x11c05680031246))))))))) (q (q (q (q (q (q (q (q (w 0x61a056c0011c06 0x9cc28584030986 0x11b456682d1128e 0x248c1a48003015a) (w 0x38fa056c4a90002 0x74600080030986 0x1fba056c0ad0655 0x1bac3d741d590f2)) (q (w 0x11b414b86a71982 0x251c2798c9f0552 0x142c2e787d91b12 0x248c13387d10346) (w 0x176c24980930006 0x4056832b0962 0x12c4702835112de 0x142c0e841df815a))) (q (q (w 0x11b4566894705a2 0x1f641e88a970e3e 0x1f440d187cd0ec2 0x38140ef84a51246) (w 0xcac2c280ad0962 0x39444841d18002 0x4f44a386bf16a6 0x213c023850b07a2)) (q (w 0x130c2e78cb5105e 0x129449181a30126 0x124c2c284370952 0x405684b11c0a) (w 0x11e19581d10b72 0x1d62056c4f71c99 0xcaa0d1c7410b66 0x11e0008047145e)))) (q (q (q (w 0x10b46168c830311 0x626216895d085e 0x74667a89270255 0x12dc25d83cd1ba9) (w 0x3d4076897e83bf 0x13ac70240ed8572 0x15ea07ac445089a 0x17fa0f1c183066e)) (q (w 0x78c3b5857b061e 0x78c12c857a83c7 0x79e2ff876a83c7 0x19ea0a2c0d50289) (w 0x99c00141eb89f2 0x1d1c18087e283e3 0x806229844683e7 0x80e008831d13c1))) (q (q (w 0x60210fc357080d 0x283c17b42219226 0x1ee476c876a8447 0x1e443f86188457) (w 0xb02118cb6107a6 0x24b43f9423386ea 0x1a7425b8e2d088a 0x2dbc61e88730552)) (q (w 0x174580800c8487 0x9260aa84b107fa 0x10c40ea8a2b0f41 0x10a4163844d0976) (w 0x9b43d8876301e6 0x1a743f38b630006 0x185c43987f30d1a 0xbb407981811c46))))) (q (q (q (q (w 0x122c6628763026e 0x1fb42d887f500e2 0x2d8c001826d0f62 0x4cc1518d4c8303) (w 0x1c840c182c70552 0x193446b8b6f0522 0x113421786930c3a 0x1f943b180f30fe6)) (q (w 0x9a65a28a428267 0x99c0388a2f0265 0x1ec43f685b10fea 0x8c015824904da) (w 0xfb45b18271001a 0x1f92099c7e70006 0xc13882490302 0x174463418196c6))) (q (q (w 0x1e82099c1810266 0x2dbc4408617174e 0x1d8c56a80f3148a 0x1fd413380710266) (w 0x9b43d887ed0b62 0x270c3f28b630006 0x90a099c05d00b2 0x1f9c2548763148a)) (q (w 0x1ec43f281330926 0x15a42b589c30fea 0x2d8c2d8826704da 0x17403887ed0006) (w 0x2c02099c3ed00b2 0x1fca0c0c4b107fa 0x81c1644249945e 0x9ee24f877284eb)))) (q (q (q (w 0xca4192823f0131 0x9f63118a5a8133 0x29420adc15b1181 0x1134218428391ce) (w 0x124c543428586aa 0xa36248848b0722 0xe4434e8e7b0911 0x4dc0be867f10e6)) (q (w 0x14d4526428d851a 0x12c283837c852f 0x3407b82da8097 0x95c46442998022) (w 0x340168b628543 0x1e5c29b81d700b6 0x2d8a016c0110002 0x4116820f117e))) (q (q (w 0x19c01680110f2e 0x8ec1038954805b 0x1e5c29b81d7005a 0x9543cb402d8022) (w 0xa116c02d0022 0x16c0cd800d04de 0x14dc000802d045a 0xb6008879703ae)) (q (w 0x15ec116c44f0e29 0x8ee3b187210fce 0x2c1214fc29f02f5 0x28c425a42a38022) (w 0xb262a08728854b 0x932167cbff0001 0x1be2126c6c30d3a 0x3a1c38842d19a8a)))))) (q (q (q (q (q (w 0x388c23f818685df 0x11fc2b489ba85eb 0xbfe6248ac685f3 0xbfc2e484a51a79) (w 0x6a417c856d02a2 0xbcc17a82d90142 0x176c4ed81ff13d2 0xc4419b83330022)) (q (w 0x441f882530a4a 0x81c2c28d0085eb 0xbfe188801111b2 0x4419b805313c1) (w 0x84c68040538622 0xc440088ac71c46 0x1f1476c87768603 0x20d2196c22b06d6))) (q (q (w 0xcbe3bb8711032a 0x1be42ce88a71531 0x88219cc195089a 0x1c1454c80f300ee) (w 0x29aa110c3390f72 0x8843b588ad089a 0x99c2bb832d065e 0x4dc24982f30ba6)) (q (w 0x283c15482d30426 0x2bac11183eb11fa 0xc440098335066e 0x88617a8011073e) (w 0x187419ac9ff02f9 0x3c0c45686e31db2 0x1134249889d0b3a 0x4c0f8822b065a)))) (q (q (q (w 0x8840d6818305ea 0xcb600882d30552 0x1c143b580771879 0x2b1c249836b0f72) (w 0x2b14498820d04ce 0xe7c009832d026e 0x8840d6818305ea 0xcd2196c0110552)) (q (w 0x2be43b943399db2 0x187419c866b0de6 0x8ac716844d0d4e 0x124c13389e9026e) (w 0x297c1b088d90a46 0xcb42bb8d8f1376 0xe7c00083110026 0x6b40c182f50022))) (q (q (w 0x2162196c2a90442 0x7dc6cd87db1456 0x17c431b82f31b56 0x284430b861904ce) (w 0x1c44079807702fe 0xb4c19687c50eee 0x10c18880130552 0x60c17a8011073e)) (q (w 0x20d20fbc221035a 0x3102196c7110a7a 0x1c14417883100d2 0x21cc34e832d1c5a) (w 0x1a4534833480d3 0x129a034c39f0022 0x93457c88950a32 0x1dac3bb8771089a))))) (q (q (q (q (w 0x124c03486f30ee6 0x27a45638c81026e 0x361c11f82070426 0x60c0d681f71952) (w 0x44009839f0442 0x1a600082f50622 0x32a412f8d290601 0x1a417f89e900a6)) (q (w 0x7d446d41f78002 0x28ec3ad873901a2 0x282c55e81110226 0x1a8430e860b12da) (w 0x12dc4548b490d4e 0x169c01b844500e2 0x13942738369007a 0x1774491800d0252))) (q (q (w 0x2f940a884a108f6 0x320429184930b2a 0x24417a839f099e 0x130c0b481af0dde) (w 0x388c17c81870b0a 0x27a409b82d91962 0x14c0c181f70552 0x1a417f82f304ce)) (q (w 0x4400983110002 0x99c0fb82a90456 0x27a41798183026e 0x403482ff00a6) (w 0xde18880110026 0x14e1aa83d31439 0x1fda034c9010c09 0x24619d833d1b4e)))) (q (q (q (w 0x15d4000412991de 0x7d6599803682d3 0x5a61f684bf02d1 0x2d820fbc07913ad) (w 0xc547334221922e 0x33fa126c85305ee 0x39a216cc5db0302 0x233400042f9806e)) (q (w 0x2c004800305ff 0xff4576808c8603 0x23625880010302 0xbe61808c8b05f2) (w 0x2361808c8b0119 0x24f425c856b0151 0x70c477869d0392 0x88430c88731096))) (q (q (w 0x1f140798b6f0462 0x1c4001826704da 0x205c41a83d3104e 0x8c213812c8153) (w 0x175422283030056 0x11ec514800d0366 0x4dc02c814d05da 0xf4c05480031cd2)) (q (w 0x205c3bb8071106a 0x11aa011c32f0e22 0xf5412781f706a6 0x25b44778dfb10b2) (w 0x30f430c82b10556 0x99c13687c516de 0x8c40b878f0006 0x1fcc04688270002))))))) (q (q (q (q (q (q (w 0x322c388832f05f2 0x8e3bb80710602 0x90c0388c431791 0x1fd4133826d0f62) (w 0x1bf45b185b10006 0x1f8c3f6876303d2 0xe7c12886fc8057 0x90c0388c4300f2)) (q (w 0x1fd4133826d0f62 0x1fb43b185b10006 0xac09e87c90fc6 0x18f4794402b8ec6) (w 0x16604281791a96 0x21609c821f1a95 0x1bf2046c44d0491 0x33d433787ef1996))) (q (q (w 0x21cc346869d010a 0x1f943f087810c2e 0x1645b740858fc6 0x1a14046808514d2) (w 0x3cc31e8f291256 0x2d8c001826d0f62 0x124c39584970936 0x29142ac87e30056)) (q (w 0x1e043a187630bb6 0x12c43f287e90fc2 0x2f5432d402b8fce 0x10dc5174059808e) (w 0x70c0e440858b0a 0x2c243268c6d052a 0x2d44616850b0d26 0x3cc13385db088a)))) (q (q (q (w 0x41c4d18132811b 0x7fc62388cd05fa 0x176c6448e7d0a4a 0x12c400980f304ce) (w 0x2a6001826d1cea 0x2b5c05480430965 0x54c325823f0d22 0xaa418384f71532)) (q (w 0x2342d58a770b4e 0x12141fd8ba70d8a 0x3aa4133856d07da 0x12c4009865b01e6) (w 0x11c13680851cea 0x8ec3f1408d8006 0x1c0412f8b288153 0x1edc38a86470152))) (q (q (w 0x168c2598191089e 0xe7c0218b4109ee 0x3cc75482670bb6 0x2a60018e750cb6) (w 0x1c40e4878716dd 0x7646e9412d81e6 0x7fc2ed823d18da 0x60c57481068267)) (q (w 0x4cc0e4822f025a 0x176c02583070152 0x12c4009827104ce 0x9b40428e750cb6) (w 0x12e0468003008e 0x1494038810716dd 0x23632d85db0266 0x1e0c40c84990581))))) (q (q (q (q (w 0x12ec0268375101a 0x44c5058ab913ee 0x3c0c88ba50222 0xe7c02181dd0966) (w 0x10c41a884f3011a 0x17d434888e91196 0x3cc54c864b0c12 0x176c32d8ea91cea)) (q (w 0xaa4009800304ce 0xc5475785d28153 0x9c425885a90152 0x12c2b3804704da) (w 0x2022054c4450006 0x25b40a9412d9246 0x23411b8619047e 0xc1c75485db03fe))) (q (q (w 0x64438a8b5c811b 0x2341cf80430966 0x3aa473a830701e6 0x141c2858059025a) (w 0x111405484f709be 0x11c136801304e2 0xc02585670962 0x4ce0ac81428153)) (q (w 0x30b425b804d0826 0x113c5d2811102f6 0x17d434888e90322 0x10c32584b30c12) (w 0x39d4079808d1532 0x142c02c812d1d52 0x169c15484f709be 0x156405485ab14ee)))) (q (q (q (w 0x4c16e827104ce 0x159c258804704da 0x2112025c0030096 0xd5468680598b62) (w 0xc240d0408d96ba 0x1c1c37f87130556 0xac37888730dea 0x53476c8a691842)) (q (w 0x95c73e8307026e 0x784129820f04aa 0x113c259804303fe 0x18f404682670bb6) (w 0x39d40798b5d1d52 0x196c258826d0026 0x130c0018047010a 0x1c46ac40a98096))) (q (q (w 0x4dc30e8b6f036a 0x2a42188a3d0d26 0x196c73a80f30bb6 0x130c042808d16ba) (w 0x11c13680130096 0x2d52054c4b10006 0x644259804304a6 0x3aa40548183020e)) (q (w 0x12c26180850cb6 0x2160f1821a8097 0x48a054c25916a9 0x48e0dc81bb036e) (w 0x2d82096cd21109d 0x1dda09cc3d311e6 0xff4000414399b2 0x5662b6800082a7)))))) (q (q (q (q (q (w 0x20d0c5710001 0x15ac00041b38ace 0x7262c280008377 0x20ecc5890001) (w 0x15a400041dd87f6 0x78e136800083c3 0x20fbc2710001 0x270c000421f84de)) (q (w 0x8de4fa8000845f 0x211dca810001 0x2c74000424394f6 0x9b648a80008493) (w 0x2137ca9b0001 0x2da4000427190c6 0xb0654980008563 0x217ccb910001))) (q (q (w 0x15cc0004303882e 0xcb65ad80008613 0x2197cc010001 0x2c6c000433597c6) (w 0xcfe49d80008673 0x21a5c4eb0001 0x3204000434d987e 0xd5e6e1800086a7)) (q (w 0x21b0cbfb0001 0x137400043659af6 0xdc66d0800086df 0x21b9cd9d0001) (w 0x388c00043759b3e 0xe06496800086fb 0x262a1c2c5590eb9 0x32c000438b8ab2)))) (q (q (q (w 0x5560aa80008197 0x21c7c8b90001 0x61c000439393ce 0xe5e4a38000830f) (w 0x21d1c4370001 0x1b5c00040db81b6 0xc60188000874b 0x21dac5590001)) (q (w 0x2e34000427784ee 0x6362ac818c876f 0x207ac0f50001 0x27c4000404f809e) (w 0x9f613e80008783 0x20c0c1810001 0xac00042d985b2 0x602580008057))) (q (q (w 0xbda025cf050df9 0x31d219cc339126e 0x1a408843cb82a6 0x151c255854280d3) (w 0xf3e1e88a32879b 0xf563a8818b0ee1 0x1f1a1edc3490ca5 0x113c51343dd806e)) (q (w 0xeac4e743df973e 0x1ee21d5c15502a6 0xf9e39f875f0316 0x1ec21f4ccf30df1) (w 0xfa41f38aff02ea 0xfa61f6815887cf 0xfbe3d8891903d9 0xf9c3d8891916b1))))) (q (q (q (q (w 0x6ac187822287e3 0xdd41b8854e8357 0xfde00d80128447 0x83c2e981b30446) (w 0x14b41458c7f162a 0x99c30043f99246 0x26432c801b1202 0x26614587e70c36)) (q (w 0x72c11380770ec5 0x17b42cc86b70a02 0x17dc44387e90f02 0xad415c804b055e) (w 0x38b41b586a70d3e 0xa2c1cf8099089a 0x70c7188d9a8097 0x1c443bb80f30daa))) (q (q (w 0xe7c2e985770096 0x81c1078211025e 0x8fc131826104ae 0x124c296828b0a76) (w 0x23c2025c3690952 0x1c441bc83d3048a 0x392414a4077902e 0x6c39a8267155e)) (q (w 0x1acc32686910a8a 0xe241c6819d0d6a 0x1dc1f1855709ee 0xd5414582d70fe6) (w 0xdc2c84077902e 0x1eac4258d9b00ee 0x14d41458013106a 0x1de2968b150a66)))) (q (q (q (w 0xaa42bb836b1c05 0xc6c6c381830ba6 0x4c2968037129a 0x14441df40998516) (w 0x3b7c26b851d09ee 0xa3c32488ef0d62 0x20b41aa801b04ce 0x186c417880b1832)) (q (w 0xf1c25a419d8516 0x192c27b88e90aae 0x84615a88cf1156 0x204114851f0fd9) (w 0xabc14a8edf01da 0xdac2fb864d0d5a 0x38b42bb86a70d3a 0x2d8c18a82c70ba6))) (q (q (w 0x8443f487e10f02 0x12a4249801b04ce 0x14d41cf81cb089a 0xd54491852d162a) (w 0x15dc58385ce8103 0x3b653a816506d6 0xdac2bb8b0706d9 0x1d3c3f582b5033e)) (q (w 0xe7c0ce80ed0102 0x14d429980770132 0xa2c009804b162a 0x12a4249852d04de) (w 0x268454a404b9246 0x250400686bb131a 0x81c17b812f02a2 0xd841cf823f04c6)))))))) (q (q (q (q (w 0x155c29a89dd04ce 0x2c3c06e80c514e2 0xdc4111834d059e 0x12c40a98d6306ea) (w 0xa2c49183f90096 0x12e25284a90a5a 0x1de1b080cb0915 0x195c0a9828b07ed)) (q (w 0x180c2ed8c7f00ee 0x83c1458f031406 0x1de296804b0bae 0x164470180251505) (w 0x13dc09781550103 0x15441e3869517ee 0x1dc2998b150136 0x280c18d820f0aee))) (q (q (w 0x12c2eb8bf11e06 0x155a025c52d04de 0x83c579850d1746 0x640e48353094a) (w 0x10ea025c52d0096 0x376414740778962 0x1ac05540998522 0x102c095409b84c6)) (q (w 0x3b634583d105d2 0xb3c06580c506e5 0xbda065c32f018b 0xaa448c8ca9040e) (w 0x277411d87b918b6 0x111423184610f8a 0x32c1a6857707ce 0x124c50484c3046e)))) (q (q (w 0x4be25881530916 0x1f0437c82630149 0x12e20b2c3d107a6 0x1ee41f381651462) (w 0xe0c3da805d00ae 0xd2c138800d06a2 0x124c1c88371025e 0x122c1178a09069e)) (w 0x7dc0a984b1046e 0x4be26180cb059e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040031),(1,178),(2,14794586003383372562438),(8,1581239),(9,14362787926),(12,16980582620),(13,1458263),(15,71946493676246668789299004826024402958),(16,999920077649363078),(17,1116995523670302840),(18,117660227412057),(19,11843354666614263267366),(21,122608432676928),(22,127005874454574),(23,1071962825931620494),(24,999917326722982038),(26,74962256289212361784475745),(27,139102583791803),(28,1134986279256711183),(31,85772107784223),(33,14966702233),(34,12987624771178794827801),(35,2039994),(36,10551974491763392094230),(37,16980516919),(39,124259243876499),(40,1271282688770091462077457424766480533688680471),(41,255044967790932804960025493521),(44,15436062822),(45,1071953480082833547),(47,139100771729565),(50,6862891410292029530143),(51,9866182799),(52,93997229354213564211183636),(54,1116994973847191595),(55,460550267830307604527801688089),(59,118761685926086),(61,122608499793953),(63,8117432186925086769185),(64,74961296860303865865175072),(66,842269347786530846),(70,138553900851271),(71,11806461178465904492561),(72,183622938517535),(73,14966800417),(75,9150553451042148909206),(76,767611684168065468537604784168),(77,8892267480221964443784),(78,36271648864101102483046434),(79,1004408282301333551),(80,106115422691473),(83,515041091276016251770177159303),(84,9187347839653445312657),(86,1612416770911297606),(87,708186330525489717430808944659),(88,136352327729185),(89,15237960912789815353375),(90,11843354684208932642848),(91,465561775529117575319551556915063255744546),(92,1116998272918429726),(94,1071952929722081295),(95,8523400165938068603033),(96,138551350878272),(98,15168364691),(99,122058341277843),(101,124259243868342),(103,9150449853955188408377),(107,869297543829495962),(108,10588994101594923728925),(109,1139542112129966268),(111,12987503189936136970272),(112,9150666030035837517881),(116,131948911910927),(118,562165912425303196434723913719253702295586),(119,86443509197128211426959382),(122,837743755846754393),(127,8486502173637977514081),(128,12886425633),(131,138551350272031),(132,4464548965583463874585),(133,10470162465),(134,106115221397657),(138,106115557179488),(140,117657945587801),(141,86443509197128211359801366),(142,26296534923593984359268377),(143,23879015370789649801011222),(145,247723820377620494),(147,103366957998188231465033759),(148,233650717581343),(149,12618036865563303231567),(150,1117024664419123305),(151,1035946124010274870),(152,36572404390318332344270870),(153,282278439581799577845237981194),(154,770075177110709532652544131104),(156,29319845682366284872990737),(157,5131994359914411147643331310567456),(161,1116976276981882910),(162,56826413324833400894414988),(169,1761491),(170,14765711562),(172,16376414418),(173,279803768576604373966018437152),(174,16980074635),(176,16912957518),(178,4219191850655879623803946998030390),(179,279803768244540444497489870862),(180,11946188883),(181,9187577548526832779416),(183,1080990361923018823),(186,12953297041),(192,14429577351),(194,138551351017505),(195,139104932872402),(196,12618608874393092939858),(198,102266796138550),(199,2398324453952106733582),(201,34155069282441684479819793),(205,1040428282691068039),(208,16376283314),(209,138550948626460),(210,12886081569),(213,869297542957056145),(217,16443531443),(218,10551893420373096783894),(221,15235440819),(222,194621209395299),(223,138550948839478),(224,1819509228529057826),(226,623991299897116723389880000594),(228,16980582645),(230,255045873673483133110011969546),(231,10846928735012546469894),(232,279805582297415733729571758112),(233,58281029197895),(234,1080969470195408960),(236,16980549845),(237,2398328957002448101393),(238,1745107),(239,8276094665860160089353458796740640),(240,16443400371),(241,12550856883),(243,85772107784222),(244,3579082724898160984081),(245,299615645461887276137289482254),(246,239478555724302879372056982676053456799775627191435274),(247,1035949974918717653),(248,51),(249,864776895597092923),(250,139104194404539),(251,12550824083),(252,131957436235823),(253,2170465435547780508135207559380998),(254,66800826302568819349110920),(256,8356949515742184425547256006180889),(257,9335169500118231785624),(258,86442107059913432592801817),(260,164715609380834053906844411840907626881046),(261,124808999788679),(266,74961592138866218084008086),(269,10201727009),(271,12282388627),(272,195611150781955346336275677201),(274,13577853039091116417041),(277,55009666959171736945557530),(278,2292152471877311495547977237471254),(279,14430060698),(280,255044967754003262176997064721),(281,136128400686889749762659555718424179056646),(285,1135043460707549394),(289,139104932954332),(292,139103389278421),(293,7870367244415686452791706793541649),(294,1116995523334848632),(296,1071959527396614286),(306,1085473625417654417),(308,76473561187222836313538698),(309,8375821726793006760071),(310,15168413909),(311,16980476117),(312,14497276102),(314,936842740469186696),(315,136903627317383),(317,131948912058401),(318,76171477238717773950632071),(321,8486502191785355919569),(322,103367622153040725921095702),(324,12323339334091253866566),(326,549708849627267291789582917646),(331,1085463728604979342),(332,9150418327106449653894),(333,1080966727188471920),(334,16107307089),(335,3189124992620875076991142087282901425968005126),(336,1085494516138827951),(337,9335169528157993132184),(338,29319845722925073020043334),(344,139104932798679),(352,1139547611097358536),(356,83567246057496),(358,1523813),(359,15168364722),(360,819734300642762767),(362,12483125315),(364,72241250767778478812381319),(367,1523779),(368,34155069282443334821085215),(371,7564079388915934544008),(375,1116971880478400527),(378,139101174456495),(380,122059348205715),(383,102816350814342),(384,1532051),(385,15168381141),(387,16913399920),(388,1139534965438587067),(389,113643491624268673533354039),(401,12483428368),(405,2064570),(406,122060555919507),(410,124257364426886),(412,846779546028163206),(415,139104932872370),(418,8191345276106266869906),(419,14794739153262386675778),(421,14497276039),(422,16376414423),(425,139104932954300),(427,134154512982199),(428,12027736546106405347334),(429,113643491678320666228826199),(434,14429806731),(437,36574286124867380379582496),(438,15436562534),(439,15638126746),(441,14429667478),(442,15638126793),(446,139104932823228),(448,139104932790456),(450,12483190814),(451,9150404801458388541468),(453,1117010367815245913),(455,1040450275608527052),(457,102816619511962),(459,139104932921560),(463,1425454),(465,134155587018973),(466,12550856858),(467,123314123386405015691821122),(468,103366643802259),(469,122060556394705),(471,1139531665762771132),(474,115),(475,136904366006482),(477,138550948528144),(480,122060287959190),(485,122060220350602),(486,7464223873909382567510261274902562),(487,34155733468823776722993184),(490,85769021300769),(493,136354006147224),(494,7896075761092322623542),(495,240186664709775253519741476889),(496,131947905556510),(498,102258474082319),(499,12214255649),(500,16376414291),(501,106115422748817),(503,131654728311047647039731663673276369076508685232656145234966790154),(504,792356585627828945952193339446),(505,1071959527396786318),(506,1522279351851835410),(514,279794095989347741577211330592),(519,1396214294466838550),(528,8117414163181131243674),(544,999917878961627271),(547,8356949515742184425547805761994777),(555,123314123386405014953541657),(557,1139543212446843056),(559,1523837),(560,136903762043084),(561,119311441690777),(565,12322933991431280402446),(569,136354006220952),(579,1071983720074371111),(601,16912678936),(606,102816284008587),(611,12483190862),(618,15054083459546891345990),(638,34155733468823776454246414),(639,58337570684929976759967886),(650,118211661447347),(671,710614156725252678529719926816),(674,12618009843414642122777),(687,14942159955973048975366),(700,100059182391311),(701,12886147105),(711,299616552525263421529146122272),(712,16644522104),(720,195611453197918226425913270294),(738,103366643630219),(743,1523790),(748,76473708738656327737770163),(751,14351864145614343323654),(752,1860017436120989718),(753,14499438098204019736582),(754,163425615864559321056148537350),(755,122608500039855),(759,1842027226665910306),(760,3449143),(761,279807093454649707523289243680),(762,3514655),(763,3547439),(764,4464580488031405129753),(766,9298122867041077305433),(771,3449113),(772,3514649),(773,3547417),(776,3416349),(781,1116998272918749241),(782,3547423),(787,8228094636420488282251),(788,12322785372643577421855),(792,139101174235281),(795,3481903),(800,282270278373146871828672757766),(802,2892087),(806,3547447),(807,1139532765609566362),(808,3350841),(810,138548935098401),(813,2064414),(817,3547457),(819,10588822942266880737311),(820,12483739702),(823,3579064710499651502097),(825,3579060201952221806617),(832,3514703),(836,1139532765072941213),(837,3383639),(838,3449175),(840,3514711),(842,132505379938449),(849,279807093454708262015361998880),(856,3481959),(861,999917328266371207),(863,29319845686869884500394006),(871,3894502447669697258207946639400982),(878,12550815898),(883,16107651184),(885,1950089428668399638),(886,3383631),(887,117659959230487),(897,36572404367797585294180384),(906,279803768576604364068803043350),(908,1135033562417520711),(917,9298023790046486437952),(926,106115422945456),(932,2398324455051618361358),(934,1121528813870317752),(970,819738705199775883),(974,15237447501882203758617),(976,1035945574924869696),(978,122060556353675),(1038,11437274089914821189654),(1042,792357796324581029851909455904),(1045,10552181672741024563231),(1071,9150422813660022513722),(1076,12322934001327489499206),(1079,14832836817),(1081,3383583),(1085,1117019159009239136),(1088,26297162157928485549760526),(1090,1072112597870639041122626953241),(1091,3449209),(1095,1117012018828288152),(1096,12483493912),(1101,4665330579186002438049520207462432),(1102,36574286124865180886564896),(1103,12986944725439260139551),(1106,14508844018487257410519054),(1109,36573843430029008950460454),(1111,119311240405195),(1113,1085494517279613073),(1114,1116992773347090489),(1118,828762948495417479),(1120,11806425149669892284448),(1125,188030850195478),(1127,11437526296992653131814),(1128,999917328803635350),(1129,8228076619823022727334),(1131,10551974489564368805902),(1134,1121523864993988761),(1138,851266649557827642),(1140,3514721),(1143,3481935),(1146,10537361542),(1148,2398328957001978265617),(1152,3383607),(1153,36574286156372784414244886),(1156,1544765462205054998),(1158,2810143),(1159,26599578080260235488083990),(1160,3088727),(1161,2547999),(1163,1292563332980850710),(1164,1116998272919207993),(1166,139101174358176),(1167,255044967790932804961032200217),(1168,1040432131183337622),(1169,16980353224),(1170,1117010367546597430),(1172,995407130697097386),(1178,4612122915974116999197),(1179,842269349062525062),(1180,999917878961684627),(1185,100949106403997718168084494),(1189,2941271),(1191,26599578080260235488075790),(1192,106115422896285),(1193,1044962120432017583),(1200,19647110820264355939139598),(1203,1035930179346415643),(1206,3481969),(1211,16912613392),(1214,549706433878633453079281008662),(1216,13872496542762679066649),(1218,1116998267818156087),(1222,1116976274834137143),(1223,102264246001680),(1224,999917328870719511),(1225,13872496542762075086873),(1226,13208332681418425950255),(1230,1139532765609935048),(1233,19647258430258388293386262),(1234,10551803339584254976022),(1243,1693488158186602552),(1244,1693481561116835896),(1248,12885770273),(1250,3449191),(1251,999917328870465671),(1253,134704738697353),(1254,15906463915),(1255,122060556353740),(1256,13872496542762007986201),(1261,16040878255),(1262,136355885326525),(1263,7121163874714264961163),(1264,9150454358654328242328),(1268,106115422830746),(1270,2398346975798534291481),(1271,12987016787981636993041),(1276,999917328870744214),(1278,19647110851799450076315670),(1281,16980541660),(1284,122059885224090),(1287,106115489947808),(1288,16926990841650492131688462),(1290,23879015370781403396653070),(1294,29319698144468883111936022),(1296,37783396393906147640672288),(1299,1292586425275514912),(1300,29319698112917294823981070),(1301,16175128798),(1302,10551803340134145040406),(1305,29319698112943136233275424),(1307,16926990841650492131721238),(1308,29319698112917294823981078),(1311,1135024762164027481),(1314,12886179873),(1318,8892402596457726746766),(1320,8486502191785355919560),(1321,1589788262728417302),(1323,869295894964674705),(1324,16926990787607296603275286),(1326,6493974576207536177288),(1330,279805582297415733729370046486),(1332,10551929453568162258970),(1335,13208413754460270772294),(1338,1116998272918601785),(1345,36574286156395326617550880),(1346,1508759207657734176),(1348,3579082724901046706193),(1349,24181431293125797785845777),(1351,869298093920854161),(1352,999914579554689163),(1355,3579060207452397232153),(1356,11437373169657520209951),(1359,36573843362462369485094944),(1360,100949475365906288218857546),(1361,98416425255046),(1362,1121528814205984976),(1364,96718234826095207838384153),(1370,106114684551325),(1372,86441110935733452277014553),(1378,1139516821147566234),(1383,1950094376806318112),(1387,12618009843415447429145),(1388,8781442908838840983698),(1389,1020139065046356348182167224352),(1391,849303339624973870246088081440),(1394,5821648315285725622554399351242777),(1400,255039526444008785631066185753),(1416,1085473625686147217),(1417,14832697501),(1419,8892402627796627103889),(1424,7261830577983853547571568783458310),(1433,1949911),(1434,1292580927314640918),(1436,123616834470152191827386402),(1441,1950141653927059482),(1445,569517102317698549896393785358),(1449,136903761952921),(1451,1121523865061171353),(1454,2064462),(1456,10551893412126692392977),(1457,12886425664),(1458,139104060407965),(1463,10551929453568162258958),(1467,10551785325185745502233),(1468,130307027779789),(1472,96722588789153246367678496),(1474,121510599155912),(1475,999920077649633427),(1476,106115489857681),(1481,14508844018487257410486286),(1482,34156139369260888915304480),(1483,12987052816778589241376),(1486,34155991763778151360233489),(1487,86441406191725022686732313),(1490,16926990841650492131713038),(1492,215419400557778545337688121373),(1495,75264635318068610969821394),(1496,75264635367608206870896850),(1500,9335137999114257268946),(1501,42041338606387068421567555897875750926),(1502,4612122915974116933661),(1506,12550627462),(1508,1071959525383323694),(1509,132503769145519),(1510,123615100291544634567647238),(1512,122105197422654854925770786),(1513,106115422830749),(1515,12654903332112488210463),(1516,130853629116558),(1519,29319698112943136232964110),(1520,1080963972637270070),(1523,12618117929806504124441),(1526,1139532765609918618),(1528,139104395952285),(1529,4827785482278861670450123736801302),(1530,1117025214578606255),(1534,8818512056613516525702),(1538,1040432681274695830),(1542,132504104689848),(1546,14362001441),(1548,1035927976296177703),(1549,12550758446),(1553,9664061455),(1554,12322888959833724805134),(1557,34155733468823776722681870),(1561,102265051004955),(1562,1080966175620202523),(1564,16912957536),(1565,12987070831177165439005),(1566,26296202859679909463449614),(1568,86744597003439445391958033),(1569,105557411618831),(1571,6715407572583371096198),(1574,1071960077957988527),(1575,8781492448984833540251),(1578,824256600088977543),(1581,36574286124867380446691360),(1589,1139547061341700271),(1594,122059884806282),(1599,16175194339),(1603,67103352950441142543122578),(1605,96217066512527),(1612,1121502422637977753),(1615,12987016787981905813536),(1617,11806425149670160719904),(1618,65289410719586457463455889),(1619,139100771664029),(1621,1139547610560651485),(1626,1523742),(1634,999920077649698973),(1635,16912957470),(1642,136353804386393),(1643,963853889651286094),(1649,139101174431920),(1650,139101174431919),(1654,15503966383),(1655,122056126210131),(1658,12987016787981637378080),(1659,119311374590104),(1660,1134992876326101023),(1665,1134986279256858705),(1670,1135033558256771143),(1675,1044962119425318983),(1677,9298276032309361516649),(1678,8781564506578871468171),(1682,819740354534367366),(1695,106115422945455),(1699,13872496542763753201720),(1702,999920077112828061),(1711,118211594469526),(1713,8191349782456284315798),(1715,8560311685525890449543),(1724,122608969900166),(1728,1035927975088218151),(1734,1139516821147631786),(1741,9150620988537844391975),(1745,279803768724178316658479456278),(1747,12322780866295170981919),(1748,100949106358957323512569887),(1757,122601989398551),(1762,279794095952431733781381193750),(1763,1067480120246591663),(1767,123617277192009961460531234),(1769,102814740267142),(1777,8781690634858845749391),(1787,106114617417881),(1789,16175055023),(1791,792729753094307879),(1793,1523808),(1794,14362820694),(1796,139100838830237),(1804,14905514202092173467682),(1806,1328616869145673762),(1814,12987052816778924843040),(1817,14757953769650516557876),(1819,62871263855890825760325768),(1829,139104596238397),(1844,16913465464),(1845,11806461178467179749408),(1850,16912924726),(1854,103366643802266),(1863,106394769933687039560712224),(1866,1024096),(1872,16913006656),(1876,2064480),(1881,1071959527396614283),(1883,62871559003796005113151628),(1899,11806208971389213605905),(1900,26296202859679909463449626),(1903,108202661326189092844003375),(1922,9150404794861318774800),(1924,1860013037537542158),(1942,16912449595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c40c383db139d 0x122c0a8833501fa 0x54c25884430196 0x1f1c5298c3a833b) (w 0x1cfc09b875f033a 0x3741f38cc50916 0x11140a984b10886 0x67606582710f72)) (q (w 0x2824230838f025d 0x6c2103c1530962 0xb4405180a504be 0x37403884430052) (w 0x1d7c1f3817b02fa 0x111425b869d10e6 0xecc1dc834b04ee 0x5340a884af066a))) (q (q (w 0xf9c11d8207026e 0x124c06581530962 0x2d0c6b140a384da 0x28c25b84a50d4e) (w 0x1d7c1a584450f72 0x12c41f38151066a 0x28e24980cb02a6 0x271c01984f1025d)) (q (w 0x54c1b9836f0962 0x341b289288067 0x8bc10389dd0066 0x32c16781f7069a) (w 0x4dc051403384da 0x59451940338066 0xd3c3da87b90762 0xa42228303115e)))) (q (q (q (w 0xcd40c0834b06be 0x6741c8815106a2 0x32c01981550916 0xce0a984b107ce) (w 0xcc0a984b104d5 0x2a9467a87c08147 0x273c5bc83db0f6a 0x1a7451c83c70986)) (q (w 0x1d7c0bd88730f72 0x111405180dd01fa 0x4dc01983e70696 0x28e25881530916) (w 0x1c42bc8bd90f25 0xd9c0188a1509ca 0xf041a8837f0f6a 0x30c064875f0886))) (q (q (w 0x4dc03080a3001a 0xf9c0aa848b0722 0xc601981530962 0x1d7c35f820b1321) (w 0x6fc17c8151001a 0x248c5c2822f026e 0x124c01981530962 0x1ed401887b907a2)) (q (w 0x1c543c940a387ce 0x343af89c71ace 0xf2a052c3e702a2 0xcc06380a50f2a) (w 0xdd422287b50f72 0xd246b180dd08ce 0x54c25880310146 0x1cfc4d2875e814b))))) (q (q (q (q (w 0x1a9c30e81bf0952 0x11143da87b919ea 0x374233871d07ce 0xc405183491ac6) (w 0x2943d781530962 0x12940df40a38f82 0x1d7c0bd80dd1ac6 0x18740a984b1026e)) (q (w 0xf9c3dc84b70d4e 0x2960188493088a 0x12a458b83f10f8d 0x28b4544873f0df2) (w 0x118c3af849307ce 0x282406e839108c2 0x2941b78373045e 0x21bc0a984b10f5e))) (q (q (w 0x12dc353861d0cc6 0x124c22283e70f72 0x28c63f87b50062 0x2c5c1f740a58066) (w 0x2a240bf804d0df2 0x118c06e871d02f6 0xeb41b7837308c2 0x1df43dd83910902)) (q (w 0x1874331886f0f66 0x1ee425b86a70c16 0xc4249844507ce 0xcc63f875f0f6a) (w 0x29343c940c38146 0x6044e386f90af2 0x4dc00681e902fa 0x30c11782f91522)))) (q (q (q (w 0x28c63f80a50ebe 0xcc0a984b10f6a 0x1ee425b86a70c3a 0xc4249844507ce) (w 0xd744918e748147 0x28c13880330986 0x102409540318062 0x28e66b880a8067)) (q (w 0x39aa052c09f0059 0x124c64f40b5816a 0x4be1e882a48187 0x10ba0b2ca3f10c1) (w 0x9cc001419d97ae 0x4140d489de8363 0x4320f4c011000e 0x1c08281e9022e))) (q (q (w 0x321a086c14b0022 0x186c54c411788c2 0x444119811283d3 0x15dc4c042078742) (w 0x196c24980188417 0xa3c32588e90972 0xf8413382350386 0x7fc1d482f31916)) (q (w 0x96419982a91796 0x2143b580110ebe 0x7fc5e94085861a 0x2141868337035e) (w 0xb4c69f408584a6 0x232a042c761010a 0x201a108c7f901e6 0x1d92111c5b10096)))))) (q (q (q (q (q (w 0x65c3fd42279b4e 0x2c4c0a381708467 0x5c611187fe828f 0x88e1a0833b1329) (w 0x8cc19481290cbd 0x4a60b88801048e 0x8de40282b50eca 0x1fda048c6ed0121)) (q (w 0x13dc2a487fb07a2 0x47c3fb423b91ba 0x1c8c11d87f901e6 0x8cc0948aa90552) (w 0x2004123833d0676 0x244361865902e2 0x8dc3f087650f32 0x89a048c7990fc2))) (q (q (w 0x1fea094c33d0676 0x8ce340822790d2 0x1fea11bc5b10ffd 0xe3c2498445025e) (w 0x1ff406d84a1094a 0x271419e833b0446 0x5c440081290cfa 0x201c01b83110fee)) (q (w 0x64408f4129846e 0x1d9439186ef0ff6 0x1e6419e833b0086 0x4bc09485dc825f) (w 0xa2c3cc87f70122 0x4bc0948b32825f 0x24616f87990122 0x29bc4a582110ec9)))) (q (q (q (w 0x23bc1134129900a 0x29bc11986b2825f 0xcf419d8047100a 0x5c440087fd0682) (w 0x72440342238fee 0x1ffc26185b1069a 0x19f44e28a6f100a 0xcf419d87fb10d2)) (q (w 0x5c440087fd0682 0x67c54242278fee 0x1fec3a2886907a2 0xcf419d84930952) (w 0x67c00c8128833f 0x16c440382f50fc2 0x20041a0833b0ffe 0x1fdc3fe809102e2))) (q (q (w 0x1a3a094c223044e 0xcec3b28211025e 0x2ccc0b88801067a 0x1fdc04881290a6e) (w 0x4a60f180028123 0x1ffc04887b305aa 0xca405e817e8123 0x2a0a05ec6630c3a)) (q (w 0xf4427c81d10aba 0x5c625789ce825f 0x1f620cfc6950aa5 0x11438b42118536) (w 0x17c40f88290808b 0x1844ce832a8447 0x3241b1800d02a2 0x54c1b989f90886))))) (q (q (q (q (w 0x28a2030c4b10006 0x89e4258967089a 0x1bb434e8b970b21 0x89e61282268467) (w 0xd5409e8051121d 0x1bec37a86f1089a 0x89c03c82ef0e12 0x443f142378122)) (q (w 0x2e74079824f0f6a 0x204c22684f91472 0x203c6198701102e 0x12c47028233046e) (w 0x14a11bc29d0216 0x1d6c379844d00a2 0x1dbc3b387610eee 0x42c2588e05046e))) (q (q (w 0x263a029c091053a 0xe14263822700f2 0x30d4337870c846f 0x254c112802c8477) (w 0x2dbc1a8818d044b 0x8ec4c7807908d6 0x1a9c350861d12da 0xe141c5821d0976)) (q (w 0x3814085829d046e 0xb40f9824a831b 0x198c2ef87b50022 0x1d403980f301d6) (w 0x27bc5148a390d4e 0x1c0440b8813089a 0x20343c187cd1866 0xe141198237031a)))) (q (q (q (w 0x87408584b11c0a 0x24414e8e030086 0xd441128668805b 0x18744b6846b16de) (w 0x1a9c35080790466 0x12ec1918cb50dce 0x14c021821d089a 0x380c14e802d0b9e)) (q (w 0x16442588e050216 0x254c15489b8805b 0xf0c1a886690542 0x1a9c30e8b6f044e) (w 0x1a7c443869d0dda 0xc8a029c44d0976 0x42c65a805300f2 0x1644701802d0086))) (q (q (w 0xc8a016c4b11c0a 0x173c701802d07a6 0x113c25d402d808e 0x1ce0d680a880a7) (w 0x3e423484b11271 0xc0f186e680eb 0x1dcc0c588308153 0x324001418d8ea6)) (q (w 0x7ce25883ca8193 0x20c415d819118b5 0x124c222846510b2 0x1dcc0c88830844b) (w 0x3240058c74844f 0x8ce18086e68193 0x32211bc2fd1cd5 0x2440fd40c9819a))))))) (q (q (q (q (q (q (w 0x160488004819b 0xd1a0fdc0910abd 0x2442ef423b8122 0x98604885e2849f) (w 0x732135c0911799 0x24405b41cd8122 0xa3e04885e4816f 0x7a14dc0910c81)) (q (w 0x24422b401f8122 0x8260488208854b 0xe9a0f6c09103d9 0x24402842af8122) (w 0x77e04881de80a3 0x3b214fc091053d 0x24410340ed8122 0x177418880da8123))) (q (q (w 0xd7425883071246 0x10d41cc8a9081b7 0x36c03b420788c6 0x2c082820702a6) (w 0x3206dc0110962 0x36e06d82078466 0x81c5e2836505f5 0x2b140f784ae8573)) (q (w 0x2f141b2848b1412 0x81c0fb810d02a6 0x36e25880db0572 0x36c0f7cbc506e5) (w 0x5541d981fc81b7 0x19bc38681ad05ce 0x11140c084631062 0x110c01488130696)))) (q (q (q (w 0x852014c4b102a6 0xc4415885d503b2 0x30ec25b885b0926 0xd2c22281530962) (w 0x21cc34e883101b6 0x1f04014873116ee 0x2162014c0db0022 0xc4415885d50416)) (q (w 0x30ec25b885b0926 0x21cc443869d1062 0x3f40bd87310c2e 0x634222802901ba) (w 0x443e087530696 0x1dcc0a6813701b6 0x193413382908053 0x6362bb86a70342))) (q (q (w 0x89c15d8225096e 0x1cc43b9883110b2 0x3f42498b85022e 0x122c504844501ba) (w 0x54c1a5849106e6 0x1f0406d80090052 0x5ea004c4b10022 0x182c0f688d7009a)) (q (w 0x263435386630c3a 0x45c3e08731096e 0x37408180fd0926 0x20f41b9848b1412) (w 0x8cc0a984b10f16 0xa60cb834b088a 0x1a74088815f096d 0x2ddc30b88730c0e))))) (q (q (q (q (w 0x65c15980e313da 0x78c08182a681b7 0x29c12a839e822f 0x1c345dd83b101d2) (w 0x19bc25283ab133a 0x24d4409835110b6 0x3f423180e10886 0x36c39886bb04ee)) (q (w 0xa409b814d0ea6 0x20c400487ef032e 0x1f041a584450302 0x12c40a989c7022e) (w 0x95462340298ee6 0x1dc1a8811f073e 0x41454484630e1a 0xe4c409877304f6))) (q (q (w 0xd941c8805d0926 0x12442458a0901ba 0xa45e281ef001a 0x243f784b11062) (w 0x27a004c23302a6 0x12c41e040298022 0x27e00880a480ef 0x79a052c00b0219)) (q (w 0x65409c403f807e 0x36e00889e0814f 0x247a074c19107bd 0x2cd4534410d889e) (w 0xef4218411781e6 0x2b94100817f0d16 0x47e1e380e510c2 0x20641e8885b008e)))) (q (q (q (w 0x443fa81970bb6 0x4e670287370bfa 0x7b4162804710c1 0x504331861d0c16) (w 0x4e444f8a390d4e 0x210c39b85fd01ca 0x65c16e8e050f22 0x216a09cc0110fea)) (q (w 0x3940748715023e 0x176c1cf80430e6e 0x20dc0cb81651052 0x6860eb80bc82bf) (w 0x2a5c0298d0d0d4e 0x39400887f5032e 0xf4408f821080a7 0x1cdc09c82c500a6))) (q (q (w 0x218440c88290bb6 0x14e00887f5032e 0x13dc68d8d1709a9 0xca42cf82871672) (w 0x1e44421889d064a 0x47e00887f510c2 0x28e431382e30fbd 0x2fc17e80dd1546)) (q (w 0x22f40eb8b81180a 0x1a7c443811f0552 0x1a9c331869d0d16 0x20a40cb83d119ea) (w 0x443fa815f00a6 0x20dc00081651032 0x3b205fc4b10ef2 0x2fc426835b025e)))))) (q (q (q (q (q (w 0x33d434e869f110e 0x218440c88290f22 0x65c258800102ca 0x20dc3bc80110fea) (w 0x2fd410b8bca817f 0x2fc42d8f2d0fbe 0x400887f502be 0x3b625887791032)) (q (w 0x34389825d00b5 0x37407b80fb16c2 0x24840f1832a823f 0x1a7412e8e8e825f) (w 0x47c006887300b6 0x65c40c80f701f6 0x75c09780110fea 0x14c05f885b01da))) (q (q (w 0x176c00887f502be 0x59441b88190ef2 0x1b8a029c4b10002 0x2fcc18584df017a) (w 0x66c2aa8d7909ee 0xf1c681825d1166 0x20a407981650bb6 0x20dc3bc81970962)) (q (w 0x218402987c7056a 0x88c34f40bf8002 0x2fc07bc4bb01db 0x218441b8197056a) (w 0x1f1c079800102ca 0x12c4414877900a6 0x1f1c07980f6817f 0x85c58840f79052)))) (q (q (q (w 0xf1c6818553035a 0xaa439e87de81f7 0x3ec51c80f7027a 0x176c6fb875919f2) (w 0x20a43e380f3106e 0x20ac14b40fb84b6 0x17e437181c30c3a 0x340c2aa84f70b3e)) (q (w 0x64415d80f7078e 0x1fd412d80fb0e6e 0x1de441485db017e 0x40b28861106e) (w 0x2fe02987c70962 0x235c15d82230c2d 0xe7c02180870e6e 0x1fd207dc0f3106e))) (q (q (w 0x1de40cb865500f6 0x96452b407b906e 0x1fd439b8b6f0072 0xaa415a82bb0c3a) (w 0xf4467a80f70d4e 0x20a407d80bf10b6 0x218441b88190ef2 0x1f1c258800102ca)) (q (w 0x155205fc07b00a6 0x1c412e8297015a 0x216c0da8b6f073e 0xf1c1e8861d0d62) (w 0x2874349868f0e26 0x213468682850462 0x1f1c079807b017e 0x4430816500a6))))) (q (q (q (q (w 0x20a43bc8819106e 0x122a029c5db0962 0x13c065407b82a6 0x2b601d82e6809f) (w 0x1a7425d804702c9 0x3cc11840bf8dda 0x2fa07bc8290ef2 0x2a2c6128137074a)) (q (w 0xf4c04a87790072 0x3dc3e3882906aa 0x2562bb83e88073 0x23a42178cef096d) (w 0x2fe32c86610d16 0x2bc2188017053d 0x18242fa86910226 0x5e0718a990c96))) (q (q (w 0x3de035831f02ed 0x21c07dc3d10519 0x4be488859c823f 0x4e61aa844f129d) (w 0x2720afc44d144d 0xca467a827f06ee 0x59632c869d064e 0x79e15d80e3146d)) (q (w 0x1d820f7c3c715c9 0x5340d5406580ca 0xfa0feccc70357 0x3da100c21b02ea) (w 0x49422040f781aa 0x12c4035800d02ee 0xec35d8a5d1626 0x2aa01dc4b1001a)))) (q (q (q (w 0x5b4589812111a2 0xec052814b02e6 0xcc410084b100d6 0x329201dc1830632) (w 0x3e406a814708ce 0x60c10083190076 0x248c1a2403b84be 0x9c403b835d01f2)) (q (w 0x2e22052c4b102a6 0x16cc03240ab8306 0x60c31883eb0caa 0x20ba032c03b0ed6) (w 0x45405540d587aa 0x62c18d81a2822b 0x194055803b022a 0x1de201dc0ab061a))) (q (q (w 0x19641b8713032a 0x16c432d81950e15 0x2ae74a803b0b76 0xc740c18e09066d) (w 0xec05580650216 0x69405684628077 0xec0c181550af6 0x15ea055c1810696)) (q (w 0xd2c0558b1308ce 0xd3a055c03b148a 0xe7a056c4b113f2 0xec0804115846a) (w 0x340a485c48243 0x60c0358313028a 0x29142bd81210156 0x1c2a01dc03b034a)))))))) (q (q (q (q (q (q (q (w 0x1dc406a819502ea 0x35619681b08157 0xa32055c0ab1381 0x33b41cf808702a6) (w 0x213c1e884b10156 0xb4c3b8874d1022 0x13c6e9412188d2 0x130c13b836f0196)) (q (w 0x11a45ab80110242 0xf4c050870a8243 0xe7c4088087051a 0x2ac6fd81530196) (w 0x130c25887710022 0x54c08f88108143 0x1dc408fc4b10156 0x38da092c0a1109e))) (q (q (w 0x2944141870b0082 0xa34222807100f2 0x15dc40883d11506 0xe7c1298153069a) (w 0x12c43b880ab024a 0x4b442784c310a6 0x6c2020c1210142 0x104008806101f2)) (q (w 0x14dc1298d1c8143 0x2a8c1cf89371522 0x18408f830101fa 0x28ac42787710006) (w 0x54c02084b10142 0xa0413f81628083 0x3b6414a81e50596 0x17c430a861101e6)))) (q (q (q (w 0x1c2a050ca690c2e 0xf5c1ec884f04ca 0x53421082f681f3 0x1d4419581a9061e) (w 0x47e24985bb093a 0xdc008804301a9 0x104249811f10aa 0x47c42a81a9123a)) (q (w 0x113415489b68243 0x644298ce51406 0x12430b88870926 0xdc3eb81210ea2) (w 0x2084079811f10aa 0x1dc400887bf0082 0xc5c381b0824b 0x1a34249842f07da))) (q (q (w 0x4843a880490c2e 0x47c42a80370fae 0x1efc020882101e6 0x49402187710022) (w 0x113400c88528093 0x124c08f88550092 0xaba024c0411042 0x1afc05080f90ca2)) (q (w 0x99c0f0848b026e 0xcac64c87510006 0xc84055883b0086 0x443df80f3021e) (w 0x16ac00c80490ee2 0x2084226885305a6 0x204207cc4450082 0x1ce039870b014e))))) (q (q (q (q (w 0x3cc226885301f2 0x443df80411042 0xba07cc0490ee2 0x2044053870b035a) (w 0x122c2ed8043005f 0x10bc038813707da 0x18743458b6f14d2 0x3e425b86a70d3a)) (q (w 0x10441080f30156 0x1243b880110f7e 0x3cc2ed802e81f3 0x443df80411042) (w 0x2112017c0490ee2 0x1c401781d319da 0x1a9c30e843116de 0x2ac25b869d0d16))) (q (q (w 0x443df80f30092 0xbe02088210ee2 0xd640e5840f0005 0xd0c017839f036a) (w 0x1433a868707ea 0x13400e80bb04c2 0x2dbc534842f0862 0x1a7430e864d0d16)) (q (w 0x2ac3c484b70d4e 0x1efc020882101e6 0x1241da87710022 0x282409b80a0800b) (w 0xabc13381e10ca2 0x1d44257839d0006 0x20ec021832b1932 0x443df83210156)))) (q (q (q (w 0xe040248771021e 0x214c16985ab0846 0x11140208821089a 0x214c03980f9000a) (w 0x3cc0248005089a 0x1efc3b880411042 0x13c08240058022 0x17744ed80770696)) (q (w 0x1408c84450022 0x1c0828076803b 0x2e002800b0022 0x213c04683d1152d) (w 0x11c6fd8ced006e 0x2084002872f1022 0x2e3b8800b005f 0x213c148864519e9))) (q (q (w 0x2ac0018dfb04ce 0x1439788530576 0x39c020c0110f7e 0x1439787bf1042) (w 0x1260088811003a 0x7402080dd00ed 0x2e00580491022 0x226c02080dd00c1)) (q (w 0xaec6fd884f07a2 0x1efc055885308e6 0x74002872f0022 0x2ff2020c00b1022) (w 0x54c599822f1a4a 0x442308399000e 0x2e020800b000a 0x11c16e802f0109)))))) (q (q (q (q (q (w 0x2042005c0410016 0x37ec422884f14ca 0x39c00e80ab19da 0x1efc002872f1042) (w 0x271c27f402f8022 0xbfc0a981f30302 0x2c0178003008e 0x12dc0c6836a805f)) (q (w 0x38b42de89928083 0x192c48088e90db2 0xdc07388550522 0x1cbc15d80ab1042) (w 0x99c00887bf000a 0xbc40f940498006 0x1240a98b3305b2 0x2c00e82ff04a6))) (q (q (w 0x2e001802f10a6 0x192c34882851021 0x32c41080e70522 0xbc42982bb0016) (w 0x443df80050e5e 0x2114261800304ce 0x464024400b99da 0x7600584b1000a)) (q (w 0x2c00e800110a5 0xbe000800a803b 0x1e418e8a8f0e15 0x99c5d28ba90ea2) (w 0x214c15d80030656 0x204400e87d7005e 0x2c25888210ee2 0x1cbc00887bf0156)))) (q (q (q (w 0x1454643400b800a 0xc00884450232 0x7602383010002 0x11c0a8836513d1) (w 0x2ae406c8854805f 0xd2c3b887510562 0xbc0f982ff029a 0x1cbc00887bf0156)) (q (w 0xc408800b073e 0xbe002801d008e 0x1dc43a880d9173d 0x1cbc055814d0093) (w 0x1ce005839f000a 0x16ac34982a90dd5 0xfb40f08cf715ae 0x39c1338c750736))) (q (q (w 0x18c06b804880f3 0x2154039897d00f2 0xbc410803701ce 0xc0008047003a) (w 0x1cbc00887bf0156 0x2044005839f000a 0xaec0f88a36803b 0x54048402f81c6)) (q (w 0x44c14984bb096e 0x21cc30385f10d3a 0x81422e82bb0c2e 0x20ec3c4802f0282) (w 0x214c005839f0156 0x1efc3b880e3003a 0x56002872f0022 0x18242fa80af051d))))) (q (q (q (q (w 0x2e94325804d0106 0x254413381e70522 0x1dc407180150fae 0x2c1cf80ab0f12) (w 0x117400887bf0576 0x14397801d10a6 0x38c3b8400b8ea2 0x1439780110f7e)) (q (w 0xe8411d8e32802b 0x167c06980d106f6 0x12ec25b8c3b1326 0x23a436c81110226) (w 0xa4432589010c12 0xaec00183b504ce 0x2c00a802f88ba 0x14397801d10a6))) (q (q (w 0x2ac41d80110f7e 0x198c11b85d4800b 0x12ec44e86a70aee 0x12c40008cd48017) (w 0x646558396802b 0xa541338168803b 0xd5a024c1cb1dbe 0x2f9c4e8857707da)) (q (w 0x78c44286930dc6 0x4a42c84063858a 0x12c40948e0480e7 0x4242df836a80f3) (w 0xa82042c2c51442 0x3a2048c01105b6 0xe7c050cb9f03de 0x24600a85db0122)))) (q (q (q (w 0x82435381a1073d 0x176c04886e719ea 0x78c16682c5002a 0x4ba048c0e50006) (w 0xdb40ac82850aee 0x1bc1f680910986 0x78c65a85cf01ca 0x1be00a82c50006)) (q (w 0x16c45b188e51cf9 0xe7c33985b9026e 0x27c3b187a10fda 0x1e403780290056) (w 0x441da84b100e6 0x1dac0318e028053 0x1f9c41a84b11036 0x442bd80110052))) (q (q (w 0x1a741f6879c8053 0x111a031c4b70082 0x178456d406f878e 0x1ce001849304ce) (w 0x151203cc3dd0f61 0x19a2048c2671212 0x1cc029409f8052 0x1bbc45a808500c6)) (q (w 0xa4009809f0b22 0x5a039c0150962 0x1413385b90efe 0x32d400182cd005e) (w 0x164403982bb16c6 0x1bbc0098015013e 0x2f22039c0290962 0x3132042c6f900e2))))))) (q (q (q (q (q (q (w 0x27e2ed8257062a 0xe7a050c5db0141 0x1ed400980a1013e 0x27e25885bb00f2) (w 0x64c104808502fd 0x2163dd85db0a7e 0x2464042809f0f81 0x39d42dd803700f2)) (q (w 0x543e2875f0f6a 0xa425886ef076a 0x55c034407980e6 0x47476c8291002e) (w 0xdc13389190fe6 0x4c3c78e690006 0x1054099401785ba 0x1b640888ad71326))) (q (q (w 0x192c48086090d22 0x79c5088291009a 0xaec031800304ce 0x4c1da8015002e) (w 0xb7401484b10dde 0x1d8a00bc07900e6 0x99c01b8291026a 0x18c001865b0926)) (q (w 0x1e400b87770576 0x1bbc009801500e6 0x88a00ac0290962 0x94470140178576) (w 0x2dbc0da8071073e 0x176c00b86170236 0x1ee441a876b1016 0xa400986ef002a)))) (q (q (q (w 0x80c0fe40158962 0x60c39c857b0436 0x5e00a81990322 0x86c10181ab1871) (w 0x5c0c1857b007e 0x39f41cf4015802a 0x268c09b808705fa 0x24643778ed91422)) (q (w 0xc13381e30e3a 0x12c439387171122 0x1c9400a87210592 0xdc4484017802a) (w 0x5400b80298966 0xeda00ac0010962 0x19640f6401783ba 0xa4a01fc6090bea))) (q (q (w 0x250a031c0bd0386 0x2f42034c6f905a2 0x6dc114407383f6 0x371c5b240798372) (w 0x104059869c810b 0x176c3268062813f 0x176c12e819e80c7 0xa6410f89208143)) (q (w 0x16c469819b001a 0x16e2ed81d704aa 0x10c296826f0141 0x3b467a40a1802a) (w 0x9433480f3056a 0x32d42c885cf0dce 0x10c02d832b0142 0x5401684b11c0a))))) (q (q (q (q (w 0x380c023802b148a 0x10c25480848057 0x16e015832b002a 0x5ca033c0670361) (w 0x176c0d380f715b2 0x19c2eb820d002a 0x83410982190472 0x176c254831f0bae)) (q (w 0x16c19580150086 0x8c4388402b8056 0x2e4226800a80b7 0x2e3b187770ebe) (w 0x19e64f8e2d102d 0x13e40e880950101 0x113463586e707a2 0x16442e7836d0656))) (q (q (w 0x130c70280150086 0x24c701802b0962 0x18c34982848057 0xae023802a8103) (w 0x3154006814f0749 0x5402181e3097a 0x1754175823c810b 0x29c11084930386)) (q (w 0x942049c2670bb6 0x70c1f940a18bb6 0x8c05087110442 0x10c2ed8925089a) (w 0x2142588013002a 0x2d82053c00304ce 0x1be4057c3d302be 0x121c50e40b38f8a)))) (q (q (q (w 0x24c1e982210366 0x176c0118e690e22 0x102011c00304ce 0x1bf478289a31c96) (w 0x6cc13384b10026 0x2fca020c0030376 0x1a4c020843106a2 0x3c142d8806300a6)) (q (w 0x8c057870b0dfa 0x5402185db0166 0x29c04284b10026 0x322c05040238056) (w 0x22c04482fe8083 0x10c01180538142 0x8e0158003002a 0x12dc044c49315b5))) (q (q (w 0x18c14886a71202 0x1ed453a8b5d089a 0x10c01187e3102e 0x2142588013002a) (w 0x8e015800304ce 0x23c12583050381 0x198c127828f03f6 0x2e5c5ef86a7072a)) (q (w 0x1be416883d30cde 0x24943e287bf0082 0x1ec43da87bb0efa 0x8c07580f301e2) (w 0x54021800303ee 0x12c4042801305ba 0x387404c40238056 0x198c32682871dae)))))) (q (q (q (q (q (w 0x227424986a7016a 0x1bcc1e9800b172e 0x196c001826700a6 0x1d7c05c8767089a) (w 0x1db43ad87630eee 0x54021821d0046 0x2142588013099e 0x14c07740238056)) (q (w 0x36ec11180030c2e 0x1dac40587b90c36 0x5402180230083 0x1b72011c02b010a) (w 0x9540458c4f05fe 0x176c0ff8eb304a2 0x8a045c0150086 0x1a745cb40238002))) (q (q (w 0x1a437c86ed07a6 0x4c3e287bd0116 0x8c258802b010a 0x16e02d884a80d3) (w 0x1c2437e8f050101 0x4c079805b015e 0x1a400180530962 0x21401180150086)) (q (w 0x2542ce405b8056 0x130c34986e3085e 0x29d422680f300c6 0x16c3f188170f6a) (w 0x8c00980150086 0x16e01580850962 0x227400585770745 0xc02986f307a6)))) (q (q (q (w 0x1d9c22684c30cb6 0x10c02d87770172 0x12c40118013002a 0x10c020802b010a) (w 0x40158085002a 0x404581a48003 0x199c5b740018056 0x6b448e832a8017)) (q (w 0x400a8043005a 0x546fb80428047 0x2011c0230002 0x8c00a80430bce) (w 0x560eb8bd88003 0x8e1e881650a91 0x37ea00ac5370029 0x126425c402b8002))) (q (q (w 0xa940ef402d8792 0xb415e85ef0083 0x8e36180228087 0x2e5a029c0010bb9) (w 0xb8c534405b81da 0x88c32e86171cd6 0x39ac111865c80c7 0x18e15a806280d3)) (q (w 0x21c1238f090045 0x205c41a885900da 0x28aa011c39f0f1e 0x33b4011406d8002) (w 0x405884cf00da 0x2ee41d585528047 0x20600081530952 0x1c41f28015073d))))) (q (q (q (q (w 0x43e68153051a 0x378c0dd828c810b 0x14dc0eb801500e2 0x91c00f40158002) (w 0x1a9c00a839f010e 0x2147028b970006 0x1f4403687d907a2 0x8c3e9877f0f9a)) (q (w 0x2160008cec802b 0x54c254832d0041 0xb84054408b8002 0x54042839f0b9e) (w 0x2141cf401580da 0x560808014810b 0x3812031c0f300c5 0x22c052408f86e6))) (q (q (w 0x22e22280f510be 0x18434f80dd0445 0x33c3d7808b19ea 0x3814079805a8117) (w 0x33c3ec83d10116 0x5401187cd0f5e 0xb8c034405b80da 0x18413380dd146e)) (q (w 0x1a601882b50006 0x1a470280630cd1 0xcac00a802300b6 0x38b200ac1011c06) (w 0x8e079844d013e 0xe7a00ac01516c5 0xe4389405b9bfe 0x1a6015839e80c7)))) (q (q (q (w 0x22e000810301fd 0x1f4404584c30195 0x38b2049c13706e6 0x280c34584930d3a) (w 0x31d41f681e10256 0x1f543ef81370006 0x24c702844d0f9a 0x1f4400080ff000e)) (q (w 0x287204ac0150fba 0x11341e884fd02f2 0x17540f0848a8133 0xc01182fd0926) (w 0x3cc22680bf1cd6 0x38143ee87d10002 0x24c04a80cf0f5e 0x4dc00a87dd0fbe))) (q (q (w 0x1d5c2548bf08047 0x25604583728127 0x31d425481e104d1 0x3fc00387510006) (w 0x409e85b9026e 0x24e09e80931c06 0xf439b81a70135 0x124c589810907c6)) (q (w 0x1ac46d48b20807b 0x71434784fb11de 0x12341f683910256 0x18b40de803d0916) (w 0x7ec38c83bb0d56 0x3d4702803904d6 0x4dc07f8095001e 0xb8c09f81410b72))))))))) (q (q (q (q (q (q (q (q (w 0x1d643c8884d0516 0x20dc0008161027a 0x26201cc09310c2 0x259c619875306aa) (w 0xf440bc819c807b 0xb0c0e740939856 0x1ac41928da909b2 0x1a3c0de866311de)) (q (w 0x4ac355862d0d26 0x211c0b7826b03f6 0x4fc0a080930f16 0x7ec70c8a9e8127) (w 0x203c406878309f2 0xfb41c880931026 0xf4254864f091a 0x25407a800f1c0a))) (q (q (w 0x50409e813701fe 0x380c000828b027e 0xcac17185b90b22 0x8c1da80150072) (w 0x374079808e801f 0xe1c39f80399346 0x6fc15a8038807b 0x2f845cb403990c2)) (q (w 0xe425480d4811f 0xb94171800f007a 0x409b8023027a 0x860008020801f) (w 0x2eea011c08b0fa1 0x110c491803986a2 0xe7c043802313f2 0x40a987dd0056)))) (q (q (q (w 0x24e00080fa807b 0xd441c883cf0fa1 0x27e42218445133a 0xf43ec802300ee) (w 0x43e687dd02a6 0x8fc27b845a8047 0x148428e88a509a6 0x23bc31483c70fae)) (q (w 0x285430b8619138a 0xac1cf808702fa 0x1f340118e0506aa 0x145c1e7403d8faa) (w 0x3fc07a8077972a 0x13e43eb87d10002 0x38141aa803d0fb2 0x1f743ea87cd0046))) (q (q (w 0x110c24980388047 0x3d404584b713f2 0x380c000815301fe 0x21cc34e85910b9e) (w 0x21c2e7403982fa 0xac1cf8039007b 0x124c7168e028073 0x4ac1c883ed0912)) (q (w 0xdb42e780251b52 0x1a34477869d0b22 0x5f430b861910e6 0x3814015839f002a) (w 0xe7c01c803d0002 0xae00a800f0056 0xd407a83d11505 0xd342bb8e030002))))) (q (q (q (q (w 0x173c05485910986 0x380c1e88050806b 0x38140128355121e 0x173c0968789006a) (w 0xac2c8836d0152 0x3c00a80230b72 0x211a011c32b076a 0x96226828519ea)) (q (w 0x99c15a8ed91c09 0x164400186690196 0x5400780230986 0x380a007cb6308be) (w 0x3e5b1800f032e 0x562fb8079003d 0x8200fc2b10039 0x28e424984450696))) (q (q (w 0x2ec2011c1530d7e 0x40a981c90562 0x7241588bae8057 0x20ba01ac00102a6) (w 0x1441740398156 0xa4c13c829a800b 0x1340e58083052a 0xc0648272807b)) (q (w 0x5fa026c0010022 0x1874326817b007a 0x1462728270807b 0x1222041c0010921) (w 0x44e3408b8002 0x2660008a08812b 0x2a4204dc0010611 0x44ce409f8002)))) (q (q (q (w 0x2960008bec8143 0x31d2053c001190d 0x44be40a98002 0x2c6000864e8157) (w 0x3532059c0010f49 0x45dc40b58002 0x2f600080c68177 0xa3205fc00104f9)) (q (w 0x40b840c78002 0x32e00086888193 0x1ea067c00113f1 0x94c1cf40018002) (w 0x34619c839e80f7 0x2da069c03b1829 0x33d425a80d30066 0x1b84376868b11d2))) (q (q (w 0xce27c859f0db2 0x20a05bc3ed0115 0x30c12140d387da 0x17cc330852311d2) (w 0x148c35140c39946 0xbf41be83530926 0x3c65a40c38186 0x30c3b3400f809a)) (q (w 0x1363b1876b0ee6 0x24a007c047001d 0x99c19f404782a6 0xb6016804081ab) (w 0x3a020c0631099 0x7d4007406385ba 0x2c44e685d881af 0xc5c065805f0952)))))) (q (q (q (q (q (w 0x3a02fc00f029a 0xbfc00740b197a6 0x3660a8800e8197 0x3a072c14d001d) (w 0xc3c00740ed85da 0x3d617b800e81df 0x3a07bc317001d 0x306c00740f983c6)) (q (w 0x3fe188800e81f7 0x3a080c315001d 0x26c00741038626 0x27e04f800e8137) (w 0x3a084cac5001d 0x3264007410f994e 0x44e6c6800e8223 0x3a08ccc0d001d))) (q (q (w 0xa8c007411b87d6 0x2d605a800e823b 0x3a05ec0bd001d 0xdc007411f8602) (w 0x486126800e806f 0x3a068c0d1001d 0x57400740098012 0xf6031803c801f)) (q (w 0x18e1c884930169 0x2d62d882b50fe9 0x54c02780bf0019 0x29d403d8ce2817f) (w 0x203c40b8d470552 0x60404a8114824b 0x42403d80d90196 0x33d4092407b82a6)))) (q (q (q (w 0x282084c69d0db2 0x33c0568923075e 0x3f448c82908143 0x42448080a101ba) (w 0x32c076834b088a 0x54c018826703e6 0xd342bb80350492 0x342056c07b0986)) (q (w 0x1c06c80b30b9a 0x28406e8a36800f 0x4dc076876b0c36 0x1ec00381f3015a) (w 0x54c1a68249006a 0x3ec26180090062 0x2da003c00304ce 0xd5455081170722))) (q (q (w 0x19c01284931096 0x29d434688ef0d3a 0x185c30c887301c2 0x960798a691db2) (w 0x249427c835500ed 0x1f143de87b50f7e 0xca033c0130f82 0x1ddc1f080b9089a)) (q (w 0x1dcc3ad87670ede 0x7543d08a328067 0x2ac09883910fc6 0x48407a844d05fa) (w 0xcc01280f3026e 0x4c001826700ce 0xbf409b80f4804b 0x186c07981310456))))) (q (q (q (q (w 0x1ee43b588350fce 0x4c0018267004a 0xce08080f4804b 0x19e076847f06f9) (w 0xca02dc07100b5 0xdc012818700ce 0xed42618003000e 0x9b4059400781f6)) (q (w 0xd340a980bf0b26 0x26408180c8804b 0x8a019c15301ea 0x2d7432d80e307a2) (w 0x32c13b84b31d52 0x5c019813701b2 0xc402782cf004a 0x1c07d84c30012))) (q (q (w 0x2dbc02d82948047 0x83c326861d01e6 0xe44069404f84ce 0x1a0c34988690866) (w 0x13e07980f5009e 0x124c47782890115 0x45c35f861907da 0x3cc027813714d2)) (q (w 0x196c001808d07a2 0x39d41838ea916ba 0x3ec00380230026 0x8e2d88184800f) (w 0xdc05885b10ca9 0x8a027c0390076 0x3ec0278a45021e 0xa003c0070072)))) (q (q (q (w 0x1e003802381f2 0x1ddc4258127102d 0x4c0c48925089a 0x1e03480068073) (w 0x187473a8b6f0cb5 0x10440c404f8d26 0x29a41684041906e 0x2d44c2405b82fa)) (q (w 0x1e042800680cf 0x2842034c1e90f71 0x9c735407181ba 0x19642a48824804f) (w 0x1de30c887312da 0x1ee00381f900a5 0x17c4346803900d1 0x22043d840858026))) (q (q (w 0x4c62187a10ec6 0x12602484328117 0xc9202fc05f021d 0x1a9a04cc2bf060a) (w 0x373c19240ab802a 0x10e01682410086 0x2b60da890d0509 0x2c605880ef141d)) (q (w 0x2ce0c1811b0215 0x44455a825f0435 0x1c92059c1830166 0x12205acd81103a) (w 0x43438e404986aa 0x2de5088b4b0f72 0x1ec43f18af10fd5 0x56a05fc7210ec6))))))) (q (q (q (q (q (q (w 0x3a2064c76b0286 0x1f9c3f1872103aa 0x1c9415987b4819f 0x91c11187c081a3) (w 0x21c0da89610c2e 0x17bc01640d3800e 0xadc15688730d3a 0x1fd462180bf11ae)) (q (w 0x1f9c3d887e30e42 0x15ec3b187810fd2 0x20e4021884c805b 0x168460c81cb0e5a) (w 0x1a7432c808712c2 0x1f1a077c1b510e6 0x1eec3dc871d0086 0x196434e807901de))) (q (q (w 0x6d430c88730c6e 0x1cb2021c08712c2 0x17c400382b30092 0x1ef203cc9c50d1a) (w 0x1e43dc871d021a 0x1e600381b50c2e 0xa4405382b11231 0xc08f82670a2a)) (q (w 0x185c2f880e301df 0x1f8c3d887631572 0x33a07ac0070e42 0x1d8c07a801300da) (w 0x1fb4060857b000e 0x246406a8294819f 0x1fac05f802d0396 0x185c2f880cf0986)))) (q (q (q (w 0x1f8c3908ab901c6 0x15ec00387630f62 0x1ca40c787b8805b 0xac00482470186) (w 0xc205fc007010e 0xc030826700e2 0x21c05f891900e3 0x7c46e240cf800e)) (q (w 0x98c040874681ab 0xac2998817005e 0x23e438080d51026 0x1c943da80d101c6) (w 0x1c067880d1016 0x2a6446087c0805f 0x7240b580188103 0xaa40368080819f))) (q (q (w 0x2060098007019e 0x14cc38e806f0f89 0x1a40698a99113e 0x1a74040891919aa) (w 0x21cc13385f10cb2 0x1c0da801b0c2e 0x1b440940698026 0x1a439287b501aa)) (q (w 0x15ec003802f0dde 0xacc038402f805a 0x1c0438e750966 0x2f43ca406996ba) (w 0x1be09b837303e6 0xbc016857b00d1 0x12cc133874880d3 0x2d740438e750036))))) (q (q (q (q (w 0xbc0348013000e 0x244c077402f805a 0x25a034c007036a 0x92403480dd02a6) (w 0xb405f802f0986 0x2962034c0310af6 0x360406880e300de 0x1c03487250f6a)) (q (w 0x1a6017802d0af6 0x10e02182b30965 0x1c02180e30965 0x15ec0348b5d0062) (w 0x2da021c02f005a 0x21c03c801b04ce 0x1a63778013000e 0x192c480807d007d))) (q (q (w 0x34405180b50016 0x1e0c39287b51b02 0x4c3778069101a 0x15ec003802f0086) (w 0x324004400b805a 0x15ec003806d009a 0xb43af82b30ece 0x112017c00b0e2e)) (q (w 0x23a43bb81430112 0x1dcc32589010056 0x196c15980d50526 0xae00387170ed6) (w 0xc28a8035012d 0xac06e84c30492 0x196c017876f0396 0xb43af857b000e)))) (q (q (q (w 0x12c3b9402b8016 0xac37780d50cb6 0xb400587170ebe 0x2e01180070af6) (w 0x39c00d808d0121 0x4ec35380de8037 0xb604380928057 0x9d427881b30225)) (q (w 0xe240828181012a 0x11dc44784391396 0x29c0d7809707b6 0x4408f805f02a6) (w 0x7c08e81d901b6 0x7e005803701fe 0xdc008804b0061 0x1c00f81f90016))) (q (q (w 0x1a00fc00b01ae 0x11c754402f8092 0x21c02985330012 0x3aa201ac01f000e) (w 0xd40098307045a 0x14cc00f8011000e 0xd6071800b00a6 0x12cc01a801f16b9)) (q (w 0x7c32d4035803e 0x3a40188012807f 0x1f043dc800707a2 0xfc01a87b50e3a) (w 0x2c02980110a66 0x29c2d28118806b 0x3140088153069a 0xd4261805303f2)))))) (q (q (q (q (q (w 0x151201fc00b000e 0x13c0148ea9011a 0x2c008803f0026 0x1c0438035003e) (w 0xfe02c884c8053 0xa600f802916b9 0x1ef401881390025 0x1ed438e87b90022)) (q (w 0xd400880290af2 0x7c32d80070016 0xaec00d88288053 0x12cc75485b1004a) (w 0x1400884c31cd2 0xd400f8e750016 0x80400580110052 0x1cac6d1400b8016))) (q (q (w 0x2ef440c401b8fc6 0x6c38a82470e8e 0x22c1f680928037 0x7e0038c430fc6) (w 0x1f8c3f980ad0fd5 0x1a9c2df8ace8053 0xd651084b706d6 0x15e41238be103d5)) (q (w 0x1f143e087b50f7a 0xd2021c7b10f72 0x244c0174035889a 0xf435a8693036a) (w 0xbe1da800701e6 0x62022c2b51b35 0x2c00e8b53094a 0x763f680c10033)))) (q (q (q (w 0x130c0e4834d003d 0x7e3f680c10fde 0x1fb400f804b0181 0x3cc1b98012803f) (w 0x7400f404781ba 0xb4003401d8fce 0x54c0048b5d003f 0xaac04e402d8032)) (q (w 0x6d40918c3d00ee 0x2d74225808707a2 0xc13380f30036 0xf3200dc307048e) (w 0x5415585190d9a 0x91c0798c3d1726 0x133c2ca801a802b 0xb40098019000e))) (q (q (w 0x6e03680191d52 0x21c6d1806302cd 0x64003830716ba 0x39402380191d52) (w 0x12ba00dc06d0036 0xb6010809f075a 0x32a024c01b00f5 0x54c03a82cf005a)) (q (w 0xb600b800b04ee 0x23d406583650065 0x2c13b82cf005a 0x2d7200bc4c3002e) (w 0x5c009803f005e 0x7400d80490096 0x6600c8e74802f 0x16c43e380c30f69))))) (q (q (q (q (w 0x1efc3dc87b1000e 0x14341cb401b8f82 0x2c0c382c108da 0x64261801b1cea) (w 0x1340034017802e 0x12c32d40198cb6 0x5e00b875f0032 0x660a9801f0fc5)) (q (w 0x4c079844d0d9d 0x1fbc3f980070032 0x29d44fe40198fce 0x54c12380dd003e) (w 0x99c003800900c2 0x1e3c04380148037 0x261415a8a751082 0xc133824713fa))) (q (q (w 0x384069401581e6 0x1c26780151026 0xc00d801301e6 0x3cc0308012802b) (w 0x186c12389fd01ba 0xc13380151062 0x5600b8019000e 0x1eec2bc80ab011d)) (q (w 0xc400987c1048e 0x1f143dc87b1000e 0x27f200ac015002e 0x1b400a4019848e) (w 0x6e0338e68802b 0x28200ec9170369 0xbe06e804701da 0x99c0a98007003a)))) (q (q (q (w 0x1c3f581cb0fc6 0x29d46c084048067 0x284200fc007003e 0x76043801d008a) (w 0x4022c5c90aad 0x4dc11f84f70d2a 0x28dc4fe89031846 0x29d46c088171422)) (q (w 0x15dc1248007003a 0x130c1678267069a 0xb3c1248153005e 0x186c2c740018986) (w 0x2400f887b106a 0xd342bb81530002 0x924167803304ce 0x5400380170986))) (q (q (w 0x1c01487e68003 0x37c09d400981e6 0xf4226802a803f 0x203c6c088171016) (w 0x1c0018267003a 0x4c00480f3076a 0x600b80150002 0x21456f869f01bd)) (q (w 0x732004c0130072 0x21cc1ca86590132 0x3940be8a150e7e 0x3ada00ec7bb026e) (w 0x294041805d00ae 0x7413180298152 0x31c1e383d30df2 0x1ec4005800907da)))))))) (q (q (q (q (q (w 0xd542bc89250f7e 0x1ed405680eb0086 0x1ef400b87c50f72 0xc40098007002a) (w 0x7600182670002 0x5f41e280550399 0xd5404286170cfa 0xe54039402b8026)) (q (w 0xa2017ca15114a 0x1be4131802f026e 0xfb406383c707a6 0x7415f80cd0056) (w 0x1eec3be800b038e 0x10c2bc87bf0f62 0x2b407580f106aa 0x5c3e287b90f6a))) (q (q (w 0x4c00380150f7a 0xc13380010062 0x2ec2e48158803b 0x13dc13186950aae) (w 0x2445586f907da 0x1f143dc87b103b6 0x1ef43da8355124a 0x4c00b80430136)) (q (w 0x130c00380010062 0x740018267002a 0x136428e83c48013 0x18d431c89c50d02) (w 0xb0c15f80cd0452 0x1ec43dd801d0012 0x3c41aa85790f7e 0x1ee43da80ad01d6)))) (q (q (q (w 0x543de80170f8a 0x40188013000e 0x2b401a88188003 0x39a4754803f0036) (w 0x39d40038ea101e6 0x130c00080250026 0x62000c017002a 0x1b4030877301ba)) (q (w 0x1dca004c75f000e 0x1c3b3815b00da 0x99c0048013089a 0x8427b80448013) (w 0x15dc06e80fd1206 0x2c0a9834d0142 0x113400f40158136 0x26c34a80150026))) (q (q (w 0xbf43b988e90de6 0x1014325823f048a 0x72c4678703004e 0x99c00484c30ede) (w 0x1d7c0038003023e 0x196c3bb80b90ec6 0x8c00b80010ed6 0x12a4035807e8003)) (q (w 0x41c07b80e50007 0x2600081a5148a 0x3940d280f70005 0x2432d8001148a) (w 0x3f41b18d5e8003 0x54c007800d0007 0x401b800b023e 0x28407e80ca8013))))) (q (q (q (w 0x2c0a9800f059e 0x401b824901fe 0xb2004c0090986 0x444029846900a2) (w 0x3e00480010016 0x2c00081ad0235 0x25dc620805a802b 0x44003865b060e)) (q (w 0xa7400280090002 0x5e00080110026 0x25dc0238c410369 0x196c5ae83071cea) (w 0x660008011000e 0x2cc0078017026e 0x5414e80050012 0x62007c00100da))) (q (q (w 0x54c001800d01b2 0x14004800b0076 0x1b400a829d023e 0x3cc05740038002) (w 0x3aa473a8e6912ee 0x4c004865b16ba 0x192006c0010022 0x3c001800d0b62)) (w 0x240008005002a 0x7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,192),(1,231),(2,1581162),(3,46),(4,253),(5,152),(8,1581239),(9,14362787926),(10,145),(18,1135043460707573942),(22,1135044010463387804),(31,16913317990),(32,9298194958721318092832),(86,2454426607009606124568040807063574),(88,12953321629),(89,16711688225),(133,10470162465),(136,136902150955161),(813,2064414),(1454,2064462),(1844,16913465464),(1850,16912924726),(1876,2064480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2569750 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x39d473480f30159 0x196c01f8b5d1d52 0x240008011000e 0xb42d88040800f) (w 0x2400581110166 0x1400184c3002a 0x1c00940058002 0xc2618005004a)) (w 0xe00080110012 0xc0c180b10215 0x1002a 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h55 h59 h61 h79 h86 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4095,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 Z1052 86),Z2106,Z3395⟩,⟨Z316,(R u18 Z1302 18),(R u109 Z2311 109),Z3686⟩,⟨Z554,Z1503,Z2670,(R Z3906 u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),Z2989,Z3987⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4119 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1150 u31 31),(R u98 Z2158 98),Z3489⟩,⟨Z400,(R (R Z1390 u95 95) u123 123),(R u109 Z2361 109),Z3761⟩,⟨Z605,Z1606,(R u61 Z2720 61),Z3925⟩,⟨Z795,(R u34 Z1916 34),Z3111,Z4026⟩⟩,⟨⟨⟨Z185,Z4149,Z185,Z185⟩,Z1187,(R Z2221 u123 123),Z3560⟩,⟨(R u65 Z440 65),Z1411,Z2513,Z3823⟩,⟨Z632,(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3945⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z1982 u47 47) u55 55),(R u61 Z3185 61),Z4046⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u86 Z1223 86),Z2252,Z3618⟩,⟨Z517,(R u61 Z1456 61),Z2626,Z3863⟩,⟨Z691,Z1782,(R u61 Z2929 61),(R Z3965 u79 79)⟩,⟨(R (R Z967 u81 81) u84 84),Z2053,Z3318,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4103 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 (R u82 Z1107 82) 86),(R u34 Z2122 34),Z3437⟩,⟨Z329,(R u18 Z1308 18),(R (R u109 Z2323 109) u125 125),Z3706⟩,⟨(R Z561 u79 79),Z1516,Z2679,Z3912⟩,⟨Z780,(R u98 Z1839 98),Z2997,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3498⟩,⟨Z404,Z1394,(R u109 Z2365 109),Z3765⟩,⟨Z610,(R (R Z1631 u31 31) u64 64),(R Z2778 u22 22),(R Z3931 u112 112)⟩,⟨Z815,(R u34 Z1923 34),(R (R Z3119 u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4155,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1192,Z2226,Z3577⟩,⟨(R u65 Z449 65),Z1418,(R u34 (R u18 Z2557 18) 34),Z3830⟩,⟨Z652,(R u98 Z1735 98),(R (R Z2884 u55 55) u64 64),Z3950⟩,⟨Z934,Z2013,Z3220,Z4050⟩⟩,⟨⟨(R u86 Z281 86),Z1260,Z2259,Z3633⟩,⟨Z524,(R Z1468 u31 31),Z2636,Z3874⟩,⟨Z701,Z1799,Z2948,(R Z3970 u79 79)⟩,⟨(R u18 Z974 18),(R (R Z2061 u103 103) u112 112),Z3324,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4109 u103 103) u117 117),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u86 (R u82 Z1114 82) 86),(R u34 Z2134 34),Z3452⟩,⟨(R (R Z351 u79 79) u103 103),(R (R Z1364 u31 31) u59 59),(R (R u109 Z2328 109) u125 125),Z3722⟩,⟨Z588,Z1530,(R (R Z2697 u84 84) u114 114),Z3916⟩,⟨Z784,Z1852,(R (R Z3016 u90 90) u114 114),Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4137 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1162,(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨(R u1 Z414 1),Z1399,(R u127 (R u109 Z2420 109) 127),Z3789⟩,⟨Z615,(R Z1653 u95 95),(R u86 Z2799 86),Z3936⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1938 98),(R u63 (R u61 Z3126 61) 63),Z4035⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4159 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1205 u22 22),Z2231,Z3587⟩,⟨Z471,Z1430,Z2604,Z3847⟩,⟨(R u109 Z664 109),Z1746,(R Z2907 u128 128),(R Z3956 u117 117)⟩,⟨Z940,Z2019,(R (R Z3224 u125 125) u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨Z300,Z1280,(R Z2271 u112 112),Z3641⟩,⟨Z530,Z1490,(R Z2644 u123 123),Z3896⟩,⟨Z720,(R u34 Z1803 34),(R (R Z2961 u123 123) u125 125),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u18 Z984 18),Z2068,Z3333,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4113 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u86 (R u82 Z1121 82) 86),(R u98 Z2148 98),Z3464⟩,⟨Z374,Z1370,Z2343,Z3747⟩,⟨Z597,(R u86 Z1540 86),(R u61 Z2709 61),Z3920⟩,⟨Z790,(R u109 Z1887 109),(R (R Z3092 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4141,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z1179 u95 95),Z2205,Z3542⟩,⟨(R u1 Z423 1),Z1403,(R (R Z2459 u47 47) u64 64),Z3799⟩,⟨Z619,(R (R Z1657 u95 95) u128 128),(R (R Z2855 u103 103) u117 117),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R u63 (R u61 Z3139 61) 63),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4163,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1216,Z2240,Z3614⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨Z678,Z1769,Z2912,Z3960⟩,⟨Z962,Z2026,(R Z3228 u125 125),Z4061⟩⟩,⟨⟨Z309,(R u18 Z1290 18),(R u109 Z2303 109),Z3670⟩,⟨Z542,(R Z1498 u125 125),Z2652,Z3901⟩,⟨Z735,(R u34 Z1814 34),Z2966,(R Z3980 u79 79)⟩,⟨Z1038,Z2093,Z3341,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4097,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u86 Z1057 86),(R u109 Z2109 109),Z3397⟩,⟨Z317,(R u18 Z1303 18),(R u109 Z2313 109),Z3688⟩,⟨Z558,Z1504,Z2671,Z3907⟩,⟨Z777,(R u98 Z1829 98),Z2990,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3493⟩,⟨Z401,(R Z1391 u123 123),(R u109 Z2362 109),Z3762⟩,⟨Z606,Z1617,Z2753,Z3926⟩,⟨Z796,(R u34 Z1917 34),Z3112,Z4028⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4151,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1189,(R Z2222 u123 123),Z3561⟩,⟨(R u65 Z443 65),Z1412,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3826⟩,⟨(R Z643 u45 45),(R u34 Z1720 34),(R (R Z2881 u55 55) u64 64),Z3946⟩,⟨Z917,(R (R Z1983 u47 47) u55 55),(R u61 Z3187 61),Z4047⟩⟩,⟨⟨(R u65 Z239 65),(R u86 Z1224 86),Z2253,Z3619⟩,⟨Z518,(R u61 Z1457 61),Z2627,Z3864⟩,⟨Z694,Z1792,(R u61 Z2931 61),(R Z3966 u79 79)⟩,⟨(R u18 Z971 18),Z2056,Z3319,(R Z4067 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4105 u103 103) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 (R u82 Z1108 82) 86),(R u34 Z2125 34),Z3439⟩,⟨Z332,Z1341,(R (R u109 Z2325 109) u125 125),Z3716⟩,⟨(R Z563 u79 79),(R Z1525 u22 22),Z2681,(R Z3913 u117 117)⟩,⟨Z781,(R u98 Z1840 98),Z3003,Z4009⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4133 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,Z2179,Z3500⟩,⟨Z405,Z1395,Z2374,Z3774⟩,⟨Z612,Z1643,Z2793,Z3932⟩,⟨Z817,(R u98 Z1932 98),(R (R Z3120 u123 123) u128 128),Z4032⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4156,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1199,Z2228,Z3578⟩,⟨(R u65 Z450 65),Z1420,(R u34 (R u18 Z2560 18) 34),Z3831⟩,⟨(R u109 Z653 109),(R u98 Z1736 98),Z2889,(R Z3952 u112 112)⟩,⟨Z935,Z2014,Z3221,Z4051⟩⟩,⟨⟨(R u86 Z287 86),Z1273,Z2265,Z3635⟩,⟨Z525,Z1478,Z2639,Z3875⟩,⟨Z713,(R u34 Z1800 34),Z2958,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u18 Z981 18),(R (R Z2062 u103 103) u112 112),Z3325,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4110 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u86 (R u82 Z1115 82) 86),(R u34 Z2135 34),Z3460⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1366 u31 31) u59 59),Z2329,Z3724⟩,⟨Z590,(R u86 Z1534 86),(R (R Z2699 u84 84) u114 114),Z3917⟩,⟨Z785,Z1855,(R (R Z3017 u90 90) u114 114),Z4017⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4138 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1168,(R (R Z2196 u47 47) u59 59),Z3536⟩,⟨(R u1 Z417 1),Z1400,Z2446,Z3791⟩,⟨Z616,(R (R Z1654 u95 95) u128 128),(R u127 Z2837 127),Z3937⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1942 98),(R u63 (R u61 Z3128 61) 63),Z4036⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4160 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u86 Z1210 86),Z2233,Z3591⟩,⟨Z472,Z1439,(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨(R Z665 u79 79),Z1751,(R Z2909 u128 128),Z3957⟩,⟨Z941,Z2020,(R (R Z3225 u125 125) u128 128),Z4057⟩⟩,⟨⟨Z302,(R (R Z1282 u81 81) u90 90),(R Z2272 u112 112),Z3642⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),(R Z2645 u123 123),(R Z3897 u79 79)⟩,⟨Z721,(R u34 Z1811 34),(R Z2963 u125 125),(R Z3977 u79 79)⟩,⟨(R u18 Z985 18),Z2080,Z3335,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4115 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u86 Z1126 86),(R u98 Z2151 98),Z3465⟩,⟨Z377,Z1375,Z2344,Z3756⟩,⟨Z598,(R u86 Z1541 86),Z2710,Z3922⟩,⟨Z791,(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R Z3093 u59 59) u64 64),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z172,(R Z4143 u117 117),Z172,Z172⟩,(R Z1180 u95 95),(R Z2217 u123 123),Z3543⟩,⟨(R u1 Z424 1),Z1404,(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨Z620,(R u34 (R u1 Z1663 1) 34),Z2859,Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,Z3177,Z4042⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1217,Z2241,Z3615⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1446 u84 84) u90 90),Z2621,Z3860⟩,⟨Z679,Z1770,(R u61 Z2917 61),(R Z3961 u79 79)⟩,⟨Z963,Z2028,(R u127 Z3260 127),Z4062⟩⟩,⟨⟨Z310,(R u18 Z1293 18),(R u109 Z2306 109),Z3680⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),Z2656,Z3902⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1815 34),Z2968,Z3981⟩,⟨Z1039,(R u109 Z2096 109),Z3351,(R Z4085 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4099,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,(R Z2114 u97 97),Z3432⟩,⟨Z318,(R u18 Z1305 18),(R u109 Z2315 109),Z3697⟩,⟨(R Z559 u79 79),Z1512,Z2673,(R Z3909 u112 112)⟩,⟨Z778,(R u98 Z1836 98),Z2992,Z3995⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3495⟩,⟨Z402,(R (R Z1392 u95 95) u123 123),(R u109 Z2363 109),Z3763⟩,⟨Z607,(R (R Z1629 u31 31) u64 64),Z2755,(R Z3928 u103 103)⟩,⟨Z797,(R u34 Z1918 34),Z3113,(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4153 u117 117),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1190,Z2223,Z3572⟩,⟨(R u65 Z446 65),Z1413,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3828⟩,⟨Z650,(R u34 Z1723 34),(R Z2882 u55 55),Z3947⟩,⟨Z922,(R (R Z1984 u47 47) u55 55),Z3196,Z4048⟩⟩,⟨⟨Z244,Z1228,Z2257,Z3620⟩,⟨Z519,(R u61 Z1466 61),Z2632,Z3866⟩,⟨Z695,(R (R Z1794 u97 97) u103 103),Z2946,(R Z3967 u79 79)⟩,⟨(R u18 Z972 18),(R (R Z2058 u103 103) u112 112),Z3321,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4106 u103 103),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u86 (R u82 Z1109 82) 86),(R u34 Z2131 34),Z3445⟩,⟨(R (R Z348 u79 79) u103 103),Z1349,(R (R u109 Z2326 109) u125 125),Z3719⟩,⟨(R Z564 u79 79),(R u86 Z1528 86),Z2690,Z3914⟩,⟨Z782,(R u98 Z1841 98),(R (R Z3013 u90 90) u114 114),Z4011⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4135 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨Z406,Z1397,Z2375,Z3784⟩,⟨Z613,Z1644,(R u86 Z2794 86),Z3934⟩,⟨Z820,(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128),Z4033⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4157,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1200,Z2229,Z3579⟩,⟨(R u65 Z452 65),Z1426,(R u34 (R u18 Z2561 18) 34),Z3832⟩,⟨(R u109 Z654 109),(R u98 Z1739 98),Z2904,Z3953⟩,⟨Z936,Z2016,Z3222,(R Z4053 u103 103)⟩⟩,⟨⟨(R u86 Z293 86),Z1274,Z2269,Z3637⟩,⟨Z528,Z1479,(R Z2641 u123 123),Z3881⟩,⟨Z718,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u18 Z982 18),Z2064,Z3327,(R Z4074 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4111 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u86 (R u82 Z1119 82) 86),(R u34 Z2137 34),Z3462⟩,⟨Z353,(R (R Z1367 u31 31) u59 59),Z2341,Z3726⟩,⟨Z593,(R u86 Z1535 86),(R u61 Z2705 61),Z3918⟩,⟨Z786,Z1868,Z3071,Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4139 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1176 u95 95),Z2200,Z3539⟩,⟨(R u1 Z420 1),Z1401,(R (R Z2456 u47 47) u64 64),Z3792⟩,⟨Z617,(R (R Z1655 u95 95) u128 128),(R u127 Z2841 127),Z3938⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1943 98),(R u63 (R u61 Z3135 61) 63),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4161 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u86 Z1211 86),Z2235,Z3602⟩,⟨Z486,(R (R Z1441 u84 84) u90 90),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨Z671,Z1763,(R Z2910 u128 128),Z3958⟩,⟨Z960,Z2021,(R (R Z3226 u125 125) u128 128),Z4059⟩⟩,⟨⟨Z305,(R (R Z1285 u81 81) u90 90),(R Z2274 u112 112),Z3644⟩,⟨Z532,(R (R Z1496 u95 95) u125 125),(R Z2646 u123 123),Z3898⟩,⟨Z722,(R u34 Z1812 34),(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨(R u18 Z986 18),(R Z2089 u45 45),Z3337,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1129,(R u98 Z2154 98),Z3467⟩,⟨Z378,Z1381,Z2345,Z3758⟩,⟨Z603,Z1542,(R u61 Z2717 61),Z3923⟩,⟨Z792,Z1905,(R (R Z3094 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨Z174,Z4145,Z174,Z174⟩,(R Z1181 u95 95),Z2218,Z3546⟩,⟨(R u1 Z426 1),Z1406,(R Z2461 u64 64),Z3816⟩,⟨Z621,(R u34 (R u1 Z1666 1) 34),Z2875,Z3943⟩,⟨(R u18 (R u1 Z840 1) 18),Z1965,(R u61 Z3183 61),Z4044⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1218,Z2242,Z3616⟩,⟨Z512,Z1447,Z2623,Z3861⟩,⟨Z681,Z1780,(R u61 Z2918 61),(R Z3963 u79 79)⟩,⟨(R (R Z964 u81 81) u84 84),Z2029,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4063⟩⟩,⟨⟨Z314,(R u18 Z1297 18),(R u109 Z2307 109),Z3683⟩,⟨Z547,Z1500,Z2664,Z3903⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1826 98),Z2969,Z3983⟩,⟨(R Z1048 u22 22),(R u109 Z2102 109),Z3352,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4101,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1103 82) 86),(R u34 Z2119 34),Z3434⟩,⟨Z320,(R u18 Z1306 18),(R u109 Z2317 109),Z3703⟩,⟨(R Z560 u79 79),Z1513,Z2678,Z3910⟩,⟨Z779,(R u98 Z1837 98),Z2994,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3496⟩,⟨Z403,(R (R Z1393 u95 95) u123 123),(R u109 Z2364 109),Z3764⟩,⟨Z608,(R (R Z1630 u31 31) u64 64),(R Z2776 u22 22),Z3929⟩,⟨Z814,(R u34 Z1922 34),(R (R Z3118 u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨Z194,Z4154,Z194,Z194⟩,Z1191,Z2224,Z3575⟩,⟨(R u65 Z447 65),Z1415,(R u34 (R u18 Z2551 18) 34),Z3829⟩,⟨(R u109 Z651 109),(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),(R Z3949 u103 103)⟩,⟨Z924,Z2011,(R Z3203 u64 64),Z4049⟩⟩,⟨⟨(R u86 Z276 86),Z1235,Z2258,Z3632⟩,⟨Z522,(R u61 Z1467 61),Z2633,Z3868⟩,⟨Z698,(R (R Z1795 u97 97) u103 103),Z2947,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u18 Z973 18),(R (R Z2059 u103 103) u112 112),Z3323,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4108 u103 103),Z88,Z88⟩,(R u86 (R u82 Z1113 82) 86),(R u34 Z2132 34),Z3449⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1363 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3721⟩,⟨Z565,Z1529,(R (R Z2696 u84 84) u114 114),Z3915⟩,⟨Z783,Z1850,(R (R Z3015 u90 90) u114 114),Z4013⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4136 u112 112) u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,(R (R Z2193 u47 47) u59 59),Z3506⟩,⟨(R u1 Z411 1),Z1398,(R Z2381 u112 112),Z3787⟩,⟨Z614,Z1649,(R u86 Z2795 86),(R Z3935 u117 117)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1937 98),(R u63 (R u61 Z3125 61) 63),Z4034⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4158 u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1202,Z2230,Z3582⟩,⟨Z455,Z1427,Z2594,Z3843⟩,⟨(R u109 Z663 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2906 u128 128),Z3955⟩,⟨Z938,Z2017,Z3223,Z4054⟩⟩,⟨⟨(R Z295 u66 66),Z1277,(R Z2270 u112 112),Z3639⟩,⟨Z529,Z1481,(R Z2642 u123 123),Z3895⟩,⟨Z719,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨(R u18 Z983 18),Z2067,Z3328,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4112 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u86 (R u82 Z1120 82) 86),(R u98 Z2145 98),Z3463⟩,⟨Z363,Z1369,Z2342,Z3745⟩,⟨Z594,Z1536,(R u61 Z2708 61),(R Z3919 u79 79)⟩,⟨Z787,(R Z1877 u45 45),Z3091,Z4019⟩⟩,⟨⟨⟨Z139,(R Z4140 u112 112),Z139,Z139⟩,(R Z1177 u95 95),Z2203,Z3540⟩,⟨(R u1 Z421 1),Z1402,(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R u127 Z2850 127),Z3939⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R u63 (R u61 Z3137 61) 63),Z4039⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4162,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u86 Z1212 86),Z2236,Z3613⟩,⟨Z498,(R (R Z1442 u84 84) u90 90),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨Z677,Z1764,(R Z2911 u128 128),Z3959⟩,⟨Z961,Z2025,(R (R Z3227 u125 125) u128 128),(R Z4060 u117 117)⟩⟩,⟨⟨Z308,(R (R Z1286 u81 81) u90 90),(R Z2275 u112 112),Z3651⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),Z2647,Z3900⟩,⟨Z723,(R u34 Z1813 34),Z2965,(R Z3979 u79 79)⟩,⟨Z1023,(R u109 Z2091 109),Z3339,(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1135,(R u98 Z2157 98),Z3488⟩,⟨Z386,(R (R Z1389 u95 95) u123 123),(R Z2354 u45 45),Z3760⟩,⟨Z604,(R u86 Z1546 86),(R u61 Z2718 61),Z3924⟩,⟨Z793,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z176,Z4147,Z176,Z176⟩,Z1182,(R Z2219 u123 123),Z3559⟩,⟨(R u65 Z437 65),Z1407,Z2488,Z3817⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),Z2878,Z3944⟩,⟨(R u18 Z891 18),(R (R Z1979 u47 47) u55 55),(R u61 Z3184 61),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u86 Z1222 86),Z2247,Z3617⟩,⟨Z513,(R u61 Z1454 61),Z2624,Z3862⟩,⟨Z690,Z1781,(R u61 Z2919 61),(R Z3964 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),Z2031,Z3317,Z4064⟩⟩,⟨⟨Z315,(R u18 Z1299 18),(R u109 Z2309 109),Z3684⟩,⟨Z548,Z1501,Z2665,Z3904⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1827 98),Z2978,Z3985⟩,⟨(R u86 Z1051 86),(R u109 Z2103 109),Z3359,(R Z4093 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
