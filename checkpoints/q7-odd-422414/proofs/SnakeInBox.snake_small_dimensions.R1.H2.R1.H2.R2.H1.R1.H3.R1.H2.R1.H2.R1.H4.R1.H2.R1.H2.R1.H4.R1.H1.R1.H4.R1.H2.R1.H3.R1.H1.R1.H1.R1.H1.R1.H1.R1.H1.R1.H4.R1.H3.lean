import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2430909 : Store4 := (node (node (node (node (node (lf 90119) (lf 129204361732267) (lf 7852433491) (lf 3490139)) (node (lf 11745239183) (lf 7852171315) (lf 121510733389981) (lf 102264782405656)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 130307900154029) (lf 1335410)) (node (lf 35736342732817) (lf 1663051) (lf 3178773) (lf 15369715802))) (node (node (lf 13355786375) (lf 12684992683) (lf 1728711) (lf 3285391)) (node (lf 7674638247921714299016) (lf 1396146674501828630) (lf 1585320401323032608) (lf 102265050841116)) (node (lf 50031738707987) (lf 9298023808193998979228) (lf 132507057856689) (lf 1425528)) (node (lf 123708011454609) (lf 7315628109) (lf 3178789) (lf 1876070))) (node (node (lf 1812062219) (lf 35737416605713) (lf 1558296054712647706) (lf 3187075)) (node (lf 14161240211) (lf 106115288604825) (lf 1908965) (lf 12482723870)) (node (lf 85837127663781805736280076) (lf 811075) (lf 138554908639444) (lf 12482797626)) (node (lf 1482921) (lf 13960265870) (lf 3359031) (lf 131957099724906))) (node (node (lf 86321394720907) (lf 132504104607917) (lf 68725718605909) (lf 105562780467216)) (node (lf 30238650327047) (lf 1548349) (lf 1925227) (lf 12482723875)) (node (lf 1288047087694594062) (lf 5436416009) (lf 139104597409980) (lf 12885737536)) (node (lf 3825541129) (lf 132506252353741) (lf 3522881) (lf 3825541129)))) (node (node (node (lf 1335431) (lf 129204361715851) (lf 7852433429) (lf 3375457)) (node (lf 1187857) (lf 12685058227) (lf 139103322218701) (lf 123155503644696)) (node (lf 7969822190145161576584) (lf 139100906021037) (lf 9298226494919463764140) (lf 1425462)) (node (lf 53328528744465) (lf 15772262603) (lf 3490073) (lf 14630666330))) (node (node (lf 11208417415) (lf 15906250925) (lf 66526963769417) (lf 3424627)) (node (lf 1204243) (lf 35737953558581) (lf 123709823844560) (lf 123155772080156)) (node (lf 120407060603027) (lf 1441187618913386528) (lf 132506990543024) (lf 548918)) (node (lf 319523) (lf 15906480331) (lf 3309861) (lf 16108003440))) (node (node (lf 5033517067) (lf 62126769446929) (lf 121510733439131) (lf 3416479)) (node (lf 10182981059645284720658) (lf 33539064487979) (lf 57731273482279) (lf 15033171998)) (node (lf 103914386186389) (lf 1876169) (lf 1693419988130267224) (lf 15369453626)) (node (lf 1876149) (lf 53331750363153) (lf 3522871) (lf 16107061360))) (node (node (lf 112710479126669) (lf 8855301943827363070096) (lf 53332555767837) (lf 15369109520)) (node (lf 1253401) (lf 68723839311931) (lf 130307900137643) (lf 1335363)) (node (lf 18144022470673) (lf 99135754527527676485877768) (lf 3162371) (lf 12885884992)) (node (lf 15637749927) (lf 123709085524113) (lf 3227973) (lf 15637749927)))) (node (node (node (lf 89070240874630) (lf 4094009387) (lf 14295916693) (lf 3514795)) (node (lf 97316511015053) (lf 12416622741) (lf 139103053652125) (lf 131951596797976)) (node (lf 32437673631771) (lf 106115557073053) (lf 876647) (lf 14631157850)) (node (lf 106113677893785) (lf 15772246155) (lf 3490077) (lf 15369764960))) (node (node (lf 84122371432583) (lf 97318524510351) (lf 14564368537) (lf 3342709)) (node (lf 3422740499) (lf 66524816023607) (lf 1013430876934635680) (lf 131951865233436)) (node (lf 120409073868947) (lf 106115288670369) (lf 1666395641519816754) (lf 1876022)) (node (lf 1368227) (lf 15906611405) (lf 3309863) (lf 1876088))) (node (node (lf 11476787339) (lf 132503030849709) (lf 120960977617050) (lf 3383707)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 66528037642343) (lf 15704342558)) (node (lf 121508719730837) (lf 125358554317000) (lf 2072701) (lf 12483182650)) (node (lf 56628540137479) (lf 16174948557) (lf 3506491) (lf 16912449650))) (node (node (lf 1171471) (lf 63225878470707) (lf 105180088500219139439820828) (lf 9664610320)) (node (lf 84122774184073) (lf 35738221977629) (lf 129207784521898) (lf 15033720928)) (node (lf 35736342749209) (lf 13490512009) (lf 3326211) (lf 835651)) (node (lf 12416524425) (lf 63228026200147) (lf 3424585) (lf 12416524425)))) (node (node (node (lf 2617368583) (lf 7315267629) (lf 14832803989) (lf 3309929)) (node (lf 114910844559501) (lf 16443154581) (lf 9298167940976408625308) (lf 10469228572)) (node (lf 50029859659795) (lf 139100905906333) (lf 7584194609) (lf 1425510)) (node (lf 123708011454621) (lf 7315497035) (lf 3440927) (lf 15033319520))) (node (node (lf 110511187435657) (lf 96768768688270) (lf 123709622493337) (lf 3424633)) (node (lf 12013707411) (lf 66524816023605) (lf 860261) (lf 286750)) (node (lf 981886983751221386) (lf 106115489988768) (lf 68727597867123) (lf 933942)) (node (lf 10773348927599370633250) (lf 13624729743) (lf 3211569) (lf 16107044966))) (node (node (lf 13624500363) (lf 106114751783057) (lf 53332555817045) (lf 10939924496)) (node (lf 1237015) (lf 103366643826858) (lf 108807456308923179341512744) (lf 16912449566)) (node (lf 8117414155484147122316) (lf 13490512007) (lf 1711436585662906428) (lf 119859653066816)) (node (lf 1384489) (lf 14027399313) (lf 3375425) (lf 1384489))) (node (node (lf 96216999387275) (lf 102816485367955) (lf 123709890977949) (lf 10200793112)) (node (lf 119309428007063) (lf 95509714816837451367415836) (lf 132507057873101) (lf 15704809578)) (node (lf 53330676293663) (lf 15638143177) (lf 3547567) (lf 983107)) (node (lf 1400875) (lf 14698569875) (lf 3211609) (lf 1400875))))) (node (node (node (node (lf 9518817198302440800262) (lf 129205167038635) (lf 6241853525) (lf 3539291)) (node (lf 11745222795) (lf 7852204085) (lf 139103053766813) (lf 105563317338136)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 139104396091597) (lf 1335416)) (node (lf 53328528777233) (lf 58829979607051) (lf 3277077) (lf 14630568026))) (node (node (lf 10134610055) (lf 15906218155) (lf 118761350283414) (lf 3482023)) (node (lf 7674638256168252850316) (lf 1396146674501730326) (lf 1585320401054597152) (lf 105563585773596)) (node (lf 50031738707979) (lf 1581121) (lf 132507057660081) (lf 16912859260)) (node (lf 864779649611399312) (lf 6241755149) (lf 3195173) (lf 15704342629))) (node (node (lf 2885804043) (lf 62126769446957) (lf 1558296054712582170) (lf 3219847)) (node (lf 14161436819) (lf 105565532881064) (lf 1941733) (lf 12885426206)) (node (lf 103914654638235) (lf 11953940565911115726914) (lf 138554908639412) (lf 119859250413626)) (node (lf 1876137) (lf 13557612686) (lf 3408183) (lf 15704408170))) (node (node (lf 95118293049483) (lf 106114751733905) (lf 68725718605901) (lf 9664225296)) (node (lf 10268893331) (lf 35738222026805) (lf 7315742795) (lf 12483584058)) (node (lf 1288047087694561294) (lf 7047159881) (lf 139104597278908) (lf 128655746220096)) (node (lf 11879653543) (lf 123709085556881) (lf 3547567) (lf 11879653543)))) (node (node (node (lf 1204363) (lf 6862972516324592599178) (lf 14564368595) (lf 3408225)) (node (lf 26939175854093) (lf 12148170901) (lf 123709890863261) (lf 15369175064)) (node (lf 7969822190145161560200) (lf 139100906021021) (lf 9298240007367613317292) (lf 12483674170)) (node (lf 53330676293657) (lf 129207314784459) (lf 3522841) (lf 14630715482))) (node (node (lf 13356032135) (lf 12684992653) (lf 66526963769369) (lf 3506547)) (node (lf 1543675923) (lf 66524279136309) (lf 123709823844512) (lf 15369207836)) (node (lf 102814874558603) (lf 1441187618644951072) (lf 132506722107568) (lf 14630469686)) (node (lf 352291) (lf 14832771277) (lf 3326245) (lf 933989))) (node (node (lf 10403029131) (lf 11216124826914660876304) (lf 121510733373595) (lf 3441021)) (node (lf 10182981059645553156114) (lf 1414163272303001642) (lf 7047274535) (lf 827422)) (node (lf 103914386186381) (lf 1745101) (lf 1693419988130267192) (lf 12483084346)) (node (lf 1026919682631073954) (lf 62128917192721) (lf 3359035) (lf 16107110512))) (node (node (lf 112711552966797) (lf 1466419) (lf 68725987057741) (lf 9664512016)) (node (lf 48932092846103) (lf 68723570860085) (lf 129758144512202) (lf 14630469667)) (node (lf 35736342749213) (lf 14027399367) (lf 3187075) (lf 138551351017536)) (node (lf 12416589993) (lf 132505178546321) (lf 3260741) (lf 12416589993)))) (node (node (node (lf 1006706695) (lf 3020251149) (lf 14832836821) (lf 3539297)) (node (lf 97317584773263) (lf 16443187381) (lf 9298167940976811344076) (lf 10201481240)) (node (lf 50029859676187) (lf 139101174472877) (lf 1974385) (lf 15033811040)) (node (lf 123705863938201) (lf 129207314768011) (lf 3522845) (lf 15033221216))) (node (node (lf 92919001325703) (lf 96218744414351) (lf 15101272265) (lf 3252619)) (node (lf 3422773267) (lf 66524279136297) (lf 106993846205060452603936802) (lf 10469916700)) (node (lf 120409073868939) (lf 869298094524989600) (lf 1666395641519685682) (lf 835638)) (node (lf 1400995) (lf 14832738445) (lf 3244331) (lf 16912449637))) (node (node (lf 13624270987) (lf 106114751783081) (lf 120960977551514) (lf 83572547584016)) (node (lf 117108525703317) (lf 103916399648939) (lf 66527500755017) (lf 16107044894)) (node (lf 6936696433977169445004) (lf 1630279) (lf 68727329235005) (lf 12483231802)) (node (lf 10847144904496058220550) (lf 14027432081) (lf 3522875) (lf 16912449656))) (node (node (lf 17043571204107) (lf 63225610002451) (lf 123709890978005) (lf 9664659472)) (node (lf 101715094462613) (lf 68723839311925) (lf 1941613) (lf 835619)) (node (lf 53328528793625) (lf 14564335817) (lf 3350935) (lf 15704342595)) (node (lf 15637881001) (lf 63228026183699) (lf 3162443) (lf 15637881001)))) (node (node (node (lf 2617434119) (lf 4094009357) (lf 16443416725) (lf 3244397)) (node (lf 114910844690577) (lf 9002857885867424759956) (lf 1843297) (lf 10940022812)) (node (lf 32437673615371) (lf 7084401006900703232156) (lf 7584161873) (lf 15704899690)) (node (lf 106113677861009) (lf 6241787981) (lf 3473695) (lf 15033368672))) (node (node (lf 900812294115631238) (lf 96768768655502) (lf 123709622395033) (lf 3449251)) (node (lf 10403111059) (lf 66524816023593) (lf 893029) (lf 1335326)) (node (lf 1286173) (lf 106115221553312) (lf 66528306159701) (lf 983094)) (node (lf 1417379) (lf 13960298694) (lf 3162419) (lf 933990))) (node (node (lf 15944059559947) (lf 132504104607919) (lf 53332555817037) (lf 11678122000)) (node (lf 17044108140563) (lf 103366643826842) (lf 132506789159081) (lf 1425443)) (node (lf 8117414157133615890572) (lf 1630343) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 3288670247) (lf 16175079633) (lf 3408193) (lf 3288670247))) (node (node (lf 9731956875) (lf 98968060313746) (lf 139103053766869) (lf 10939990040)) (node (lf 101715094446217) (lf 106115557187765) (lf 132507057873069) (lf 16107044899)) (node (lf 18143888220177) (lf 14564270217) (lf 3383707) (lf 16912449603)) (node (lf 58827831861259) (lf 119860996235410) (lf 3359067) (lf 58827831861259))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 7852466261) (lf 3244381)) (node (lf 11745222791) (lf 7852236853) (lf 139103322218709) (lf 10201096216)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 139104396091565) (lf 16912449571)) (node (lf 53330676293661) (lf 12175328511995280900106) (lf 3375385) (lf 128657491050586))) (node (node (lf 11208351879) (lf 12685025453) (lf 1777753) (lf 3359091)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 123709890961569) (lf 10469531676)) (node (lf 85232590957988797898440714) (lf 35738222010417) (lf 132506990739664) (lf 12482723894)) (node (lf 1008894837687255184) (lf 14027432139) (lf 3227941) (lf 15705350250))) (node (node (lf 5033287691) (lf 35737416572945) (lf 1558295504352788506) (lf 3375485)) (node (lf 7748434236364146507923) (lf 101716906541208) (lf 2007269) (lf 548894)) (node (lf 121506840682651) (lf 1679561) (lf 134705476960436) (lf 123157785346106)) (node (lf 1482925) (lf 1712209) (lf 3424567) (lf 15704457322))) (node (node (lf 112710479093899) (lf 132504104607913) (lf 68725718605853) (lf 119856431841296)) (node (lf 10268893319) (lf 35738222026797) (lf 7315742763) (lf 12885426211)) (node (lf 1318945) (lf 5973286921) (lf 139104060407996) (lf 131954281152576)) (node (lf 12416524455) (lf 132505178579089) (lf 3178821) (lf 12416524455)))) (node (node (node (lf 1335435) (lf 8633913990596238000266) (lf 14832804051) (lf 3440993)) (node (lf 82209907429036952849072140) (lf 16443154611) (lf 139103322218653) (lf 10201382936)) (node (lf 1269787) (lf 106115557138589) (lf 925803) (lf 12886327360)) (node (lf 53330676293649) (lf 15772377291) (lf 3244315) (lf 138553095848026))) (node (node (lf 22541666230281) (lf 15906349229) (lf 12691900403601361141784) (lf 3539315)) (node (lf 1812111379) (lf 35737953558569) (lf 123709823778976) (lf 10469818396)) (node (lf 120407060603019) (lf 106115557171377) (lf 64329148424243) (lf 15033172022)) (node (lf 417827) (lf 15906513101) (lf 3162407) (lf 1876082))) (node (node (lf 13624254603) (lf 106114751783085) (lf 120410684874907) (lf 3506557)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 6913024039) (lf 1875998)) (node (lf 103914386137229) (lf 1876173) (lf 1693419988130136120) (lf 128655343566906)) (node (lf 1368103) (lf 12396716465226405969936) (lf 3391803) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 32439284441139) (lf 53332555702301) (lf 128652524994576)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 129758144512170) (lf 14631067738)) (node (lf 53328528793629) (lf 14564270279) (lf 3227907) (lf 14630469699)) (node (lf 11879653513) (lf 132506252353681) (lf 3293509) (lf 11879653513)))) (node (node (node (lf 2617319431) (lf 7315234859) (lf 16443449557) (lf 3195235)) (node (lf 114910844559503) (lf 12685058197) (lf 8265136760400524181660) (lf 10201530392)) (node (lf 50031738724379) (lf 139101174472861) (lf 7584194665) (lf 1425509)) (node (lf 106113677893777) (lf 1053962173263995018) (lf 3359007) (lf 128657893703776))) (node (node (lf 110511187370119) (lf 96768768688294) (lf 15101272217) (lf 3375481)) (node (lf 10134659219) (lf 66524279136281) (lf 15302680738) (lf 10469965852)) (node (lf 837755303000948874) (lf 106115490054320) (lf 1666395090623021106) (lf 15704342582)) (node (lf 1466531) (lf 14027415751) (lf 3309867) (lf 16913309820))) (node (node (lf 11476885643) (lf 97318524493969) (lf 120410617757850) (lf 85771570872336)) (node (lf 954862087250813074) (lf 103916399583387) (lf 66527500754985) (lf 933918)) (node (lf 8117288054694580748428) (lf 1646791) (lf 1711436585663037532) (lf 138550948364346)) (node (lf 96218610196615) (lf 15101206729) (lf 3277117) (lf 96218610196615))) (node (node (lf 17043571204103) (lf 92487031301390908245950482) (lf 123709890977997) (lf 138548129792016)) (node (lf 119307280507029) (lf 68723839311917) (lf 110016382146554406048989228) (lf 1335398)) (node (lf 35736342749201) (lf 15638077641) (lf 3449251) (lf 16107044931)) (node (lf 15637749897) (lf 14698586323) (lf 3342667) (lf 15637749897)))) (node (node (node (lf 10134560903) (lf 7315365933) (lf 1777875) (lf 3309933)) (node (lf 6493974569610265067656) (lf 31339772796951) (lf 1585320401323098192) (lf 11678220316)) (node (lf 50029859659787) (lf 9298023808194401697964) (lf 7584161841) (lf 16107552880)) (node (lf 123705863905425) (lf 7315529805) (lf 3490079) (lf 138553498501216))) (node (node (lf 1006739467) (lf 96218677297294) (lf 1794139) (lf 3506553)) (node (lf 12013723795) (lf 66524816023577) (lf 958565) (lf 1425438)) (node (lf 85835946946058649289785356) (lf 614467) (lf 112434528969722038816768052) (lf 16912449590)) (node (lf 1482915) (lf 114362766901390) (lf 3309875) (lf 983142))) (node (node (lf 24740957921293) (lf 132503030849681) (lf 68725987057755) (lf 9664118800)) (node (lf 30238650343447) (lf 103366643761306) (lf 131957033566376) (lf 1425571)) (node (lf 17044242358287) (lf 5973352521) (lf 139104127525053) (lf 12885729344)) (node (lf 7046766631) (lf 15101206673) (lf 3440961) (lf 7046766631))) (node (node (lf 96216999387271) (lf 102266595197074) (lf 121510733455517) (lf 11678187544)) (node (lf 119309428007061) (lf 106115557187757) (lf 139104127639757) (lf 16107462768)) (node (lf 35736342732825) (lf 15638012041) (lf 3244303) (lf 123159932829786)) (node (lf 10994736873683535806474) (lf 1744981) (lf 3391835) (lf 10994736873683535806474))))) (node (node (node (node (lf 1204359) (lf 129205167055019) (lf 6241820693) (lf 3318163)) (node (lf 783705509597364358) (lf 12416622771) (lf 123709890928797) (lf 119856968712216)) (node (lf 7969822186296669536392) (lf 103916399599773) (lf 8855504637150434525356) (lf 16912769148)) (node (lf 35736342700049) (lf 14698520779) (lf 3424537) (lf 131956025983066))) (node (node (lf 13355835527) (lf 11879686285) (lf 66526963769429) (lf 3391859)) (node (lf 7674638256168252833928) (lf 1515577) (lf 123709890896033) (lf 119857237147676)) (node (lf 102814874558611) (lf 1441187618913452064) (lf 132506990739632) (lf 12885426230)) (node (lf 1008911880453062800) (lf 14832738507) (lf 3260709) (lf 16107044965))) (node (node (lf 2885902347) (lf 62126769446953) (lf 121510733439179) (lf 3391869)) (node (lf 1220629) (lf 1531963) (lf 7047274595) (lf 14630469662)) (node (lf 86322065875085) (lf 1745097) (lf 66528305946681) (lf 12483076154)) (node (lf 1876141) (lf 53331750395921) (lf 3506487) (lf 138554169589866))) (node (node (lf 95118293082253) (lf 132504104607889) (lf 68725987057749) (lf 123154966773776)) (node (lf 83573018345606) (lf 35738222026781) (lf 7181262891) (lf 12886237248)) (node (lf 18144022470681) (lf 7047028745) (lf 1139544861982818492) (lf 12885835840)) (node (lf 11342766217) (lf 132506252353737) (lf 3195205) (lf 11342766217)))) (node (node (node (lf 1335443) (lf 3288703019) (lf 16443416787) (lf 3490145)) (node (lf 82209907429036952849072136) (lf 12685090997) (lf 139103053717661) (lf 128653061865496)) (node (lf 17044376608779) (lf 139101174472885) (lf 925799) (lf 1425475)) (node (lf 88521223381137) (lf 14698504331) (lf 3391773) (lf 15033213024))) (node (node (lf 40134926016521) (lf 15906218125) (lf 15101272277) (lf 3309941)) (node (lf 3422724115) (lf 35737953558553) (lf 123709555343520) (lf 128653330300956)) (node (lf 120409073885339) (lf 106115557105825) (lf 1666395641519816786) (lf 827446)) (node (lf 811043) (lf 14027432077) (lf 3211559) (lf 983141))) (node (node (lf 10403045515) (lf 97318524526737) (lf 120960977617098) (lf 3539325)) (node (lf 117108257235091) (lf 1414163272302936090) (lf 1908841) (lf 835614)) (node (lf 121506572181645) (lf 1876181) (lf 1693419987324829752) (lf 131953878499386)) (node (lf 56628540153895) (lf 15101206733) (lf 3440955) (lf 983154))) (node (node (lf 918828892453707914) (lf 63225610018867) (lf 68725987057693) (lf 131951059927056)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 129758144315562) (lf 15033172003)) (node (lf 18144022437905) (lf 15638012103) (lf 3293443) (lf 15033172035)) (node (lf 15637815465) (lf 1728595) (lf 3342661) (lf 15637815465)))) (node (node (node (lf 1543626759) (lf 4094042157) (lf 16443482325) (lf 3211625)) (node (lf 97316510998665) (lf 16443220149) (lf 9298154428528259072156) (lf 138548666662936)) (node (lf 32437673615379) (lf 139100905971869) (lf 7584194641) (lf 1876142)) (node (lf 123705863938193) (lf 5436448843) (lf 3408159) (lf 131956428636256))) (node (node (lf 92919001391241) (lf 792729753094504590) (lf 14564270233) (lf 3408249)) (node (lf 10403094675) (lf 35737953542169) (lf 827491) (lf 138548935098396)) (node (lf 981870491076804746) (lf 106115490054304) (lf 2007157) (lf 16107044918)) (node (lf 1859747) (lf 14027415695) (lf 3326251) (lf 15704342630))) (node (node (lf 13624369291) (lf 132503030849705) (lf 1810525) (lf 9663922192)) (node (lf 954862087519248530) (lf 102816351084699) (lf 66527500509225) (lf 983070)) (node (lf 8117414157133615939732) (lf 13490512007) (lf 1711436585663037500) (lf 12885450816)) (node (lf 92370185240710) (lf 16174948553) (lf 3350935) (lf 92370185240710))) (node (node (lf 1215980696489771014) (lf 92487031319405306755432466) (lf 139103322218715) (lf 85772107743256)) (node (lf 101715094462601) (lf 68723839311901) (lf 139104396091627) (lf 15704342563)) (node (lf 53328528793617) (lf 14027399305) (lf 3514795) (lf 933955)) (node (lf 8560118009301034123400) (lf 14295916691) (lf 3211601) (lf 8560118009301034123400)))) (node (node (node (lf 11208302727) (lf 11879686315) (lf 1777863) (lf 3342701)) (node (lf 7674566190327676371080) (lf 1396146674501828646) (lf 1585320401323098144) (lf 10469425180)) (node (lf 50031738740763) (lf 9298010295745849426076) (lf 7583965233) (lf 1425522)) (node (lf 123708011454617) (lf 5436448781) (lf 3522847) (lf 835685))) (node (node (lf 2885787659) (lf 1450033) (lf 1558296054712647754) (lf 3539321)) (node (lf 12013756563) (lf 106115288703129) (lf 1876195) (lf 442398)) (node (lf 85837127663781805736280084) (lf 680003) (lf 139104664330421) (lf 105565599039546)) (node (lf 1417385) (lf 13960298638) (lf 3326259) (lf 16912449638))) (node (node (lf 42333143965709) (lf 106114751766673) (lf 53332555816989) (lf 102264245534736)) (node (lf 30238650327059) (lf 102816283967642) (lf 128108407095464) (lf 1335350)) (node (lf 1288047087694594070) (lf 7047094345) (lf 139104597410012) (lf 15369502784)) (node (lf 3825606697) (lf 16174948497) (lf 3506497) (lf 3825606697))) (node (node (lf 9731956871) (lf 1482805) (lf 139103053766861) (lf 10200989720)) (node (lf 119309428007049) (lf 106115557187741) (lf 139104127639725) (lf 933923)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 3457297) (lf 14630559834)) (node (lf 102816082665643) (lf 5973385299) (lf 3440987) (lf 102816082665643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xefa3eac37306a1 0x1c723ebc3c306d6 0x16523ecc7190a1e 0x1f6e2ec85958ca2) (w 0x10ac34647dd82be 0x1f8608f815e8fbf 0xefa3f1c051010d 0x17823f2c08107a6)) (q (w 0x1f7c3c945e18af2 0x15dc2ef47df8f7a 0x18e23f3c59d0656 0x1fae2ee87e98c76) (w 0x1d123f6c32b0a96 0x10dc1a847ef823e 0x18e431d860c8fe3 0x15343fac4a30fe7))) (q (q (w 0x1e0c08f874a8fef 0x1fee2ca86088ff3 0x172a3fec6510c69 0xf2c33545cb8ca2) (w 0x181c2d447ff8f72 0x20061a181b90bda 0x113a3fec7fd0b81 0xe943ea4803871a)) (q (w 0xf641a848058782 0x15e42cf43d387a6 0x167e103823c87b3 0x201e3c3845f0d61) (w 0x1b02404c2e70d61 0x128a405c6bd040e 0x1ee2406c3cb0312 0x582407c50d0a22)))) (q (q (q (w 0x20141e14811823e 0x5e40ba8666900b 0x16ee32085ba9027 0x137a40ac2b1053d) (w 0xf441a8481786de 0x3740b1481986d6 0x88c2b0481b82e6 0x172c2ec481d8442)) (q (w 0x208627b8524903f 0x17a2411c3db0a49 0x11c41a186050c66 0x209e27b84ea904b) (w 0x20a619487db02c5 0x182a415c2bf0395 0x12ba416c6470c92 0x1844307482f87b6))) (q (q (w 0x1284419c5df1063 0x20de1f384ae906b 0x12822e2c5750b89 0x19242ed48398ff6) (w 0x4b4008483b8c8e 0x19442fd483d8252 0x174241fc6090bf7 0x19242e648418aee)) (q (w 0x1802421c5970b9b 0x20f43a148419082 0x1bb4008483d8dc6 0x20f409781270256) (w 0x20f638380108ddb 0x42373c6e70021 0x1b8c00846f18de2 0x21161ea83508dc7))))) (q (q (q (q (w 0x12ac2578489090a 0x211623a8844908f 0xd4424483cf0959 0x2126423843b0872) (w 0x212e244848506a1 0x20aa426c2290671 0xe1c229482b8582 0x10c43f8484f88fe)) (q (w 0x20ce41983288fe3 0x1702428c3cf06a1 0x1fac2a645c18ca2 0x21562e085d890a7) (w 0x167415185770b8d 0x130c262855e90af 0x216e2e2859890b3 0xce236fc6df0021))) (q (q (w 0x11fc1a8485d849a 0x191e324864690bf 0x1e6a2bbc5770b39 0x1676396875b0562) (w 0xb62430c5e50685 0x1582431c1b3036a 0x20ac432c4c3098a 0x1c1c0e5482b90c6)) (q (w 0x15cc2d547078f6a 0x81c11a45738372 0x1ed610384ee8b57 0x170a431c25b0669) (w 0x19242fe48678b9a 0x10640a880d690d3 0x14c043486b852a 0x21aa436c3c10776)))) (q (q (q (w 0xe3c22740b5816a 0x1b4c28686d090d7 0xba417386b690df 0x1acc173875090e3) (w 0x1a7417b872290e7 0x1abc17b87c690eb 0x21e63f3816290ef 0x1df236ec6dd0021)) (q (w 0x14aa43dc6a90226 0xdd426f48199032 0x1f0243ec5290a4e 0x1ab243fc5110a1e) (w 0x22063a586cf0222 0x220e1b983790a55 0x1c7638e850d0e35 0x1aa43ce84650ef9))) (q (q (w 0x130c1d6850a910b 0x6fc0e282c4910f 0x18a631d86289113 0xe941ca488b8b9e) (w 0x18921d2c3c10786 0xeb428446518ca2 0x70c0f9852b0a4e 0x6fc0e282c2911b)) (q (w 0x156441d8326911f 0xee43f884229123 0xfe40718455070e 0x22561ad83c29127) (w 0xc7a1bfc1f306fd 0x15d43254897851e 0x14222bac6390ab2 0x191c31b46398986)))))) (q (q (q (q (q (w 0x15a244cc54b0aaa 0xc2d0889b8c82 0x14ec2a6489d8372 0x227e215854c8a77) (w 0x1b5a450c3b70a55 0x192431348a38a72 0x15ec31285308c4f 0x18961bd803a8af7)) (q (w 0xa451c8a30db1 0x14ca2b5c56b0ad2 0x87c10648a58a72 0x1262453c23d0476) (w 0x6cc11e4499881a 0x1a52453c8a70362 0xb3a454c2af0562 0xc7c19a48ab903e))) (q (q (w 0x22b60df81c104ca 0x22be38482b10e19 0x142c458c3d706a1 0x10841fa83b10776) (w 0x174a459c45508a6 0x14e42ac45798af2 0x227e15a889e8ba7 0x22d60db84bf0969)) (q (w 0x155245bc5cb0c89 0x15c27848b988de 0xe341e148bb80aa 0x13ac11188b2917b) (w 0x22ce45a838d09e2 0x22fe028805309e1 0x13b2460c2b10655 0x7e411e48c389ee)))) (q (q (q (w 0xac11d48c5839a 0x159420b8494918f 0x232e10382389193 0x157a464c8c90ac1) (w 0xac436148cd89ee 0x14d61388534919f 0x113c42fc47b10bd 0x4c41fc845491a3)) (q (w 0x1fc4071842291a7 0x235e098845091ab 0xf0c227835510bd 0x884112823891b3) (w 0x78e0f1823891b7 0x27246ec2710599 0xf5c1e048df84c6 0x238e279852491c3))) (q (q (w 0x1592472c23f0a55 0x19042f948e7882e 0x2116239884491d3 0x158a475c3db0951) (w 0xdbc0fb48ed8602 0xad43b441f786e2 0x23c623a835091df 0xd42479c2ef0d45)) (q (w 0x11d422748f58826 0x23e61aa83ba91ef 0x149429481ef09bd 0x23f620a835091f7) (w 0x23fe217843306a1 0x23c2480c3db0a51 0xf5442848f188e6 0x221c116884c90a3))))) (q (q (q (q (w 0x19ee33d8010909b 0x240e19d828f0671 0xd0c001889b0bc9 0x18c18881529137) (w 0xcdc0f582c480c7 0xf9c1a849058672 0x12bc1d584aa87cf 0x12b41b984aa920f)) (q (w 0x242e20a855e9213 0xeea419c833093d 0x11dc2b1490d871a 0x24463248596921f) (w 0x58a489c84302c1 0xc9a48ac2a110b6 0x214c193491785ee 0x14261d8850890a7))) (q (q (w 0xcda48cc2650a4d 0x24442fe491b8322 0x1d428683cc8bfb 0x17cc2fb8003070a) (w 0x179c32086430ad2 0xe5c02283430bca 0x10ec21c8350879b 0x8fc267852a8ad3)) (q (w 0xcac2f9c54f0bcb 0xf841f345f7857a 0x1494114850887c3 0xa5c16c43e78a56) (w 0x1fec2514911851a 0x4440af47fb82c2 0x10ac3fa854e923b 0x5a433b44d189a2)))) (q (q (q (w 0x117422147f58ca6 0x78e0f1823c923f 0x248602b804f077d 0x248e220883f093d) (w 0x180429786110c55 0x7c60f8803a924b 0xe142b885d70be9 0x13f427549278006)) (q (w 0xa82495c3891253 0x1af242dc15f10b6 0x98c19d492d82e6 0x1c8c185869c925f) (w 0x246a498c45d08be 0x17bc1a1493385fe 0x24d618a891a8bdf 0x24de2a584cb0545))) (q (q (w 0x212249cc83b0ab5 0x20b42aa493b833e 0x24fe0ce84ae927b 0x245a4a0c3db0fb1) (w 0x1f6248bc6130bc2 0x178c2e4494389ee 0xefc01383ba8b93 0x251617782cc804f)) (q (w 0x99429581f30675 0x25260bc86bc928f 0xcda4a5c3db004d 0x19342ad494d833e) (w 0x12a2307c60f0c22 0x20fc250494f884a 0xec41d684a8907f 0x17a62f4834292a3))))))) (q (q (q (q (q (q (w 0x22bc15a819f0cf9 0x43422149538e12 0x23de1c588f692ab 0xd0a4abc11f0885) (w 0x184430045ed8bda 0x245e48b849e8c03 0x1c8a4acc7eb064d 0xb8419a495b8abe)) (q (w 0x257e17f82da92bb 0x8fc4b0c4cf0a4d 0x22bc0c6832b0a9e 0xf1425149638e1a) (w 0x259e45b855892cb 0x15024b4c953064d 0x13142a24541898a 0x9ee0da827a8a8b))) (q (q (w 0x832105c1b30415 0x6c40eb420d8366 0x9f60da827c83af 0x150a40bc4c1102d) (w 0x130c2834543898a 0x137626084dc8a0f 0x137a285c4c30a15 0x6dc25a44df8982)) (q (w 0x7f60d581fc896b 0xe1226cc4b909b1 0x12f429e4385867a 0x9de0d682768a7b) (w 0x13d213ac1ad04e9 0x6a40e944f58976 0x6be0d784b28353 0xa0e9c33d124d)))) (q (q (q (w 0x15c400144b38ade 0xe2b680028adf 0x6e22b6c5a10371 0x16940dc45718b46) (w 0x168e2d381b88b43 0xd0a0dcc5a90371 0x17ac1a145a58bce 0xda62f883688687)) (q (w 0x161a2c7c6490b1d 0x18ec1b445878c76 0x15fe311857e86d3 0x16422c4c6110b11) (w 0x178c2c545918c22 0x164e2f185928b17 0x18522d3c6410b59 0x190c2b845a98c86))) (q (q (w 0x169632185a48ae3 0x1682001c6330005 0x18cc2f445a18c66 0x168e31085a28b5b) (w 0x12ca1a1c6210685 0x181c2f644b38c0e 0x16de2eb85b68bc7 0x15ba2dfc5d70b7d)) (q (w 0x6c4008456f8bae 0x6f60de80108363 0x420dbc1b70021 0x6d400841b38366) (w 0x6ee0dd8010836b 0x422ebc6e90021 0x1bd400845e78d76 0x17ae38080108bd3))))) (q (q (q (q (w 0x422f6c6fd0021 0x1c0c00845f18d36 0x184637c80108c0f 0x72a008c6590021) (w 0x340e540098012 0x3e00781ca801b 0x6be25b8341035d 0x20aa0e5c1e9102d)) (q (w 0x144438d44b78602 0x6fc26f852a8c2b 0x23ec310c6390452 0x18ce08a89448c47) (w 0x18ee00680090369 0x14a2320c2e7064d 0x140c47d46438762 0x134c26a88008c93))) (q (q (w 0x1a6e2fe81608cb3 0x1c622dec4b30b79 0x14c1ca46bb8a22 0x18e2374c3c10776) (w 0x1bd6292852b0452 0xce237cc2f50ae5 0x65c25646fd8622 0x153a380c48b07c6)) (q (w 0x133c381c32b0fd6 0x20ae2948525047e 0x3400780090db9 0xb0415f8261124f) (w 0x251638b83370672 0x15524aec2a712b9 0x37449b496b89e6 0x1af433e870912a6)))) (q (q (q (w 0x21d44b44953833e 0x17243f489530e1a 0x1554327864b0bc2 0x12bc0b288fb09e6) (w 0x14e4243841308ae 0xd4424287230e3e 0x25043ec87190e2e 0x14b422048758e42)) (q (w 0x216a4a0c5590c66 0xc2c2b1495384e2 0x25b6111850a92d3 0x6c24b7c4eb09e2) (w 0x15d42a64971804a 0x14e423282f70aeb 0x21d643a88ea92e7 0x25d627a85e30c39))) (q (q (w 0x10bc43a4977843a 0x21d638b83510fb2 0x113449080270db9 0x235407286dc889b) (w 0x25e61cc81d29243 0x25ee13082fd0671 0x25ba4bec10d08a5 0x4544a0496f871a)) (q (w 0x1194220494188ca 0x14e44ad497f8226 0xa5c2b2495b8a6e 0xa5e14b85449303) (w 0x10fa4c1c6290bfd 0xa5c2b24925924a 0x1c5c49342978abe 0x115c49885648abf)))))) (q (q (q (q (q (w 0x123c2488350924f 0xcec160855e891f 0x104c4854491861e 0x25244a2870c9217) (w 0x156410e84f49263 0x186c27a49858aaa 0x155426788e28c37 0x1a6c22148e38a92)) (q (w 0x99c19c469b8226 0x1c3432d869d062a 0x5940c5818902fe 0xdbc1b58524930f) (w 0x14a41ba85269313 0x262e133852a86eb 0x196c13384911289 0x5940c281830e1a))) (q (q (w 0xce2248c9870cfa 0xc342af4987832a 0x13e41c584ea931b 0x2646186800c931f) (w 0x264e0ca82670675 0x994130898d1289 0xa9c45781910676 0x178c30e8984928b)) (q (w 0x12840b289308c3b 0xb54110820a930b 0x108a4c6c4510aca 0x263442f89891242) (w 0x111c14b49218e2e 0xe2c1c9892107ea 0x13dc45a84eb09da 0x22bc24888529243)))) (q (q (q (w 0xc2c180869d0e1a 0x15944ad82e10612 0x263618082dc8923 0xb7c16e828904f5) (w 0xdcc1bc8820932b 0x266609582dc932f 0x266e07280e30db9 0x42a4cec3e10959)) (q (w 0x2d619b8109016a 0x267e4ce842f0955 0x238e32387e911c5 0x12824d0c503052d) (w 0x11f41a849a388de 0xec44b6447d8902 0x7f24b6c4eb09e2 0x12824d2c5a10b66))) (q (q (w 0x11bc177860f8c1e 0x26a61338528934f 0x82a4d5c4f909d5 0x13ac278850100aa) (w 0x104c1d587d48a03 0x26b627c85248fab 0xca24d7c2e9064d 0xe2c49449b185d2)) (q (w 0x24a618285628717 0x9ea2d7c5af0351 0x26ce16c82dd017e 0xc6627f83190ac9) (w 0x21d24dac4cf1041 0x13aa4dbc3470696 0xf8441049b9916a 0x117c18c869c9377))))) (q (q (q (q (w 0xb942b649bd88ae 0x26b61f089ac937f 0xd424e0c0dd02bd 0x115c4be49c38756) (w 0x2716033809c92fb 0x15824e3c30b0929 0xbf419a49c98a0a 0x22d44d587d89397)) (q (w 0xbbc4a049cd8712 0x102e20588029283 0x16e24e7c2230415 0x1b72125c24b0ae2) (w 0xe122dcc07f00f6 0x200a474c86111d2 0x114a207c417081e 0x60c32d49d188fa))) (q (q (w 0x13f414b49d38d3a 0x238c30644fd86a2 0x275624f88e38c16 0xe442788051077d) (w 0x102e209840a93af 0x14762a7851d0655 0x18343f488af0a99 0xe244d549d9893e)) (q (w 0x82c46986dc9357 0x13c411189d7004e 0x1132469c38d09d6 0xe3440184530182) (w 0x1fce3f9849e889b 0x276e189830f0abd 0x251447d83470929 0x1c8c33e84f7119a)))) (q (q (q (w 0x153c29b8539056a 0x1c2439087170a92 0x1c8c29c88e293bb 0x1fa44ee84cf1042) (w 0x274a471c7210c1a 0x153426789451316 0x156432587e913ba 0xb844ed87230a72)) (q (w 0x19f43868931128e 0x127c0b2892d1292 0x1c8438988d311c6 0x238e38b84b51356) (w 0xb841cc895505b5 0x24b62ac85550c3a 0xc0424884170ac1 0x1c2c496872309ee))) (q (q (w 0x134c298826b04e2 0x1c544ec8549098e 0x144c27087090e1e 0xc04105449187fa) (w 0x258c2b0881d0722 0x1c8c27b84ed09d6 0x1c8a269c5370a72 0xe3449084eb12d6)) (q (w 0x1a740c184910e22 0x153433e89450fe2 0x191c3f484d3113e 0x18342f085fb0ca2) (w 0xd4430986090c16 0xf7c1eb849d0cb6 0x1c6438488e3078a 0x1c7c39087d91356)))))))) (q (q (q (q (q (q (q (w 0x124638b84b50e26 0x90e12182470ae5 0x1874170839d1309 0x182432285590aaa) (w 0x91e289870f0e2a 0x12761aa83b511f5 0x266c21f83ef0846 0x13ac1c683910e22)) (q (w 0x155430e84f30732 0x138438787150e2e 0x134e39085390a26 0x247c0b083f30799) (w 0x12841e6c11312fe 0x251434e86bd02da 0x187636d870f0e2a 0x49c35e83cd0d39))) (q (q (w 0x275c36e80cf018a 0x1c3c38a84a1078a 0xf7c32d43cd8db6 0x1a742af8183128e) (w 0x1c3417f82fb05fa 0xf340b289491262 0x1c2c1aa835b06a2 0xfbc13582710846)) (q (w 0x131c06c852f0a62 0x1c2430e854b126e 0x1c5c25a89ab0e32 0x19442fd85c10b2a) (w 0xf362708539048e 0x13ec10582d51309 0x13ac27883c51176 0x1c441c688d31166)))) (q (q (q (w 0x192c41887e9079a 0x91c2fd84d30c9a 0x12d439087230a72 0x2322123c4e10e2e) (w 0x1c2c45789450602 0x14cc26382710a96 0x18a438c8709124a 0x1c4421f85ff0fd2)) (q (w 0x10344e3820a879b 0x14dc4ad8561103a 0x127421183ef079a 0x13ac1c083911336) (w 0x91c27b892109da 0x19f42138429084a 0x12443ec89ab0856 0x12d4389871f0e42))) (q (q (w 0xc0416c42478e2e 0x1c641238614879b 0x217c20788cc848f 0x12760ca83368923) (w 0x12d62f1862f0a79 0x12d21d3c3a711e9 0x156c2aa8285080a 0x10161d48524850b)) (q (w 0x22c225ac3890775 0xf5c47c44d387a2 0x265c48583508abf 0xea431045ff89ee) (w 0x101620286f48c3b 0x25ba30ec61d11f5 0x114c09788b50a02 0x1a7422b871d071a))))) (q (q (q (q (w 0x1c8c22e871108de 0xd42280c713048e 0x200c1e883d707ea 0x1c4422b8717089a) (w 0x1886389824708ba 0x1884314c6bb0e35 0x82a280c7230a02 0x82e27584ed0722)) (q (w 0x185427b89bd124e 0x1c4438c88b50fb2 0x91e12385010e26 0x13aa310c34b1341) (w 0x1404123838d1286 0xeb41a84247916a 0x1c6412386148a03 0x12bc38088fe848f))) (q (q (w 0x65c38b89b710a2 0x14e4429462f848e 0x23fc4e686288cb7 0x12a433ec717048e) (w 0x1c5c12389b710a2 0x1aee18681528d3b 0x122c36dc8ff095d 0x91c4db88510d3a)) (q (w 0xd541e046dd8e2e 0x1c5c4db88510e17 0x108a386c24710ea 0x21b4003802307f6) (w 0x26dc428871186aa 0x12943868717048e 0x122c23c88750dba 0x129631782470d3a)))) (q (q (q (w 0x25441a288fb0fb1 0x19f425484a5092e 0x91c38b89b710a2 0x18be42082ce894b) (w 0x1c6445a898f0c29 0x1c5c12388ff0fb2 0x24c3f14615894a 0xdbc45a852b09e2)) (q (w 0xe3401383bb077e 0x18a438b89b710a2 0x12a423a88750fb2 0x21442528615095e) (w 0x129638b8247136e 0x10cc27ec84b09f9 0x91c2528717136e 0x212c31046158e3a))) (q (q (w 0x91c252871710ea 0xdb44cb86e88cfb 0x214430a867d068a 0x129438b8247136e) (w 0xf0404987108c2b 0x26ec27b836f0a52 0x1854254884b095e 0x1c5c25289b710a2)) (q (w 0x24e31487d9048e 0x24c23b844d0c51 0x1c5c4db8851094a 0x37448a4093848e) (w 0xd441d88524848f 0x129608a8440889b 0x13ba30ac16b0d7d 0x11bc48b46298412)))))) (q (q (q (q (q (w 0x1a7615e873a8cfb 0x26c236ec20705bd 0x26c2386c45d106a 0xbcc19347119272) (w 0xa0c2ac42b98572 0x26c2141c2f3064e 0x12ca389c2e91156 0xd4208cc119023a)) (q (w 0x12a438ac48b090e 0xb8c15b83268e2f 0x1c661c487e4856f 0x1c6e16e828905bd) (w 0x1c8639a85110e65 0x1b7a391c5230781 0x1f8e398800f001a 0x1cda297c5390a5d))) (q (q (w 0xe3439a850d0dea 0x154422e872b0776 0xdcc1b68379068a 0xde441087208fcb) (w 0x143c399481d86e6 0x1cf440e88358e6e 0x255c39247e58fca 0x1a7c18182dc903b)) (q (w 0x43408987250fc6 0x2044114823104ae 0xf64295852502c2 0x1cac0bb849f0c26) (w 0x2041c686bf0cba 0x20141dd8071010a 0xde41a384250e62 0x1cdc3f2837306da)))) (q (q (q (w 0x1c2428887350a1e 0x10cc39647e58e66 0xea41de47e58fca 0x14e422e89d49083) (w 0x1f8e00487e290db 0x1c9a43ac1730d7d 0x6240c5865d1316 0x152426787f10cfe)) (q (w 0x21b42aa864b0fd2 0x14e4212873108ba 0x21b447f872c90db 0x13cc27c84f70e7a) (w 0x23ec39c87210e62 0x21b63f287310e76 0x1c84436890d0e55 0xc5c0f187e290db))) (q (q (w 0x242c2b1831909d2 0x117422f873d0d3e 0x1cac20a84130e62 0x21b441a43198816) (w 0x22ae03e823a90db 0xb72457c25d0471 0x1c9408688b1840e 0x159c39e870d123e)) (q (w 0x17842fd832905c2 0x63425186130c12 0x8fc12d85230e4e 0x10bc42848bb878a) (w 0x234e398886d1193 0x81c471c8b509e1 0x1c41db88110e4a 0x232c40e48f98e12))))) (q (q (q (q (w 0xf0c1c088bb0632 0x18241ec85fb11f2 0x19740bb84a30c26 0x143c39b870907be) (w 0x1f541e284250e66 0x1cb435f873110da 0x20d218cc41511a6 0x1f94398835107a2)) (q (w 0x1c2218cc31910da 0x13c06086df010a 0xe344018453100a 0x1cc443687d50816) (w 0x1f9418c872a8fcb 0x1f9612882388633 0x1afa18cc3190e41 0x75c11e480582ee))) (q (q (w 0x107c18c481d83c6 0x21b6015823c8633 0x113a45dc4e50aad 0x8d2469c4530182) (w 0x1cc43f148f9841a 0x242e1ee84ac8fc7 0xcea48ac1790d7d 0x248613189178582)) (q (w 0xcda492c16d0d7d 0x1bf2493c30d057e 0x96438446fd84be 0x24c63808568925b) (w 0x24de185812702ad 0x8ea49cc42b0e75 0xc343f149438102 0x7a40eb49458622)))) (q (q (q (w 0xb7405f82d8928f 0xafc16087e29293 0x256e089816092ab 0xf024b1c1830d31) (w 0x114203fc35b00fe 0x94443e496b90be 0x2f40da497f837e 0x114c20689c2930b)) (q (w 0x6c411e498b88aa 0x16440e49978366 0x604194499b877e 0x273c27549a185ce) (w 0xdac4c549b789e2 0x13c21b5c3c3077e 0x222c29949bb871a 0x222e138829e8a67))) (q (q (w 0xf021abc35711c1 0x23861eb86f506de 0x15d629c842b0ae9 0x12bc4dec48710a1) (w 0x16c02e889c9387 0x13b41d484f080b7 0x271e103809280bb 0x1d6c36181770cc1)) (q (w 0x273e237849e939b 0x16d24e9c4fb09d9 0x9643b345b58966 0x242f549d58ce2) (w 0x224ebc7ad001a 0x3a4ecc253049a 0x6cc11a49db8d9a 0x240d8800d0012))))))) (q (q (q (q (q (q (w 0x242f349dd801a 0x276e4ed86cd001a 0x8e411a804f12e1 0x7fc4a481ff12e3) (w 0x6ca4efc1ff05ba 0x25244b849e1840a 0x277600789dc93c7 0xfea4f1c9e305b9)) (q (w 0x1b9a224c449081a 0x1d7c004800d001e 0x14ac1d6863893cb 0x1fcc2a649e78a4e) (w 0x27a606184548fe7 0x8d24f5c28f05b1 0x26ca4f6c1eb03ca 0x239c2a243098612))) (q (q (w 0xd601a810291cf 0x13b24f7c50512fd 0xb7227fc20109fe 0x27aa4f8c1ff11b6) (w 0x239c2a149eb850e 0x117422f86b68a87 0x6241e584d091cf 0x1d1422f86a089a3)) (q (w 0x27d627b852693e7 0x122c25683af02b5 0x1a9c237878c93ef 0x241c24b48e791ce) (w 0xebc03749078956 0x141a4fcc09d014a 0x158c2b082070762 0xb62283c29313d6)))) (q (q (q (w 0x81c278428b8516 0xbec4f689dc93f7 0xd1c24b49fd85fa 0x239c44249ff868a) (w 0x239e4ff8908910b 0x280611a820713cd 0x141e17d8507066d 0x276c455c1d51155)) (q (w 0x280e0ff82050366 0x8d403e80790361 0xd42501ca030472 0x276a502c3e307d2) (w 0x1252503c25704a2 0x123c1d5884b10be 0x8044e94417882e 0xe4c0968452892b))) (q (q (w 0x8ec028820c9413 0x7ac0f281bf13da 0x283601c81029417 0x2332507c3010669) (w 0x15924c0c4f71302 0x8e220bc561082e 0x14443674a1180e2 0x285650386bc9427)) (q (w 0x15821f0c3e10951 0xfac1a84a1789ee 0xeb61d684ea87d7 0xefa50cc45d0d8d) (w 0x2041df4a1b871a 0x10ac33c4a1d87ba 0x1460288234943f 0x2886188830d13b5))))) (q (q (q (q (w 0x8ea4cdc0831335 0x15a441b405180a2 0x9844ed4837868a 0x7a411d426184ca) (w 0xd144704a2383de 0xd141ca87d691c3 0x289e0b389c0944b 0x1b222fac5b70be9)) (q (w 0x204e4098657031a 0x1f8a514c2071221 0x12b2515c25f04c6 0x14dc14d48c99192) (w 0xb342ac80c704d6 0x163c2e68647027e 0x14fc1a84a2d85de 0x11260608448945f))) (q (q (w 0x16e2284c4c30a11 0x204c4e645b98102 0x249e0c889269027 0x75a4e6c19b1241) (w 0x3c31d4a318056 0x27be0e389ee8c77 0x266a474c33d11d1 0x714283499b800a)) (q (w 0x12e625c86588a0f 0x1da32cc1c712fd 0x1ada03bc0030afa 0x22422bec79d02da) (w 0xe341b5497f85ee 0x28d644483349467 0x16451bc2230419 0x14451b4a3989d2)))) (q (q (q (w 0xd1431c4a37846a 0x130426185269477 0x28ee51d84de947b 0x142a51fc2ef0ba5) (w 0x265a285c4ed00ba 0x27640068997801e 0x181a520c24d04a6 0x1ec4004800d001e)) (q (w 0x291610389e29487 0x218a523c0bb026d 0xbec4ee4a4985c2 0xedc2754a4b85fa) (w 0x2ec16d4a4d8a52 0x14142a189c8949f 0x150e10384ec8a0b 0x24006800f036d))) (q (q (w 0x9344e549c9897e 0x1f3429c87c89397 0x1ad4232878a94a3 0x1acc232878894a7) (w 0x168e2d185d494ab 0x175604288c70785 0x4da463c5390e75 0x295e4a482dd00ae)) (q (w 0x27a609889e905b5 0x128252cc12f08a5 0x98c4ed4a5b8796 0xcdc19d82fd05f6) (w 0x297e45a84ec94bb 0x5940c18a5d0cad 0x8f20c1c1850d86 0x112c52b4a5d80fa)))))) (q (q (q (q (q (w 0x281e50382348897 0x2986285822909d9 0x174a51dca3b13cd 0x298e24f882d905a) (w 0x19e2532c3db0a55 0x1a640bf81830582 0xbf417d89db05fe 0x299e28786ce8307)) (q (w 0x81c5034a698da6 0x1b3c28886bd0da2 0xf1430746bd83d2 0x1af4293852b09e6) (w 0xb840c18a6904ca 0x11bc17e82fb13b6 0x1a6418086d90d92 0x4c44b8418385fe))) (q (q (w 0x12ac0f680b48d7b 0xcea05ac19f0676 0xa82503c2c1033e 0x3c33d4a6b84e2) (w 0x1a2c004868b001a 0xfbc29982d08cf7 0x113e229844f021a 0x18420f0c1e11001)) (q (w 0x1e94007800d0012 0x20060ff89488a67 0x29b600780090365 0x2044537c1110d4d) (w 0x218c0494a7182c2 0x29be08f8a6e94e7 0x8d253ac5110e95 0x1bc253bc1cd03f2)))) (q (q (q (w 0x29e6006800f0012 0x56c0ab804b00d9 0x94106823894f7 0x47c34c4a7d800a) (w 0x44c3504a7f822a 0x5bc0b986669503 0x2a1600680109507 0x17a253cc79114f1)) (q (w 0x1e84006800f0012 0x275e00789d6950f 0x289a544c3df0a55 0x5c41934a8b8222) (w 0x3940d94a8d855e 0x16fc3184a8f81c6 0x9d614082750a7a 0xce229ec2590671))) (q (q (w 0x13dc4d445bf84be 0x18be31784428c63 0x8ea4d4c1e30125 0x119c2f14a9183aa) (w 0x1be617986f89527 0x17ba54ac22d13c5 0x13c254bc46b08ce 0x11ac54943938726)) (q (w 0x2a6613c82da9527 0x255a00dc01b0351 0x20c11c41a98702 0x2a761c688d29537) (w 0x15aa013c38d004d 0xe344a54a9f8236 0x16862d0861a9297 0x186e27c838909dd))))) (q (q (q (q (w 0x12ba550c36f1219 0x24c64988aa387ba 0x2244212845711d5 0x2a9e0f28942954b) (w 0x15aa554c1cd1029 0xf3c2b44aab81c2 0x5c1ae889a879f 0xe7c01e84090156)) (q (w 0x57c24f84a10ab2 0x19140a0813f02c2 0x172c2c885771062 0x44423782cd0ba2) (w 0x9644c3403d85de 0xa2414388628157 0x89e1138152850f 0xf021cfc5690955))) (q (q (w 0x7c31249879462 0xa3c14a81050202 0x28c61ba885e852b 0x12a2556c025128d) (w 0x117c2524aaf90a2 0x28465088810894b 0x158a558ca770595 0x2332146c289051a)) (q (w 0x10e450248cd8a6e 0x2532559c4ab095a 0x27d4505494d857e 0xec41a84ab583e6) (w 0x2a7a1d8c5291106 0x37c5554a9f822e 0x2ade27b85289557 0xec255cc1a11215)))) (q (q (q (w 0x1541b543b18826 0x10b245fc4f1117e 0x255a216c5a50bf2 0x8a427745a58bf6) (w 0xf941f544ef843e 0xfae147856087cb 0xfaa2fcc2571569 0x14447c43eb8526)) (q (w 0x23e627b890080a3 0x1eda480c19d1565 0x2ace407887f90fe 0x9da55ac2b1064d) (w 0x11743c545bd8b7a 0x7fc4f34abb8fa6 0x17a42888610957b 0x26661028998957f))) (q (q (w 0x127a414c0711051 0x163409245538aa6 0x143c35841258006 0x14443e2458d8d5a) (w 0x2b0e0ff80929583 0x24a562c0850475 0x8fc03881cd0476 0x6b405985bc958f)) (q (w 0x6b64b880928167 0x41a2dec2450655 0x168c17c4ac983ea 0x168e04181e285f3) (w 0x24a565c45d0ab1 0x81c52e46bd8d7a 0x2b360e6859e94bb 0x8e2567c0850479))))))))) (q (q (q (q (q (q (q (q (w 0x1a7433f4ad1849e 0x23bc341469d9152 0x3453648a99152 0x3c006813691df) (w 0x275e3d689d694db 0x1b62569cac10f79 0x13c09b4a199432 0x1ac4089878695ab)) (q (w 0x23bc53682de95af 0x11b423485ee94db 0x26d64da876495b3 0x15542ac839d12ed) (w 0x14003813692ef 0x2b6e01b809c826f 0x29b256ec20309d9 0x1be454b4a6d8c76))) (q (q (w 0x240078a848df3 0x140038138950b 0x2b8608f872495bf 0x27a571c4571301) (w 0x10640814ae580c2 0xc0c4ed4ae78826 0x34c0854307860e 0x2400785f095d3)) (q (w 0x3c2f645f1801a 0x279a575c00d0012 0x1e12576c527045a 0x12ca577c7c708ba) (w 0x1a8a090c1210246 0x4ac373412382da 0x87e10f88ee8967 0x1412578c16d0d41)))) (q (q (q (w 0x12dc5074af38626 0x117c41c895a95eb 0x5b40bb86549073 0x2be60cd833895ef) (w 0x195a2bec57d0db1 0x1aa24b1caf712c6 0xbf42df4afb82d2 0x5e40b9868295fb)) (q (w 0x5e40c5867895ff 0x5cc0b686769603 0x19e40bf86989607 0x1ea45754b039606) (w 0x2c163348a8495d7 0x19e206ac0b901a9 0x194a583c1770312 0x2c1e583865702e6))) (q (q (w 0x2c260ca825f0665 0x1272585c30d13ad 0x714579449d862a 0x82e27b820a95e7) (w 0x89e1888331044d 0x1e32584c3111611 0x14a2586c755023e 0x65437e4b0f8752)) (q (w 0x26461888990832b 0x1d0a0d8c86b0361 0x249c542486b93e6 0x19a60bb8af70cd2) (w 0x27ce35081130e85 0x17c24dbc38d136d 0x1f843534a8584c6 0x6cc27846a7923a))))) (q (q (q (q (w 0x17c635585f0923b 0xcec17d82fd1509 0x24ce49986ab066e 0x293a4d6c34d1359) (w 0xb0405a4a4f817a 0xa560e08294816b 0x141243eca3d10f9 0x12ec4ba4505838a)) (q (w 0x168625d85a092eb 0x24ca498c18f1261 0x28f440c49338336 0xf60b6803c9033) (w 0x20da225c44b05b9 0x28f41d848378692 0x19f60c2867c8763 0x23ba41cc16d1071))) (q (q (w 0x188451742238446 0x72442f8a2f8ac6 0x2bde0b78654950b 0x1ac23fac7f50cf1) (w 0x12ba588c6d302ce 0xc341994b138ad2 0x1fd40b38af6962b 0x12ac21c899c95ef)) (q (w 0x2c5e1298092933b 0x2c663e5850f0f79 0x1e5c58dc50f0f25 0x1f1c28887be963b) (w 0x1f0c28887ba963f 0x28ee51d887c9643 0x1b22591c8d30bd5 0x2bee4b1866715f6)))) (q (q (q (w 0x1a4242ec31110b9 0x7a40284b119622 0x29d653a874c964b 0x2c9e35685110d5d) (w 0x2ca63c185110f09 0xcd2595c1670d51 0xb32596c311049a 0x1aca597c2ef0222)) (q (w 0x28fa598c69302ce 0x5ec32b4a3f88ca 0x5ee57b87f50d32 0x1fd63a7850f0e95) (w 0x2bde575850f150d 0x1b1a599c2530675 0x16fa53fca7f14de 0x98c19943138626))) (q (q (w 0x2bfc58086c28b7f 0x1d84287876495ff 0x2cd6287868c9603 0x2cde2f6850f0bd1) (w 0x234a59cc1790da5 0x12ca4b6c38d12da 0x1b0c0b686a3024e 0xd5442783508967)) (q (w 0x48e09186c2909f 0x110c220840111d1 0xe4e10483928803 0x1472474c18f02a5) (w 0x184c30685e10fd2 0x147c28d87028a3b 0x1a6228ec51d0946 0x48e091818502f2)))))) (q (q (q (q (q (w 0x11420c2c1790bcd 0x5e436747038906 0x6143734b3b8ec2 0x41431281008dcf) (w 0x12cc09381848c4b 0x14443b141858246 0xdc05044b38ec2 0x284e50986d08143)) (q (w 0xd422dec2bb0b79 0x144434746498c92 0x230c1108504967b 0xea447d420b8416) (w 0x1ba41dd8345069a 0xd2c1e88648869b 0x2cfe17488908a0b 0x1a4a27dc4fb0cb1))) (q (q (w 0x28c2050c6710142 0x41a32cca3d0aba 0xeea518c36d06e2 0xbdc5934b4189a6) (w 0x1c44ad4b43963e 0x48c0958184968b 0x22be04088ae830b 0xf02487c143121d)) (q (w 0x10cc324405380a6 0x13042024b47885e 0x130431144058c3a 0xf6c5a3461d8dea) (w 0x130426185248c47 0x2d1e1fc88d68deb 0x107647f841d11ed 0x23fa47bc9c709d9)))) (q (q (q (w 0xe2447f4b49870e 0x23ec27c88fe9697 0x29aa5a6c8eb0866 0x295c27847fd8ffa) (w 0xbdc29c889094af 0x111e22384a8969f 0x225a5a8c2051039 0x225e19d83391112)) (q (w 0xb123d4c7a906a1 0x22a43934b539206 0x28de51b85289153 0x19560ba816b0ca9) (w 0x24a5aac11f0881 0x2a0c3644b5784b6 0x29e2541cb070d12 0x5e43b146698cd2))) (q (q (w 0x1b0a583c6d10f2a 0x2d66351868302ce 0x18ba5adc1710ced 0x1f725aec11505de) (w 0x124a3eeca8d01ba 0x190a249c345068e 0xfa425743ab8756 0x5e441f89568c87)) (q (w 0x2a360b58b5a907f 0x24fa599c2c11665 0x5ac364493f87d2 0x48e091875b0d52) (w 0x40a42bc85702bd 0xdd25adc0cd01c6 0x684321437589ee 0x59429e8a828c87))))) (q (q (q (q (w 0x2026404876496bf 0x1a625b0c69d0655 0x2d64546867902fa 0x289e0898a2682fb) (w 0x4ac09381b312e1 0x2d6621a84ae951b 0xc9c11f82e113c5 0x2d96079815296c7)) (q (w 0x60634c81810cad 0x1cb25b1cb630655 0x19540c04915922a 0x28fc45b86328303) (w 0xb3445b85d28c67 0x28fe59886d48cab 0x2d72598cb571479 0x454317446588ca))) (q (q (w 0x8de11b809296bb 0x2d9e11c802503ad 0x2ab611a8aad0471 0x2a060af87e11501) (w 0x1c7a52bc20714ad 0x1f6c0b04b6993aa 0x56a3edc1111342 0x4440b04b6b891e)) (q (w 0x101c056889a96db 0x3b4056815e880f 0x5e436a40ad81b6 0x52c46f89d69137) (w 0x1c7a0a5c311061a 0x3dc19d48df84b2 0x19c43b389d5013a 0x2c2413189d693ab)))) (q (q (q (w 0x3c407980d1013a 0x13c4ea871e81e3 0x2756338869300c2 0x42c5b7c2bf13ad) (w 0x56c3ea825f04c6 0x1eb4078809f013a 0x10f4499813896e3 0x105424e85409267)) (q (w 0x1e24097827d0536 0x275c15f810b1266 0x51c033814b04c6 0xb045b741478d66) (w 0x19c0a3833304fb 0x8c00e814b16e2 0x1d9c05d89d50bd6 0x7635986710d26))) (q (q (w 0x19c0a3c27d0675 0x2b6a0a5c6b311be 0xc4418689d704c6 0x1acc0a580f102a6) (w 0x52e3ea810a81e3 0x98c4eb80d10d75 0x2c22048c1470122 0x244033831116ca)) (q (w 0x19c4359801d01e2 0x5cc0bb816d0d26 0x226c3b381650daa 0x34449789d6803b) (w 0x2c2a048c6fd04fa 0x2440808153006e 0x275a048c6fd04fa 0x3440a680f18b7e))))))) (q (q (q (q (q (q (w 0x2c544eb414784fa 0x51c0808037012e 0x1acc37e827d0122 0x1b540bb816d0ce2) (w 0x7444d876702ca 0xdc49389d68123 0x3c20a3c27d0202 0x9f40a3814901a2)) (q (w 0x40c3ea80a681e3 0x1acc0ca80f0828f 0x5940bb816d0ce2 0x24400e889b0ece) (w 0x5cc36a401d8daa 0x1c5200ec01d0d26 0x56a048c4ab0c86 0xec425640f18132))) (q (q (w 0x59447f8090829b 0x1eb400e87990e02 0xa6e129871e8123 0x5bc36a441593ae) (w 0x28fc34980910ce2 0x1276126871e8123 0xa6c19d45418672 0x5a45b4429b82ca)) (q (w 0x275c18685bf8d66 0xcec19b82250536 0xa6e36a832302ca 0x27dc33881690d65) (w 0x9f40b2832d04be 0x743cc87ad0ad2 0x240235dc09101fa 0x1acc0b48671028e)))) (q (q (q (w 0x1aec19c822b0622 0x5943d680fd01fe 0x9f436a801d0f32 0x19c2115c0910536) (w 0xc4435981691546 0x150436a81650d77 0x59414d827d0456 0x8ae048801d0f32)) (q (w 0xa6e048849d04f9 0x3e414d86bb0671 0x743cc816504fa 0x8ae11586d50122) (w 0xcec36a83230b7d 0x105214dc1650456 0xcdc112829b124e 0x2440b2822b0676))) (q (q (w 0x1d9c0ba86d48123 0x2b92115c6710122 0x24c4359407b80f6 0x1e643d686d502d6) (w 0x8ac0488767003a 0x1a4c0b886d4803b 0x760488767003a 0x2432048c20703c5)) (q (w 0x6d2115c37306da 0x207214dcacf0106 0x95c0494373840e 0x158a24ec52b082b) (w 0x17f42224541851e 0x17f646580928b7f 0x1aee0068009132d 0x8d237ecaad0125))))) (q (q (q (q (w 0x974049489b96ce 0x87410a82ce91bf 0x1a7634e88a89267 0x12aa454c4890c41) (w 0x1d6a4cbc48d032e 0x20424eacaff02e2 0x24a2dfc11f0b7e 0x148437e4a3f903a)) (q (w 0x1d1432086a8959f 0x2a043a146418eb6 0x21ec3ee46a78d4e 0x1f763ad872d0d12) (w 0x277a43dc4f7082d 0x81c5b149df84a2 0xe142fa81fc9503 0x17d61268092870b))) (q (q (w 0x14a2568c20115a1 0x27f419d4adb87be 0x27f6103825b13c6 0x1152572ca810125) (w 0xc40524b0b871a 0x245c5254b1580fa 0x20dc38a899c922f 0x267622e849e906f)) (q (w 0x5825b2c0850125 0x97456d47e78fce 0x35e20c80d696cf 0x7fc17e824d13c5) (w 0x8b41148a4496d3 0x2dbe061827a8453 0x212c49fc43b127d 0x117c2214b719202)))) (q (q (q (w 0xc14488856096e7 0x2dd610388c29223 0x2a562938a9513cd 0x1fb241bc193106d) (w 0x14a4292823f099e 0x2a460428a908fdb 0x2dde2ad84e30885 0x218a54acabd1529)) (q (w 0x107c1a64abd857e 0x176431a85f696f3 0xcdc0f5821e8bef 0x8c41e0421f8672) (w 0xd541ba83d716f7 0x2dfe47f88ea96fb 0x2dca5c0c5fb0885 0x7e440e4115822a))) (q (q (w 0xe404b8b6a96e7 0x1ed627b87b4812f 0x2dae1e383c910c1 0xefc1e0836d074d) (w 0x1e1c56b844286db 0x165c434845708ee 0x1ac40b586d295af 0x2041b68aa29707)) (q (w 0x2e161ee84ad07ba 0x2e1e3a982b10e7d 0x25325c2cb850125 0x1d3a536ca6d05f6) (w 0x24a5c4c787023e 0x14443c94b8b8dba 0x8b42ae8508971b 0x191c45d82ca971f)))))) (q (q (q (q (q (w 0x2e343ca48bb8b9a 0xa9c19a859c971b 0x29ac42a89ae9723 0xa7c164832690ab) (w 0x134a164c1db03be 0x22fa248c3d70922 0x230c3e448bf871a 0x1eec45a8b210a1e)) (q (w 0x63e0c78a0c9727 0x7be55b81ef1041 0x283615780dd10f1 0x91a05fc0bf15a9) (w 0x23d256ac2af02e2 0xdee080810506f6 0x10e621c843b09f9 0x115204dc09b01e1))) (q (q (w 0xec2078c4530932 0x94431d43b18faa 0x1e4c0b9868c8933 0x275436444fd8d9e) (w 0x2b2a31dcaff0d12 0x1b2241dc3291076 0x143c3d048f59432 0x2e56287879695ff)) (q (w 0x6845cbc2590675 0xa340a2844a8343 0xa3618083cd131a 0x2b2a1e6c2590125) (w 0xb34225cb550a5a 0x165c2e688690c8e 0x2d5622e8811023e 0x25aa184c1c50611)))) (q (q (q (w 0x88a4b5c34707ea 0xb0419942238986 0x5a4330426384c6 0x6060c086a30d86) (w 0x27524d6c34b1359 0x80c4e949d581d2 0x98e0cd82628407 0x2e1223fc47f0c41)) (q (w 0x5c4506419d833a 0x8a611485428c43 0x25aa1d8ca3d0761 0x1bd41f3496b869e) (w 0x23ee37a88fa87cf 0x2d3220bc865082d 0x6ac4d2486587b6 0x1f6e0b587da8357))) (q (q (w 0x22200c4bd0801 0x24a25ec2c1057e 0x233c35f49a59666 0x249c0c8821e919f) (w 0x1f5c28083be843f 0x1f5e0cc84aa8a03 0x274e3df850f0f99 0x11bc22986ed0d41)) (q (w 0x1a22376c43d08ae 0x8e2506cb031656 0x3743954b2b94c2 0xaf43a94b4d8d0e) (w 0x64442e4b858d02 0x2e6e100889a9733 0x29c653889f302c1 0x1b5a42bc0dd10ad))))) (q (q (q (q (w 0x2e1c39248cf919e 0x195c15a84d0970f 0x1afc36b86790da6 0x26ba268c6c90d9e) (w 0x1fc45ad4b9d8562 0x2e7e0eb823a96b7 0x21c435082f70ea9 0x1a5c2fb87cc90e3)) (q (w 0x126612b84988bef 0x2bea14dc29b0479 0x1c425d0ca83124e 0x16a430b471185d2) (w 0x87610e85a08b53 0xe2430bc9fb0125 0x13ac11184f09747 0xba413887d08447))) (q (q (w 0x1f425d2c2cf05a2 0x1f542264a5594aa 0x2ccc40944138826 0x83c0d5444d82ca) (w 0x11e16682cb008e 0xd5426980530abd 0x11362268a8280a7 0x956127825513b5)) (q (w 0x2e9e180830b02f9 0x55c16d841b01a9 0x3540938a0281ab 0x18ec0be848d12d2) (w 0x9540b28ba70a7a 0xb4c4f6810081ab 0x21225d4c0bd0172 0x2040524bab8d9a)))) (q (q (q (w 0x293c49b81030faa 0x280c18586cd019a 0x2eac01b82550246 0x35457a816501aa) (w 0x8d206ac1bf04aa 0x7cc500886f1016 0x2ea436e4a0183ca 0x232c03e8a03030a)) (q (w 0x59412a8b33006e 0x2ea628786d2830b 0x2045118a9514d1 0x95406a86c9030a) (w 0x7940a58156830b 0x280c11d8127019a 0x95401b80a50d9a 0x48c0c280810297))) (q (q (w 0x27e20c2c1651666 0x2c01b81bf0296 0x52e04082551406 0x1b340a589310641) (w 0x5940c28b33037e 0xbfc58140d581aa 0x276a0a5c6c90c76 0xbf412c81a11402)) (q (w 0x232a0c2c2c705f6 0xc0c12a8a130102 0x20961d088248643 0x52c0c2832102f9) (w 0x974534414b974e 0x52e0a58a13148a 0xce417d82fd13b5 0xe9a0c2c2591666)))))))) (q (q (q (q (q (q (q (w 0x28745518901127e 0x52c0e080d48643 0x1b340ce812281ab 0x6160b2814b030a) (w 0x291412e88b514c1 0xc1c50982c71016 0x29721d3c0d5030a 0x27ac2f381010052)) (q (w 0x21bc163880b1292 0x2664366825d012e 0x21ba014c0d1060e 0x2a3c0c74097948a) (w 0x344366848f0762 0x179c1f28b14831f 0x63c4b489370a7e 0x344014809713c6))) (q (q (w 0xa618389990d9a 0x179c03e80311389 0xa412a89db1002 0x61418383a71332) (w 0xa60b2814b01aa 0x12344cb890911f9 0x1c041ee86da812f 0x52e138863281ab)) (q (w 0x9820c2c25b14c9 0x67c19d833705f6 0xa9c46782b50cf2 0x22620c7c6d70d7e) (w 0x14ac29484cf09e6 0x1b6422b84a716ae 0x1b3442588a30dae 0x7cc53242558daa)))) (q (q (q (w 0x2d5c19d8903058a 0x1b5c33c82b504aa 0x5f44bf42558d7e 0x2ea2183c6990d86) (w 0x19e415a830704aa 0x1b3c36c871508ae 0x1b3442588a30dae 0xce212ac6bf0daa)) (q (w 0xc1e0cf894d04c2 0xbec1308a0713b5 0x9860cf897b060e 0x25fc2128165105d) (w 0x63c13086c312e6 0x1b0412a850f0da6 0x1b1c22b86bf0296 0x1c5434c86d911e2))) (q (q (w 0x212c45186d70d9e 0x24a0c7c6d50d9a 0x2bfc3d4425594ae 0x98624484851096) (w 0xf543ec80810e15 0xd5413042fb84c2 0x1bd41aa884a860f 0x1b3a183c30707b6)) (q (w 0xe9e3c186ad0d36 0x24c11888b51185 0xf6c37483c1156e 0xf9618384770912) (w 0x1e1c3698ad712b5 0x115c1d3850f0d62 0xeec1c08477091a 0x9841ea83c100e2))))) (q (q (q (q (w 0x5ea1d3c3e5060e 0xd241d381651092 0x12341f2826105f6 0x1cd446087c484c3) (w 0x15142b042fb8ec6 0x4241488102874f 0xb7405f82d88777 0xf9653789f2817f)) (q (w 0x1734535895d11b9 0x129e2cc85c50b2e 0x19722a2c3151209 0x1caa34dc72702ea) (w 0x288c04946f595c2 0x20064d688fe8e17 0x12d22a0c2930a81 0x24a25ac8ff083e))) (q (q (w 0x8ac1a8480b9136 0x2b3439f422b8816 0x1f84151840b80e2 0x1f861ec85c91036) (w 0x18fc251851b0a9d 0x1c9c34e87e10c26 0x146e04986830ed2 0x146c1e289b50ed5)) (q (w 0x18fc251899d0a9e 0x1da421587e10c26 0x37424d89d50d3a 0x49228dc6830e4e) (w 0xa8c53580190082 0x172440d815f015a 0x153431f83d90b16 0x20843b58539139e)))) (q (q (q (w 0x1b943ab84a3078a 0x37424d89d50856 0xa8c535840a815b 0x3741ec85c91036) (w 0x198446985b8824b 0x1d94406838d1436 0xf1422b84cf015a 0x18fc251849f0a9e)) (q (w 0x146c3ac81250c26 0x1a7439387690856 0x2b6341849b13aa 0x24a092c361080d) (w 0x8c404940ad815a 0x13a62748a4d0817 0x1b4a28dc967059d 0x16e63b2866f02ea))) (q (q (w 0x111234dc69b0d7d 0x144434647e1823e 0xde4417480d8d1e 0x24a1bcc4dd09be) (w 0x134c1a644dd958a 0xe461c886289043 0x18a6002808316a1 0x1d7c366816b0d55)) (q (w 0x1d7e040809282d7 0x5f4091819d0301 0x18a4049416b82d6 0x7c0f381d69093) (w 0x81c114850a9133 0x12b41e784aa8453 0x146428f860e879f 0x23060fc82d08c1f)))))) (q (q (q (q (q (w 0x2caa47ec32f1495 0x81c465825b116a 0x22240c880be920b 0x25ec4e582fd0fca) (w 0x2772484c9e703fe 0x24de51e88fd157a 0x1f9248bc9170671 0x6440ff82fd017e)) (q (w 0x2fe21e8a3d122e 0xf1427184a10f29 0x13cc08985290886 0x191c304855b164e) (w 0x22142cb859510d2 0x2c9a089c43d0aa2 0xb840c1811312b6 0x7cc511886300e2))) (q (q (w 0x5940c880bf126e 0x10f44848a3d122e 0x222451d40bf8aa2 0xbfc43181f3017e) (w 0x6942a8843d1212 0x7cc4ee40bf817e 0x28f419d890312f6 0x24240f98a3a8227)) (q (w 0x66c4448551087a 0x10f44848113017e 0x20451141838aa2 0x2fc0c1886311fa) (w 0x10f42a889090226 0x65c06a40bf947a 0x60e45f89b681ab 0xbf61c680271645)))) (q (q (q (w 0x10f61c6855f11e1 0x42a0a6c14d105d 0xca43b347e5829e 0x2fe12d80be917f) (w 0x2db247ecaad0a55 0x75a421cb2f1086 0xf7c037807f0142 0x82411d80890e32)) (q (w 0x1be38f82390402 0x75c2ea8a3910f9 0x22b453281a68113 0x1bc0448a2303ca) (w 0x1f24590823b1516 0x17442bb87bb0a1e 0x1c7c11c81f9059e 0x1d443e882ef0222))) (q (q (w 0x1be39c86d50d66 0x17ec3c48a550351 0xf6c2ec8a1b077e 0x9743b381a70652) (w 0x2c8428787c904b6 0x8fc177871f0f76 0x1f4435986d502ca 0x2c8a037c75100de)) (q (w 0x1f0c1c680850106 0x28b4286845714aa 0xcc419787c913ae 0x1d9c12d8253049a) (w 0x59438f823f0652 0x2263e886b305de 0x1e6406083d51315 0x11bc40182fd071a))))) (q (q (q (q (w 0x1f443d6845714aa 0xb434940a18d66 0x14640cf81ab011e 0x1e64109803f0a2e) (w 0x28452d81410ab6 0x5943d5850d0f86 0x187a016c6b30fa2 0x6a60fe84f50b6e)) (q (w 0x84c01f805f09ca 0x2c82197c1410ab6 0xb4197c32f0142 0x20404186710bd6) (w 0x166c2bf86470b1e 0x22411a80250c12 0xb3c0fc85950bb2 0xbbc08885970b9a))) (q (q (w 0x1ce4136871f16da 0x1f4435980711086 0xcba016c6d502ca 0x20c33885eb0492) (w 0xb43b383290102 0x7e40448235004a 0x173432385d9059e 0x2db42cb85950b1e)) (q (w 0x1b54088806f00e2 0x1acc17781650e3e 0x22fa016c7d10ea2 0xe12037c23f04b6) (w 0x110c109803f00be 0x17344348141059e 0x2c42da403f8b1e 0xb3c166893303fa)))) (q (q (q (w 0x2b7c1c689b880bf 0x4a409685ea8113 0x92628787c88427 0x10ac2a9426d8f76) (w 0x1a4c0cc8799113e 0x1ce413e83390f9e 0xbbc3b386b310c6 0x182416782e105d2)) (q (w 0x16642ca85cd0fd2 0x1b5213ec71f0b2e 0x67c1e7432982c2 0xcc60cc802c865f) (w 0xe163d688c90955 0x12ba194c0710651 0x143c3dd436d86da 0xdb41ed826c89cb))) (q (q (w 0xe163d683850652 0x15dc2a882c70662 0x1b6a27ac2cf0ba2 0x29ec38a851787aa) (w 0x94c4eb829113ee 0xcdc29e86b3049a 0x13d417082ef0672 0xb1c38f87ad0662)) (q (w 0x36c44e42918aa2 0xadc120801700e6 0x1a4c338816102be 0xb40c981970daa) (w 0xb1c3d587770dfe 0x176419381df070a 0xb3c2e885cb0aee 0xa443b3871305d2))))))) (q (q (q (q (q (q (w 0x221c04440db8aa2 0x234c22982fd0bd6 0x11743c4838d1412 0x9b2044c55108ae) (w 0x226a120c71f04b6 0x240c18f81bf0442 0xb638f802d0672 0x226c148c2011641)) (q (w 0x1a4a15bc71f037e 0x87c15386d510ae 0x1ce438f87ad10c6 0x1b544e08692843f) (w 0x275c0f2833b0322 0x8e40e6821f061a 0xadc13e83290476 0x1c7c2a882c7005a))) (q (q (w 0x1eec12482410e72 0x1acc1008088805b 0x183c286846f0f86 0x1c7a044c71f0f92) (w 0xac10942018522 0x1eb45908a33117a 0x86427185a08427 0xa0c250855b072e)) (q (w 0xc9c0ef891f08ba 0x1acc1e289a28433 0x1e2459082131436 0x8e404485130432) (w 0x176432283290476 0x172c2bb86011062 0xba411f82cf0ba2 0x1e6401687670e26)))) (q (q (q (w 0xb1c38f86ff01b6 0x22655b8b20805b 0xf144eb8ae30941 0x2c844fa8ab703d2) (w 0xca411d82390402 0x7a641885770e3e 0x2c82037c06f0e3d 0x1bc0f4879911f2)) (q (w 0xb3c2e885cb0bb2 0x21ea0f4c02d0fa2 0x224590820186ea 0x159a044c2e10f5a) (w 0xf5c269848f0a7e 0x9444eb87ad0a46 0x2c82109c71f04ae 0x2dec5c942199302))) (q (q (w 0x1eb410c848f1312 0x1c7c12b825113ae 0x86427b8b208433 0x96c3b388730426) (w 0x1c7c0f482e10112 0xb601687d1058e 0x2c92044c4170a51 0xb413641e9837e)) (q (w 0x9060ff8308843f 0x1d4436e82891161 0x81c06d87508493 0x1f4206dc71f03f2) (w 0x1641d2427d85d2 0x26bc3a840598786 0xac400e871f1502 0xa460c88b328507))))) (q (q (q (q (w 0xf02156c2ad0e71 0x2ada15bc23b0396 0x2141e142018402 0x86217ec38d06b6) (w 0x275c27b83170426 0x84e38f825704a2 0x87a10cc2b70a55 0x28cc0fc8789023e)) (q (w 0x7438f87ad0472 0x228215bcb210daa 0x232c4fd8025128e 0xedc47e40258b56) (w 0x22cc3c4430989d2 0x7e410f8317823e 0x293427b830909e2 0x1eb40128751056e))) (q (q (w 0x22d436a801d0e3e 0x2c843dd850f0f92 0x8e418484f0856f 0x943a8802d03f2) (w 0xadc086801d0e3e 0x143c3e48b21116a 0xd940f0402d8f76 0x128420183a30436)) (q (w 0x15fc3fd808d011e 0x5842ca86090b36 0x1f4415686f8811b 0x1ddc37f84571302) (w 0x94412b89d70f56 0x8fc12d87670656 0x19c41e4801d00de 0x23e016871f04ba)))) (q (q (q (w 0x96c3b382ad0655 0xb411f801d0e3e 0xa142a3855483c3 0x21ca10dc7ab0eee) (w 0x84c27b85611452 0x87410d87d1050b 0xf1c047849f03c2 0xcac170808d0792)) (q (w 0x191c2ec860900de 0x1bfc0b085970b2a 0x1b5400e87ab0eee 0x1d9c28984e1047e) (w 0x9fc12e867104b6 0x1c7c128825713ae 0xa143b3408d805a 0x94412b89d704b6))) (q (q (w 0x23e170802d0e3e 0x22d4276802b0e45 0x2664093859f0bd6 0x1d4435982071162) (w 0x23c3e889b105ee 0x8fc00e806f05c2 0xb438f825b0ece 0x167c44c810680df)) (q (w 0xba4359875101a2 0x364153871f05ee 0x7c2f541e18d26 0x3444cc8949020e) (w 0x41210dc71f0606 0x11bc063c13f018e 0x126c00e86b3034e 0xb438f825d04b6)))))) (q (q (q (q (q (w 0x81c10d859e827f 0x151c13a421b8e3e 0x155c14e80b10806 0x1d4402f82cd0ab6) (w 0x1bfc0f0813f0436 0x96c3b384e10eee 0x1d4128825713ae 0x172c153842500e6)) (q (w 0x3642ed86470b1e 0x16540af80eb0d26 0x974338806f0bb2 0x234038802d0e3e) (w 0x31a02fc6d5003a 0x23c35981a708ae 0x17c3e882131302 0x57c06c80eb0d26))) (q (q (w 0x17642ed85950b1e 0x96c24d801d00de 0x1c4128825713ae 0x1c7c12e86d5011a) (w 0x17e1538425005a 0x2c41668b9304f9 0x7e40fe85b30006 0x172c3bb86ff043e)) (q (w 0x1b5400e859502be 0x41414a828a8007 0x81c2cf821b034e 0x41a058c49b0e3e) (w 0x1f4400f813f01a2 0xb9411e8b93103a 0x1d4410f800303f2 0x95c4eb84e10162)))) (q (q (q (w 0x1cc03a807104a2 0x109412e8671011a 0x57c06c85db0b1e 0x17c19585d90b2a) (w 0x8fc38f825b0ece 0xe36a801d005a 0xc34980dd0e71 0xcac2ec859502be)) (q (w 0x1c7c12d876700be 0x1b5400e802d047e 0x15bc54b84a08007 0x37c214842716d6) (w 0x1f4439c87cf1556 0xc1478293142e 0x177c2ca883102be 0x1bfc02f832b0bb2))) (q (q (w 0x8fc00e87ab0eee 0x95c4eb825b0ece 0x234039807504a2 0xb438f825d0ce2) (w 0x286c3c440038daa 0x74251899d078a 0x184c2f0806e803f 0x115c419401f803e)) (q (w 0x7c3e88981011e 0x275c04680710006 0x96c12b82510ece 0xb411f801d0e3e) (w 0xe34277400384da 0x22c43a8811f0f12 0xb436a871f044a 0x274200fc003021a))))) (q (q (q (q (w 0x1acc3c4838d0abe 0x8fc3d687db023e 0xc36a815d021a 0x974338825b0ece) (w 0xb438f84e50f92 0x1f2412b89d70492 0x434016871f09ca 0x1d9a02fc01f0006)) (q (w 0x275c12980911052 0x22c416f82e10512 0x1b5400e871f040e 0xc086802d047e) (w 0x238a00fc05f003e 0x1e241c68a330462 0x1eb400f8751023e 0x43401686d50e3e))) (q (q (w 0x6a2001cb210006 0x110c10a80490732 0x26c42ec85fb0e22 0xb60cf8b12803f) (w 0x13e410383310db5 0x2adc5328529155a 0x2c8438f87ad04b6 0x1f24001879907b6)) (q (w 0x1b5202fc7bb0a1e 0x36c08687ad062e 0x2c840018799003a 0x2c82037c7510fa2) (w 0x1484556407594be 0x28441b8692811b 0x21436a85eb0c42 0x2c843d680710106)))) (q (q (q (w 0x234295823f0e22 0xc3cc83db0e3e 0x13cc3dd850f0f92 0x1d9c3e8806f00ea) (w 0x7600e875100be 0x8f41e0802b1039 0xf6c38f806f003a 0x143c3e480030f32)) (q (w 0x115c5c0401d8f76 0x1f3c14188650bb2 0x95c4eb871b021a 0xe041c680250f12) (w 0x7410389fb0406 0x22d438f87ad0fa2 0x1eec28787c91642 0x17c3b380030f32))) (q (q (w 0x26040f789d6803b 0xf6c00e826109fe 0x1c7c590850f0f92 0x22d43dd80030f32) (w 0x1a2c25a40038e72 0x10bc3458851101a 0x2bb451a89e6803b 0x17845b0405f84b6)) (q (w 0x96c2aa86830c9e 0x9429c84f3047e 0x115c0b280030a86 0x24c475882f116a) (w 0x1a5c34a801d101a 0x1a0c34e8b3e80df 0x1a1c0a586770332 0x20bc21e845702ca)))))))))) (q (q (q (q (w 0x1a5400e868b11d6 0x1a0434b80030cfe 0x1be3468b3d00de 0x1a5c03785390005) (w 0xd1c029406f8d2a 0x7413083e080a7 0x23aa03ac06f0d16 0x740378075090a)) (q (w 0x7459a8690803b 0x1be24684aa803b 0x17242bc8ab11115 0x116c430407584e2) (w 0x8401d408f88b2 0x8621181071462 0x222050c0dd0039 0x1142044c3450a06))) (q (q (w 0xf6c0a640b188ee 0x36e1ed83be818f 0x2082075c4a702bd 0x4fe26f834706de) (w 0x44e19c811315d9 0x6a63de82071581 0x148c0f0c50f0f95 0x25c445a8ac10a86)) (q (w 0xf0400387bd0352 0x4e20d4c35b010a 0x2140038005117a 0x4e60d48ad306b6) (w 0x1f4c1c08a530885 0x22d43c588c313f6 0x1c40b0859710d2 0x1c0f0881d0dae)))) (q (q (q (w 0x4c4093810d1582 0x1e6c19086728353 0x59c0b681690d2a 0x6a435a87b102ca) (w 0x6a63de81270dae 0x4e631481390c0d 0x78603881630dad 0x7f611a82571631)) (q (w 0x41c3f88ba31581 0x2e43d880dd0d2a 0x5bc08086948407 0x171c2bb81e102ca) (w 0x261405c8203054a 0x1b5c4f682df04d6 0x79c0e680810ce6 0x181c0d488b50f7a))) (q (q (w 0x1cec2d181e3010a 0x89444d40b983fa 0x6a44a4871b1486 0x2140dd41a98172) (w 0x290c11288db1536 0x6a405c871b05ba 0x2e40d481388173 0x2a8a09cc2070173)) (w 0x191c5bb41a9886a 0x5c432941bb90d2 0x1e18cae 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,114),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,1324114368224616471),(14,15100739608),(15,170159794802573447013674270624883251871770),(16,534853572365972554773314044048),(18,8892389113697800683695),(19,129207314808967),(20,842269347316768798),(22,8412728721890614976665),(26,65289410570967669760229511),(30,2535548817783202240660741470543901),(31,69288159443515199456957103638206169105),(35,6368939089060312379133258705018920),(40,8633913992795529773222),(41,132506453614731),(44,1053962172861079694),(45,16616688715103144019930474951534026758),(46,129207784546474),(47,76171219020335035117330584),(49,58337054090517623562469515),(55,1139534415279685789),(58,1072109273214080734491128037431),(59,19948530483311984024567814),(61,7674566196924947456136),(63,13959831687),(68,1139543210634739888),(70,1085497817961980074),(71,117269494288334069109948482),(72,1058448728514699406),(73,174),(75,626471714997582534824546246801),(77,66498631664601462463430801),(80,1013393482733314071),(85,869298093920854161),(86,71031476136694140270805023),(88,1139534415481421978),(89,282270278373146871828672757766),(90,1013428676367556761),(92,102816082641016),(95,596757829361011390874142089307),(99,132506252083360),(106,125359426347153),(107,995394484165582994),(109,132506252296334),(117,3914940843157395123115444261830678),(120,76170591763467142023053466),(137,623994626214408963997237108896),(138,12765583798203610259485),(140,122407096840658888262115334),(144,122407096840672632358789126),(145,123158188490785),(146,136128400686889749762659555718424179056646),(155,119857237680263),(156,129205167054968),(159,8892384613949215817896),(163,37887480728195765903539943364824760456),(165,37783396492986988307603485),(166,1085491219214500000),(181,12886179873),(189,85772108693537),(190,105563586494497),(192,105563586428961),(193,8670996659618042036398),(194,1085495068646187183),(199,123709890822174),(202,106114483200145),(206,125359426314385),(208,1013416031379906705),(212,123705796796561),(213,32040223802813787805122570),(214,96768433021074),(215,194620672491619),(216,8117553796210526142598),(217,94018043199622),(218,98416089710726),(219,124804368777350),(220,14905419600110310195234),(221,126035128862779262621941786),(222,99515601338502),(229,15637995687),(233,32039338462675541940060166),(235,11275657350),(240,684626312559861776),(241,96218677321870),(244,8634125667475641458857),(247,1139543212648169641),(248,900821639964467334),(251,7416487435123968778406),(256,9335137998015148032176),(261,9335137998015013798062),(262,1053944578930204810),(268,1085481871218172046),(273,1058470170803470504),(275,58337496888945382551404692),(276,9298240006267967332527),(277,1058471271456252108),(283,96768433111182),(288,139100771705005),(289,123616834470152191827386402),(291,16926990841650492131713038),(293,277328793864097631546246447120),(298,8670987648018660417692),(304,16980386013),(305,869298093518168209),(315,11289920815357093109778),(317,12081062034),(323,1085473625216540847),(326,76472048338016765945921697),(328,869290946692620441),(331,139104060408020),(333,806240551976616082),(348,11806479223652350337056),(356,6491138615640113003696900110884896),(380,2515266397298923014271456770277404),(381,11806970155047147929632),(382,129207314538631),(387,139103322218695),(393,1139516820207960209),(396,1777718),(407,1026944424864129177),(417,14794739153262386675778),(422,1085496167688175814),(427,132504641192071),(436,127243279833567804797796360),(437,1026941125120966798),(438,8412728729037708722318),(441,1058448728514478214),(442,1139543212648112304),(444,128108205506720),(445,564567458592767445992035500180),(447,65289669010057027776749704),(453,1139539913509396685),(456,129758144094347),(457,1058470171944280203),(463,8412728728487684472985),(466,1053962172860842122),(467,1139540462325432500),(469,132505983885488),(470,1058470171273437386),(472,132505983983792),(477,7969808679346279465096),(486,12953460881),(487,1026944424863858841),(489,125358554357905),(492,3547423),(498,981886983817388059),(499,9298244509318241820880),(501,139104060121269),(512,7018003432872599576236663391862794),(514,9298244509316631060680),(515,16617236399593237087901235419493253126),(517,11879669903),(519,134705946779861),(521,8892375604000712237256),(522,16174686377),(526,1058471271858921689),(534,297135835857880420980431011864),(540,9335110972568892022937),(547,8302021240249109840075),(548,14832787611),(549,517286689366230118061172669833153459150879),(550,1008902535140999201),(551,544759813427198308464242081834),(562,4612095886679368613917),(574,1026942225773822109),(575,139104395944141),(583,1139536064882999453),(584,9335137998015148286161),(585,1135030266232520905),(586,1085496717980590253),(588,8892357563211104788655),(590,132506722107561),(594,12765583798204147130397),(601,15705047104),(603,9334921798841869369497),(604,2454431560583041301546289728946210),(606,8412584594056007590023),(616,1080987066072956958),(617,132506453704913),(620,13282160193960348811304),(622,11812520071),(623,15638003880),(637,132506923163821),(638,123155503693857),(639,1139539913509036205),(640,1067478470241108110),(642,1139543212178383048),(643,76473413397078220452782240),(644,1135037413930541228),(645,9298240006267967209642),(651,1026944423790452896),(653,37783211921946417352228890),(654,36574175444400737622622240),(663,13651153631026661310546),(665,1053941280395296874),(666,13651108582383788974135),(669,13872496542212319518776),(670,869298093920878737),(672,139102986379445),(673,1062978719843836079),(674,9334921794991900827800),(687,16174891209),(692,1026944424662892697),(693,14351864145614343323654),(694,14315123789751604543522),(695,15089733908562725388294),(696,14499591230488700059682),(697,15089887040847405711394),(698,309521584070576447955929595929),(699,3514655),(700,3547451),(701,1860050425496748082),(702,1135030261869674529),(707,3449113),(708,3514649),(709,3547417),(710,16107405340),(712,3514653),(713,3547421),(714,3383583),(718,123158187999289),(722,15237424986082553323551),(723,3186983),(724,2957667),(726,14647165200672710262850),(727,1765467131706925062),(732,1080969473349779489),(733,3186995),(734,11806461178465904492561),(735,27506087995559712257204238),(736,3383607),(738,3449143),(740,3547447),(741,3383611),(742,3416379),(745,14020088512500852293692),(746,111062486999175),(747,80273610948675),(752,3547457),(753,14942313105852063088706),(754,132505110650929),(755,80273610948638),(756,80273610948710),(758,1080944184179867760),(759,15052993570294320398402),(760,810742502202245148),(761,113647919311233919278841905),(762,12953460909),(763,68460353465172287774693975991874232352),(764,9335137971074227364009),(765,3383643),(766,129205167063182),(767,9335137998015148269772),(768,3514715),(776,1053922586415644778),(778,35737752051741),(779,129207784521915),(781,132506923409578),(782,9298244509316631068872),(785,1139543212178546905),(786,455612715245090992391564951686),(787,3416435),(788,12550791307),(791,27808651491857247890653210),(792,9335137998013805895825),(793,37783396492986988307562525),(796,1135037413930401964),(797,123158188458017),(800,792349332072929274772731658272),(801,1013428676904624273),(803,3416445),(804,9335137994165783757000),(808,3383667),(810,309521584070553912365539541018),(812,9335137990317962666160),(813,309521584070535900715876286496),(820,4543737650481146651058823999266847),(829,810742502202212376),(830,4612122915974116999197),(845,105562780385313),(846,12886147129),(851,86446239720617418101612566),(861,8412526041763293757582),(862,986391134543888539),(877,1026944424058912928),(879,80273610948662),(881,837749804301860922),(883,7084207325725359611937),(884,1053962173532438726),(886,542278794823679445675146977338),(888,1008886590141939808),(890,981886976972283931),(894,15637807274),(896,123708816728209),(897,1139531116342124698),(899,1135006073687965820),(901,15637749902),(902,309514329630138468605683433504),(906,1026944424931295389),(907,8412728726288929980573),(908,129206375014545),(909,102816485294234),(910,16108044462),(912,1916982),(913,1085497815613186190),(943,1187983),(980,1080980472493310064),(986,9335137998013403193519),(1002,125359158403281),(1003,1013430876934512797),(1004,1966254),(1006,4543799551109298011017162017472543),(1007,123155503693913),(1008,12765556771658043711519),(1009,98967590600758),(1010,547234786147519752868272906376),(1011,19647110820264355939172366),(1012,3449209),(1013,3088705),(1014,596758433233301089616807788576),(1015,8264979067335235330075),(1016,125358889861273),(1017,36574286124867380446691360),(1018,16107651130),(1019,36574286124865180886564896),(1020,981886980193509403),(1022,13909362977973501091862),(1023,1080943082252017745),(1024,8892389116999087431897),(1025,129207382008018),(1026,53329938096145),(1027,8855419025868775497821),(1028,8855301932278463569979),(1029,11812552872),(1031,1966187),(1032,10551947470165694996494),(1033,123158188392481),(1034,11437526296992653131814),(1035,15637995688),(1036,1085495067773821104),(1037,10551974489564368805902),(1038,96218677100678),(1039,2629947),(1041,132506990739681),(1042,2211030263823540322784191168659484),(1043,1139543212648317130),(1045,596758433233301074223644999712),(1046,13023964332520536506428),(1047,132506252411040),(1048,3514721),(1050,1966134),(1051,1085492869622636697),(1052,3579078221848289452046),(1053,309520072249192106574746091552),(1054,1134987379708313724),(1055,240188176272882659873069162527),(1056,1067467474655035534),(1058,1026944424931451089),(1059,1139536065151565984),(1060,1532043),(1061,1139536065151606984),(1062,9298240007366338158752),(1063,9335079442422825541786),(1064,125359426797777),(1065,36574286084320138514333728),(1066,309519768837001462063827255318),(1068,16980418780),(1069,16926990841650492131721238),(1070,869290946961080477),(1071,1139536064883155144),(1072,14315123807345938333762),(1073,1085473625686343855),(1074,1085496718115217628),(1075,2580791),(1076,3416411),(1077,8265123232005697019962),(1078,896312544523829383),(1079,16108044318),(1080,1135009371148263485),(1082,53329938096153),(1083,9298212941231439749181),(1084,19647110820264355939139598),(1086,132506990280872),(1087,16108044394),(1088,102265051201563),(1089,132505715417264),(1090,1135030266030686301),(1091,1135039063399211180),(1092,12416557208),(1093,11437499272096421175334),(1094,76171219020309195453202601),(1095,12886417581),(1096,37783211921949166198521888),(1097,8412701670602613874831),(1098,13557153927),(1099,76169447916700388346265752),(1100,1368201),(1101,96768768688296),(1103,13872496542762679066649),(1104,1085495067169652879),(1105,138546317778974),(1106,13651153631026661179442),(1107,8633913992245169733770),(1108,139104395993293),(1109,792729753027223687),(1110,76171218835662161023672476),(1111,132502896590993),(1112,1058449279075868826),(1113,1135036314016243866),(1114,227),(1115,3121467),(1116,14020088509751603503133),(1117,126035128903319903525101618),(1120,1414224295198343194),(1121,1139543212648317098),(1122,96216797241383),(1123,68727329415222),(1124,1026944424864325792),(1126,1139543212648267893),(1127,12885368862),(1128,9335079442422691348680),(1129,120960977551507),(1130,8412661165696778182803),(1131,990912328639144083),(1132,9335079442422691348622),(1134,11585073225236054728730),(1135,16174686353),(1136,1135039612953632910),(1138,132506722107441),(1139,9298172442926029996188),(1140,56825306493165181198278796),(1141,132506252443864),(1142,1139544860908855483),(1143,1026919682631098536),(1144,1026944424931451080),(1145,7084252354570109820987),(1146,1135030266030170142),(1147,129758144512187),(1149,132506990543048),(1151,125359426838732),(1152,1026944424863801489),(1153,106115020226720),(1154,9298217465177468952718),(1155,76170628652458287555674268),(1157,123709823385745),(1158,129207314809030),(1159,76473561115163589048770715),(1160,1139540460647653546),(1161,1418651476888338446),(1162,123149664829473),(1164,1085497268139204777),(1165,869298094524833945),(1166,8670987639219748421766),(1167,12765709902292852490266),(1168,869287647553724561),(1169,29319845736440270149648410),(1170,53329938096157),(1171,106115020071065),(1172,1139544860908806325),(1173,139103993348301),(1174,106114751537206),(1175,869295894494970001),(1176,1026944420635943057),(1177,1414190210337841178),(1178,1139516820946133145),(1179,4888538615858992838079762366996633),(1180,53332287078425),(1181,1139536065151377561),(1182,1589839395724034140),(1184,940939013525403965817992208413),(1185,96768768655505),(1186,869298643206905910),(1187,15637733510),(1188,103366643761299),(1189,1085496717913841799),(1190,1013416031648391321),(1191,123709823778905),(1192,130307229155533),(1193,284744042757759830836367278102),(1194,869296444452053046),(1195,12765561280205473407007),(1196,1697892797673570336),(1197,10551947455322220896270),(1199,869297544366366874),(1200,132506990280809),(1201,85771571437601),(1202,1585381974309797920),(1204,1139544860908806301),(1205,139102919499930),(1206,9298240006267967594643),(1207,9298240006267967594700),(1210,277331515939597768003812868140),(1211,517249969260297448407461202620828797698114),(1212,32947139632030936394186758),(1214,120410079993883),(1215,37783211921949165929889821),(1216,1139543212648267957),(1217,3039579),(1218,98416425255046),(1219,114360484946062),(1220,132506990485703),(1221,8412701700842472407194),(1222,1139516821147566234),(1223,1085496717980950733),(1224,8412584596254762442891),(1225,1085473625417687185),(1226,102815746965650),(1229,13960077451),(1230,12987070831177367224352),(1231,1085492869623152800),(1232,11806208973588706598929),(1234,106114214789273),(1235,37782916796570231252451357),(1236,11409891470),(1237,132506923581645),(1239,11806479192865622130720),(1240,11806479192865622065184),(1241,103366643843242),(1245,129207784661162),(1246,1026944424931369117),(1247,960671696029296940649682370594),(1249,8412728729038245593245),(1251,15772115115),(1252,124806650757288),(1254,106114214731921),(1256,8412701696994047139994),(1257,16913399932),(1260,8412584591307564245127),(1261,98967590600734),(1262,8412526042313250930856),(1263,1085470876840091821),(1264,842269349062525062),(1266,864790096045736000),(1267,9298244509318241452204),(1268,986399381686542483),(1271,139104395583661),(1272,842269349196808334),(1274,1139543212648366256),(1275,8301958174457740894356),(1278,72846451628422881728651424),(1279,1135028616763613340),(1282,1026944424327389329),(1285,1053944579802652841),(1286,1008892088638775327),(1287,1139516821147680944),(1288,708154901664426648692720926751),(1289,1916958),(1290,132503232192542),(1292,1135026959375114270),(1293,129207314808974),(1295,684613670324084766),(1296,869298643206905886),(1297,128104850071694),(1298,1053962173062168714),(1299,10551947467966604615705),(1300,1103511113872875695),(1301,869293696008462390),(1303,76473450448210498046886069),(1305,1058471271455735950),(1307,72846414644858892733243558),(1308,130305752514731),(1309,9298244509314483323048),(1310,16175112368),(1311,11409670278),(1312,8412584591307564245134),(1314,1058449279075877039),(1315,981870491076845706),(1316,1085473625417834557),(1317,68915893012529460567990440),(1318,8892393622247847624847),(1319,103366643605651),(1320,1135039055613829232),(1324,990912328102273181),(1329,309521584070576447957808676896),(1330,132506722246832),(1331,925726),(1332,1966110),(1333,11437499272096421175318),(1334,4624946528543837732261119401361561),(1336,86446239720617418101612558),(1337,132504104698040),(1338,15704997946),(1339,96768767647783),(1340,1008905284121591904),(1342,70729023428980979902242951),(1343,119857236893723),(1344,96722736381154319414001696),(1345,123155504037921),(1346,9335137989217175961781),(1347,98967590600806),(1348,132506721845393),(1350,6899875013319594303622),(1351,94018513068170),(1352,96768768680071),(1353,122408351372412926619615298),(1354,76171219020335034714685615),(1355,123315045737123898500644930),(1356,846779546430816403),(1358,129207382007955),(1359,117570471193471488694116358),(1360,1058474020235247817),(1361,123709554950289),(1362,4888617825280942901733359482241056),(1363,833262699832221841),(1364,11437733493362508881970),(1365,117570471175457090184601610),(1366,128104917229738),(1367,1026944424864317652),(1369,1966314),(1370,11806461178467179749408),(1371,1139543212648169648),(1372,123709823656081),(1373,1135026960918650973),(1375,128652659474566),(1377,12550774955),(1379,3288653839),(1380,70427898814747242390536340),(1381,14020088509750865256508),(1383,132507057856682),(1384,1058442131310518414),(1385,1917048),(1386,2398324455051618361358),(1388,123314123386407213708361757),(1389,132506990280849),(1390,1062978719843836077),(1394,11806974655895244832800),(1395,8154420235271450837128),(1396,65289853400915678606860424),(1397,1080962878159519856),(1399,9298212975316300472413),(1400,6862891410292029530143),(1401,139104395731117),(1402,9334921798841265389721),(1403,131953476337832),(1404,869298093987930257),(1405,123155772473377),(1406,869297544030847121),(1407,1876081),(1408,16107700288),(1409,85772108308513),(1410,810742502202146832),(1411,1053965470992777249),(1412,869295894763380881),(1413,129207314825370),(1414,9298140900131283918875),(1415,1085481873164558512),(1416,1080949682677350433),(1419,12953460905),(1420,1966200),(1421,15033311328),(1422,16107962464),(1423,16913350780),(1427,15704752156),(1428,15705260122),(1430,869295894897729693),(1432,16175112385),(1433,869290946692645017),(1435,131951194357894),(1436,1080925489730166817),(1437,105559962165281),(1440,1085492868750590150),(1441,1135035759427330109),(1442,10552181674938504306717),(1443,120960977428627),(1444,1026944424797216971),(1445,1058471271858905291),(1446,981868287690530839),(1447,309521584070553915114117136413),(1449,7121276475151249309848),(1450,2535585955985303143781221217329166),(1451,16174817457),(1452,123709018079385),(1453,68916298710278198766231688),(1454,27808651491857247890653213),(1455,8265010643115799937057),(1457,96720965439677298989531168),(1458,1171591),(1459,132506990272657),(1460,106115422871725),(1462,10551803340134145040398),(1463,14161445043),(1464,1139536065151049873),(1465,96216797986859),(1466,9335137998015013806255),(1468,1085496167688249552),(1470,9335137998013335986347),(1471,1085492869623152844),(1473,1080949679992610849),(1474,837753097937174585),(1475,105565598990393),(1476,8855419042361449373723),(1477,129205167079578),(1478,15705309280),(1479,130307833176253),(1480,1008909682435948601),(1482,131956428562528),(1483,869295894897623185),(1484,869290946961055897),(1485,1058442681200779432),(1486,96718677800160054364004384),(1487,792729752960090246),(1488,1008912431550955553),(1490,94909974291527954891882522),(1492,16106971166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2430909,get4 s2430909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2430909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7840c381750cf1 0x47c17482cc830f 0x9c4154804683c3 0x219c168404783be) (w 0x7f650f86d683bf 0xe243d48aff06a1 0x44a101cab30446 0x6fc446411384b6)) (q (w 0x8561588b4e8427 0x155a10dc1c9145d 0x292210ec2cb116e 0x67c050421f854e) (w 0x1abc0b686d0844b 0x9262248422847b 0x155a136cb710cb9 0x9d629c85d3104a))) (q (q (w 0x9f618a80ab0e11 0x5fc393865d0d3e 0x1afa0bfc18b0312 0x12340c4c69f02ce) (w 0x5fe33f817f0e5a 0x5b40b4826d0e59 0x5fc0c5c6bf0e62 0xa0e402872c84db)) (q (w 0xa16136869f091a 0xcdc144c19512a9 0x197448a8727062a 0x9b434f848d050a) (w 0x1c9a0bfc16502fe 0x1cc45b8891504fa 0x9b40c5869e84db 0x62c0c4867e8317)))) (q (q (q (w 0xc5404b85628313 0x5c439687270e02 0x19fc0c486bf02e6 0x5fc0b287310316) (w 0x15a407e89f6812f 0x19fc39684ab066e 0x1a6c0b78177062a 0x5fc0b287310d7e)) (q (w 0x1c220bfc0970cba 0x5a435f41899666 0x25c32e817f0d3e 0x4561c08114812f) (w 0x19720bfc9250e59 0x5a433f872d1202 0x1cc435f816702da 0x5fc34f418b8d3e))) (q (q (w 0x5a4551865c82ff 0x1afc34f816502fe 0x19740d0870884db 0x5fc34f86bf02d2) (w 0x3fc515814684fb 0x9f415f80f901fa 0x197413685690766 0x1afc0b381690cfe)) (q (w 0x594398818b02fe 0x185439340ff8d3e 0x12c207fc69f01fe 0x1c9a0bfc5690fca) (w 0x1c9a0c5c915125a 0x344515826d922a 0x1a40bf818a84fb 0x594398809f014a))))) (q (q (q (q (w 0xcec39340a581fe 0x26604c8165122a 0x2642b48ae91409 0x3fc0b28731075e) (w 0x9b41868a2a8133 0x1cc408587d50136 0x24c413e80ff02ca 0x1cc40528099013a)) (q (w 0x251204cc0ff02ca 0x24543938333139a 0x3fc4988099012a 0x1b7a04ac73102ca) (w 0x13c05d809b8046 0x59418c810a814b 0x1e603c870882ff 0x62e39389311229))) (q (q (w 0x1cc403080a71456 0x3fc0bf80d1012a 0x1f4384406182ca 0x5fc06680610dbe) (w 0x56a030c0ff0132 0xb045158945028e 0x3fc0b28731057e 0x1f8a04ac0fd01f2)) (q (w 0x56c04cc1eb051e 0x2814245888f014e 0xd2c07f81650e62 0x1c9c03080fd122a) (w 0x5fe2b48914828f 0x51e3938731028e 0x1c9c0a3806902fd 0x2520a3c0ff0e62)))) (q (q (q (w 0x3fc0a3895500ce 0x25540c5409580c2 0x18407f873100ce 0x4ac04d809c828f) (w 0xa3c3f1831d03d6 0x223c0aa815b0176 0x3fc04b8165090e 0x3cc0a38323122a)) (q (w 0x2940a9409780c2 0xb045158945013a 0x3cc07f8165057e 0x223c04c80a68137) (w 0x245405d8a0511d2 0x3fc0b287310dbe 0x26c393809701e6 0x8c03c8061028e))) (q (q (w 0x27c50289148047 0x26c39380970046 0x51c03081650e62 0xb0c0f580a68047) (w 0xc8c48a8a0500f3 0xeec0a380610e62 0x594011810301a6 0x2be204bc0ff012a)) (q (w 0x1c9c1608a2b128a 0x25401183bb012e 0x8e07f816500c2 0x3fa030c94504d9) (w 0x3fa04ac7311262 0x254011803700c2 0x3dc4968332806f 0x59404a89150e4e)))))) (q (q (q (q (q (w 0x412030c023006e 0x245439383190512 0x59407f8061012a 0x3ec515833280c3) (w 0x18407f816501a2 0x25401b89150e4e 0x6244a240238046 0x3fc0b28037866e)) (q (w 0x5dc1cf872c80c3 0xc440ad806b0d7e 0x594398806112aa 0x1a6c011865d01fe) (w 0x8c34d40618046 0x25545cc870880d7 0x26f4141865c812b 0x18401180ff0e62))) (q (q (w 0xa0c245802c812f 0x1cc4030806b012e 0x186011865d01fe 0x12ac0a88095066d) (w 0x5dc396869b02ca 0x184011865d0d7e 0x3f401b406b81fe 0x8c0b2869b00d6)) (q (w 0x1afa011c0ff00c2 0x1c541f4865d02de 0x59439884ab095e 0xc64011867f01fe) (w 0xdc43a872c806f 0x1f5a011c0230cfe 0x145a01bc1991192 0x66401b87150916)))) (q (q (q (w 0x1864e184aa806f 0x1ae2ed86470aad 0x2b6c0e588410c71 0x20411d83df1512) (w 0x25e4f78092812b 0x2660df81ff1135 0x152a04dc59d0c81 0x24a04ec2b112b2)) (q (w 0x7c457340a593be 0x802053c419020a 0x6c14f40bb84b6 0x2cec3c9401b8542) (w 0x3f65d0881281f7 0xdec15f82c1001d 0xafc160800c81ff 0x4ae29e8092820b))) (q (q (w 0x4637881770021 0xc540a3cb5f0125 0x55659989da82a3 0x5fe34581670d55) (w 0x12240bf8a050db5 0x5940bd8a0d090a 0x12340a8863a82ff 0x1b6a0bfc17f02a3)) (q (w 0x63c366817b07d2 0x5440bf81650912 0x62e58186c88313 0x5460bf81510312) (w 0x6a20bfc26115f5 0x5460bf815102ca 0x5fe094812d0dbd 0x4020c4ca230d75))))) (q (q (q (q (w 0x23cc3b540338066 0x208c10141f190e2 0x13041a78349097e 0x7fe0e481c30986) (w 0x1b32136c8f70f49 0x2cc4101427d823e 0x70c1a78349097e 0x9f431742838392)) (q (w 0x88c276838103f2 0xb840e184bf0392 0x115c26184c50ac2 0x9f63c0874910b2) (w 0x1e94142c5110f41 0xa0c18d848304fa 0x13142b081c70392 0x9b213ec8590986))) (q (q (w 0x130c25f827d050a 0x1e04386874884db 0xe341e2823f0a86 0x149451e80930446) (w 0x12fc28882030f4a 0x130c260834f0692 0x9b438381ff0f22 0x7240e181c7150e)) (q (w 0x70c0e4828313ca 0xf7c5824223838e 0x80c4f28525031a 0xd2425f81c90506) (w 0x13041a781c70386 0x88c0ff87910986 0x70e2e0888a831b 0x5ea0e3c18d16e1)))) (q (q (q (w 0x7260c68181005a 0x18ea0ffc6e70de1 0x27840494203895e 0x7c4438873e8447) (w 0x1e1c287878283e3 0x4600885e684db 0x9f636081730d01 0xfd442884470779)) (q (w 0x10344284283831a 0x6340cf832f095e 0x249c5208092850b 0x6340c8804f0676) (w 0xc444d2800c8513 0x1940c88153061a 0x3e4144818d0fe2 0x19600280e701ea))) (q (q (w 0x3dc0c881ed0675 0x264207ac00501ce 0x3d448d80f9831a 0x3d600280e701ee) (w 0x3d408580630209 0x19400280e70322 0x17d41994063831a 0x2c5c00640f58322)) (q (w 0x3cc0c8833301ea 0x14073806301a2 0x6444d24063831a 0x18c07c800501ce) (w 0x79c0f6823680c7 0x3e40a481050216 0x15402781910622 0x41448d40f3831a))))))) (q (q (q (q (q (q (w 0x24c0c68239049a 0x18c027805501e6 0x13e00280e700ca 0x2772031c18d01a9) (w 0xd42032c18d1732 0x63442340d5831a 0x3ce0c6884a81cf 0x22ca07ac18d0fe1)) (q (w 0x63442f40f7831a 0x42e0c688d881f3 0x23520a4c18d1125 0x63442841e7831a) (w 0x8de0c688fe83db 0x3a144c18d0ad1 0x634006400f831a 0x260c68008801b))) (q (q (w 0x267a145c18d0bfd 0x63423e4293831a 0xa760c68716852b 0x262a154c18d091d) (w 0x6341b542ad831a 0xb360c688d0856f 0x276216ec18d1275 0x63442242f7831a)) (q (w 0xc5e0c684d28613 0x292a18dc18d13b9 0x634498431d831a 0xc8e0c688ee8643) (w 0x1922194c18d13a1 0x63420e4331831a 0xd260c68b40866f 0x14121a5c18d0c45)))) (q (q (q (w 0x634427434f831a 0xd960c68b4886a3 0x2d2a1b5c18d10c9 0x6344784385831a) (w 0xe7e0c687148713 0x20da1d1c18d0d75 0x63453643af831a 0xef60c686da8767)) (q (w 0x27f20cec18d0339 0x6341bd43e1831a 0xf4e0c683d286f7 0x10e2206c18d0921) (w 0x6342804417831a 0x10be0c684bc883b 0x2002209c18d0825 0x63424c4439831a))) (q (q (w 0x111e0c68a32887b 0x2aba1b6c18d06d9 0x6341e7447d831a 0xcbe0c6832e879f) (w 0x8aa0c1c18d0305 0x63409f422b831a 0x8060c68200827f 0x14a016c18d0059)) (q (w 0x63401b4053831a 0x1860c68060806f 0x2dfa05dc18d0175 0x6345ad4485831a) (w 0x3fe0c680fe890f 0x622082c18d0209 0xc040894189831a 0x28ea089c25b0672))))) (q (q (q (q (w 0x494077418d8426 0x552092c39b01da 0x5560c88b99124e 0x84e19f83410a5d) (w 0x1db2245c25b1529 0x192247c0710b7e 0x124612d8291124e 0x2ad411f82e10401)) (q (w 0x27224cc2b10656 0x133c17082a9119a 0x13dc293820106ea 0xcfc1a0853486eb) (w 0xcfc19e87e08683 0x1a140868148894f 0x1b140fc80dd05a2 0x286c01385d709e2))) (q (q (w 0x1b121c9c393071a 0xe4c3b684a7894e 0x17242bc860114d6 0x9c41a0862d0c56) (w 0x84a1c9c003116a 0x2d8c2ec87790ca2 0x2dd43bd86c502ea 0x974331825b0eae)) (q (w 0x22d42a1808d0a56 0xe4c3a082070006 0x150c291802482eb 0x4344604025916a) (w 0x1db41c682ad09e2 0x15e430083d7094e 0x9c41a0862d0c56 0x22d40ba80250e82)))) (q (q (q (w 0x14aa0bac70f0006 0x961038aad004a 0x96c3ab82b10ef1 0x960ba870f004a) (w 0x119426f8aa10ed9 0x6440fc86a5115a 0x14ac19d8aad0ef6 0xac43ab825b156e)) (q (w 0x5d4153833d0ef2 0x1dea109c0250e82 0x21f418784f3134e 0x288a156c25b0636) (w 0x22b44fa840d091e 0x64436286a5055a 0x96c431833b02ca 0x1de427d82b10eae))) (q (q (w 0x5d4153833f067a 0x1dbc1e280250e82 0x1de2012c21307b6 0x5d40128685056a) (w 0x14443b940258e1e 0x1dc2012c771004a 0x1ca401287750a1e 0x5d61818a98804b)) (q (w 0x25bc1c683ad004d 0x27d4511887c8427 0xf0c210810a855b 0x234c09a410b871a) (w 0xfd4166430388a6 0x1c6c1d142cd81aa 0x246103809113e2 0x2e6a03fc3df00fd)))))) (q (q (q (q (q (w 0x5bc3614207837e 0x5be0c386830cc2 0xcf622e893d1339 0x19ba010c3ef0041) (w 0x5b40b48797038e 0x71e35886d31622 0x107416880711225 0x11ec27884eb03f2)) (q (w 0x25b41c68803038e 0x4a4060810d1566 0x4c43a782710da6 0x30600188b50e6e) (w 0x71e18683cd0665 0x79a19fcb0b1565 0xfe419f434186aa 0x5c442a40c18182))) (q (q (w 0x2baa19fc2af01ba 0xe7a1c9c2c1057e 0x64c03083cf0876 0x246048809280c3) (w 0xeb63a78b8912a5 0x12b2045c08b0281 0x81a0a0c3bd0912 0x942b74207849a)) (q (w 0xf5e01285ac879f 0x178a1a1c0250685 0x944304421804a 0x119601285ee8877) (w 0x462244c0250ad5 0x9402d4119804a 0x123e01284b880b7 0x2a4a253c02512e9)))) (q (q (q (w 0x9454b44ad804a 0xf6012803c896b 0x2a7a25cc0251555 0x9456c44bd804a) (w 0x13060128976897f 0x482059c0250165 0x942034121804a 0x10b6012842c880f)) (q (w 0x23a03bc02500ed 0x9413a408f804a 0x96012812484eb 0x17b2092cb390ec9) (w 0x2c02744c38106 0x13e506818a8017 0x142032c29100c9 0x28343ee418b94fa))) (q (q (w 0x6fe0df81d68523 0x20c00280551039 0x16041838f056e 0x1d8c3a68b9d0f89) (w 0x72202ac7c70e6a 0x20e23c830908ea 0x2472002c0050125 0x140db8005153a)) (q (w 0x122421d41b791a6 0xa8429d82730393 0x1f603e809284e7 0x12ba102c2050125) (w 0x1a421c7c4ab0612 0x5e40b887970642 0x1d943698b830b72 0xb8c17281aa82e3))))) (q (q (q (q (w 0x165c2e688dd05a2 0xeb20bcc27102c2 0x6aa157c2af01ba 0x116c20343218086) (w 0x127c25183610026 0x162441880ef01da 0xa8442d80410b8e 0x10606e8173048e)) (q (w 0x128c009811d0049 0x3bc0af881b093e 0x5cc2c485771062 0x14b4491401381ba) (w 0xd0c13b811d08b6 0x16042c185bb0912 0x5405784090196 0x5cc07780ed06ce))) (q (q (w 0x9cc05940af8502 0x47400c845b06be 0x57c40d849f0946 0x16142c585950c26) (w 0x153c1518281015e 0x4c31e85c7113e 0x10ac0b980dd0082 0x14ac0f982c48027)) (q (w 0x15b200cc33b1206 0xe340db40418912 0x62013c027015f 0x594481401984b6) (w 0x1b4c1ef80188167 0x18ec54184fd0a1e 0x5cc074849b02ca 0x2ccc58240198126)))) (q (q (q (w 0x5940bb892710ba 0x554049849b1506 0x32e24d8a830126 0x258a03ac0750125) (w 0x126c40980cb8196 0x8340df88a681d3 0x476264853081db 0x55615a80dd10b5)) (q (w 0x6fe40a88c505a1 0x2ad2123c27102a9 0xb42139c8dd103e 0x171c2e8881514ee) (w 0x7e40ef888a84ef 0xfc421481c883bf 0x127c2508397008a 0x20c40b08957094a))) (q (q (w 0x72622f85770c02 0x8d415381cd053d 0xb4417081f9066a 0x9c42e385d111ba) (w 0x69e49b81a6846b 0x115c22e89810ea9 0x1d6408f873e8503 0x93c1268812853f)) (q (w 0x39401883ba849f 0xd8657886c08687 0x2c2a0a3c49b028d 0x24a1b3c3f90252) (w 0x222458443ad972e 0x24bc0e3867a880f 0x2c0c541840702ca 0x24a0e3c0190936)))))))) (q (q (q (q (q (q (q (w 0xcb433d81e51286 0x640e38147061a 0x126c5418b03080e 0x9c422e86548033) (w 0xc543408697023e 0x1a220a3c2e105fe 0x9941bc41c7803a 0xa4c0a684330826)) (q (w 0x225a0a6c3db105e 0x17c2132c06304b2 0xa457e8167154e 0x96400c81c704ca) (w 0x6840b2853d051e 0x3cc255402980c6 0x5041f183e9046e 0x5ea014c1650052))) (q (q (w 0x2912014c029006e 0x16a426c40f385fe 0x2c6c26381af06c6 0x18d4298854b0a9a) (w 0x29ac2e185c10c4e 0x1e74001853904e2 0x7643cd8545056a 0x1d1427081c70382)) (q (w 0x3ce5c6825901e6 0x3cc58e8b531325 0x13c364825901ba 0x8c0b280291506) (w 0x660498019038e 0x21345598add0765 0x12bc2558151016a 0x52c32f88b502ca)))) (q (q (q (w 0x5a433986650cea 0x5444ff818f0b1a 0x6401b84350956 0x12ac04181650046) (w 0x5340b28019086a 0x640d4800302ca 0x248400c402982ca 0x194049404f82ca)) (q (w 0x20e57c801880cb 0x64041830d00c9 0x5b453c4065879a 0x2b42041c5f113b6) (w 0x143404987950102 0x3ce0b2812a816b 0xc2e980750c9d 0x2bf42be836108de))) (q (q (w 0xcb404186d70626 0x8c0b282a70582 0x1b2407982e10032 0x8e03286990052) (w 0x8e01181650759 0xa4032804f0105 0x8b412f8ada809f 0x163203ac0f3009e)) (q (w 0x1d4011806502da 0x8c05a87968047 0x2cc014804f00ea 0xa45d08023879a) (w 0x10bc0198008809f 0x1134312403381ca 0x2c008406582ca 0x8c57d801901c6))))) (q (q (q (q (w 0x19a4510400b8052 0x1d657d83110582 0xa401180650031 0x2e6400740658016) (w 0x55c0ad804b0022 0x59403282c100ea 0xa40118afb0032 0x2e64019404b809e)) (q (w 0x2bec00c81650096 0x24c02780290046 0x4b409480108097 0x39401a408395f6) (w 0x89c0824035886e 0x108c1fc83390022 0xdec081807506e2 0x10dc01a800b0106))) (q (q (w 0x640b282950902 0x13c014802315f6 0x8bc07f40838096 0x108c0a983a707f6) (w 0x124c1b883150492 0x2ce1a28347086e 0xec16080650125 0x2bec00c81650166)) (q (w 0x12c02780290046 0xce201dc00b0106 0x2c01d810100ea 0x640148023009e) (w 0x93c049404b82ca 0xb040258a7900cb 0x594005803b0202 0x32c014804f0032)))) (q (q (q (w 0xbdc049400b8046 0xc4419c800b009e 0x2bec027800b0066 0xa4011801902ca) (w 0x2400680108017 0xc440328332801b 0x3340278165001a 0x8c00c8afb0016)) (q (w 0x5944d240118052 0x24a008c0110032 0x44160800d1732 0x2bec00c800b019a) (w 0x2e0148023009e 0x4622089831149 0x66034807d013d 0x354004835906fd))) (q (q (w 0x422011c06900ce 0x594018834300f2 0x204a014c0e50016 0x2c0b28029095e) (w 0xa600581650406 0xce00581650405 0x12c41cf814f0069 0x40c0698022806b)) (q (w 0x204c01883430212 0xa401980e5006a 0x48a011c00b02ca 0x2c0b28023095e) (w 0x204c01880188047 0x59421a80f50246 0x5ba00cc0230016 0x18ec011c17d00c6)))))) (q (q (q (q (q (w 0x12aa00cc00b0032 0x204c0c08435073e 0xddc005816502de 0x18c0be40298032) (w 0xa401880338c76 0x2c01140298016 0x6406981ec8047 0x8c21a80e50206)) (q (w 0x12aa018c02902ca 0xeec081803101ae 0x59401180e5086a 0x24a011c029000e) (w 0xd0c16181eb1156 0xa40b280e50212 0x2c01188130c76 0xa421883d28053))) (q (q (w 0x64011863b1026 0x14340b840198016 0xa60b284ae8047 0x2c07d850f0249) (w 0x204c1ef80fb172a 0x1840c040318016 0x2c01883dd02de 0x5bc5ac88128063)) (q (w 0xa201ac00b02ca 0x22bc04940298062 0x14ac51184de8077 0x5c4049825d0102) (w 0x3ec01880350a1e 0x7fa025c00b0052 0xd1401c807b090e 0x59401481230096)))) (q (q (q (w 0xc401a80190016 0x2c1c12e80228033 0x24c04087190146 0x10c406a806902ca) (w 0x48c0188035086e 0xcc0058019086a 0x2e018800b006a 0x2c1a00cc9cd0a65)) (q (w 0xc3400c40238936 0x1c7200cc0230622 0x594199825904ce 0x14ca014c0230032) (w 0x98c01482bf032a 0x1b4200cc0230032 0x6600c868f02e6 0x6433681770da1))) (q (q (w 0x2fc0494019847a 0xb540a486108047 0x1e145488a23066a 0x66c0d3818d155a) (w 0x44c5b4848b017e 0x1f1c248825b0c52 0x1d34138803c8053 0x1e8c37b87c70052)) (q (w 0x1abc36887350936 0x6c43c240298922 0xc5c0e48411019e 0x37c19a8107171e) (w 0x246429580d901c2 0x251c11a80eb0582 0x62c088889903ae 0x1e8c37b874d00a2))))) (q (q (q (q (w 0x96c3e286d10032 0xa404b84910d5e 0x2bd439a8ab30126 0x24c12d8029012e) (w 0x10141a440299566 0x107c43f834f07a2 0xa407a84370862 0x10ac3e240298006)) (q (w 0x2aca018c0290d1e 0x8d43a6403384b6 0x20c429b810d11da 0x128c3fb847b12d6) (w 0x17c29583c5062e 0x1edc28787c10006 0xa434782b50066 0x6401887c50e6a))) (q (q (w 0x1c440d86d0806b 0x128c1e282190073 0x18fc31e83d91062 0x1f0401a84cf0a9e) (w 0x643db80330a1e 0xa434787c5056a 0x4fa01ac0310e6a 0x96c295886303e6)) (q (w 0x2ac33683cb0f82 0xf1401a8aef062a 0x1a3c01c8734807b 0x2c3c55940398052) (w 0xe41df83950066 0xf424f861307b2 0xd400c83c51336 0x79418a88628067)))) (q (q (q (w 0xd6c0e581d700be 0x96c11d823900b2 0x184c1ec80391566 0xa400c80330946) (w 0x289c3684033806a 0x117c24f861307b2 0x1cd400c80330d5e 0xd43c280290d1e)) (q (w 0x92014c0930062 0xa8c251849f002a 0x161c2e2860901de 0x10ac15a85990b2a) (w 0x158c1708ab4802b 0x1fdc30985370bc2 0x25a43e340258946 0x12b2018c5370a72))) (q (q (w 0x6e417c824b0792 0xa8c10b826f03b6 0x17842e482fb0542 0x214c2a687f70c7e) (w 0x1e8c37b874d0062 0x1d8c00c851d08ae 0x1792018c6af0052 0x128c17d854f078a)) (q (w 0x170441885d90c6a 0x14743e08a6b0b8e 0xce01487630032 0x176431a85f305f5) (w 0x1b4201ac0290032 0x165400c8ac702c6 0xe601a85c10546 0x132c210861909b1))))))) (q (q (q (q (q (q (w 0x1fa42a7835f03ba 0xa8c01c832b0bba 0x941e280350b82 0x19f4234846d0f8e) (w 0x115c3d180330062 0x1d8c00c851d0f82 0x132c26c40318052 0x24a43a6888b03ba)) (q (w 0x186429584150a66 0xe6c3e38421012e 0x14e4267835f078a 0x153c29d84a30a6e) (w 0x17043f488310a9a 0x1e8c2ec85dd0bbe 0x6428e87c108ae 0xd2019c0290ec6))) (q (q (w 0x171c2e0883112ca 0x15ec01a40398032 0x6c1e28537099a 0x15b42d380250ac6) (w 0x1bdc138888b03b6 0x14743e080390f46 0x9fc01487630032 0x1a3c06e86d0806b)) (q (w 0x220c295837d020e 0x150410d8299078a 0xd43a68929004a 0x1d8c00c851d0f82) (w 0xd611f80d90052 0x20ac31c83a908a5 0x14e409787f7078a 0x1f1c577887700aa)))) (q (q (q (w 0x1f0422b81c5006a 0x85c17080310a3a 0xcc17d8763156a 0x15201ac0290032) (w 0xb842998097014a 0x14743e08033156a 0xd401487630032 0x1542028a58806b)) (q (w 0x1d8c00c8aef10ee 0x41a01cc4570052 0xcc407a85630836 0x37434780390a06) (w 0x136c0fa81f30da2 0x36422b852b1056 0x2ad417082fb047e 0xe601487630032))) (q (q (w 0x1fdc29c80250f8d 0x115c01a8039078a 0xcc018851d0f82 0x9601487630032) (w 0x23aa018c3c70495 0x22c4049403384c2 0xe609c8092806b 0xf63ad80ad0d85)) (q (w 0x1f8a025c2e90cb5 0x13e5798201061e 0x1b02028cb630125 0xa43ca40559502) (w 0x1663f7877c8053 0x5d2023c325008d 0x94404c405f824e 0x19628880fa80c7))))) (q (q (q (q (w 0x152033cac70545 0x3c0064055973a 0x202c110831a801b 0x1f4c17488dc80d3) (w 0x9ca03ac7690e76 0xb24020407985d2 0x17142ec82d103f6 0x165c2cc85950b9a)) (q (w 0x38406f88110fce 0x1fac2a4407b90b6 0x149411f84cf1362 0x152203ec5390a52) (w 0x17843f489b10bca 0x13cc2ab864f0c96 0x1f629c82e900fa 0x242a041c0850985))) (q (q (w 0xf3c25a4099891a 0x1061788040813f 0x9a051c429097d 0xa5a052c40d01f2) (w 0x103c48740ab89ee 0x39c23e84530606 0x2b6002838d08ee 0x27e3d186f7013d)) (q (w 0x1d0c1f2886b0885 0x344010843e8167 0xe8c547828107d6 0x95c12e82310d02) (w 0x2cc09d83750026 0x2e1c24c85d90bf6 0x1b843a987450e4a 0x125446187430e8e)))) (q (q (q (w 0xa2c1c0820b0722 0x209c1c689ab09ee 0xb9c5ae4021916a 0x6244fa40b588be) (w 0x1f8c47d8257076e 0x13dc0558981068e 0x2fe45a8827092a 0x230c05f8b7d0551)) (q (w 0x1cac05a869f116a 0x230c0fc820b0e5a 0x22d4413838d0702 0x1e2c05a86b4817f) (w 0x172c2ec84990136 0x23ea04dc3e505a2 0x2ac2118347076a 0x111406c845707de))) (q (q (w 0x15dc300815f12ae 0x7e408f82d10ba2 0x13dc14583811186 0x9c445a88271356) (w 0x74425e89be8157 0xb44165827f039e 0x17042e583a3102a 0xdd42ec82570462)) (q (w 0x1dfc3c587830932 0x9c404d80ab0dd6 0xe041c68021017e 0x230c24a882703f2) (w 0xb32010c8b50416 0x8453a409b8abe 0x32e0108720817f 0x1f9c2bb823f04ed)))))) (q (q (q (q (q (w 0xac403880d19022 0x9143f340d7823e 0x119425c857300e6 0x116c0128429011e) (w 0xf141ef883f0cda 0x3541fe80d7077e 0xac442d855f069e 0x9cc17282e304e2)) (q (w 0x9608f86f70f46 0x205416881cf0641 0x562071c5c10b96 0x354026805701a6) (w 0x1361a782a9072a 0x13602680531449 0x9c4347802501ae 0x47c13982e1048e))) (q (q (w 0x135c1b485dc804b 0x15b4214802f0b7a 0x19ac03984b9011e 0xf141ef8353107e) (w 0x13403883bf0786 0x1e7c379807b00e2 0x24c01285110d1a 0x9c4158885b048e)) (q (w 0x2c9c17282e305c2 0x2ca408f827305ce 0x5e402482d0804b 0x1f9c2cb82450b9a) (w 0xbe08f82711022 0x176425c85bd0ad9 0x19b401780e3008a 0x1edc06b83bf07be)))) (q (q (q (w 0xac413887a30dee 0x9cc17282e30126 0x16f2017c381023e 0x172c2b680770bb2) (w 0x1bcc16884b900f6 0x144427383830f3e 0x38406f8025005e 0x9cc42d82e305ca)) (q (w 0x2b4c1588b29023e 0x2fc06582710042 0x2afa012c021171a 0x1c0c1e083f9010a) (w 0x25ac593831706a2 0x24c002810d0222 0xedc47287e6805f 0x148c4c3404d80e2))) (q (q (w 0x13411c88a703c6 0x2c9c2418565011a 0xbc13982e105ce 0xac404980050136) (w 0x24c4f7820d0e42 0x94569800508fe 0x1fd4010c021017e 0x47c15880d0804b)) (q (w 0x8e2026c271005f 0xcac11f8ac703be 0x13403880e30bb2 0x1f6427087a70f72) (w 0xac413982e505c6 0x136138826d023e 0x14e2e085cb037d 0x90c250845b08c9))))) (q (q (q (q (w 0x1764304832b0a3e 0x10a4017807100a6 0x14743cf86f3084e 0x9cc171804d0a1e) (w 0x1f6441a82710562 0x2c6458e826d023e 0x17b2012c021004a 0x140608083112a)) (q (w 0xd0407c404d871a 0xbf459b81b707f2 0x134287851d0fbe 0x2c643ec88350562) (w 0xe3400288b50716 0x2acc0108025163a 0x112c0f040218042 0x176c2e585fb0c8e))) (q (q (w 0x1002012c2e90bb2 0x2b2c022835d072e 0x19144ab899d0942 0x17442e586011062) (w 0x2aec08f8b5500ea 0x1d4c3e982e90f16 0xb3c4be855a808b 0x17642ed85cb0c8e)) (q (w 0x115c17e81b6809b 0x11c2e586450ab6 0x1344d789b10e76 0x13ac27884f303f2) (w 0xba40498045071a 0x22d43d787530fa6 0x25842a5404589c2 0x13cc250860d0fd2)))) (q (q (q (w 0x109c28985550982 0x11e22e87f30852 0x152c26a8031091d 0x192c41887e90942) (w 0x144c11f80470c9a 0xc622e87f3084e 0x191c41884c10941 0xc419585db0bbe)) (q (w 0xbcc17a84270852 0x11745c388910fe6 0x14e437087470a26 0xbf437140318e96) (w 0x1a82023c00506ce 0xbf402386ed042a 0xc43a1838d0e4a 0x11427087550126))) (q (q (w 0x2b1c40a40318042 0x2e942e785c5005e 0xbe13884f103f2 0x20545d281db0641) (w 0xf642e485791022 0x9cc17282e304e2 0x255c1c0802e808f 0x24c27080470c06)) (q (w 0xcac07185d8805f 0x2e7a029c2b10fce 0x91433a808100fe 0x10a421081b903b2) (w 0x116c22c848f0a9e 0x8fc023802f0c7e 0x9cc17182e500a6 0x24c39e82710562))))))))) (q (q (q (q (q (q (q (q (w 0x1efc58687b30e0a 0x11427088b50f1a 0x6aa017c0310042 0x10c10782b90576) (w 0x146c01288910e5e 0x11745aa883b00f2 0x961748539023e 0x2742ec84cb0385)) (q (w 0x1e0c39582b1173a 0xbc01282e90a72 0xc4010804509c2 0x7c40868272805f) (w 0x6cc1fc83671616 0xca2023c00505fa 0x43407880538abe 0x155c3278579059e))) (q (q (w 0x11c39e88c705d2 0x13ac27884f303f2 0xbc4c78093071a 0x8445a80450062) (w 0xf6411f8a10805f 0x146c32781f9003e 0x24c17485390ba6 0x16403c872c803f)) (q (w 0xbc3a2879b0f3a 0x16744d740318042 0x13c427981f9009a 0xba4018838d09d6) (w 0x22d401787450f3a 0x94136402f8042 0x1459b40259632 0x274c012896d0426)))) (q (q (q (w 0x138401088b50fea 0x960178b1d005e 0x2b4a010c021163e 0x22ec04f402f804a) (w 0x46c08b836301c2 0x12c42a88910bb6 0xac45ce8079013a 0xbc29c872104e2)) (q (w 0x9453a802105d2 0xca010c025171a 0x2b4c012c8a90516 0xbe58c87d30042) (w 0x582018c0250041 0x284535403380e6 0x1d542e0873d008b 0x28e444d4047875e))) (q (q (w 0x2994294855f09b6 0xcac212823f053a 0xaf402385d90bee 0xf6c28983af0d2e) (w 0x444139873c808f 0x24c02381f10d6e 0x8401780310eaa 0x11e1a588ea8063)) (q (w 0xc458f802104c2 0x105c0c9806e8063 0x8ac056404d8d5a 0x1a44157873680af) (w 0x15c3fa880900c2 0x1be55988b51256 0x1fd408f82471069 0x143c026868c80eb))))) (q (q (q (q (w 0x2acc3fa82e700de 0x1341398834809b 0x15c136811f00ea 0x2acc3fa88b51256) (w 0xbc010803113a6 0xc623c80ae805f 0x25040388a1b0f15 0x17ec2e5859516da)) (q (w 0x1362ed86470bb2 0xbc34a833f0e75 0x22c5b640578ea6 0x156c32783d90b26) (w 0x13e414488eb08ae 0x268411f852909e6 0x1ad43398111009a 0xf6c02b83af033a))) (q (q (w 0x84017875305d2 0x15e0358326809b 0x191c2aa845706d5 0x18da037c5db00d7) (w 0x2994267854b00d6 0x13cc037832b047e 0xf6c29c8b850fda 0x72c0fb881680d7)) (q (w 0x8c423983891032 0x286c013890d09e2 0x15a037c3db071a 0x7c45c387ed09e6) (w 0x15441ed806b075e 0xbc02685390042 0x47c22b801e80d7 0x1bc212868711d6)))) (q (q (q (w 0xaf404983db00fa 0x138428988b5054e 0x24cc08f8274803f 0xd8c0d184a70276) (w 0x1fa4254854b07da 0xe8425585cb0c8e 0x177422b84030976 0x15c21285d90bb6)) (q (w 0x7c02589af1122 0x14e427085130936 0x253c03e401f85d2 0x156422b83db00eb) (w 0x14e44d885db0c8e 0x2b2426f407785d2 0x125c4ff80d90832 0x1bc04940798d4e))) (q (q (w 0x155c32783d900f2 0x14ac21284f309f2 0x22d403e852900ea 0xa9c17485390aa2) (w 0x7c03b83db047e 0x134010802f00d6 0x1bc552804a80df 0x1ac174801f075e)) (q (w 0xbc010804d0a72 0x2c9a026cad3003f 0xf0423c807116da 0x28dc0f481cb027e) (w 0x17841ec89b1047e 0x115c1f385d30c9e 0xba41ed809300ea 0x8400f804d14ea)))))) (q (q (q (q (q (w 0x20d200fc02f0aa2 0x11c2026cb190562 0x24cc302811f0222 0x14541b184a707ae) (w 0xe842e587e90a96 0x100c2ec85dd0976 0x12c4d7889100ae 0x1fd4174880f009a)) (q (w 0xbc00f8b190a72 0x1c9a00fc0210936 0x209c1c687590156 0x1dac39f88b50966) (w 0x8600f8b01003e 0x1a8a017c467091d 0xa7c088838d00a6 0x12cc580873f021a))) (q (q (w 0x10c4bc404b803e 0xb4448f855501c2 0x1804322815f02c2 0x18ac32883d90af2) (w 0x6aa021c45d0c5a 0x152c024c0490566 0x21a43f482d1123e 0x1362cb85990b9a)) (q (w 0x15e41ad8b7305a1 0x1554212864f0846 0x1302029c45d067a 0x1ae250849f06ba) (w 0x222c1688049123d 0x18242e485790bf6 0x195417682eb0c26 0x129a024c45d04e2)))) (q (q (q (w 0x128424f839d06ba 0x36403880530092 0x131c026815f02c2 0xfc40218531099a) (w 0xbac17683ef07e6 0x1c9c13886550022 0x1cfc3ae86e508ba 0x24c28785110a72)) (q (w 0x19142aa40118ec2 0x113c16884570b96 0x7e4279872704e2 0x1d641c684f109d6) (w 0x1cfc45a804b0022 0x12cc3b480210a72 0xc43514011803e 0x1cfc14f81111296))) (q (q (w 0x1a0c1d786a28087 0x1cfc39382470296 0x1d6c02180210ed2 0x7c58084b30022) (w 0x12e0fc851a8093 0xc4278845703e2 0x1d644a5838d004e 0x1d6c1ed80430092)) (q (w 0x14e458084b30022 0x1cfc3b480210aa2 0x9a008c8b5003e 0x101406d401f878a) (w 0xa010c3db11c2 0x1282008c00b0022 0x1ff444f40318c16 0x1a1c3c68539056a))))) (q (q (q (q (w 0x12441f240438f16 0x93407e800c8093 0x59419d825304b2 0x3412c831a809b) (w 0x59442e89271666 0x2ae41ee836c801b 0x3404940538102 0x1e52006c36104fa)) (q (w 0x21b440e40198032 0x6445998a8680df 0x17a203ac9271732 0x14223808506ce) (w 0x43455988810ff2 0x304041844680ef 0x47c03b850f04da 0x6da03bcab3021a))) (q (q (w 0x107417e888708f6 0x15dc0b080711436 0x13c40fc82d10ba2 0xe3445a827109d6) (w 0x1e641a82070006 0x12841c085a50c11 0x9640fc87ff09e2 0x7242e8823505a2)) (q (w 0x38403a86ad08be 0x9c445a8b1d01be 0x143c34686f30f3e 0x1d641a8b19048e) (w 0x6ac2b880010b5d 0x237416882a50422 0xacc15585cd0b8a 0x57c42d85970b32)))) (q (q (q (w 0x143c3cf86f300ea 0x2c6441a827109c2 0x1ac4170891a8003 0x7e422e86330a36) (w 0x9c428587cd14a2 0x1d612386910726 0x246c27881150d61 0x237416882e103f2)) (q (w 0x1ee13885cd10d2 0xb441e081f900dd 0x72425085d1078a 0x1c449a86b1100e) (w 0x1ec2cb860b02c2 0x9b406f80e100ea 0x1e9c37d8271116a 0x2c6412386910726))) (q (q (w 0x165a037c207106a 0xe4c037815f00f6 0x2c6412380010d22 0x22d41368b1d040e) (w 0x2acc03b8079106a 0x600580930006 0x1e7c0b1801515a5 0x2cb200ac0dd0de6)) (q (w 0x8340ea81c5058a 0x1c411c823b01da 0x1408d825b002a 0x1244346811f1652) (w 0xa42888111164e 0x28c25040158002 0xf3c3de8b270946 0x8640398491078a))))))) (q (q (q (q (q (q (w 0x1e7c379866b0d1a 0x20c40b080710a22 0x37c07080dd0aee 0xa400a80eb046a) (w 0x56390800104b6 0xa024c0491699 0x20410c4015802a 0x96c00a806f87be)) (q (w 0x3da00ac0930002 0x1d64c7838d0136 0x2024c10d0092 0x1de45a810d00ea) (w 0x10c03cc3150175 0x22d402483e50922 0x540008077023e 0x22b40eb40438006))) (q (q (w 0x1d417e810b0286 0x218c038823b116a 0x2d32024c25b0676 0x221455d8491028e) (w 0x13dc156407781ba 0x8641e284a100ee 0x222c15388630092 0x73416885cf0b8a)) (q (w 0x1c411c823b03f2 0x8d42bb883102c2 0x96c00a827101d6 0x10e00180430002) (w 0x22d4024c10d00e9 0x10c00080150dea 0x231c177851a80ef 0x7e434f873d08ae)))) (q (q (q (w 0x26ec0bf8827036e 0x1ee03a838d05fa 0x1f6531821f0fe5 0x22b4177804b1135) (w 0x19fc24889550d3e 0x1174463807d1272 0x1fe39d825b0e7a 0x13c4fa8a4d1445)) (q (w 0x1cac03f825b09ee 0x54103800100f6 0xc45a80770086 0x22d403a40158126) (w 0x545c6810d00b2 0x32409e40438002 0x2e44155805b05c2 0x222c2c0879b0566))) (q (q (w 0x1cc1fe85c50972 0xb4433383170b9e 0x7e40e6806f0432 0x124411c823b0d52) (w 0x3740b0868900e2 0x16442bb80df01c2 0x1e3c12d823501d6 0x5439682710dde)) (q (w 0xc04980430002 0x240c5058068802b 0x59412d804d0672 0x5400080438126) (w 0xc6c037844c809b 0x59412d82071206 0x54000804d0126 0x1fd200aca750003))))) (q (q (q (q (w 0x43c019404d8002 0x5840248a708067 0x13e29c88b88093 0x13ac3a9875509e6) (w 0x1aa02cc38d104e 0x209c21687550a72 0xe041cb835d07fe 0x2cc41c8441093e)) (q (w 0x1643a183e510d6 0x165443486470c12 0x1d143a380490b2e 0x144c00188b509c2) (w 0x1a0424886a1002a 0x24c026872501ba 0xb0408340498002 0xbf409a80b703ae))) (q (q (w 0x1d5202cc49100ea 0x74c4138399009e 0x17ec32384430702 0x21ac25086090c16) (w 0x1d4c44c80590e86 0xf1418b82090862 0x1cc10c82390476 0x1a84024807102ba)) (q (w 0x37406f86810922 0x1c9437080d901c2 0xc45a84e10e8a 0x96c037865f002a) (w 0x126000804d0126 0x13e2aa85390ea5 0x175427987550dda 0x96c1c684eb104e)))) (q (q (q (w 0x209c1c080b280b3 0x13445a800100f2 0x13cc027405b802a 0x12841e28529009f) (w 0x1d0c02d875508ba 0x21a4323860900b2 0x22d43a285970b2a 0x13412d80150006)) (q (w 0x1d4a02cc0010126 0x184c2e482a3056a 0x1d54340845d0942 0x1d0c35380790922) (w 0x8ec22383c5039a 0x58c08680710432 0x96c024805902be 0x43a287250126))) (q (q (w 0x1d140068015009a 0xd6c05340018002 0xa1421188e7001b 0x6a421a838f120e) (w 0x89416e8061065e 0x1c9400080d90142 0x2b44a8896e802b 0x419b838d09d6)) (q (w 0x342114049916a 0x12ac14283d503da 0x8940298435095e 0x20d406c80010142) (w 0x2374170894c801b 0xf942cb85cd15ee 0x67c59980610d4e 0x55458c404d8002)))))) (q (q (q (q (q (w 0x401b83e480a7 0x400e805300b3 0x124006804d04e2 0x24c41a87f5040e) (w 0x614043400d8006 0xe24115864306de 0x286c486802708ea 0x761ed80051296)) (q (w 0x23ea013c00d0002 0x9843aa89ff009e 0x115c35385970c8e 0x41ed8485006e) (w 0x22d400689ab002a 0x12c5564015804e 0x96c1778a65118e 0x115c13080930e7a))) (q (q (w 0x16401b84850d3e 0xb400a80270142 0x126000800d07b6 0x11417082a714e5) (w 0x250439e404591ba 0xdc24282610d3e 0x191c2e280450e56 0x165c2cc85cd10d2)) (q (w 0xf6c016804902be 0x9c00a80590002 0x3445a89ab001a 0x2acc006c00b0006) (w 0x8641198aac802b 0x3412d8a3714ca 0x54049800107b6 0x240c0f283a28003)))) (q (q (q (w 0x96411d8ad1075a 0x18c2006c0930102 0x4534401587be 0x13dc4c4890c804f) (w 0x9c016c40d014a 0x179a01bc0011426 0xce42ea831f06ce 0x60c103825b1206)) (q (w 0xe340028001116a 0xdc0008a13004e 0x240c2fc831a800b 0x25c049825b0676) (w 0x15d433c4037804e 0x276c17086d71666 0xcec4818339054e 0x1b64049820704b6))) (q (q (w 0x23d4001800114d2 0x43648005006e 0xc61e28030806f 0x117c36c85290376) (w 0x29fc34c8097045a 0x282c1708a2113b6 0x96c19d89030672 0xdc014886f0126)) (q (w 0x1436386c90d82 0xfc01840058002 0x29fc1708ab708be 0x1e405d825b0d32) (w 0x5436386570126 0x1b0401384e1005a 0x7c47a40158002 0xad403e87f708ae))))) (q (q (q (q (w 0x1b6436b88a303fa 0x5400281910cf2 0x160008093004e 0x4341c6898f01e1) (w 0x9c40a586550d8e 0x1b5c36c869905de 0x22d4002869908de 0x9c00a86d90d82)) (q (w 0x284a002c0030002 0x1600280158002 0x14e4445811d0a95 0x14364401f84e2) (w 0x2d5c55b40058002 0x14013801507b6 0x1a640a580028063 0x74363814d0332))) (q (q (w 0x1b643608027000a 0x5400080310dae 0x762838092802b 0x24a018c31d0125) (w 0x2a340494037850e 0x1161d18092807f 0x24a024c3e10125 0x1ed4049404b89fe)) (q (w 0x13e5488092809b 0x24a029c29b0125 0x28a40494059887a 0x186114809280b7) (w 0x24a034c9050125 0x2e4049406b8482 0x1de10c809280eb 0x24a031c0630125)))) (q (q (q (w 0x44c0494079812a 0x1f61b9809280f7 0x24a02ac0550125 0x2d9c049406f80de) (w 0x59400680e880ff 0x10c00086c9000a 0x435f8027000a 0x540b2814c800b)) (q (w 0x435f8027000a 0x40088a688003 0xb9409081b8800b 0xb4413f81d1039e) (w 0x172c50a888b0596 0x1a642ec83750b82 0x1b1c40980b50932 0x1b2c35c802d00fe))) (q (q (w 0x9c427b86c30d92 0x209c276838103f2 0x1b3c36b86c1116a 0x13dc0008011119e) (w 0x872002c003000a 0x13c427581f909e6 0x2c448400d871a 0x3436c82e911ea)) (q (w 0xba413888b51146 0x1436186c10db2 0xc0008011119e 0x1b3c0128ba8800b) (w 0x1fa400f8002801b 0x17642ee85c10ca2 0x1400686d9173a 0x233c36186cf0d82)))))))) (q (q (q (q (q (q (w 0x61a006c0010022 0x5ac06383af11be 0x5943618a670da6 0x40088005001a) (w 0x400886d6800b 0x237c0374005800a 0x561e283be801b 0x284a00fc1970131)) (q (w 0x1600280010022 0x1afa012c3c500ed 0x600280010022 0x22d430b4005858e) (w 0x2008c001071a 0xc14000402784f2 0x10e4e38000805b 0x2037c1330001))) (q (q (w 0x4bc000407f8262 0x20e16b80008103 0x2042c1270001 0xb6c000408785b2) (w 0x23618580008117 0x2047c2df0001 0x81400040939586 0x25e1808000812b)) (q (w 0x204cc2d30001 0x12dc000409b85aa 0x27e46b8000813b 0x2051c9490001) (w 0x283c00040a5931a 0x7600e8000814f 0x2018c0310001 0x1af400040ab93d2)))) (q (q (q (w 0x2be00282f8815b 0x201fc03f0001 0x26cc000405180a2 0x2d612a80008167) (w 0x201ac0350001 0x244400040b79716 0x2ee4af80008173 0x2024c0490001)) (q (w 0x13400040bf91ee 0x3065278000809b 0x2063cae50001 0x17f400040c9968e) (w 0x3464ca80008197 0x2069c28d0001 0x16c00040d792d2 0x8e011800080b7))) (q (q (w 0x206dc8490001 0x1a4000406180c2 0x1ae035800080d3 0x201cc0390001) (w 0x1d400040df8e36 0x38e111800080eb 0x2031c0630001 0x17c000407b80f6)) (q (w 0x1f603e800080bf 0x4a000c0910001 0x26a40224005800a 0x1160088ab28027) (w 0x279c0d281490e15 0x25c05d803100f2 0x22c0318b5700f6 0x32420a86588063))))) (q (q (q (q (w 0x1e6031802d001e 0x14e444884570191 0x12cc5698b1f0562 0x38c01880790e42) (w 0x22c1708043008a 0x2b4c4168b1e8063 0x11441e284570942 0x1e61ad83f50782)) (q (w 0x1e2027c415009d 0xadc1c380d512d6 0x1140188b6506ae 0x2e3404582e10086) (w 0x2d5c51d40318086 0x11bc158897e8123 0x2c7c59384b30a72 0x13c048872115a6))) (q (q (w 0x2e34048c04500c6 0x13c1ab8009150a 0x26022806316ca 0x26c040807f0366) (w 0xc02180950062 0xee41da80768063 0x27c02c83b10846 0x261406180270156)) (q (w 0x26404a804501c6 0xa545a140278062 0x3541fa807908a2 0xdc25982b7070e) (w 0x9ec04c8357150a 0x9c5b28043000e 0x2e3402280310106 0x1272003c0030086)))) (q (q (q (w 0x4c22a86fd076e 0x23c0618059001e 0x3e03180d101be 0x1f8c03882b10fcd) (w 0x8fc0098a1513ca 0x6f2013c41516ae 0x1d4013802d0122 0x1bc040810d00c6)) (q (w 0x1c00780ad00fe 0xc60088b8d008a 0xc404380090369 0x3c040806f00fe) (w 0xc0088007008a 0x6403d8064800f 0x11400381650022 0xa4428e8690800f))) (q (q (w 0xf4268869d15aa 0x108c0f384250632 0xee45b780bd1026 0x1d7c170808d04d6) (w 0x37c06880a500e2 0x401a80b709e2 0x22d4021805d0072 0x137401583a48013)) (q (w 0x24559401996ca 0x1845594009800e 0x2aca004c8b50012 0x24001402b8086) (w 0x2cc069801c8013 0x16c06b401d812e 0x115c03e8013026e 0x17ec0b0844300e2)))))) (q (q (q (q (w 0xac406385d90b2a 0x29a441a826d1602 0x12c2788381003a 0x22d403a810d00c2) (w 0x1c004802b1566 0x1c400040098016 0xc60af8163021a 0x272400983b703dd)) (q (w 0x230c27b804d0172 0x228403440378086 0x11ac017403996ae 0x191c3f485550a96) (w 0x176c2ee82f505e6 0x14e415880c700ae 0x1bac3c1878d0eb2 0xee4000402f8e56))) (q (q (w 0x110c1f7810d0846 0x79a01ec381087e 0x37c06883b916de 0x1160218001016e) (w 0x6b4038835b0e45 0x4340428161107a 0x3d401e8885008a 0xc406c80dd0d2e)) (q (w 0x31c2ec85950bf6 0x10c30d876b0562 0xc406c803c808b 0x193c32283d90bf6) (w 0x117419e8555084a 0x11439e40318a72 0x2b3c01c802f0062 0x22d427684f109e6)))) (w 0x1d4031803701b6 0x1c00480030086 0x5f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15771844750),(1,114),(2,20106601917395090494755535584776912921),(3,1835227),(4,1966304),(5,33),(6,1974417),(7,132505849381018),(8,1925339),(9,98967590617230),(10,13557153873),(12,1053962171384414343),(13,93702598165047054264844328),(14,1139542660744749226),(15,139103321694353),(16,1135039612953829518),(17,8892384608999063920731),(18,132502963470417),(19,596741507128358065509937446938),(20,128657894416490),(21,1966251),(22,16980091061),(23,1058469064244199455),(25,10551681742394315907083),(26,15772123290),(27,139104396075180),(28,9298244509867997487297),(29,16174629009),(31,96767560605830),(32,16616668454977670222599963511674191878),(33,1925291),(35,139104395993308),(36,132506923311264),(40,1441245343609454624),(41,98417700552850),(42,6490952942770394932180088216879134),(43,37783211994006760236449824),(44,132503232209073),(46,129207784546474),(47,12147990675),(48,138554573152482),(49,1974445),(51,11437233557518913028111),(53,2072749),(55,14698111115),(58,1392760),(61,132506856202400),(62,15771746438),(63,14698111123),(66,10537361555),(67,12617924778),(68,1139543210634739888),(69,12617924762),(70,16980091037),(73,1417387),(78,1139516821013364889),(80,1013393482733314071),(81,12617859219),(82,139101174317210),(83,139101174431920),(86,120408335794331),(87,307039355139001662269479469084),(88,1139534415481421978),(90,1058470171877277852),(91,15772041370),(95,15839617250),(96,12617703571),(99,1441281077737357344),(100,14765744275),(101,15772024974),(106,14228750536),(109,139),(111,12148097178),(113,11476811910),(140,14942272545964605792262),(155,119857237680263),(159,1085496168694890664),(198,9298244509315087335596),(222,99515601338502),(266,309521584070553915114050027549),(269,9335137989766931775669),(321,8302021240249109758094),(340,139103053611165),(347,120410080493710),(387,139103322218695),(388,123709890978001),(396,1777718),(401,98967590625448),(422,1085496167688175814),(423,139104395829448),(434,123709756743883),(437,132506923573468),(450,129207717535947),(452,123709890977992),(466,1053962172860842122),(469,132505983885488),(478,123709018439840),(492,3547423),(499,9298244509318241820880),(517,11879669903),(522,16174686377),(540,1085496718383653081),(548,14832787611),(578,132506252443852),(583,299613227610234533879222730786),(601,15705047104),(604,14351814606019314769930),(644,1135037413930541228),(687,16174891209),(694,14315123789751604543522),(714,3383583),(718,123158187999289),(736,3383607),(740,3547447),(752,3547457),(782,9298244509316631068872),(796,1135037413930401964),(803,3416445),(846,12886147129),(884,1053962173532438726),(894,15637807274),(912,1916982),(1007,123155503693913),(1012,3449209),(1014,596758433233301089616807788576),(1017,36574286124867380446691360),(1033,123158188392481),(1034,11437526296992653131814),(1037,10551974489564368805902),(1048,3514721),(1084,19647110820264355939139598),(1105,138546317778974),(1108,139104395993293),(1114,227),(1127,12885368862),(1141,132506252443864),(1192,130307229155533),(1197,10551947455322220896270),(1236,11409891470),(1267,9298244509318241452204),(1289,1916958),(1292,1135026959375114270),(1298,1053962173062168714),(1309,9298244509314483323048),(1311,11409670278),(1315,981870491076845706),(1330,132506722246832),(1351,94018513068170),(1364,11437733493362508881970),(1369,1966314),(1370,11806461178467179749408),(1375,128652659474566),(1379,3288653839),(1383,132507057856682),(1385,1917048),(1423,16913350780),(1427,15704752156),(1428,15705260122),(1442,10552181674938504306717),(1451,16174817457),(1458,1171591),(1468,1085496167688249552),(1478,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2430909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x233c36185e100a9 0x2b3c2aa80390c9e 0x13b445184f109e6 0x1afc0218075116a) (w 0xc03180370db2 0x18c01b802f1432 0x123a017c0070012 0x15542a5846308c2)) (q (w 0xbd417986470fd2 0x31c02b85db0bba 0x2b3c01c859d0eb6 0x13b429c84f109e6) (w 0x1e743778793116a 0x1d43be8063006e 0x2401780030086 0xec409402f800e))) (q (q (w 0x2401781650092 0x14346402f8086 0x1ef4379879f0f06 0x144409d87330d9e) (w 0x29c153809d034a 0x2d5c5c6807b0052 0x240178063000e 0x1abc1548158800b)) (q (w 0x9ac40a8ac712b6 0xa62e483d90116 0x2c9c00b80730081 0x434042816102be) (w 0x1a3c12280cf0052 0xb8437b87a30cda 0x5e1ec80a9042e 0x384563811902c1)))) (q (q (q (w 0x6c15088150b62 0x6e2e483d90562 0x43401984b902bd 0x9bc06280af0ada) (w 0x33c122801b04d6 0x1bcc3cf868d0cd6 0x85c2a880170a22 0x5e1ec82e10182)) (q (w 0x5c06e80671035 0x5e15883d90b92 0x6e34785110fbd 0x14dc2b18419020e) (w 0x4fc0f981f50a96 0x1094215852b099e 0xa6250849f078a 0x2c9c20d803f02b1))) (q (q (w 0xa422b845f0ac6 0x5c309863f0053 0x157c06080d507ee 0x641ca806d01c6) (w 0xcac170823f0112 0x9200bc2b1156a 0x256c20a84a100e2 0xb4593832308be)) (q (w 0x352012c063011a 0x1b4060855f0052 0x6404480e3072a 0xe5400a84a08053) (w 0x289410d834f08ae 0xa420a840b0646 0x16543f48831004a 0x5c2ec85dd0bbe))))) (q (q (q (q (w 0x3406d84b30562 0x565698b2900c6 0xb45938b450025 0x2aa40294013811a) (w 0x4c04380a304d6 0x1442ec85950b82 0x5403a84b30562 0x284c39080631652)) (q (w 0xbc0068005000e 0xbc5c680030012 0x7d40668106800b 0x279c51d818d01c6) (w 0xd6c55f40138032 0x102c19183a500be 0x4e5478013082a 0x5603186fd13cd))) (q (q (w 0x128427983c50fd9 0x177c32388310aaa 0x5411f832b0bb6 0x1094215801b0026) (w 0xac410a87f3164e 0x8c29c845d0966 0x18c5698b29163e 0xbc002800901b6)) (q (w 0xc0178721000e 0x204a001c02f171a 0x34001816500f6 0x2aca001c02f0012) (w 0xd541e0840b0a52 0x2c418483890a12 0x4400183f90192 0x2aca002c0e30126)))) (q (q (q (w 0x160088005001e 0xf04141830908a1 0x2d9415b836506b6 0x12a2002c003000a) (w 0x2992003c55d070a 0x1c03080590dfa 0x13c405f80df076e 0x10c00080b7006a)) (q (w 0xc5598001916a 0x121418386e88013 0x24006c3db1152 0x3e00180050002) (w 0x14a431c8b7912a1 0x241ed80210816 0x24c00180050002 0x2d5c00a400f801e))) (q (q (w 0x40064013814a 0x28443c40178006 0x10d434e8a130966 0xf9c03888eb0632) (w 0x10541ed8021027e 0x5c00a823f0033 0x400780090026 0xf02000c0050006)) (q (w 0x1872002cb6506b6 0xd54475840b0756 0x341a68b790042 0xf6c00280e300fe) (w 0x402180030056 0x11dc0238ab28013 0x6f2007c0110006 0x18c010802716ca)))))) (q (q (q (w 0xc03a80ad1566 0x4403f806f021a 0x3e00780010012 0x32c09b801f04d1) (w 0x2d2008c07d1352 0xedc00384a9091a 0x7403583850022 0x22d405f84f100c2)) (q (w 0xee45238422800f 0xdac51f8449028a 0x2b3c1de80050872 0x17405f800707b6) (w 0x36c45a800309e2 0x1e0068002800b 0x5411f8b570031 0xc0028ab3000e))) (w 0x2c00780090002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h95 h97 h103 h107 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u107 (R u103 Z2425 103) 107) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2430909 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1053,(R u34 Z2125 34),Z3739⟩,⟨(R u103 Z336 103),(R u18 Z1297 18),Z2364,Z3924⟩,⟨Z612,Z1530,Z2789,(R Z4012 u121 121)⟩,⟨Z791,Z1852,Z3412,Z4126⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1107 82),(R u123 (R u107 Z2210 107) 123),Z3823⟩,⟨Z402,(R (R Z1364 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3945⟩,⟨Z637,Z1552,Z2898,(R (R Z4032 u23 23) u124 124)⟩,⟨Z823,(R u34 Z1922 34),Z3488,(R Z4142 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1196,(R (R Z2299 u47 47) u61 61),Z3866⟩,⟨(R u65 Z450 65),Z1437,(R u98 (R u82 Z2583 82) 98),(R Z3965 u79 79)⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R (R Z3012 u121 121) u124 124),Z4051⟩,⟨(R u82 Z907 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3572,Z4158⟩⟩,⟨⟨Z275,Z1223,Z2335,Z3903⟩,⟨Z529,Z1500,Z2700,Z3985⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1812 34),(R (R Z3225 u125 125) u128 128),(R Z4073 u115 115)⟩,⟨(R u18 Z984 18),Z2051,Z3619,(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1065,(R u34 Z2137 34),Z3758⟩,⟨Z353,(R u82 Z1319 82),Z2369,Z3931⟩,⟨Z616,Z1535,Z2804,(R (R Z4017 u23 23) u91 91)⟩,⟨Z795,(R u103 Z1881 103),Z3437,(R Z4130 u121 121)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1115 82),Z2240,Z3837⟩,⟨Z406,Z1395,(R (R Z2482 u111 111) u128 128),Z3952⟩,⟨Z651,(R (R Z1630 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),(R Z4036 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3495,Z4146⟩⟩,⟨⟨(R u1 Z213 1),Z1202,Z2309,Z3875⟩,⟨(R Z483 u2 2),Z1452,Z2598,(R Z3972 u79 79)⟩,⟨Z703,(R u98 Z1737 98),(R (R Z3092 u59 59) u64 64),Z4058⟩,⟨(R u82 Z914 82),Z2029,Z3579,(R Z4162 u121 121)⟩⟩,⟨⟨Z288,Z1234,Z2342,Z3911⟩,⟨Z565,Z1504,Z2736,Z3991⟩,⟨Z779,Z1824,Z3317,(R Z4077 u124 124)⟩,⟨(R u82 Z1000 82),Z2055,Z3635,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1081 18),(R u98 Z2152 98),Z3763⟩,⟨Z382,(R u82 Z1328 82),Z2375,Z3936⟩,⟨Z621,Z1540,(R u63 (R u55 Z2817 55) 63),(R Z4024 u23 23)⟩,⟨Z815,(R u103 Z1894 103),Z3456,Z4134⟩⟩,⟨⟨Z172,Z1158,(R u107 Z2253 107),Z3849⟩,⟨(R u1 Z420 1),Z1401,(R Z2487 u128 128),Z3957⟩,⟨Z663,Z1649,(R (R Z2934 u59 59) u61 61),(R Z4043 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),Z3505,(R Z4150 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z1212,(R (R Z2325 u111 111) u125 125),Z3881⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),Z2652,(R Z3976 u79 79)⟩,⟨Z716,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3177,(R Z4062 u121 121)⟩,⟨Z937,(R u103 Z2040 103),Z3595,(R Z4166 u121 121)⟩⟩,⟨⟨Z300,Z1248,Z2351,(R Z3915 u121 121)⟩,⟨Z593,Z1512,(R (R Z2752 u119 119) u125 125),Z4000⟩,⟨Z783,(R u98 Z1829 98),Z3327,(R Z4091 u115 115)⟩,⟨(R u82 Z1010 82),Z2070,Z3654,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1089 18),(R u98 Z2161 98),Z3799⟩,⟨Z395,(R u82 Z1334 82),Z2381,(R Z3940 u79 79)⟩,⟨Z631,Z1546,(R u55 Z2863 55),(R (R Z4028 u23 23) u115 115)⟩,⟨Z819,(R u34 Z1911 34),Z3463,(R Z4138 u121 121)⟩⟩,⟨⟨Z185,(R (R Z1179 u95 95) u119 119),Z2262,Z3860⟩,⟨(R u65 Z440 65),Z1407,(R u34 (R u18 Z2557 18) 34),(R Z3961 u79 79)⟩,⟨(R Z670 u79 79),(R (R Z1656 u95 95) u128 128),Z2966,(R (R Z4047 u91 91) u121 121)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1997 103),Z3546,(R Z4154 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),Z1216,Z2330,Z3899⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),Z2670,(R Z3980 u79 79)⟩,⟨Z722,(R u107 Z1781 107),(R (R Z3200 u61 61) u64 64),Z4069⟩,⟨Z970,(R u103 Z2044 103),Z3614,Z970⟩⟩,⟨⟨Z329,Z1267,Z2359,(R Z3919 u79 79)⟩,⟨Z601,Z1525,Z2782,Z4008⟩,⟨Z787,(R u98 Z1839 98),Z3339,(R Z4099 u124 124)⟩,⟨Z1023,(R u107 Z2103 107),Z3726,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1058,(R u34 Z2128 34),Z3741⟩,⟨(R u103 Z342 103),(R u18 Z1303 18),Z2365,Z3925⟩,⟨Z613,Z1532,Z2793,(R Z4014 u124 124)⟩,⟨Z792,Z1872,Z3417,(R Z4127 u115 115)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1109 82),(R (R u107 Z2218 107) u111 111),Z3830⟩,⟨Z403,(R (R Z1366 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3946⟩,⟨Z638,Z1606,Z2901,(R Z4033 u23 23)⟩,⟨(R Z824 u79 79),(R u34 Z1923 34),Z3489,Z4143⟩⟩,⟨⟨(R u1 Z206 1),Z1197,(R (R Z2300 u47 47) u61 61),Z3868⟩,⟨(R u65 Z452 65),(R (R Z1442 u91 91) u124 124),(R u98 (R u82 Z2586 82) 98),(R Z3966 u79 79)⟩,⟨Z700,(R u34 (R Z1729 u2 2) 34),(R (R Z3013 u121 121) u124 124),Z4055⟩,⟨(R u82 Z909 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3574,(R Z4159 u121 121)⟩⟩,⟨⟨Z281,Z1225,Z2337,Z3904⟩,⟨(R u107 Z542 107),Z1501,(R u55 Z2703 55),Z3986⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1813 34),(R (R Z3226 u125 125) u128 128),Z4074⟩,⟨(R u82 Z997 82),Z2052,Z3620,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1070,(R u98 Z2145 98),Z3759⟩,⟨Z356,(R u82 Z1322 82),Z2370,Z3933⟩,⟨Z617,Z1536,Z2805,(R Z4018 u23 23)⟩,⟨Z796,Z1886,Z3439,(R Z4131 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1119 82),Z2242,Z3840⟩,⟨(R u1 Z408 1),Z1398,(R (R Z2484 u111 111) u128 128),Z3954⟩,⟨Z652,(R (R Z1631 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),(R Z4040 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),Z3496,(R Z4147 u121 121)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1205 u23 23),Z2311,Z3876⟩,⟨(R Z484 u2 2),(R (R Z1469 u31 31) u61 61),(R u55 Z2601 55),(R Z3973 u79 79)⟩,⟨Z705,(R u98 Z1739 98),(R (R Z3093 u59 59) u64 64),(R Z4059 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2031,Z3589,(R Z4163 u124 124)⟩⟩,⟨⟨Z293,Z1235,Z2343,(R Z3912 u115 115)⟩,⟨Z575,Z1507,(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨Z780,(R u98 Z1826 98),Z3318,Z4078⟩,⟨(R u82 Z1007 82),Z2056,Z3637,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1082 18),(R u98 Z2154 98),Z3764⟩,⟨Z387,(R u82 Z1329 82),Z2376,(R Z3937 u121 121)⟩,⟨Z622,Z1541,Z2859,(R Z4025 u23 23)⟩,⟨Z816,Z1898,Z3458,(R Z4135 u115 115)⟩⟩,⟨⟨Z175,Z1167,(R u107 Z2254 107),Z3854⟩,⟨(R u1 Z423 1),Z1403,Z2511,(R Z3958 u121 121)⟩,⟨Z664,(R Z1653 u95 95),(R (R Z2935 u59 59) u61 61),(R (R Z4044 u91 91) u115 115)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),Z3521,Z4151⟩⟩,⟨⟨(R u65 Z233 65),Z1213,(R (R Z2326 u111 111) u125 125),Z3895⟩,⟨Z498,Z1478,Z2655,(R Z3977 u79 79)⟩,⟨Z718,Z1746,Z3196,(R Z4063 u124 124)⟩,⟨(R Z940 u23 23),(R u103 Z2041 103),Z3596,(R Z4167 u124 124)⟩⟩,⟨⟨Z302,Z1251,Z2356,(R Z3916 u124 124)⟩,⟨Z594,Z1513,Z2753,(R Z4005 u115 115)⟩,⟨Z784,(R u98 Z1836 98),Z3328,Z4093⟩,⟨(R u82 Z1011 82),Z2083,Z3661,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1093 18),(R u98 Z2163 98),Z3813⟩,⟨Z399,Z1337,Z2435,Z3942⟩,⟨Z632,Z1547,(R u55 Z2865 55),(R Z4029 u23 23)⟩,⟨Z820,(R u34 Z1916 34),Z3464,(R Z4139 u124 124)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1180 u95 95) u119 119),Z2267,Z3861⟩,⟨(R u65 Z443 65),Z1412,(R u34 (R u18 Z2560 18) 34),(R Z3962 u79 79)⟩,⟨Z671,(R (R Z1657 u95 95) u128 128),Z2968,(R (R Z4048 u91 91) u124 124)⟩,⟨(R u82 Z902 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3553,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨Z249,Z1217,Z2331,(R Z3900 u23 23)⟩,⟨Z513,(R (R Z1496 u95 95) u125 125),Z2692,(R Z3981 u23 23)⟩,⟨Z723,(R u107 (R u103 Z1790 103) 107),(R (R Z3201 u61 61) u64 64),Z4070⟩,⟨(R u18 Z971 18),(R u103 Z2045 103),Z3615,(R u18 Z971 18)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1285 u91 91) u121 121),Z2361,Z3921⟩,⟨Z605,Z1527,Z2783,Z4009⟩,⟨Z788,(R u98 Z1840 98),Z3341,Z4101⟩,⟨Z1043,(R (R Z2115 u97 97) u121 121),Z3733,Z1043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,(R u34 Z2131 34),Z3745⟩,⟨(R u103 Z345 103),(R u18 Z1306 18),Z2367,Z3926⟩,⟨Z614,Z1533,Z2794,Z4015⟩,⟨Z793,(R Z1875 u39 39),Z3432,Z4128⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1113 82),Z2223,Z3833⟩,⟨Z404,(R (R Z1367 u31 31) u59 59),Z2474,Z3947⟩,⟨Z643,Z1617,(R (R Z2906 u119 119) u128 128),(R Z4034 u91 91)⟩,⟨(R Z825 u79 79),(R u98 Z1932 98),Z3491,Z4144⟩⟩,⟨⟨(R u1 Z207 1),Z1199,(R (R Z2302 u47 47) u61 61),Z3873⟩,⟨Z455,(R (R Z1444 u91 91) u124 124),(R u98 (R u82 Z2587 82) 98),(R Z3967 u79 79)⟩,⟨Z701,(R u98 Z1735 98),(R (R Z3015 u121 121) u124 124),Z4056⟩,⟨(R u82 Z910 82),Z2011,Z3575,(R Z4160 u124 124)⟩⟩,⟨⟨Z282,Z1226,Z2339,Z3908⟩,⟨(R u107 Z547 107),Z1502,(R u55 Z2704 55),Z3987⟩,⟨Z777,(R u34 Z1814 34),(R (R Z3227 u125 125) u128 128),Z4075⟩,⟨(R u82 Z998 82),Z2053,Z3632,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1074,(R u98 Z2148 98),Z3760⟩,⟨Z377,(R u82 Z1323 82),Z2371,(R Z3934 u115 115)⟩,⟨Z618,Z1538,(R u63 (R u55 Z2808 55) 63),(R Z4019 u23 23)⟩,⟨Z797,(R u103 Z1892 103),Z3445,Z4132⟩⟩,⟨⟨Z158,(R u82 Z1120 82),(R Z2247 u43 43),Z3841⟩,⟨(R u1 Z411 1),Z1399,(R (R Z2485 u111 111) u128 128),(R Z3955 u115 115)⟩,⟨Z653,Z1643,Z2922,(R Z4041 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),Z3498,(R Z4148 u121 121)⟩⟩,⟨⟨(R u65 Z227 65),Z1210,Z2320,Z3878⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),(R u55 Z2607 55),(R Z3974 u79 79)⟩,⟨Z714,(R u98 Z1740 98),(R (R Z3094 u59 59) u64 64),Z4060⟩,⟨Z917,(R Z2034 u39 39),Z3591,Z4164⟩⟩,⟨⟨(R Z296 u66 66),Z1236,Z2344,Z3913⟩,⟨Z588,Z1509,(R (R Z2748 u119 119) u125 125),Z3998⟩,⟨Z781,(R u98 Z1827 98),Z3321,Z4083⟩,⟨(R u82 Z1008 82),Z2057,Z3639,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1083 18),(R u98 Z2157 98),Z3767⟩,⟨Z389,(R u82 Z1331 82),Z2377,(R Z3938 u124 124)⟩,⟨Z628,Z1542,(R u55 Z2860 55),(R Z4026 u23 23)⟩,⟨Z817,(R Z1903 u97 97),Z3460,Z4136⟩⟩,⟨⟨Z176,(R (R Z1177 u95 95) u119 119),(R u107 Z2256 107),Z3858⟩,⟨(R u65 Z434 65),Z1404,(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z3959 u124 124)⟩,⟨(R Z665 u79 79),(R (R Z1654 u95 95) u128 128),(R (R Z2938 u59 59) u61 61),(R Z4045 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1985 103),Z3524,Z4152⟩⟩,⟨⟨(R u65 Z237 65),Z1214,(R (R Z2328 u111 111) u125 125),Z3896⟩,⟨(R Z509 u66 66),Z1481,Z2656,(R (R Z3978 u79 79) u121 121)⟩,⟨Z719,(R u107 (R u103 Z1777 103) 107),(R (R Z3198 u61 61) u64 64),Z4064⟩,⟨Z949,(R u103 Z2042 103),Z3602,Z949⟩⟩,⟨⟨Z305,Z1259,Z2357,Z3917⟩,⟨Z595,Z1515,Z2776,(R Z4006 u115 115)⟩,⟨Z785,(R u98 Z1837 98),Z3333,Z4095⟩,⟨(R u82 Z1012 82),(R u107 Z2091 107),Z3670,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1094 18),(R u123 (R u107 Z2199 107) 123),Z3816⟩,⟨Z400,Z1344,(R (R Z2456 u47 47) u64 64),(R Z3943 u23 23)⟩,⟨Z633,Z1548,(R u55 Z2866 55),(R Z4030 u23 23)⟩,⟨Z821,(R u34 Z1917 34),Z3465,Z4140⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1181 u95 95) u119 119),Z2276,Z3863⟩,⟨(R u65 Z446 65),Z1413,(R u34 (R u18 Z2561 18) 34),(R (R Z3963 u23 23) u79 79)⟩,⟨Z692,(R u34 (R u1 Z1666 1) 34),Z2989,(R Z4049 u91 91)⟩,⟨(R u82 Z903 82),(R (R u103 Z2007 103) u119 119),Z3560,(R (R Z4156 u115 115) u124 124)⟩⟩,⟨⟨Z261,Z1218,Z2332,(R Z3901 u91 91)⟩,⟨Z518,(R (R Z1497 u95 95) u125 125),(R (R Z2695 u115 115) u124 124),(R Z3982 u23 23)⟩,⟨Z735,(R u34 Z1810 34),Z3223,Z4071⟩,⟨(R u18 Z974 18),(R u103 Z2046 103),Z3616,(R u18 Z974 18)⟩⟩,⟨⟨Z332,(R (R Z1287 u91 91) u121 121),Z2362,(R Z3922 u23 23)⟩,⟨Z607,Z1528,Z2787,Z4010⟩,⟨Z789,(R u98 Z1841 98),Z3385,Z4124⟩,⟨(R Z1046 u23 23),Z2117,Z3735,(R Z1046 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1064,(R u34 Z2135 34),Z3756⟩,⟨(R Z347 u79 79),(R u82 Z1316 82),Z2368,Z3930⟩,⟨Z615,Z1534,Z2802,Z4016⟩,⟨Z794,(R u103 Z1880 103),Z3434,Z4129⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1114 82),Z2235,Z3835⟩,⟨Z405,Z1394,Z2476,Z3951⟩,⟨Z650,(R (R Z1629 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),(R Z4035 u91 91)⟩,⟨(R Z827 u79 79),(R u98 Z1936 98),Z3493,Z4145⟩⟩,⟨⟨(R u1 Z211 1),Z1200,Z2307,Z3874⟩,⟨Z459,Z1447,(R u55 Z2595 55),(R Z3971 u79 79)⟩,⟨Z702,(R u98 Z1736 98),Z3087,Z4057⟩,⟨(R u82 Z912 82),Z2026,Z3578,Z4161⟩⟩,⟨⟨Z287,Z1228,Z2341,Z3909⟩,⟨(R (R Z559 u79 79) u91 91),Z1503,(R u55 Z2716 55),Z3988⟩,⟨Z778,(R u34 Z1815 34),(R Z3229 u128 128),(R Z4076 u121 121)⟩,⟨(R u82 Z999 82),Z2054,Z3633,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1077 18),(R u98 Z2151 98),Z3762⟩,⟨Z378,(R u82 Z1325 82),Z2374,Z3935⟩,⟨Z620,Z1539,(R u63 (R u55 Z2811 55) 63),(R Z4020 u23 23)⟩,⟨Z814,(R u103 Z1893 103),Z3452,Z4133⟩⟩,⟨⟨Z160,(R u82 Z1121 82),(R u107 Z2250 107),Z3848⟩,⟨(R u1 Z414 1),Z1400,(R (R Z2486 u111 111) u128 128),Z3956⟩,⟨Z654,Z1646,(R (R Z2933 u59 59) u61 61),(R Z4042 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1944 98),Z3500,(R Z4149 u124 124)⟩⟩,⟨⟨(R u65 Z231 65),Z1211,(R (R Z2323 u111 111) u125 125),Z3879⟩,⟨Z489,(R (R Z1471 u31 31) u61 61),Z2647,(R (R Z3975 u79 79) u115 115)⟩,⟨Z715,(R u98 Z1742 98),(R (R Z3096 u59 59) u64 64),Z4061⟩,⟨Z926,(R u103 Z2039 103),Z3593,(R (R Z4165 u121 121) u124 124)⟩⟩,⟨⟨(R Z298 u66 66),Z1239,Z2345,Z3914⟩,⟨Z590,Z1510,(R (R Z2750 u119 119) u125 125),Z3999⟩,⟨Z782,(R u98 Z1828 98),Z3325,Z4085⟩,⟨(R u82 Z1009 82),Z2064,Z3641,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1087 18),(R u98 Z2160 98),Z3794⟩,⟨Z391,(R u82 Z1332 82),Z2380,Z3939⟩,⟨Z630,Z1545,(R u55 Z2862 55),(R Z4027 u23 23)⟩,⟨Z818,(R u34 Z1906 34),Z3462,Z4137⟩⟩,⟨⟨Z184,(R Z1178 u119 119),(R u107 Z2258 107),Z3859⟩,⟨(R u65 Z437 65),Z1406,(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨(R Z666 u79 79),(R (R Z1655 u95 95) u128 128),Z2965,(R Z4046 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1988 103),Z3525,(R Z4153 u115 115)⟩⟩,⟨⟨(R u65 Z238 65),Z1215,Z2329,(R Z3897 u79 79)⟩,⟨(R Z510 u66 66),Z1490,Z2667,(R (R Z3979 u79 79) u124 124)⟩,⟨Z720,(R u103 Z1779 103),(R (R Z3199 u61 61) u64 64),Z4065⟩,⟨(R (R Z967 u91 91) u115 115),(R u103 Z2043 103),Z3613,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z1260,Z2358,Z3918⟩,⟨Z599,Z1516,Z2781,Z4007⟩,⟨Z786,(R u98 Z1838 98),Z3337,(R Z4097 u121 121)⟩,⟨Z1021,(R u107 Z2094 107),Z3690,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1103 82),(R u123 (R u107 Z2204 107) 123),Z3817⟩,⟨Z401,(R (R Z1363 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),(R Z3944 u91 91)⟩,⟨Z634,Z1551,(R u55 Z2869 55),(R (R Z4031 u23 23) u121 121)⟩,⟨Z822,(R u34 Z1918 34),Z3467,(R Z4141 u115 115)⟩⟩,⟨⟨(R u1 Z200 1),Z1182,(R (R Z2297 u47 47) u61 61),Z3864⟩,⟨(R u65 Z449 65),Z1432,(R u98 (R u82 Z2577 82) 98),(R (R Z3964 u79 79) u91 91)⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),Z3010,Z4050⟩,⟨(R u82 Z906 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3561,(R Z4157 u115 115)⟩⟩,⟨⟨Z262,Z1222,Z2333,Z3902⟩,⟨Z524,(R (R Z1499 u95 95) u125 125),(R (R Z2697 u115 115) u124 124),(R Z3984 u91 91)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1811 34),(R (R Z3224 u125 125) u128 128),Z4072⟩,⟨(R u18 Z981 18),(R u103 Z2047 103),Z3618,(R u18 Z981 18)⟩⟩,⟨⟨(R u103 Z333 103),Z1288,Z2363,(R Z3923 u91 91)⟩,⟨Z611,Z1529,Z2788,(R Z4011 u121 121)⟩,⟨Z790,Z1850,Z3395,Z4125⟩,⟨Z1051,(R u34 Z2119 34),Z3737,Z1051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
