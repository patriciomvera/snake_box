import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1313118 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 827470) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360121175480811558) (lf 51133398294557) (lf 3457327)) (node (lf 87420906365067) (lf 16980025501) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 118757524684948) (lf 129207314768011) (lf 7315742765) (lf 10200834072)) (node (lf 53328528793629) (lf 7852499029) (lf 16712106200) (lf 15033172003))) (node (node (node (lf 9597689991) (lf 123159932829786) (lf 9597689991) (lf 9597689991)) (lf 63225878437907) (lf 139103053766869) (lf 3227973)) (node (lf 1204243) (lf 1646787) (lf 1892455) (lf 3424627)) (node (lf 50031738707979) (lf 15906611405) (lf 1990771) (lf 138548666662936)) (node (lf 1859747) (lf 12617996333166656897094) (lf 1056831) (lf 13087653934))) (node (node (node (lf 1138699) (lf 16241279077) (lf 1138699) (lf 1138699)) (lf 12148170901) (lf 6510338127) (lf 3342675)) (node (lf 15944596496403) (lf 56630687883271) (lf 7047274569) (lf 3391869)) (node (lf 8043492070650799079562) (lf 5436465225) (lf 133605831098546) (lf 136349911810076)) (node (lf 11745419399) (lf 123709622493337) (lf 3326211) (lf 119859250413626))) (node (node (lf 7453250302387237781643) (lf 1414164371814629402) (lf 106390194929471084095537184) (lf 3318163)) (node (lf 10268893331) (lf 14027399305) (lf 1630361895557480490) (lf 10939924496)) (node (lf 34636696870927) (lf 63227757764691) (lf 134706483601589) (lf 133051511095326)) (node (lf 58827831877675) (lf 12765570287955625000986) (lf 3408159) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 16241279054) (lf 1597575) (lf 1597575)) (lf 11142112669538808283150) (lf 53332555767837) (lf 3277107)) (node (lf 96217938911367) (lf 4228243487) (lf 8634112179769926238370) (lf 3506539)) (node (lf 17044376608787) (lf 5436448843) (lf 130307833233612) (lf 10201096216)) (node (lf 18143888220177) (lf 14832804051) (lf 68727329366109) (lf 1876131))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 16308936883) (lf 139103053766813) (lf 3342663)) (node (lf 5570224147) (lf 1745097) (lf 1612345848116068390) (lf 3277173)) (node (lf 120407194837147) (lf 44535523139655) (lf 1666395641519816786) (lf 95667980976156)) (node (lf 1482915) (lf 1777753) (lf 1949918) (lf 123156980039726))) (node (node (node (lf 2885804043) (lf 16913309820) (lf 2885804043) (lf 2885804043)) (lf 12013854871) (lf 6376087583) (lf 3424599)) (node (lf 117108525703317) (lf 126457193447558) (lf 8121032777) (lf 3506557)) (node (lf 10478164982626875818004) (lf 5436448785) (lf 66528306159669) (lf 95668115193886)) (node (lf 1384489) (lf 136904298930329) (lf 3482023) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 12550824107) (lf 123710025212121) (lf 3473761)) (node (lf 10671546515) (lf 8560262142083443769480) (lf 130307900334283) (lf 9664315408)) (node (lf 86441664369572614550765582) (lf 63227757748243) (lf 9150688575524852891828) (lf 11678277678)) (node (lf 102816082649227) (lf 122610245066955) (lf 3522847) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 15033172054) (lf 1335443) (lf 1335443)) (lf 16040452239) (lf 68725718556701) (lf 3391803)) (node (lf 9346855575561) (lf 680003) (lf 827491) (lf 3408241)) (node (lf 32437539397651) (lf 5436448781) (lf 16040911023) (lf 119856968712216)) (node (lf 1335331) (lf 14564368533) (lf 1711438235534458972) (lf 15704809578))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 133603213598867) (lf 123709890863261) (lf 3342667)) (node (lf 10403094675) (lf 1876181) (lf 131407143526567) (lf 3375481)) (node (lf 102815008776339) (lf 12322785372643846045710) (lf 134706483716307) (lf 10469687324)) (node (lf 125356406538402) (lf 66526963769431) (lf 1056889) (lf 128654538260526))) (node (node (node (lf 9597722763) (lf 138553901154406) (lf 9597722763) (lf 9597722763)) (lf 1360022) (lf 15101321435) (lf 3359067)) (node (lf 17044108140563) (lf 5973352521) (lf 136904835915945) (lf 3408255)) (node (lf 14832345237) (lf 123709085556881) (lf 66528305913909) (lf 10603839518)) (node (lf 7046766601) (lf 1117015867454554264) (lf 3375377) (lf 138550948364346))) (node (node (lf 43431850270731) (lf 102816283967642) (lf 1013431976714764496) (lf 3162467)) (node (lf 31338296188951) (lf 50033081278475) (lf 1071986469458690250) (lf 15369109520)) (node (lf 87421510402190) (lf 133605361344659) (lf 66528306077753) (lf 1335363)) (node (lf 837765199679471754) (lf 999920078253801626) (lf 3326245) (lf 16241279043)))) (node (node (node (node (lf 2617368583) (lf 15704342614) (lf 2617368583) (lf 2617368583)) (lf 1384593) (lf 123709890978005) (lf 3350935)) (node (lf 9731956873) (lf 1728707) (lf 1876195) (lf 3506545)) (node (lf 50029859659795) (lf 15906480331) (lf 202318730330216) (lf 126454038577176)) (node (lf 811043) (lf 48934106587207) (lf 16980549853) (lf 16644333688))) (node (node (node (lf 92919001391241) (lf 138553498501216) (lf 92919001391241) (lf 92919001391241)) (lf 7852171315) (lf 9298154428528259072156) (lf 3457359)) (node (lf 14161207443) (lf 56630151028807) (lf 1071984270166769830) (lf 3473785)) (node (lf 120409073901723) (lf 1712209) (lf 134156727894226) (lf 15369207836)) (node (lf 10847144904496058220550) (lf 66526426865689) (lf 3187075) (lf 12482797626))) (node (node (node (lf 13624270987) (lf 136355683172466) (lf 13624270987) (lf 13624270987)) (lf 1405154423310975000) (lf 1843297) (lf 3490139)) (node (lf 47830836371475) (lf 14564270279) (lf 1925227) (lf 3539327)) (node (lf 18144022454287) (lf 123159329734800) (lf 136905641320661) (lf 10604027934)) (node (lf 1384585) (lf 51133398278219) (lf 3326235) (lf 1597526))) (node (node (lf 43433863553039) (lf 16980074653) (lf 123709958062288) (lf 3359079)) (node (lf 84628054252200188107210772) (lf 99740291233316286277107722) (lf 1071985919098699946) (lf 136349106503696)) (node (lf 122056462221454) (lf 5973385299) (lf 13872528070709319761976) (lf 704547)) (node (lf 1433647) (lf 53332555817037) (lf 3309867) (lf 16913031292))))) (node (node (node (node (node (lf 1138823) (lf 1876046) (lf 1138823) (lf 1138823)) (lf 1360112928808026126) (lf 68725718605901) (lf 3506479)) (node (lf 87420906365063) (lf 138550948823196) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 118757524684936) (lf 981896882577490058) (lf 8389501005) (lf 10939990040)) (node (lf 18144022437905) (lf 7852433429) (lf 16712007896) (lf 15033720928))) (node (node (node (lf 10134560903) (lf 15369715802) (lf 10134560903) (lf 10134560903)) (lf 11289920812058490978322) (lf 121510733455517) (lf 3260741)) (node (lf 1543675923) (lf 1679555) (lf 57731273252903) (lf 3506547)) (node (lf 85232590957988797898440714) (lf 14832738445) (lf 64329148555347) (lf 86871887822876)) (node (lf 434221) (lf 12617996333166656897046) (lf 778303) (lf 11677581358))) (node (node (node (lf 1006739467) (lf 16242221170) (lf 1006739467) (lf 1006739467)) (lf 16443154611) (lf 6510338079) (lf 3424597)) (node (lf 46731190509587) (lf 98531217821732469624815622) (lf 7047274537) (lf 3416479)) (node (lf 8043618171440365453450) (lf 6510223439) (lf 2007157) (lf 138548935098396)) (node (lf 15503581351) (lf 136903762026649) (lf 3350935) (lf 123157785346106))) (node (node (lf 15944059559947) (lf 1414164371814563866) (lf 106390194929471084095471648) (lf 3375457)) (node (lf 87421443301511) (lf 15638143177) (lf 131407546245347) (lf 95667175669776)) (node (lf 86441664234464075638292494) (lf 47834460741651) (lf 139104933028021) (lf 136350046027806)) (node (lf 32438747488267) (lf 12765570287955624935450) (lf 3440927) (lf 1876035)))) (node (node (node (node (lf 1204363) (lf 16643981390) (lf 1204363) (lf 1204363)) (lf 11745452199) (lf 68725987057741) (lf 3326259)) (node (lf 783705509597364358) (lf 1597507) (lf 8929260084949279064226) (lf 3539307)) (node (lf 17044376608779) (lf 6241755211) (lf 138554371768524) (lf 13087473688)) (node (lf 53328528777241) (lf 16443416787) (lf 14020102025498824900700) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 12550824083) (lf 139103322218709) (lf 3162443)) (node (lf 5570256915) (lf 1876169) (lf 1612345298024710182) (lf 3309941)) (node (lf 120407060603027) (lf 44535523106831) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 1482921) (lf 53332287348821) (lf 8658067577) (lf 11677769774))) (node (node (node (lf 5033287691) (lf 128658296356966) (lf 5033287691) (lf 5033287691)) (lf 11946737814) (lf 6376054863) (lf 3473751)) (node (lf 954862087250813074) (lf 1646665) (lf 8121032745) (lf 3539325)) (node (lf 10478164982626875817996) (lf 6510223433) (lf 68727329415253) (lf 102265185058846)) (node (lf 3825541159) (lf 136903761928345) (lf 3514795) (lf 128655343566906))) (node (node (lf 112710479093899) (lf 12550824091) (lf 123710025212113) (lf 3490145)) (node (lf 10671546503) (lf 1663051) (lf 130307900137643) (lf 9664380944)) (node (lf 86441664369572064459407374) (lf 63228026183699) (lf 9298262528114529304756) (lf 12482723875)) (node (lf 129205167055019) (lf 999920078253867210) (lf 3178789) (lf 15436636262)))) (node (node (node (node (lf 1597587) (lf 827478) (lf 1597587) (lf 1597587)) (lf 1071952929991475342) (lf 68725718491165) (lf 3473723)) (node (lf 10035172900632860393480) (lf 811075) (lf 860261) (lf 3441009)) (node (lf 50029725442067) (lf 7315628109) (lf 131407344877742) (lf 123155503644696)) (node (lf 319523) (lf 16443482325) (lf 1711436585663037532) (lf 16241279011))) (node (node (node (lf 13745036271623) (lf 128657893703776) (lf 13745036271623) (lf 13745036271623)) (lf 8929061900174174208146) (lf 139103322218653) (lf 3359055)) (node (lf 12013707411) (lf 1026937276964864194) (lf 1071984270166999238) (lf 3408249)) (node (lf 120407194820755) (lf 12322848423588720623630) (lf 134706483716275) (lf 119857237147676)) (node (lf 1368103) (lf 53332287348761) (lf 8658034785) (lf 133052584837166))) (node (node (node (lf 10403029131) (lf 133056611369066) (lf 10403029131) (lf 10403029131)) (lf 11946737814) (lf 15101321375) (lf 3391835)) (node (lf 17044108140551) (lf 7047094345) (lf 136904835670185) (lf 3441023)) (node (lf 990878240020267148) (lf 123709085524113) (lf 112434528969722038816768052) (lf 10603905054)) (node (lf 1384615) (lf 1117012018828214424) (lf 3522833) (lf 639043))) (node (node (lf 43431850270727) (lf 1532085) (lf 1013431976714764496) (lf 3195235)) (node (lf 31337759301641) (lf 58829174300683) (lf 1071986469458690218) (lf 126453501706256)) (node (lf 999886538786652302) (lf 981901281160872082) (lf 13872528070710125199448) (lf 1597603)) (node (lf 1053937981793255562) (lf 990912328639266970) (lf 3211559) (lf 16241942642)))) (node (node (node (node (lf 4764852231) (lf 16241279062) (lf 4764852231) (lf 4764852231)) (lf 11678318736) (lf 123709890977997) (lf 3547567)) (node (lf 14026940559) (lf 1859779) (lf 1908965) (lf 3539313)) (node (lf 50029859659787) (lf 14832771277) (lf 202317388120144) (lf 128653061865496)) (node (lf 1368227) (lf 48934106587159) (lf 16980484317) (lf 16912769148))) (node (node (node (lf 110511187435657) (lf 15436914790) (lf 110511187435657) (lf 110511187435657)) (lf 3825639445) (lf 1826911) (lf 3490127)) (node (lf 12013756563) (lf 56630687899719) (lf 1071983720075411622) (lf 3187075)) (node (lf 120409073868947) (lf 53331750412365) (lf 134156727894194) (lf 126454307012636)) (node (lf 11745435815) (lf 66526963769369) (lf 3195139) (lf 13087752250))) (node (node (node (lf 11476885643) (lf 138554706460786) (lf 11476885643) (lf 11476885643)) (lf 1531963) (lf 53332555735073) (lf 3539291)) (node (lf 47830836371463) (lf 15638012103) (lf 59930564976683) (lf 83572547584016)) (node (lf 18144022421519) (lf 123159329702032) (lf 136905641320629) (lf 15369224222)) (node (lf 1908905) (lf 51133398278171) (lf 3490077) (lf 14630469699))) (node (node (lf 43432789794827) (lf 1482909) (lf 123709823844560) (lf 3424615)) (node (lf 84628054252200188107210760) (lf 129207314784459) (lf 1941613) (lf 138548129792016)) (node (lf 999886538786652302) (lf 6241820755) (lf 136905641238745) (lf 1335382)) (node (lf 34637770743847) (lf 68725987057755) (lf 3359023) (lf 704590))))) (node (node (node (node (node (lf 1204359) (lf 15435874382) (lf 1204359) (lf 1204359)) (lf 1360121175480811534) (lf 68725718605853) (lf 3522863)) (node (lf 96217938927759) (lf 4228341807) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 118757524668552) (lf 1053954476615417994) (lf 8389500973) (lf 95667712540696)) (node (lf 53328528793625) (lf 102762974726248130400632852) (lf 136905574121688) (lf 1876003))) (node (node (node (lf 11208302727) (lf 126458467762266) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 139103053766861) (lf 3293509)) (node (lf 1812127763) (lf 1745091) (lf 1612345848116297798) (lf 3539315)) (node (lf 87421711769747) (lf 15906480269) (lf 64329148555315) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 12617996333166656798742) (lf 210015311609918) (lf 11677646894))) (node (node (node (lf 5033271307) (lf 16643981413) (lf 5033271307) (lf 5033271307)) (lf 1482901) (lf 6376087639) (lf 3359063)) (node (lf 29139004497941) (lf 127007083520135) (lf 66527500755017) (lf 3441021)) (node (lf 1286173) (lf 53331750412305) (lf 68727597867123) (lf 10603487262)) (node (lf 15503515783) (lf 136904298930377) (lf 3416479) (lf 12483076154))) (node (node (lf 24740957921293) (lf 1414162721943142426) (lf 106390194929471083827036192) (lf 3408225)) (node (lf 10671562903) (lf 14564270217) (lf 131407546245323) (lf 102264245534736)) (node (lf 86441664369572614550798358) (lf 63228026216531) (lf 136905641074869) (lf 138549069316126)) (node (lf 58827831894059) (lf 12765570287405265141786) (lf 3473695) (lf 1597541)))) (node (node (node (node (lf 1335435) (lf 16912449614) (lf 1335435) (lf 1335435)) (lf 11745419407) (lf 53332555702301) (lf 3309881)) (node (lf 783713206245908618) (lf 581699) (lf 8929278099347788546210) (lf 3285391)) (node (lf 32437673631771) (lf 7315497035) (lf 16040943847) (lf 10201186328)) (node (lf 53328528777233) (lf 14832836821) (lf 1711438235534524524) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 138553095848026) (lf 11208417415) (lf 11208417415)) (lf 16308986035) (lf 123709890928797) (lf 3260747)) (node (lf 5570453523) (lf 1745101) (lf 128108608643239) (lf 3342709)) (node (lf 120407060603019) (lf 43435743043599) (lf 1666395641519685682) (lf 13087506460)) (node (lf 1876137) (lf 66526426882133) (lf 1056893) (lf 15369355310))) (node (node (node (lf 2885902347) (lf 133056342933606) (lf 2885902347) (lf 2885902347)) (lf 1458342) (lf 6376054815) (lf 3490135)) (node (lf 954862087519248530) (lf 5973286983) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 10537361557) (lf 5436416017) (lf 68727597867093) (lf 10603749406)) (node (lf 7046766631) (lf 1117015867454554312) (lf 3547567) (lf 133053390143546))) (node (node (lf 1171471) (lf 12550758555) (lf 123710025179345) (lf 3514795)) (node (lf 711652314142883974) (lf 50033081294923) (lf 131407411962059) (lf 119856431841296)) (node (lf 87421577519247) (lf 102158438020455122562727954) (lf 9298276040562678857908) (lf 12483584058)) (node (lf 129204361715851) (lf 8191345281055680184474) (lf 3195173) (lf 15704342595)))) (node (node (node (node (lf 873787397950750854) (lf 1876054) (lf 873787397950750854) (lf 873787397950750854)) (lf 1433769) (lf 105180088500219139439820828) (lf 3506491)) (node (lf 10035389081661512728588) (lf 1630403) (lf 893029) (lf 3457393)) (node (lf 50029725442059) (lf 14027432139) (lf 7315726417) (lf 10201374744)) (node (lf 352291) (lf 14832803989) (lf 139104664527069) (lf 16241680498))) (node (node (node (lf 40133852274697) (lf 133055940280416) (lf 40133852274697) (lf 40133852274697)) (lf 1482805) (lf 9298167940976811344076) (lf 3408207)) (node (lf 10403111059) (lf 1630279) (lf 1071984270166999206) (lf 3424633)) (node (lf 102815008776331) (lf 12322848423588720590862) (lf 134706483585203) (lf 123155772080156)) (node (lf 56628003266567) (lf 66526426882121) (lf 1056865) (lf 136351119769646))) (node (node (node (lf 10403045515) (lf 136355146301546) (lf 10403045515) (lf 10403045515)) (lf 66524279119897) (lf 14967070879) (lf 3440987)) (node (lf 47830836387863) (lf 7047159881) (lf 1049465172316979368) (lf 3473791)) (node (lf 1302559) (lf 123159329734856) (lf 112434676543674628493180980) (lf 119857371365406)) (node (lf 11342766217) (lf 1117015867454455960) (lf 3211543) (lf 1597518))) (node (node (lf 25840603766799) (lf 1532061) (lf 123709958095064) (lf 3309923)) (node (lf 48929945346057) (lf 58829979607051) (lf 1071986469458493610) (lf 128652524994576)) (node (lf 122056462254230) (lf 1089987672217763986) (lf 13872528070710125199416) (lf 639011)) (node (lf 7315234859) (lf 999919527894007962) (lf 3309863) (lf 16643981379)))) (node (node (node (node (lf 2617434119) (lf 16643981398) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 139103322218715) (lf 3178821)) (node (lf 14026940553) (lf 696397) (lf 1941733) (lf 3359091)) (node (lf 50031738740763) (lf 15906513101) (lf 202318730330192) (lf 133051108442136)) (node (lf 1400995) (lf 48934106488855) (lf 139104597410012) (lf 102266258800686))) (node (node (node (lf 900812294115631238) (lf 15704342629) (lf 900812294115631238) (lf 900812294115631238)) (lf 7852204085) (lf 6510338139) (lf 3539279)) (node (lf 14161240211) (lf 56630687948871) (lf 1908841) (lf 3219847)) (node (lf 120409073868939) (lf 5436465229) (lf 134156727763122) (lf 128653330300956)) (node (lf 11342766215) (lf 66526426767385) (lf 3260675) (lf 12482887738))) (node (node (node (lf 13624369291) (lf 138555109113976) (lf 13624369291) (lf 13624369291)) (lf 34638576115739) (lf 106390194929471084095537232) (lf 3244381)) (node (lf 10256524826167014998022) (lf 14564335817) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 17044242358287) (lf 1728595) (lf 139104664576213) (lf 126454441230366)) (node (lf 15637749897) (lf 50033349713947) (lf 3522845) (lf 14631329882))) (node (node (lf 43432789794823) (lf 2072757) (lf 1859683) (lf 3457383)) (node (lf 119307280507029) (lf 120410282221707) (lf 8389501035) (lf 85772107743256)) (node (lf 18144022470681) (lf 7852433491) (lf 136905574121688) (lf 14630469667)) (node (lf 25841409253391) (lf 53332555816989) (lf 3408175) (lf 14630469710))))) (node (node (node (node (node (lf 1335431) (lf 15704342606) (lf 1335431) (lf 1335431)) (lf 1360121175480778766) (lf 68725987057749) (lf 3162419)) (node (lf 96217938911371) (lf 4228341791) (lf 133606435250403) (lf 3457387)) (node (lf 1269787) (lf 1679437) (lf 139104127639757) (lf 102264782405656)) (node (lf 53328528793617) (lf 14564368595) (lf 2072701) (lf 1335397))) (node (node (node (lf 10134610055) (lf 128657491050586) (lf 10134610055) (lf 10134610055)) (lf 12148170899) (lf 121510733389981) (lf 3342661)) (node (lf 3422740499) (lf 1679561) (lf 1612345848116297766) (lf 3178869)) (node (lf 87421711769739) (lf 8707854109071898132620) (lf 64329148424243) (lf 10940022812)) (node (lf 1384611) (lf 12617996332616565440534) (lf 1958111) (lf 119858445107246))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 2007221) (lf 6376087631) (lf 3408215)) (node (lf 46731190542357) (lf 109964519030918) (lf 66527500754985) (lf 3473789)) (node (lf 10477894764999764770828) (lf 5436465169) (lf 66528306159701) (lf 10940039198)) (node (lf 8486285992611741450374) (lf 123709622395033) (lf 3449251) (lf 15369453626))) (node (node (lf 42333143965709) (lf 11584834533905444192282) (lf 106390194929469984315408416) (lf 3440993)) (node (lf 10268893319) (lf 15638012041) (lf 131407546245291) (lf 13087408144)) (node (lf 86441664369572614550798350) (lf 50033618214931) (lf 9298276040563618513108) (lf 11677319203)) (node (lf 90067113590792198824411146) (lf 121510733373595) (lf 3490079) (lf 1876163)))) (node (node (node (node (lf 1597579) (lf 14630469718) (lf 1597579) (lf 1597579)) (lf 16040452263) (lf 68725987057693) (lf 3359035)) (node (lf 783713206245908614) (lf 614467) (lf 1876069) (lf 3375473)) (node (lf 50029859676187) (lf 6241787981) (lf 16040943791) (lf 10201251864)) (node (lf 53328528744465) (lf 16443449557) (lf 1711438235534524508) (lf 15704342563))) (node (node (node (lf 13355901063) (lf 15369764960) (lf 13355901063) (lf 13355901063)) (lf 16308920467) (lf 139103322218701) (lf 3293515)) (node (lf 10134659219) (lf 1876173) (lf 131407277777063) (lf 3252619)) (node (lf 120409073885339) (lf 12322848423588720623686) (lf 1666395090623021106) (lf 10469621788)) (node (lf 1876149) (lf 53332287348809) (lf 8658067553) (lf 126455514972206))) (node (node (node (lf 5033517067) (lf 136354877866086) (lf 5033517067) (lf 5033517067)) (lf 1458326) (lf 6375989279) (lf 3539287)) (node (lf 1237015) (lf 7047028807) (lf 136904835915977) (lf 3383707)) (node (lf 10537312397) (lf 6510223377) (lf 68727597867061) (lf 13087522846)) (node (lf 7046897705) (lf 1008925627771322520) (lf 3383707) (lf 136351925076026))) (node (node (lf 17043571204107) (lf 102816351084699) (lf 123709890961617) (lf 3539297)) (node (lf 1253401) (lf 58829979639883) (lf 131407411962027) (lf 123154966773776)) (node (lf 122606218043535) (lf 133605361361107) (lf 2039929) (lf 1597475)) (node (lf 129205167022219) (lf 999920078253867162) (lf 3309861) (lf 15705071722)))) (node (node (node (node (lf 1543626759) (lf 15435874390) (lf 1543626759) (lf 1543626759)) (lf 1433745) (lf 105181121517887267174711324) (lf 3522875)) (node (lf 10035389081661512728584) (lf 1663171) (lf 958565) (lf 3482023)) (node (lf 50031738724379) (lf 14832738507) (lf 1657395038865129552) (lf 15369175064)) (node (lf 417827) (lf 16443416725) (lf 16980549869) (lf 16643981347))) (node (node (node (lf 92919001325703) (lf 136354475212896) (lf 92919001325703) (lf 92919001325703)) (lf 3825639475) (lf 8265136760400524181660) (lf 3440975)) (node (lf 12013723795) (lf 47834058006599) (lf 1044962122311188646) (lf 3449251)) (node (lf 120407194820747) (lf 12322848423038629232654) (lf 133605898215603) (lf 10469810204)) (node (lf 10846892702916925472774) (lf 66526426882073) (lf 3162371) (lf 138550143057966))) (node (node (node (lf 11476787339) (lf 138554169589866) (lf 11476787339) (lf 11476787339)) (lf 66524279021593) (lf 123160269373598) (lf 3473755)) (node (lf 47830433718279) (lf 14027399367) (lf 1117020815994978472) (lf 3506559)) (node (lf 18144022454295) (lf 114912656949392) (lf 139104933028083) (lf 123155906297886)) (node (lf 15637749927) (lf 1794139) (lf 3522841) (lf 704579))) (node (node (lf 43432789811215) (lf 2072763) (lf 123709958095056) (lf 3342691)) (node (lf 84628054144109948558278664) (lf 99740291179273090748661770) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 122056462254222) (lf 1744981) (lf 13872528070710125068344) (lf 1335374)) (node (lf 7315234829) (lf 1810525) (lf 3326247) (lf 16644595832)))) (node (node (node (node (lf 4764917767) (lf 16912449622) (lf 4764917767) (lf 4764917767)) (lf 63225878454323) (lf 123709890977949) (lf 3195205)) (node (lf 936828446616682632) (lf 11953940565911115726914) (lf 2007269) (lf 3391859)) (node (lf 50031738707987) (lf 14027432077) (lf 202318730297424) (lf 136349643374616)) (node (lf 1466531) (lf 47834326425623) (lf 1056863) (lf 11677491246))) (node (node (node (lf 900812294652502150) (lf 15705350250) (lf 900812294652502150) (lf 900812294652502150)) (lf 1482931) (lf 6510338135) (lf 3277139)) (node (lf 14161436819) (lf 47834057990151) (lf 8121032807) (lf 3375485)) (node (lf 6862900449933387776138) (lf 53331750412361) (lf 1099011914909499570) (lf 133051376877596)) (node (lf 15503532199) (lf 136904298930389) (lf 3293443) (lf 12482953274))) (node (node (lf 13624500363) (lf 1414164371814629418) (lf 106389051217826615441096736) (lf 3342685)) (node (lf 87421443301523) (lf 15638077641) (lf 1630362445917470762) (lf 86871082516496)) (node (lf 34636696870935) (lf 50033618231379) (lf 139104664576181) (lf 128653464518686)) (node (lf 1400875) (lf 12765570287955625001034) (lf 3359007) (lf 15033172035))) (node (node (lf 43433863667727) (lf 2072733) (lf 63229100089443) (lf 3506535)) (node (lf 84122707067016) (lf 129206375243915) (lf 7315742797) (lf 86871619387416)) (node (lf 18144022470673) (lf 6241853525) (lf 16712106216) (lf 14631067738)) (node (lf 34637770711055) (lf 68725718605909) (lf 3440943) (lf 15033172046))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217e1a18441065d 0x812430c2dd0565 0x1b3c33c486380ea 0x219e36785de90cb) (w 0x21a641884bf106d 0x1a4a435c6b70d69 0x147c436c6b50d6e 0x21c624384b290df)) (q (w 0x1eba2fdc6cf0bf5 0x1adc3334873897e 0x21de25f857290eb 0x5a443cc8670cc5) (w 0x173c36685a490f7 0x21fe36786b090fb 0x1b32440c6cf0cc5 0x169433188838d9e))) (q (q (w 0x1ac2443c465110b 0x12fc43b84a510ca 0x222e367860e9113 0x19f2446c34f0de5) (w 0x2246255888f8b92 0x1694441c8830d61 0x22560eb84d69127 0x1a3a430c31510c1)) (q (w 0x226636688978d9e 0x17a244dc5a50a3e 0x21bc43b489d8b9a 0x2286116824e913f) (w 0x1692451c5fb0d1d 0x173436c48a58dae 0x1792453c5e90b4a 0x93a454c6010d2e)))) (q (q (q (w 0x6cc12948ab819e 0xd3c0c78464915b 0x22c608e8166915f 0x1d2c459c1e50409) (w 0x8c400a48b58e92 0x1aec30348b7833e 0x181e0d282230bd6 0x22e62d5854f0b19)) (q (w 0x19e245dc025007d 0x22a40b348bd912e 0x23062298178917f 0x11d423b838710c1) (w 0x230e22883f107de 0xa7c32e86af0c41 0x1b0c3324415882a 0x3940ba48c58d82))) (q (q (w 0x1f643bd8014918f 0x232e2e786be9193 0x18e2466c66d0cd5 0x234636a88cf8d2e) (w 0x1612469c5a5066a 0x126c24f88470792 0x18ee336863a8b0b 0x232c2ef48d58c06)) (q (w 0x235e43c84628bbf 0x4ae095812d0029 0x198c096c6cf0ca1 0x236e2e5861491b3) (w 0x178446ec6c30c21 0x236e46d865891bf 0x1dfe3ee877f0029 0x52470c12d0d7d))))) (q (q (q (q (w 0x52471c79b0ff2 0x523c1c7830fc2 0x189a3b6c7bb0eda 0x23962f8829f0b86) (w 0xaca473c6d30b49 0x203a474c42f0856 0x1802475c4470896 0x112c40846018b92)) (q (w 0x17ec35f48ed8882 0x1d4422687fa91df 0x3c009813e91e3 0x113c22587528027) (w 0x1e2400a413f91e2 0x4cc09b80148f13 0x1f643bd880f11e3 0xfaa479c4470896))) (q (q (w 0x167247ac2970532 0x218447bc49d093e 0x114420e847707d6 0x23ee35b864891f3) (w 0x23fe1d288fd8bc6 0x1ac4480c6cf0c89 0x147c2e6869a9207 0x241e34b86d4920b)) (q (w 0x1812484c0e501fd 0x23ec31b490b8b9a 0x243e19a83a5121b 0x198a488c4250565) (w 0x1b0c36049139202 0x245e2e585e6922b 0x6c248cc1d70361 0x1e94139891b842a)))) (q (q (q (w 0x24763df88150ef6 0x1e6e424879b0361 0x179c10385cb0c05 0x1e6c10a87b68b97) (w 0x20543bd81b0923f 0x248e30e829e9243 0x170e0d285c30be1 0x4c42f8c0df02e9)) (q (w 0x249e2ab8580924b 0x160c24f855b1231 0x1e8a48cc19b0b02 0x4c43bf4929810e) (w 0x52495c139026a 0x119a496c1350262 0x155c29d4467918a 0x24c64658632925f))) (q (q (w 0x18ca499c48709e5 0x24de33189358d9e 0x1b0c3294939866a 0x179249ec6471277) (w 0x250619a893f919e 0x250e2d785ab106d 0x25163ab85b30ec5 0x251e2d885b5106d)) (q (w 0x160c12381db0361 0x67c12649498b02 0x16144a4894b8336 0x3322c2c56f0792) (w 0x546122839502a2 0x25263a4844d0f49 0x83c4a6c23f0499 0x5424a7c94b1236)))))) (q (q (q (q (q (w 0x40c23a8151815e 0xa1c3ce4951820a 0xa143a549538e92 0x246a4a9c9530512) (w 0x246e4a581c3129a 0x914058814d0199 0x24244a881750722 0x12e24a5c45301ca)) (q (w 0x84a4a8c1c30a22 0xd9441249558386 0xa6c25d4957909a 0x12fc2544959852a) (w 0x147a4aec75d12b7 0x1d7425f895d117a 0x1da43d0801492bb 0x1f543bb801492bf))) (q (q (w 0x1d8423f875e92c3 0x259612080cc92c7 0x14e24aec95d0ec5 0x5a24b3c499093e) (w 0x25a614482071152 0x1cea4b5c19b038d 0x25b63e4875d021a 0x179c36bc66d0dad)) (q (w 0x25c6453816892df 0x25ce24d849f0afd 0x25d6070822b049d 0x147c2e4c5c90d29) (w 0x1e941d887b48d2b 0x20e4202882092ef 0xc7428549798e6a 0x1b3c341497b893a)))) (q (q (q (w 0x25f643685788d07 0x1a824bfc1e504c5 0x1b3c34e46a18d6e 0x1a76465869c9303) (w 0x1ad42c785c70d89 0x1ad635d85b68b8f 0x17ae0d280010bd6 0x1a7a465c5450ec5)) (q (w 0xe44066469f8d86 0x3fc08182731307 0x261e172803c930b 0x2465c8cb0ec9) (w 0x522dbc5b90b6e 0x1a422dcc0eb01d2 0x15142964989922a 0x263609987829317))) (q (q (w 0x13c22e6c5cd0c2d 0x1264245498f88fa 0x222c35f448b8342 0x264e207858a9323) (w 0x26560ef84fb09e5 0x265e3ff843f0ff5 0x18ca4ccc34f0a3d 0x150c2ce4897912e)) (q (w 0x25f64be851e9337 0xfac488c4211221 0x23b64768996933b 0x265e29484fb1335) (w 0x15a24cdc6970d0d 0x1a124cfc59d048e 0xe2c1ba46858d86 0x268e2e6825e9343))))) (q (q (q (q (w 0xfd2451c8a30409 0x18aa4d2c2970532 0x1514406462b8d76 0x26a627e8590934f) (w 0x93a4d5c9010d1d 0x13f428e49ad843a 0x26c635b867a935f 0x18ca4d9c41b0565)) (q (w 0xf14159487f90fe 0x26de10e8252936b 0x13724dcc6c30c8d 0x12f42c14997932e) (w 0x26f60ed85829377 0x14724dfc1ed0425 0x23bc2c849c19146 0x167c0f284fd040a))) (q (q (w 0x241430248ef8b46 0x241605d824e8c0b 0x524e1c0e902ea 0x86a381c70b0e06) (w 0xfc04f470b8356 0x18724e2c0810432 0x1ad614f80010d6a 0x31c06080350066)) (q (w 0xd60c480f901f6 0x3e6288850f0911 0x3ee2cc82470ad9 0x271e13b82750871) (w 0x5da0d3c1a70029 0x11f429d49c98102 0x230401482509397 0x273e1168252939b)))) (q (q (q (w 0x274623c831b08e9 0x274e15382ad07a6 0x23ac3fe84450ff5 0xe3c284859c91d7) (w 0x6cc12649d58566 0x5dc05a88c093af 0x2054225880293b3 0x2776074817493b7)) (q (w 0x23ac21d89df8266 0x11dc430847493c3 0x279615482a113c7 0x9c4b0844b1191) (w 0x1644f283e702ea 0x276c4f088eb0876 0x2796116827087cf 0x9324f3c2290505))) (q (q (w 0x128414181ab038e 0x23bc40347778eee 0x279c3bb88050a1a 0x24a44f2880d0f7a) (w 0x112c4b0808700ae 0xfdc0ba802700da 0x276c461841d083e 0x23ac1f383f506ea)) (q (w 0xa844f082a90876 0x239647281a48eef 0x2794477c70b0505 0x2324043808100ae) (w 0x107c20e83750eee 0x5d446183f5004e 0x276c4f088eb0876 0xf9e1f382a90542))))))) (q (q (q (q (q (q (w 0x13f40f283471381 0x168c2cf850d1032 0x183c4db82608eef 0x12fc28f868f0b9e) (w 0x167e2d1859f068e 0x18442e285fd0409 0x160a2e2c1e504c6 0x183e23c85cf85be)) (q (w 0x205c2cf881d078a 0x20c3d286eb0eee 0x207c3df80890052 0x278421d87fb1192) (w 0x5b409b810700da 0x184647583e70272 0x2584014816d04a1 0x112c475813713c2))) (q (q (w 0xf9e1f386111383 0x184623b82dd08e9 0x23ac21d83e7083a 0x276c4e088c287cf) (w 0x23ac21d841d11ea 0x27a61c7859c93cf 0xdd42ab80ff13a5 0xc7447c80cd0b3a)) (q (w 0x843858357055a 0x279c46480890106 0x230c09b816d0252 0x107447a847708ea) (w 0x276c4f088eb0876 0x7c427b49e787ce 0x76c10d49eb8a62 0x27ac4f7c57f13db)))) (q (q (q (w 0xc5440e83eb06ea 0xd5c289859f055a 0x230c083847712f6 0x1dec21d88f513b6) (w 0x1e943758777102e 0x20c3fd881f0f7e 0x278446480890052 0x4e40b689e700da)) (q (w 0xf9c47a88c3026e 0x270421d88eb13b6 0x23ac21d88f51186 0x112c3ea459f93b6) (w 0x106420d82b30fb2 0x23ac4ed83e70b3e 0x167e075896087cf 0x1dde2cf80eb11e5))) (q (q (w 0x1dee3d1844b0f49 0x5dc09b87771181 0x10ec47589e107ce 0x203c08b873087cf) (w 0x1e9422287a68eef 0x23ce202859091d7 0xb1a244c4990911 0xd3c23249c185b2)) (q (w 0x2786229817493b7 0xfc24f3c66d0d31 0x14e2212c42505f6 0xa44af49eb8726) (w 0x5d40bc80bb00aa 0x7bc4f249f18b4e 0x27d6229892493e7 0x1182499c50d1265))))) (q (q (q (q (w 0x27e60b289f790f2 0x27ee1fa831707dd 0x27f622680d502c9 0x93a4ffc22d0a81) (w 0x1b0c2f04a01844e 0x28161a884769407 0x220e2d288830aed 0x22142304a078a8a)) (q (w 0x282e49d86d09413 0x1ad2506c5a507be 0x12e2507c2ed05e2 0x98a508c2df05ae) (w 0x284e08689fd11be 0xfbc1f5805d0609 0x90c29a8568942b 0x286649b845c942f))) (q (q (w 0x119250dc4fd09b9 0x59250ec3a51226 0x194a50fc11d050e 0x169c4f14a039406) (w 0x28861af86b493c7 0x288e1d283a101b2 0x6da510c3671441 0x130e25584a50986)) (q (w 0x195c2d2815f07c1 0x130c33e86970daa 0x16fc1bf86610bea 0x28845118001141e) (w 0xbc415e844f01b6 0xe9c06c8a2585da 0xcd400c84c11442 0x19ec31c84ab094a)))) (q (q (q (w 0x1b5435b86970c92 0xbc415e844f0da6 0xf041594a2785da 0xefc4da4a29878e) (w 0xbbc08783e2936b 0x1a1c34b86569457 0x21e643c84648d0f 0x4340b24a2d82ce)) (q (w 0x23fa518c287145f 0x28ce4fe80d50766 0x28d636d817f0df9 0x118251bc3fb07c5) (w 0x59a51cc3e111b2 0x1fc4b7c5a512de 0x170430c86309477 0x13c251ec00105ee))) (q (q (w 0x279c3354a3f8a0e 0x2906116853a93cf 0x6c2521c12902ed 0x14e42a08243037e) (w 0xaa416d8373096a 0x291624385a7058e 0x6c2523c5610361 0x291c29d8a498452)) (q (w 0xdca525c1d70566 0x90c0d84a4d8f42 0xaa452685390a82 0x12cc25d81d71496) (w 0x169c3d087ad0ed2 0xc0417f8a45090e 0x1e843d6876909f2 0x291600584870b4e)))))) (q (q (q (q (q (w 0x292e0d8827d0a15 0x24dc19740398072 0xd5404f4a4d88ca 0xccc49f816886ab) (w 0x192443a8460949f 0xfc0ee857e90eb 0xe8c47e8168807f 0x23f647f816483bb)) (q (w 0x62c3a481270e51 0x4ac39448ff830a 0x1da40aa818108ae 0x142a095c4590f42) (w 0x121c29c8a518aba 0x295615687ad14a7 0x118252bc8a702c9 0x8645254a598776))) (q (q (w 0xd0c2324a5b8dc6 0x1b34367866314bb 0x35c5104a5f8b4a 0xe941d083f9067e) (w 0x198c325846108ca 0x19e433e86cf0d2e 0x1e7c2bf84bd094a 0xaf421d87ab0ece)) (q (w 0x204034835494c3 0x63c0c586e30e52 0xfcc3d3845714c2 0xe343d48705007e) (w 0x16041d489b50786 0x1eb42ac853908fa 0x1e943d78041055a 0xfe52a87a10f46)))) (q (q (q (w 0x1292531c08102e1 0x19d42428a0f098a 0x5c2532c5bf0cc2 0x1b3c319833500da) (w 0x1b8c1a284650cc6 0xaf421d80cf14c6 0x299c1a18a1c94cf 0xaf421d83d708ae)) (q (w 0x299e22c87a50f46 0x254c534c3f71411 0x299c3d3845507e6 0x6da535c43b12ee) (w 0x121425284ab098e 0x16fc33086750bea 0x59406d80d90002 0x186c35b85e90cf6))) (q (q (w 0x169408e86d90da6 0x114c3d3874912a6 0x1e7c53587a908a2 0x136429087ab0ece) (w 0xaf43ce80410876 0x131e3da87a50f46 0x944535c1d312d5 0xd5404e89c494db)) (q (w 0x62c371872900d2 0x3940b78705031e 0x11641eb845714da 0x108c0c0872880d3) (w 0x1e9c22a83f30e92 0x12920b7c2ad00d2 0xcda536c675090a 0x3640ad800114ca))))) (q (q (q (q (w 0xf8a0adc2bd01b6 0x2884507832f061e 0x5ac1da836700fa 0x18e40ad83a5074e) (w 0x17a432986490cf6 0x186c36186b70d2e 0x1b6436886d30daa 0x1d244a985a5023a)) (q (w 0x1ea422884530f4e 0xfc3da84c702de 0x27cc3ce87a3057a 0x14843d587670f3e) (w 0x10421d837709b2 0xfe52a87af0f4a 0x23c43a489531465 0x1c1447f8a610f4e))) (q (q (w 0xea44da83c30f52 0x156429e8581045a 0xab43d087ad0ed2 0xaf408380410876) (w 0x130a0adca550f5e 0xe84326866d0cfe 0x18642fa864106da 0x42df85c10cc2)) (q (w 0x1d9c3cf80db01b2 0xf5c09e895311fa 0x10421d874908ae 0x1e943d182bd020e) (w 0x742628a0e82df 0x12ac25283a507c6 0x1b3c33f86450ca2 0x19ac33183670cda)))) (q (q (q (w 0x1ca41fe84611472 0x5bc22a81270f4e 0x1d9c3cf845912ee 0xaf4083843b0f56) (w 0x5be3da87a50f46 0xab41168a510a79 0x16fc33085f4898b 0x129400081cd036e)) (q (w 0x19ec06d80d90956 0x1b4c2f386b7143e 0x254c45285a50cda 0x1e9c3a484c50f3a) (w 0x5bc3d4845108a6 0x14843d687670f3e 0x11f4020843b06ee 0xaf42d3805b09f2))) (q (q (w 0x29543d787a50f46 0x1b8c01c835482df 0x1d240938729031a 0x116447f812b0e0a) (w 0x15402987ad0ed2 0x4ae25f84a48073 0x169436986b70cf6 0x114c2628953039b)) (q (w 0x1ed40b780390f52 0x11f43d182bd02b6 0x1e9401f805b09f2 0x169c21d82ad0f5a) (w 0x1ea201cca550f5e 0x16044da803f8b6a 0x16c43da855902b7 0x1e843d6803902df)))))))) (q (q (q (q (q (q (q (w 0x1a45334039855a 0x16c43d782ad12ee 0x1afc2c640698f6a 0x169436683558d9e) (w 0x1ea42298953098b 0x1edc2d889f300d2 0x150c2ac855d0f6a 0x13a43d38a450a72)) (q (w 0xe4180805f00ba 0x193201cc43b09f6 0x287a034c5a50dae 0x1b442d244c7914e) (w 0x19462078a088bcf 0x150427c88b703e1 0x1eb40b746d78b4e 0x23c6156816f8f42))) (q (q (w 0x121c1178a6b0499 0x1e8401c80150dae 0x8bc00a46d78ed2 0x1e8427485410ed2) (w 0x1ca201cc0390dae 0xd0c52646d784f2 0xaf421d8a6105e2 0x1da40c78a5a91fb)) (q (w 0x23f43d248ff8f5a 0x28ca47ec7a30f52 0xfcc3a48953020e 0x23fc47e87a708aa) (w 0x11f429e843b045a 0x1e8c15e87a90a72 0xf0c1c687050f4a 0x15642c083a9136a)))) (q (q (q (w 0x1ebc15687a10f5a 0x1b0436185e691fb 0x942519c58b11ff 0x29360d88a45837a) (w 0x29145254a51819e 0x292e0c2870501ce 0x295636086c30da1 0x273c29e81bd148d)) (q (w 0x189c14f4a5b845a 0x3c408087048c4f 0x191c2bb8461074a 0x1b0436186b30cca) (w 0xe5c3db83fb0b16 0x3c62a1838f0aba 0x3c429e82291499 0x1da43d384570b72))) (q (q (w 0x10ec27d87a10f5a 0x1e8c3d282bd0006 0xb41264a4d88b2 0x29961168a5b14c3) (w 0x1adc3248a510749 0x15842d286d314a3 0x297a2b0c7ad0ed2 0x292c22a89530876)) (q (w 0x293422a874914ca 0x1e8c15687ad0ed2 0x1b044dc83a49497 0x3c42c589b9819e) (w 0x150c2ae87b707f6 0x1ed44bb8a4a81e3 0x1edc1aa86449497 0x33c2a1855d074a))))) (q (q (q (q (w 0x1da41168a5b0a7a 0x29421aac4fb0f5a 0x169429e86d30452 0x1da41aa89530ac2) (w 0x1da452343558f5a 0x292429e4a478f5a 0x1c140738a45148e 0x1eb43b48355076e)) (q (w 0xaf452587a908a6 0x23f43da87a30f4a 0xd563d780390876 0x23f615687a10605) (w 0x14e44ff89530ac1 0x1ea43d182bd12ee 0x23f422884550f4a 0xd5427485390ab2))) (q (q (w 0xe4001843b0f5e 0xd561568a528073 0x1eb41aa88f10071 0x1694483867c8073) (w 0xefc2c04355894a 0x1b34440845c89d3 0x14e427185a88ac3 0x23c601c85591103)) (q (w 0x22f628b88bd0949 0x193247ec4bf0686 0x1f40b549078cda 0x29542c84a4781b6) (w 0x3c44404a498b4a 0x25dc27d8447057a 0x11d2525c7b50f4a 0xe41c98a4d871e)))) (q (q (q (w 0x23c452587a91102 0xe43d787a70f46 0x292e2e686d891e3 0x16a2528c5a504ce) (w 0x5d43a444e589ca 0x29562ac858094a7 0xe41f583931101 0x139601c84e511e2)) (q (w 0x22061d286970c95 0x23c628b89e708b9 0x12d2137c26f03e1 0xe42d44a5b837e) (w 0x56a01cc4e50a1a 0x1ea20adc7a10f5a 0xe2272c5af09d2 0x160a01cc2ad02de))) (q (q (w 0x145c22e84bd0752 0x14720b7c7a30686 0x1b0c34887a30686 0xbc12844e98d82) (w 0x12fc2c187b494cb 0x117428b83a9097a 0x5ba533c7a30686 0x1b0436186650d22)) (q (w 0x14e42a1856d0b16 0x5be3d687b70b5a 0x23c2537c6bf0b21 0x16042bf83a9097a) (w 0x12fc4bb88f094e3 0x1e8c1a18a710f6a 0x13ec114816f0a66 0xfec21e87af0b5a)))))) (q (q (q (q (q (w 0xe415985070f6e 0x299a0b7c7ad0f42 0x1b0436186650d22 0x5bc29e85430b16) (w 0x16b427d843d07f6 0xacc28387b70f5e 0x5be3d687a10072 0xc740b784770f51)) (q (w 0x1eb43d082b30642 0x224c43b4a678072 0x93c016896a9127 0x15b40d58a73849a) (w 0x254c08e8a5094eb 0x13e40ef822d0f3a 0x1a253bc21d0e92 0x35411683a512a6))) (q (q (w 0x16041d483c90e0a 0x8b44a94a798e92 0x1a5c36a85a514f7 0x1ed425f84a50cfa) (w 0x29dc23e853314f2 0x19f253bc7af0b5a 0x33c25583a91102 0x93412781b31232)) (q (w 0x150423e8a751103 0x1e9415e8a770a7a 0x10ec2d384530f46 0xc640b787a914ce) (w 0xacc3d785070f6e 0x5be3d687a10072 0x150427c805b04dd 0x1b4c4d884a484df)))) (q (q (q (w 0x254c2bf85a5097a 0x1ebc2d68533045a 0x12f445e4a6788fa 0x1ed45338880917b) (w 0xaf4137847d11fa 0x11543d287a90f46 0xfcc21d85a708a2 0x1da40b787a707d6)) (q (w 0x16b4190831909f6 0xacc3d785070f6e 0x5be3d687a10072 0x15b4137c4d114b5) (w 0x14e42a082430362 0x141c0b784870a1a 0x1eb43b480390566 0x14d453840398f42))) (q (q (w 0xea422e416f8b6a 0x1b0c12689190cca 0x14ec2a1858b0d82 0x138c3d1834302de) (w 0x5be2da803909f6 0x16a2271c8d908c5 0x141c3db83fb02de 0xe2c2c0416f887a)) (q (w 0x5bc159838711b3 0x5be01c87a10f5a 0xaf428b89ab0741 0x24663d185b50686) (w 0x1ed425f87a512ee 0xe41ae84fb02de 0x5be3d4843d0f5e 0x1b3c4d5c68f0a39))))) (q (q (q (q (w 0xd0c21f83a10c8a 0x160c24288bc94b7 0xa7c31286610cea 0xea445ec3af0756) (w 0x1e8c1a182bd14b6 0x14843d587670f3e 0xe41ae84fb09b2 0x1edc2d783070f5e)) (q (w 0x1e841b782b30a0e 0x5bc3d387a50f5a 0x24620b7c7a90072 0x24663da8977097e) (w 0x1ea43d2843f02de 0x1ebc01c835d09f6 0x29c618e847682df 0x26d446c4a758642))) (q (q (w 0x22642d248d98566 0x29de041892c9133 0xa7c33886bb0c39 0x29d653a816e8c3b) (w 0x29e61c3838908e9 0x1e843d68a750566 0x93a0b7c16f0072 0x22844a94a758a6a)) (q (w 0x29fe2a1858094fb 0x296c1d488bd12ed 0xc1c3d18343057a 0x14843d587670f3e) (w 0xe41ae84fb09b2 0x22f63d285b50f5e 0x296e3d685870a15 0x2462540c27712a5)))) (q (q (q (w 0xacc1c3838b0b02 0x1e843d687a5117a 0x1ebc01c835d09f6 0x4aa45ec16f0876) (w 0x160429d87b508fa 0x16341d085430752 0x1adc35f86490cf6 0x169436686d30d9e)) (q (w 0x1edc05c80bf14fa 0x1e84156850706e6 0x10ec01c835d09f6 0x1e8c15e845108a6) (w 0x5bc45e87a90f4a 0xce423d49198f5e 0x1b3c319832f1507 0x36450785190d1e))) (q (q (w 0xe841d383b501b6 0x296c3db8a8100d2 0xe1c1c487b5097e 0x246415988d906ee) (w 0x1eb43d587670f3e 0xe41ae84fb0f42 0x1d2422887a70876 0x1e943d182bd08a6)) (q (w 0x1ebc0b788bd0f52 0x1edc28388d882df 0x5bc2d885ad0f6a 0x1e843d688bd0f52) (w 0x23ec1d140398072 0xf9245ec66702df 0x364507833702ba 0x192431c83a701b6))))))) (q (q (q (q (q (q (w 0x1b0c35b86970ca6 0x246636886d30daa 0x13e252dc5810f69 0x14342d44a8585d6) (w 0x2a262688582950f 0x2a2e2ad82290a75 0x1eb43b4826f0362 0x2a3601c850d090e)) (q (w 0x1e8a310c621053d 0x2a4622e8a8f8686 0x1b0636086c30cca 0x12cc25a8031058d) (w 0x12ea54ac4bd1527 0x163244ac4b3112a 0x75c5324a978a86 0x1e8454982c709ae))) (q (q (w 0x121c2868a8d112a 0x299201cc7ad0072 0x155c2ce40318062 0x77c17584f4951b) (w 0x99e08e82669533 0x1edc3d488e91519 0x1e843d685ad0b6a 0x160c0ed84d49537)) (q (w 0x2a7e1d48478953b 0x29de0ba8a7702f1 0x5dc04f80231259 0x13bc2a0402394ee) (w 0x5b404088b704e2 0xc8c53b8023004e 0xce41a384770dc6 0x8e2d487a10ed2)))) (q (q (q (w 0x5b617d841b07d5 0x6425548b78f4e 0x19d42fa84850986 0xeac14f86250cc2) (w 0x18e422e8335075e 0x1adc34b86630cf6 0x1b3436986d50d9e 0x10fc3d587670f3e)) (q (w 0x2202261c343057a 0x254c4ff822d08fa 0x13043308a6c8beb 0x5c0008a210b7e) (w 0xe841d282f106ce 0x18cc322885f066a 0x198c33686cf0cfe 0xaf421f845d0cd6))) (q (q (w 0x75c26a44c18686 0x2a72496c5831103 0x1e8c536c4c10752 0x1eb43d587670f3e) (w 0x2a6c18384d90a42 0xfec3d287af0072 0x27c64f8825094ef 0x4dc2dc85a9049e)) (q (w 0x1e943d787690bea 0x1eb43d082b313f6 0x130c3d2843f0b4a 0xfac1fb87a3057a) (w 0x148453b87a705f6 0x1e84159830709b2 0xe454d87a50f5a 0x46c1f144c38f5e))))) (q (q (q (q (w 0xd7c06d8a23141e 0x194c1d083a506ce 0x1adc32486d10d86 0xce41a08a9f0da6) (w 0xc1c3d587670f3e 0x99a511c7af057a 0x13dc10e879d03be 0x289c23e854113fe)) (q (w 0x1e7c511832f05d6 0x185c15e87ab0ece 0x1a5c31c86d90c36 0x2a6c3d785a50daa) (w 0x283c1f142678072 0xd9c1af80d7022e 0xe841d287050e52 0x1e741d483c90862))) (q (q (w 0xd04011847908ee 0x1eac3b3879f0672 0x192436886c30ca6 0x2302011c6d30d6e) (w 0x1adc32483a5019e 0x18e419a806d0da6 0x185e15e86d50d2e 0x1604511c5430b1d)) (q (w 0x2a761d489d094ef 0x99c3a480230c2e 0x2a6c3d785a5057a 0xce423b40238072) (w 0x185e1d4847484cf 0xcbc1ec8a9f8742 0x18e401183f704ce 0x1b5435b86970c92)))) (q (q (q (w 0xe454d85a50da6 0x93a011c7af057a 0x13bc13881350b72 0x14f2550c9ff045a) (w 0x2a962ad8aa38452 0x1e843b48aa10505 0x161c21885a9154a 0x163c4dc82509543)) (q (w 0x27bc10d854303a6 0x11d423b83a906a2 0x17d401c8a9b1542 0x32c0a949b98f5e) (w 0x9442dc80e9024e 0xd4418f821b03a6 0x1ca423a84770792 0x17d44dc83f7080a))) (q (q (w 0x2a9415987690046 0x1ea43d182bd0ef6 0x1e943d687a10986 0x130c3d488b70f5e) (w 0x8e3d687a10566 0x1e9c3d484c10f45 0xfdc488842f0752 0x1edc2ab8a8d0b02)) (q (w 0x1d9c3cf80230987 0x1ebc26c85210f56 0x1eb43d082b3060e 0x8e01c8a9b0f4a) (w 0x29b22dcc5430afd 0x1d9c3cf87a907f6 0x1e943d787ad0f56 0x35438248b78f46)))))) (q (q (q (q (q (w 0xf24536c3a51373 0x4741f14aa18752 0x27fc175879d154f 0x2aa62d3843b09e2) (w 0x129428a8a27065d 0x1e7c2c58aa908fa 0xaf421d87ab0ece 0x194c36686cf0d7e)) (q (w 0x1adc33d86d10d86 0x1b5434b86390da6 0xbac4c78a268ca7 0x194c1fb8a83065e) (w 0x18e455085810a86 0x1b5435b86970c92 0x1d242fa85a50da6 0x1e8c15e88b708a6))) (q (q (w 0x14843d587670f3e 0x1e84159830709b2 0xe454d87a50f5a 0x8c2d3843b0f5e) (w 0xe94489845c8c73 0x12ac53389d68ca7 0x169436986b70cf6 0x1e8c23e82bd0bea)) (q (w 0x1e9c17d845509e2 0x1eb43d082b30c72 0x1ebc01c8a9b0f4a 0x130c01185a70876) (w 0x1d9c3cf8a9b0f4a 0xe426c85210f56 0x1e8415983070f5e 0x189414f40238f5a)))) (q (q (q (w 0x19b434c851e8987 0x19ae22e86398cd6 0x1b0e1a184bf0b62 0x14e2368c4490b49) (w 0x12942a1891388fa 0x1adc358867b10ee 0x16c436686d30d9e 0x90c2b646cd897e)) (q (w 0x1e8a4c7c5390a82 0x25dc4ebc3fb0d86 0x1e9422287af0f6a 0x14f4139856c944f) (w 0x299e3d68953045a 0x33c2d489f10a79 0xea444483a50a86 0x1a5c32587a50b62))) (q (q (w 0x1ed425f84a50cfa 0x169453389d10f5e 0x129433e86970daa 0x289c3d487a3057a) (w 0x16c43d082b3088a 0x11f43d787b5097e 0x1eb40118587131e 0x25dc3614a278f4a)) (q (w 0x106c3d487a30ef6 0x1e9c17d83eb07ee 0x1e8415987af144e 0x289e01187b50f5a) (w 0x150c437c86f0ae5 0x12fc2d8847d0a72 0x1672533c3430f5e 0x1b3c331845d07ee))))) (q (q (q (q (w 0x129444486790a86 0x10f43d784bf0b62 0xbec4ce4aa18686 0xaf45338aa09553) (w 0xe44bb8a678f46 0x1e943d387b50f5e 0x1eb43d087b71552 0x7407780dc9557)) (q (w 0x12a44e985d506ce 0x19e435e83a1074a 0x1b3c33981550c8a 0x169435884851502) (w 0x1e7c36685731112 0x136429087ab0ece 0x1e943da84bf0b62 0x167415e85430c2e))) (q (q (w 0x2aac3d488e90f46 0x2aa43d387a511d6 0x1ebc01c8a270f6e 0x8c3d687a10566) (w 0x16c4347851e81bb 0xb40e345d5897e 0x15b4126824f0356 0x71e4a9822d0a7a)) (q (w 0x10ec3da89d70f5d 0x191453387b68c8b 0x1e943da87af12ee 0x1b540e386d08c8b) (w 0x11f4252867d0d2e 0x1eb43b48587131e 0x16920e3c7490f5e 0x1692339c5b10d9a)))) (q (q (q (w 0x12141aa49d78daa 0xa7c31286610cea 0x2a0433983b5075a 0x1e8c15e81c70f6e) (w 0x1e7c32287a908a6 0x136429087ab0ece 0x1ed425f85b1060e 0x3743d2843b0f5e)) (q (w 0x1eb43d082b30046 0x1b3c2ea41c78072 0xaf41a184a50cf2 0x1ea427887a308fa) (w 0x71c3d3845105f6 0x12fc06e85a70f4a 0x1ebc01c80230f6a 0x8e3d687a10566))) (q (q (w 0x5a206ec5610b49 0x71e30d80cf0bd2 0x9421aac55b0b01 0xe942b0c1b3019e) (w 0x1b5c3ce45d58952 0x1ca22f4c11d021e 0xff43db862584fe 0x24e4232464587f6)) (q (w 0x1b3c319885e8ce7 0x1174260866305da 0xe3454687b707f6 0x160415e83430752) (w 0x1d9c3cf87a302b6 0xe426c85210f56 0x56e2ac82ad0f5e 0x56a319c66d0cb1))))))))) (q (q (q (q (q (q (q (q (w 0x1ea43d283d711d6 0x19664da858082b7 0xab43d087ad02b6 0xfaa0adc0230ab2) (w 0x1b5e2768581071a 0x169249cc13d07e9 0x1b5c2d44a279496 0x156429c815b0f4e)) (q (w 0x286442f415b8046 0x22dc15e834305da 0x14842c083a90f46 0x1e9421d85590f5e) (w 0x8c26c83fb08b2 0x17d42d246d782b6 0x129433e86970daa 0x15f43d184bd057a))) (q (q (w 0x1b5c3d489b508a6 0x11f415687a10f5a 0x10ec01185590a72 0x17d63d787a502b6) (w 0x2a3436bc38d0b01 0xe42fa88b78f6e 0x13922fac0230ab2 0x13962ac88b70ab2)) (q (w 0x1c1406a81851439 0x16041a183a90786 0x1e8c3a487af057a 0x114422a87a50f52) (w 0x10ec27285f50f4e 0x8c01c855902b6 0xfec28184c082b7 0x1e8c15e80f10983)))) (q (q (q (w 0x1d9c3cf87a512ee 0x1ed426c85210f56 0x15743db87af02b6 0x7343d740f18046) (w 0x139644987ae839b 0x17d642f887f10ed 0x1e8c3d28977057a 0x3c43d383eb05d6)) (q (w 0x150c3d7815b0f6a 0x1ea2078c0230726 0xe4c1c780f108ea 0x254a078c77b0046) (w 0xe9411680cf13e2 0x169445bc6970c96 0x12fc36684a50cfa 0x14f43d787a3057a))) (q (q (w 0x16a41d4853908fa 0x3c40ad87b50f4a 0x25dc26088fc8d9b 0x1ed43d587670f3e) (w 0x19f2260c7a5057a 0x1ebc25f84a5116e 0x29ec0728178916f 0x11e419c833500da)) (q (w 0x1ea445b83b70e0a 0x1b5429085a50982 0x1adc31b867d0d2e 0xaf425f84a50cf6) (w 0x13063da87af0f4a 0x10ac3d489771541 0x136426087b70b3a 0x14e423e853d0f6a))))) (q (q (q (q (w 0x1ebc3d187a5057a 0x25dc1a1845c8983 0xfac1fb84190f52 0x1b3c33184c10f4e) (w 0x12fc15e84a50cf2 0xe427687a30f4a 0x56c3da80230f5e 0x1b34078853908fa)) (q (w 0x5e2078c77b0b52 0x17c18144c181d6 0x98231bc4f309e2 0x4ac3d74679944e) (w 0x23f42c488888d9b 0x11ca361c2bd0d86 0x10ac2ce44738672 0x1edc3d4855d0d9f))) (q (q (w 0x73236ac5ab0b66 0x1ed436a845314f6 0x10843d348b78876 0x1b0c3db859d1542) (w 0xaf429c847d0daa 0x16743db48fd8f5e 0x1ea44bb88fc9433 0x1ebc3d182bd116e)) (q (w 0x14f43d2843b0f6a 0x1b54078853908fa 0xe4011815b0f6a 0x41404e8356916f) (w 0x22241db870508f6 0x11f43d787a3057a 0x1ed43d084510c6e 0xbac27848898b4e)))) (q (q (q (w 0xaf436185f508fa 0x169c21d87af0f46 0x1edc44487a912ee 0xe3c1cb83930aba) (w 0x3c43d288b70a86 0x8c15687b50daa 0x118a011c15b0072 0x282c1f040f1910a)) (q (w 0xe3423c415b8b4a 0x16722fac477072f 0xaf419746c391d2 0x222615e885e8dab) (w 0x16a245bc26903e1 0x17c45b48fd88a2 0x121c2a0850d09e2 0x1da401c80231266))) (q (q (w 0x8c2d38a788047 0x7340ba8a7c9417 0xdcc15e80b9017a 0x169c3d787a10f4a) (w 0x289e3d187a7088e 0x292e0ba805502f1 0x16b423e841b144d 0x8c29886c30f6e)) (q (w 0x1e8450582b30072 0x169c5254a278f5a 0x1a5c3258a9e9497 0x1dec15e86cd0cfa) (w 0x1ebc1ae8a270f4a 0x8c23e87a30b4e 0x129425e857e944f 0xe84326866d0cfe)))))) (q (q (q (q (q (w 0xea43d2877b057a 0x14c451387b50b02 0x1ebc011835d08fa 0x23442d2464d8f46) (w 0x23460bd87488cff 0x289e05c80bf049d 0x8c3d08a0b06e6 0x240e48183a09417)) (q (w 0x22da533c07702cd 0x93a45bc05b0ed2 0x25040b34a6194c2 0x22dc530494180ee) (w 0x13dc1f8805b002a 0xdc415982fb0836 0x1eb43b48a0b06de 0x169c01180390f42))) (q (q (w 0x16c43da464d8c9a 0x18da45bca9b0ed3 0xe43d08a0b8a6e 0x28941f24a798046) (w 0xe9c1da815f01b2 0x1a5c32586570742 0x23643da86cd0cfa 0x1eb43d587670f3e)) (q (w 0x1ebc15e835d0f42 0x19f603b86e282bf 0x114c3d1815f0e91 0x29e429d847d0b52) (w 0xacc1c587a70c9a 0x57e01187ad0f42 0x1e8432680391415 0xb5425246978046)))) (q (q (q (w 0x1adc324867b0742 0xaf436889190da6 0x16a422987a30e92 0x57c34b853b08fa) (w 0x1e7c15983770716 0x1e843d687ab0ece 0x1e94326802306ba 0x57e47587a70f5e)) (q (w 0x22ea16ac29b0915 0x2cc4b2448b83aa 0x12260d084888c93 0x159a119c19f0465) (w 0xa641b94567893e 0x15a624f856886e7 0x12322b5c49f0ad5 0xa54164448d8342))) (q (q (w 0xb1e14a82c68593 0x7ca0f8c19d03e1 0xa5c18141f3833a 0xdd614c83748607) (w 0x14222b6c49f0ad9 0xa5c1824509893a 0x19ee14b8860860b 0x135a26ac49b09a9)) (q (w 0x127428544d78936 0x1a5e14c89a08a17 0x270207cc1a101f1 0x127c50b4295852a) (w 0x3ee1c980fa8da3 0x21da369c45313a1 0x125c2aa48618b62 0xb0e14682c28aab))))) (q (q (q (q (w 0xbda17cc28f05f1 0x124c26642f7851e 0x154e24b8552899b 0x6da111c1970445) (w 0xa441b641b78326 0x79e0ca81e686db 0x120a0c9c1930371 0x66424041b98332)) (q (w 0x6660cc84848903 0x2722241c449143d 0x21c4df448588a6 0x22ee0738a4490ef) (w 0x22ba46cc43d146d 0x16d44ed48af8b6a 0x259614b89e29233 0x28f20cbc1970c0d))) (q (q (w 0x254c45a4607851e 0x268621f8a1c916b 0x284a4dfc28f141d 0xa4451049c1850e) (w 0x194e21f865293b7 0x28e2478c5b511e1 0x113c4a049e3887a 0x16fe2df80009283)) (q (w 0x22e0c5c10001 0x16f400045bb8b76 0x16f62f681a48003 0xa7a0d2c5ef0349) (w 0x188c14f45ed8c3e 0xe163218384853f 0xe122d2c6d90b49 0x19b42ed43858d6e)))) (q (q (q (w 0x174e30d85d28bb7 0x17722ebc61b0bad 0x1aec33845dd8c36 0x16ee35e85ba8bdf) (w 0x17b22dec6bd0b79 0x1abc31045ed8d7a 0x187e346862c8c37 0xa7a000c68d0001)) (q (w 0x1984317429f8d1a 0x16fe33085be8c43 0x1762261c6610985 0x18642fb45d98c32) (w 0x182e30c860a8bef 0x522e0c6190b81 0x6a400a419b8336 0x6860d080148353))) (q (q (w 0x520c8c1910029 0x67c00a419d833a 0x18663b88014833f 0x52311c7870029) (w 0x1e3400a462d8e8e 0x190e3ca80148c5f 0x52330c7270029 0x1e4400a466d8f32)) (q (w 0x5637080148ce3 0x6c2003c0070361 0x440d8400d801a 0x6c63b981b08023) (w 0x12020dcc2930371 0xa4c0cc44818526 0x6e624881b88333 0x662149c4910901))))))) (q (q (q (q (q (q (w 0x1f9c3c441998922 0x124614d84888903 0x3e2246c4990919 0xe2c36840f98932) (w 0x3ee24f80fa8d1b 0x6420d0c29b0341 0xa2c30c41918ede 0x18663f286228517)) (q (w 0x14220d8c7e70361 0x143c43b4623863a 0x18b63a7862c8d5f 0x190a317c7eb0c5d) (w 0x1cb433046438fe6 0x19b63fb866c8cc3 0x52338c7ef0ce1 0xa144bf40158dce))) (q (q (w 0x1aee0be89c08d6f 0xe1c0af85ab14b5 0xe2c36187b706de 0x1e8401c80230566) (w 0x2e453e415f8f5a 0x23f42d4845306e6 0x1b343da46bd855a 0x12941d484bd0afa)) (q (w 0x239c47d89b10742 0x1af41ae853b08fa 0x1ebc011815f0c9a 0x1b4632685a88d9b) (w 0x1b661da83ad0985 0x57419b46e18742 0x23ec46783e5074e 0x179c47389d71276)))) (q (q (q (w 0x1c9e48188608dcf 0x14c427882eb0dcd 0x1af41ae80390d9a 0x1d2421d87a70c9a) (w 0xab41b980bf08a6 0x1e8c15e802302be 0x22dc3d786d10f4a 0x57e32688fd0072)) (q (w 0x289c1b94531950e 0x114418182ad0c9b 0x1434278805f0a62 0x8c0af84871266) (w 0xbbc36a415f8072 0x1af61c384748a63 0x982366c93b0c69 0x2fc29d46d1822e))) (q (q (w 0x1c0cf46d586e6 0x8bc0ed8747801a 0x1e8429f857f0452 0x144c2d4476f8f5a) (w 0x9c23b9c15f0ee3 0x1e1e00580bd03e6 0x21f43c4c6bf0b1d 0x1e4644c851c8f1b)) (q (w 0xe823c3c78706e5 0xc7445b479580d2 0x1f961c489ea8f33 0xe2e29d838b0a81) (w 0x14e4298838f1505 0x1b9c4eb835d119e 0x1d243f2838b14f6 0x1ca243bc2bd05de))))) (q (q (q (q (w 0x10ec1fb84311456 0x1e9c22987490f46 0x1e1c2a0490388a2 0x17523c3ca7b12a6) (w 0x1f44ed82d105a6 0x241c298833700f6 0x275c45288cf111e 0xacc18387870dce)) (q (w 0x1d9c3d587ad10ee 0x1d2421d87a10912 0x1e8c15e82ef08a6 0x11443d387af0f4a) (w 0xb4e0af87b10ee6 0x15643db85ab0f69 0x236c13045d58aba 0x9dc2f4879d07ca))) (q (q (w 0x296c2d085ab0f6e 0x175429c835d070e 0x1eb4159838b043a 0x1d2421d87a10912) (w 0x1e9c3d182ef08a6 0x57c3d8877308a2 0xc8445b487785a6 0x24ce49f816691b7)) (q (w 0x155c4bfc5ad0f6d 0x122429c85b10f6a 0x1934169815f0f42 0x1dcc2288877055a) (w 0x1936083817685a7 0x18cc19983e300da 0xbbc50d86890c76 0x29ec23c83390f46)))) (q (q (q (w 0x1b432687488ee7 0x18cc1998a2b07c6 0xbbc4eb88a5119e 0x275c4cd8a1a8c9b) (w 0x1edc3d182ef10ef 0x1dcc3d887a708fa 0x1edc3d383f70f62 0x1f94475847d0a7a)) (q (w 0x106421583890726 0x1a4428e4773871a 0x270627e8a1b0d0a 0xce44e089d50f6d) (w 0x1dcc3d8847708ea 0x57c3d087ad0566 0x1dcc50a87a705de 0x1ec43d087ad0566))) (q (q (w 0x47c0f349eb82be 0x79e23e89ea823f 0x1e8a43bc8770f61 0x293429c41e783ce) (w 0x1eb4159877303ce 0x16da0f3c15f0f42 0x130c49185f9023e 0xafc15b81f50626)) (q (w 0x13841ef83e50092 0x18cc199832f09ba 0x275c45288cf1336 0xbbc3b3879f0f56) (w 0x1dcc35e81e68093 0x57c3d087ad0566 0x79e28486ce823f 0x5a406d80d90b81)))))) (q (q (q (q (q (w 0x164447083e289c3 0x2252284c405022e 0x11f419785f9856a 0x1eb445288770c76) (w 0x4940e2819a8d7b 0x23040ba825300aa 0x5dc02881528ee7 0x100c4ed49eb824e)) (q (w 0x286a505c3e307ca 0x1a1e23e8a2b0d0e 0xfdc21687e50e52 0x58450547e585de) (w 0xccc15f82b700f6 0x18ec3198a83065e 0xe2c23e8a1b0d12 0xbbc3b387ab14f6))) (q (q (w 0x1af20b0c7490fca 0x1f940b08a8314aa 0x1e843d682b305a6 0x1d243d285a70876) (w 0x1e9c3d182ef08a6 0x57c3d8811f08a2 0x1af649d85e682c3 0x28aa33ec67d0665)) (q (w 0xd7448947e5880a 0x24ec34283e509ba 0x2a042f484fb0bce 0x5843db855d0d9e) (w 0x10ec3d087ad0566 0x1e8c17784530e92 0x1ec408f84510f4e 0x474130416182be)))) (q (q (q (w 0x179c46e822d0f3a 0xe3c29e821d14f6 0x1d243d38161070e 0x47c21d845308a2) (w 0x47e3d687a10566 0xf5c3a486870f0d 0x47a0b0c7b105de 0x4b4537468793a2)) (q (w 0x240e1fb89030d9f 0x244e20286cf1455 0x145c505c47d1529 0x24d4342868f1436) (w 0x11ea507c4fd0c6a 0xccc03b86e306a2 0x13f44818a83141e 0x169c08f82d30f42))) (q (q (w 0x1e8c17784530e92 0x240e0af87b10d0e 0x582509c47d1435 0x16420b0c3f702be) (w 0x11f450d899b0d8e 0x274c4fa8373131e 0x161c1eb82ad0f5a 0x1ca4284879d07ee)) (q (w 0x1dba50bc4fd0862 0x286c2c5847d0a86 0x1dbe27e8685122a 0xcdc1a082bf13b5) (w 0x1b43b786350666 0xd74083811502ee 0x1d9c3d583df07c6 0x285c367876f85de))))) (q (q (q (q (w 0xbbc27e83070f4a 0x584218872907ee 0x47c15684310e52 0x5860af87b10f46) (w 0x1f9450bc2750e51 0xccc31a893b143b 0x2814371834700ee 0x287e177874912a6)) (q (w 0xce44c7847d1381 0xf4c4fa847706e6 0xab40af87b10f5a 0x1ec24e0c587023e) (w 0x270436784050ede 0x240c1eb83070f4a 0x101408f8161143e 0x1e8c17785090f3a))) (q (q (w 0x1b3e0af87b109fa 0xf4c07289f10ee5 0x16a408f82ad0f42 0x914065476f85a6) (w 0x2be0ba8153015e 0x3ac3b9c1c504a1 0x49c092895f1383 0x1dbc4f8c3c9015e)) (q (w 0x1b3c3948477063e 0x1ec43d18161143e 0x240c08f82ad05a6 0x18cc50e416182be) (w 0x11f41778a1b0d12 0x1e1c3d1874912a6 0x47c156816108a6 0x5860af87b107ae)))) (q (q (q (w 0x1f403d80a10b7d 0x263c33a833306e6 0x11f40dc843104ce 0x229443b87290c76) (w 0x1d9c3cf87ad1226 0x161c1eb82ad0a42 0x2863d882ef09fa 0x3440dc85c10ced)) (q (w 0x59450d807d00f6 0x195c44e899b02ce 0x43c515817d0cb6 0x28122dfc2ef080a) (w 0x60c52746cf8862 0x99c36786e300ee 0x3542df87290862 0x2841e487050f4a))) (q (q (w 0xbbc29087670f3e 0x15c0f940a18f62 0x284a2dfc17704e2 0xdcc32b85411336) (w 0x16fc083813107c6 0x1e7420283d7045a 0xab43d884fd0a12 0x1ec4177815f023e)) (q (w 0x240c0b080a10e92 0x57c16984a1023e 0x142627e87908143 0x16fe0b0815f0f62) (w 0x14743b7c9890b19 0x10c413385be8f0f 0x1e8c08f80a10e52 0xd7415a86e68143)))))))) (q (q (q (q (q (q (w 0x21dc23e898f112a 0xbbc3d285870f5a 0xd044ed45bf8f62 0xf9428e807b00fa) (w 0x2274319869102d6 0x1f634586890d0a 0x15ec00883730a71 0x286c23e8a9304de)) (q (w 0x9ec3ce811d00fa 0x1eac3d687a104ea 0xbbc1eb83070ece 0x1ec427e89130e52) (w 0x16fc1e4870501aa 0xab40b085a70f46 0x240c0af82d3023e 0x28422987490f4a))) (q (q (w 0x44003895e80fb 0xd7429e40a1801a 0x16fe010894a82c3 0x3940bc8a4b0116) (w 0x10bc23b83511502 0xf4c34346898b52 0x1a1e08f8689055a 0x10bc3438a711519)) (q (w 0x33c0b94687823e 0x276c1f283a3020e 0x6c03882b70e92 0xccc197806d00ee) (w 0xbbc49d863b120e 0x1b8c3d185e7114a 0x1d9c3d5833906a2 0x11dc1d487b1060e)))) (q (q (q (w 0x47c217815f13a2 0x1f43db86870f4a 0xd1c499833280e3 0xd4433e417380ee) (w 0x784472467d8672 0x984131837b046e 0xf8c1f281cf0992 0x17a444185730f3a)) (q (w 0x1e84361854304ee 0x1d9c3cf87ab0f5a 0x1ed41778749060e 0x1ac42f3893b11ba) (w 0x1edc2298a8110fa 0x1c43d1811f00fa 0x135a343c15f0f62 0x225454982951176))) (q (q (w 0x1a1c27d84dd08fa 0x1eb43d083a907a6 0xbbc2d382ad05a6 0x114c54085e70d0a) (w 0x1e8c08f807d0f6e 0x1a1e0af87b100e2 0x11ea344c10f13f9 0x18ec33e842f0d0e)) (q (w 0x1f43db8a81114a 0x1d240af87b105de 0x47c03887a308a6 0x1a1e0ed80a08cfb) (w 0x98426e821d1395 0x27f42f088dd0d0a 0x9fc3ce872902fa 0x11ec1e4870504ee))))) (q (q (q (q (w 0x1e8c17787a50d17 0x13ec0af8a810f62 0x1d242ab85e9063a 0x19f4546807108a6) (w 0x1f43db811f085e 0x1f627e8a4880e3 0x60c0b9467d8f62 0x8bc074824e9207)) (q (w 0x24ce0d582829227 0xc6c18f89f111dd 0xc6e4a982ad06a2 0x1c142f183b702dd) (w 0x273c06780e702c6 0x1ca40bf8077038a 0x4f4097874912be 0x1dca0b7c1070272))) (q (q (w 0x4dc4e9895f01ca 0x1b8c3da816f12a6 0xd741f887a3140a 0x106c1f587a506e2) (w 0x7144af45e388a2 0x1dce116813d049a 0x1dcc4a9831b0da5 0xfc41b885e3151a)) (q (w 0x114418a831d07d6 0x1a1426e431b8836 0xb4c18d84768bc7 0x65a18dc41b08a2) (w 0x15cc05382370996 0x21f435883a31106 0x9840f088a5120e 0x1edc361854304c6)))) (q (q (q (w 0x179c46e8a9d0a12 0x1eb43d0816f0f3a 0x57c3d885210f56 0x1e9c18d845105a6) (w 0x1b8c083811f00e2 0x1e8c1ae83710f4a 0xc5418e83eb07e2 0x106c228833906a2)) (q (w 0x1ed408f80710f4e 0x114420d847682df 0x5bc08f80710f4e 0x65e0e9824c82df) (w 0xfac4f7821b0a6a 0x114420d8a05062a 0x78620d845108ee 0xe8c083835d07dd))) (q (q (w 0x7ce0f989e485a7 0x5ba18dc8a713f9 0x47c03887a703c2 0x79c3db40718ef6) (w 0x1e8415985d50b5a 0x47e038815f0f5a 0x11dc0b7c07111b6 0x786038811f0f32)) (q (w 0x1a2a0f3c5b100e1 0x1edc27d85570bd2 0x1e642d085ad116e 0x1e940b78071023e) (w 0x1e8c17784530e92 0x1ec40f084510f4e 0x1c60f387b502be 0xedc382809d0209)))))) (q (q (q (q (q (w 0x1e8c1ab82bd0e4e 0x14a434e858a813b 0x47e2a2847f09fa 0x15141b2809d0f5d) (w 0x1edc1ca838d0f4a 0xacc20c87a70856 0x1c43d987a10f5a 0x1eb4159841911d6)) (q (w 0xaca04ec7b50f42 0x57e3d087ad072e 0x18dc35f84fb0b15 0x47c1f087b1025a) (w 0x1e943a48365021e 0xfdc0af85a708a6 0x10643d3842d0e52 0x10ac3db87b30a8a))) (q (q (w 0xb543d087ad0566 0x106447587af00e2 0x47e3d087ad0566 0xe8a0afc8e107c1) (w 0x3540b7c3e1127a 0x1ed20f0c365076e 0xf7a04ec09d023e 0x13f4177858b11c2)) (q (w 0x47e28687b10f46 0x24c419741e78b52 0xe5627e82ef0b16 0x1e921cbca870f61) (w 0x1edc2a281e706ca 0x1c43d987b507ee 0x13f431b87b083cf 0x14a42c5847d09f6)))) (q (q (q (w 0x195409686a10d7e 0x1d241b2810f07c2 0x79c2d384530f4a 0x1e9c216872907ee) (w 0x1ecc3da85450832 0xacc21587b700e2 0x27604e87a10f5a 0x162c23e84fb0c6d)) (q (w 0x4b435086bf0a52 0x1e220f3c3e10caa 0x43c215c3e1025a 0x1064475809c8bab) (w 0x2763d087ad0566 0x14c417785e30c69 0x18dc3d8847f09fa 0x178e3d387a10f46))) (q (q (w 0x1eb415983930dad 0xe5204ec09d0f42 0x1e843d8848d0bf2 0x1ecc3da85450f5a) (w 0xe5608b842a8727 0x163c368852707c1 0x145c44b832e8bf3 0x1b5e04e84748d17)) (q (w 0x4740878a170f39 0x169c22981e70e92 0xd941eb87a10dae 0x1dce03887b30a8a) (w 0x1e8416a850b0c6d 0x19d415a86e08f13 0x14a423e8293112a 0x179c452869f120e))))) (q (q (q (q (w 0x9d44a946e18942 0x114c3c486e10f33 0x100c39484750b4e 0x1edc2a28773080a) (w 0x2743cf87ab0f5a 0xd9426c83d70f6a 0x1472370c0710f66 0x77c27a877389f6)) (q (w 0x9dc3ce82630f13 0x237449d83e505d6 0x2a0443e85e70d1e 0xd9423d83390bd2) (w 0x1b5c2d384530e92 0x1c43d9809d0dc2 0x3ac074895e8daf 0x1b5e36b87a48dc3))) (q (q (w 0xe4a441c50b09e1 0x178c39487af080a 0x254c3db897b04ea 0x12341eb87b31502) (w 0xe4e3d183390f42 0xad444ac8950f5d 0xe4c02486e708fe 0x1e8c3a4836505de)) (q (w 0x169c22983390f4a 0xacc1bb847508f6 0x1ec43d9809d0f5a 0x1b5c3d08071091a) (w 0xe4e08787288093 0x145a36bca930f5d 0x172445bc59d09f6 0xe842a2864b0f6e)))) (q (q (w 0x236e25f82bd0e4e 0x23ae2a28405023d 0x26041f2825d0a59 0x9d43ce89ab025a) (w 0x151427e88eb0e52 0x1ec417789d50f6e 0x1e8c46d87af0a1a 0x1eb4159838f0752)) (w 0x16a419c83650f42 0x27403887b308ee 0x25d8f4a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406538375),(6,125356406538379),(8,125356406538387),(9,878304192523108507),(10,657604719695413264),(17,8966176081197418266670),(24,1630343),(26,3122240455364105195389349438561857214248787978),(28,8966185102140568354862),(31,123156980310062),(36,41210631946344973253429358038597984302),(52,188574834868286),(56,1094498417932353582),(62,4722929491653247598654),(78,68010231733047757523386414),(80,1026919682765291566),(87,549711876184923292575420579980),(110,38689205319407381657550910),(120,38689205319407381120532512),(124,131406874820783),(125,16645005533),(143,325348327764251681985475864222042845495342),(149,1612355193965133894),(150,3383643),(159,1294431),(168,14832296085),(173,38689094629935189986885658),(175,14056842373115293614106),(176,134156727500883),(182,8670983146620136865997),(183,232760536037206414168659542038),(185,232756606400986244287413043217),(200,80273610948643),(201,1324114368224616454),(203,1458345),(204,194621209395299),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(210,14905419600110310195234),(211,873791246241448070),(212,873797843311214726),(216,13087703208),(219,1324083581899038726),(220,194621209362531),(227,130871791313366320427556878),(230,4665385050663646290981949220044846),(238,1906764406487333368666467946643470),(240,2454456316664039130489589294383129),(243,178114211754951732924860099543585554468385572101177370),(248,102266259726474),(249,8966171564951662182538),(273,1378164161628233746),(281,1089973376486105234),(302,2509136041635968389231920485823408265421643822),(307,123709958094929),(311,1121527164602957993),(325,80273610948675),(329,194620672491619),(330,14564253830),(335,14794739153262386675778),(353,12027736550504451858438),(355,13423403142),(356,15436669062),(361,6937133796325314169927653866561558),(362,16242229475),(379,12175328513094859710474),(380,12175328519691929477130),(385,119860459298954),(386,128656552321162),(397,316941063023831003756406980633),(426,136905506881717),(438,12470512453668838203410),(441,119860996235410),(442,133055135768722),(450,127243722573444371188432916),(453,133605831123122),(457,6420169549223660085275),(458,2596457949339552330425275408408605),(459,1040453571391078446),(499,131406740316255),(522,2028478672963555933725056765018140),(530,9335110969269954388122),(533,316950433268988321585116626970),(563,115154907121676045832028192),(569,1013431976714764369),(576,125903880405126),(577,10551947470165694996502),(578,1013397337668722827),(580,128658297348290),(581,109962371203209),(582,133056612294850),(584,15705358563),(608,122056462155911),(609,14942313105852063088706),(610,4722929496601989464126),(611,316941063171404971189557518358),(614,13282196222757367775272),(618,128108541313192),(619,136355079848104),(624,556749474090266561228193417926154848944138),(625,104879037654952797627088928),(626,4665385050663646372046743720673326),(628,14057202680877833527342),(644,4722929491653247500350),(645,16913375436),(664,826976288808761382545797021775),(681,13724918087124272185396),(682,13724936101522781667380),(688,319511),(691,1135043461982863572),(692,1117027414004367540),(693,1135041812513849524),(694,1135043461982617780),(706,16711950489),(719,716155363678830670),(722,237503102304318),(731,14351864145614343323654),(732,16712007797),(733,14499438098204019736582),(734,14499591230488700059682),(735,1013397337601597575),(736,15089733908562725388294),(737,15089887040847405711394),(738,3947882487389488365582),(739,1697927436652413020),(740,3481969),(741,1292567181070221326),(742,3547451),(743,136903694885065),(745,3547409),(746,2596457949339552330425275408179229),(747,3547417),(748,3350811),(749,3514653),(750,3547421),(751,3121439),(753,21742468650882092819266423091625313122214373621806),(755,228707009282110),(756,9334836177663061909531),(757,2028404384168011861222355525255174),(758,14499591248083033849922),(759,3187043),(760,999886538786676883),(762,123709958037712),(763,3350823),(764,34714522342944213141358224298883669902270574862362),(765,3383599),(768,3481903),(770,166584602394704),(771,262466865186225991416331452422),(773,3350835),(775,1121520017173315785),(776,123709958095049),(779,123709958094937),(780,80273610948709),(781,14647165200672710262850),(782,13097638698481107927106),(783,3285323),(784,3318091),(785,15906717905),(786,139099898232860),(787,15052993570294320398402),(789,3187019),(790,711649014735487006),(791,1035908187906162790),(793,3514715),(795,71939794188743398680789186),(796,194072393089104),(797,3514703),(801,1089951383434608754),(802,783679667718283310),(804,116560246309013),(806,2475619574834094525027815969357396930464170013),(808,316950432568012044583183843357),(809,316941969902780279295553617942),(812,9187577552375861838018),(816,702641815480746012),(821,38689463587336312253513808),(822,1116972981198831736),(824,1053922586415644778),(825,2596388618048038926270742678208526),(828,4722789855323438333978),(829,1026940026280878283),(830,579408531381640689528177410094),(831,184176788357182),(833,3383659),(834,3416427),(835,1049464069583913006),(836,708129208743646459652649230361),(837,316945294891533095044219748422),(838,136355885244595),(842,233654811689040),(843,134706416476306),(846,3121523),(847,3416435),(848,3449203),(855,1058442130840871051),(858,2028448957264014187361744988487686),(859,1414189110826229786),(861,3209999204295301636121),(862,190773858123838),(864,943362902931416389558953771054),(865,76473561164708137047490754),(870,2842959),(871,1013431975707648145),(872,11584965139944509423645),(873,123709555318943),(874,9003105606939157627091),(875,589329584736207807250613190702),(876,122408203798455938494070850),(880,783713756471443502),(883,21269554704392781535618445367853957151),(897,684627416971264024),(901,12148129936),(915,299616552156283516705145765958),(931,8412589094907325776018),(948,136351119843374),(950,837749804301860922),(951,1661898639633449068),(952,128658297307310),(953,202326045360208),(955,981870486445580315),(957,11677720622),(959,981864992377716826),(961,1008886590141939808),(963,576529479565672528),(964,111229957113181941516599339),(966,4722929496601049923646),(968,576520132240212030),(970,38689094611918592454213694),(972,95668116103231),(973,138550546071676),(1010,856692290065372727563801321501),(1071,1504255607157899334),(1072,1693419988130259032),(1073,11142112669538808225809),(1074,3383655),(1075,3383583),(1076,1117019166458323040),(1077,3449209),(1078,3088753),(1079,4722911482203211497552),(1080,8966189605742343676102),(1081,1035923579927863342),(1082,103670111835338168452448288),(1083,4746514689078400546630328170037294),(1084,86745150360733359738060832),(1085,106691171848117653227094030),(1086,227057741840446),(1087,3088719),(1088,1049465172316979367),(1089,9298230999068712730826),(1090,194072393007166),(1091,38689205319405182097276960),(1092,12322888965331752706122),(1093,3383611),(1094,1035907085978312785),(1095,3481959),(1096,1914086473058533414),(1097,38690090862208159234850878),(1098,5030626910081424653333738780672046),(1099,3023183),(1100,202868486029374),(1101,576517933216956478),(1102,3547423),(1103,38690090862208709594644560),(1104,16308986006),(1105,1661862350514634766),(1106,235304079048766),(1107,157788509290558),(1108,2482463),(1109,1458199),(1110,11946606631),(1111,12986944728738331566097),(1112,708130115585585138057680773134),(1113,11142315339769518088206),(1114,91280762353413126405472270),(1115,111230510556046445054328912),(1116,1711436585998581813),(1117,11342651527),(1118,13023824702788267032598),(1119,91579599102934788543299598),(1120,123705729663118),(1121,8412728728488691384474),(1122,3121505),(1123,122056462254233),(1124,80273610948694),(1125,9298275992726473170974),(1126,3514721),(1127,3481935),(1128,67101803149186385637130270),(1129,38689094575885396583366670),(1130,2744623),(1131,86745150360733360006496288),(1132,12765709902292852490266),(1133,182602574136327416631409141650264007827440487417634862),(1134,3416379),(1135,2580767),(1136,3121499),(1137,1134987379708313724),(1138,2028448957264014187371642338213922),(1139,230906032537662),(1140,9335079445721964413122),(1142,1835103),(1144,32644834489263166379982928),(1145,14020102025498287890461),(1146,122060556427459),(1147,16980418780),(1148,76472860111866094232944834),(1149,3449175),(1150,15973753051),(1151,209465555796030),(1152,3383639),(1153,232756606400986243737321676817),(1154,10403102867),(1155,3514711),(1156,87421443276936),(1157,3547439),(1158,2810191),(1159,232759326963776813753937608718),(1160,9335079443522806939842),(1161,16308756627),(1162,3416445),(1163,3514655),(1164,12986944728738331623441),(1165,15504015535),(1166,5771837486),(1167,138550545711150),(1168,12080971862),(1169,14315123807345938333762),(1170,999901932285010067),(1171,139104933011672),(1172,716150965162065966),(1173,842260551895662682),(1174,9187514501980474638503),(1175,1139547611231699122),(1177,138550948733084),(1178,3383631),(1179,2892111),(1180,8191340772507713495179),(1181,3416411),(1183,2744607),(1184,198094285153421644000561152017),(1185,136354475286653),(1186,1117015863494451230),(1187,16644833409),(1188,95668115595310),(1189,123705729687688),(1190,1482918),(1191,16040886447),(1192,127558852591791),(1193,102266259619903),(1194,1071983716652630158),(1195,8929260079443331440723),(1196,130857387450534),(1197,1612355193964904486),(1198,614087778549924089557195997214),(1199,783706608773414958),(1200,80273610948686),(1201,8929278060856559296542),(1202,8818570611658029957323),(1203,16309330130),(1204,28411490926041094410125326),(1205,1035923583082487942),(1206,8486340030308973068315),(1207,38689094494794762149904398),(1208,38689094494794762149871630),(1209,2040037),(1210,12550611091),(1211,1116988371609788462),(1212,9298167939323382202461),(1213,16913375441),(1214,4722911475605067923512),(1215,138550143098926),(1216,3383667),(1217,977380085656101010),(1218,6899784929231949152392),(1219,977373487780929670),(1220,3121521),(1221,13651153631026661179442),(1222,67707926288481080732336224),(1223,76171477315282266889027794),(1224,3121467),(1225,114852675792886373586575389),(1226,1071985919097937963),(1227,7505387898412235848170025041674314),(1228,1657395038596636689),(1230,626466576841461225469628711106),(1231,76473708765686722736128212),(1232,316941969755201819257287737366),(1233,1950092727471718442),(1234,122060489121946),(1235,1134973634403524686),(1236,1711438235534450780),(1238,1228851),(1239,1657395040006004816),(1240,3449191),(1241,68917073748282960657318082),(1242,9187505493132019597506),(1243,11141300275),(1244,6420151532626127347735),(1245,16711876713),(1246,16711876777),(1247,2028466290842674116885172300431366),(1248,15503450247),(1249,14899470483),(1250,515043508500448168123758108806),(1251,995415378645057723),(1252,999886538786611339),(1254,123705729663111),(1256,123709958062285),(1257,1117016417545855128),(1258,626468390451556083745957675202),(1259,233105055793214),(1260,1013431972620558478),(1261,2028466291749516060052333485178886),(1262,122056462254227),(1263,122060488827027),(1264,123705729695894),(1265,316941969902793790644325449754),(1267,3023201),(1268,1139540462862541013),(1269,8191345248066774139019),(1270,15637790864),(1273,1094503914617913483),(1275,86745150360733360006561824),(1276,21269615559050744104900861743958540310),(1277,999919527894032538),(1278,86441406115155582617075737),(1279,133605831098555),(1280,12147933331),(1281,2842911),(1282,1013431976714674321),(1283,316950433453550339013697060920),(1284,38689205319407381657403424),(1285,8781690620563851911267),(1286,38689094629935189986983998),(1287,55666250108967772874147468635443691594),(1288,1071983718934585510),(1290,70730351792736862400512194),(1291,102816014516252),(1292,9003074078440277639214),(1293,1630371791766306890),(1297,1711502557166149724),(1299,1728659),(1300,8412728726838417309849),(1302,21269615559049534883933341935431008270),(1303,708130114515660456140170567702),(1304,86441664356061815668711446),(1305,38690238436163497690366014),(1306,5756068777307792465944),(1309,316941062728683106823458512922),(1311,9335124487216131842250),(1312,134156727894203),(1313,999919524471087246),(1315,708130115438087748310869950471),(1317,131402311057547),(1320,38689094494809606832078874),(1321,8191138079734665429022),(1323,38689094494794762149904406),(1324,871548477747684348347361263641),(1326,106390194929471083827028000),(1327,38689205319405182030168096),(1328,1458311),(1329,716157013214765195),(1330,13356023943),(1331,708130115142863265445177409553),(1332,66797874337091978355261472),(1333,126455515504774),(1334,6937014933525192126931991531995167),(1337,126455783997608),(1338,134706483585174),(1339,14020647011082321240156),(1341,1094473127419953215),(1343,16711876725),(1344,139099899150399),(1345,123709823844433),(1346,1071985919098437707),(1347,15772475614),(1348,136904701575337),(1349,136905506963637),(1350,1139547611231781084),(1351,95664021839918),(1352,871562380652864333614804566062),(1353,8781695141208057774274),(1355,1711502557166149740),(1356,1071986469457453099),(1361,134156727763125),(1362,136905506832565),(1363,104575551798932479471476767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313118,get4 s1313118 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313118 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218423e84bd0dad 0x1a7c35885290ae6 0xe8c2a286471202 0x1d2454080d50f6e) (w 0x1ecc3d085a708a6 0xea412e87a500e2 0x1e941b283c10e0a 0x1ecc3d087ad0566)) (q (w 0x874455425d80e2 0x241c36bc52d0746 0x15142f388a50d3e 0x1434439851691d7) (w 0x1edc2ce89d509f6 0x16a443e88eb0d1e 0x1eb4159838f0752 0x27423b83390f42))) (q (q (w 0x1c43d987a506ca 0x241c1d148eb84ba 0x114c3a480d5114a 0x1c141d4825d11d6) (w 0xacc3d283650782 0x1c43d987a10f5a 0x15da024c0490f6a 0x130c340425d8b8e)) (q (w 0x3540c181dc8b8f 0x282c2b941dd876e 0x1dc4b746818a52 0x23be228847491d7) (w 0x21fc1974931813a 0x1eba43fc2bd10c2 0x1e8c50a887f150e 0x15141f582eb0f42)))) (q (q (q (w 0x20c0bc487f8672 0x257c0758357127b 0x21fc3db8a810266 0xea403887b308ee) (w 0xfbc1f5805d0f4a 0x1eb41598931070e 0x1ed404e84510f42 0x225202ec0490f4e)) (q (w 0x21fe3d682b5057a 0x225602489310f4d 0x24c62a28a8709c9 0x1edc2ce84fb0f21) (w 0x285413384511262 0x27f23c8c4510f42 0xea43c8496f8306 0x17444a8387071e))) (q (q (w 0x1eb415980490f4e 0x1ecc3da809d0f42 0xe52024c77b00e2 0x11f443f405d880a) (w 0x1b40678178813b 0x23ec19983a3072b 0x195e32b8655119e 0x1dee282850311c9)) (q (w 0x1ac42bc85710a3d 0x225635885730d1e 0x4ce09b813312bd 0x160c2c085650d0d) (w 0x29fc29445658f5a 0x234e15e88d28d0f 0xacc02483bf0ac9 0x145a2b2c7a10f5a))))) (q (q (q (q (w 0x13f428b499b9132 0xd7417583ea9357 0x23ec31d83a7065e 0x17e24e5c8e7114a) (w 0x10aa2fcc405022e 0x1ca43db810f0a8a 0x1e841fb843111d2 0x1ecc1b285650f5a)) (q (w 0x10141f0442b80e2 0x18cc50b89cf821e 0x1edc2a285290d46 0x27563a48a8112a6) (w 0x27962a185451431 0x2756278847d13a9 0xcc43458a0f10e5 0x123427e82ef10fe))) (q (q (w 0x2a043db89d50f62 0x1e941b287b50f42 0x1d2437180770f66 0x27419a43318f46) (w 0x2294350863b0a52 0x1dc4f2833111ce 0xd4418a831d0dc6 0xd94215847b0672)) (q (w 0x169c22987a50e92 0x1ed43d1856513a2 0x2763d380710f66 0x1c9a198c2470ad1) (w 0xd9408f87af057a 0x1e8c3d2811f8a8a 0x16a43da87b30752 0x5543cc442b87ee)))) (q (q (q (w 0x5d407e81528ad3 0x1d2432b83e5020e 0x14343d882ef0ad2 0x236c20287af0e52) (w 0x1e944e98365023e 0xc7c19c83a90f6a 0x1e8c2d4842b08ee 0x161c2b387b30f4e)) (q (w 0x10142ea40fd855a 0x1d241b285690e52 0x151407e84530f4a 0x1c43d987a70aca) (w 0x267a07ec09d0f6a 0x2a042298477063a 0x1eb407e87b7085e 0x3f62b282ad00e2))) (q (q (w 0x47e4a581d90435 0x1e32215c9150b1d 0x17561fb85698a8a 0x1ec4345c4fd0b19) (w 0xea42f389151262 0x1e6603887b30a8a 0x239c350886b0d01 0x1e941b287a109ca)) (q (w 0x15141d487990b4e 0x13963da80710f66 0x169c47d887f0741 0xc74246847711ce) (w 0x10bc03887a10a0e 0xcc42ce46818aca 0x1e941b286808663 0xab419880710f66)))))) (q (q (q (q (q (w 0x1edc2b2842f00e2 0x1e9c3d180fd09ca 0x28204ec09d0752 0x3f613e80a18f5a) (w 0x1172272c2ef1419 0x23341d083df0652 0x179c45288fb1276 0x6c161432991ce)) (q (w 0xb0e1a1833310be 0xca2340c34301b9 0x1704314479986ca 0xb0c1b580470036) (w 0xf7c1f1885f0666 0xd741ef401b8686 0x13c417583de8587 0x8c243850d06ba))) (q (q (w 0x18a60df825086d7 0x21ce198838d13d1 0x162a43fc4cb0a3d 0x25dc34048db89fa) (w 0x267e2a2858e9263 0x18da4eac1810c49 0x143443849e5854e 0x121c4f2836a90e3)) (q (w 0xdae1eb87a10a1a 0xcda4f2c487131d 0x26fc2db83e3008e 0x6641d284ab003a) (w 0xcec26189230cea 0x24ec31d88cd08ba 0x179c45288fb1362 0xca41af836711ce)))) (q (q (q (w 0xcda4f4c7af057a 0x27be15f83a5002e 0x14344f8c48709e1 0x15e411e855493eb) (w 0xf6442f4a0b8ae6 0x191449843d98742 0x8a42af853a8c8b 0x12c00b85c09263)) (q (w 0xdb2506c335065e 0x283e1d083a50152 0xe841d283691419 0x197432f861b056e) (w 0x12f4505465f882e 0x6e42f784b30d4e 0x19020dcc47d0f5e 0xe94054836d141a))) (q (q (w 0xcfc15b85ef8742 0x8c165829e8d4f 0xe84507835d0c7e 0x18fe3d9879f0f56) (w 0x1e84159836f0045 0x9ec0504a0d8f5a 0x694282851c941f 0x19d4149852b046e)) (q (w 0x21fc2b984c90986 0x21ac3508545140e 0x8de4eb85c911ce 0x141628b85890ae5) (w 0x1ecc31f82b510e1 0x1e7c3d584d9046e 0x1ebc47388fb0ece 0x8dc4d787b0846f))))) (q (q (q (q (w 0x12f425f89d70b92 0x21ac20584070a0a 0xd0c4eb85c911ce 0x141610c80a0846f) (w 0x634371887f84fa 0x2856189851c9427 0x1e7c3d58a130cbe 0x23ec3db83430ece)) (q (w 0x275c2e4863b11ce 0xd0c45288cd08ca 0x186c32e84168cbf 0x1e7c3d58a13142a) (w 0x1e7c32f86a70f6e 0x18ec47388fb0ece 0x233423289d70b92 0x25dc11b8343114a))) (q (q (w 0x105e32287b50f4a 0x1edc20b84090c49 0x1ed43d28977046e 0x12c17c42378c8a) (w 0x283220bc335065e 0x8dc340461b85f6 0x163c4628460846f 0x279415480228c4b)) (q (w 0x151446d46458f5a 0x197e50987288cbb 0x257a11bc977046d 0xbac19946a7804e) (w 0xa9c28548db80da 0x285628689f10072 0xb6e25d82db0969 0x118250bc22d0a79)))) (q (q (q (w 0xc5c31b48bd917a 0xdd218bc48713e2 0x5b450cc3f1017a 0x1144156841b05f6) (w 0x8dc3c887a8943b 0x140c2c647918f6a 0x14a414986750db2 0x11cc19782bd0732)) (q (w 0x15143cf87ab0752 0x1a8448a863b0f22 0xbac47385e7114a 0x13643da87a507d6) (w 0xe6611b87a908a2 0x1ed2239c3f70f19 0x1e8446145d58baa 0x2f411b87a90f5a))) (q (q (w 0x159c2ea839906ea 0x1ea450e80490552 0x1263db87b3046e 0x184411b809d0f51) (w 0xe9a05ec2370f52 0x8844df82bd01b6 0x14a429683e50526 0x179c47d86a11276)) (q (w 0xffc261867511ce 0xb2c08e81e70806 0x114c04e8749054e 0x1eac3d080bd0b4e) (w 0x151426c87670f3e 0x1e943d383650f6e 0x11cc3da82370f52 0x1edc3d985450092))))))) (q (q (q (q (q (q (w 0x151434540498f6a 0x79e1fb858e817b 0x1243d884fd0989 0x1ed43db87b30a8a) (w 0x184403840498f3a 0x8dc3d484510443 0x1ebc15e81cc8733 0x19d40cc8a87039b)) (q (w 0x163c281854d0986 0x13642f389150b22 0x11441cc83f70cfa 0x1edc3da879f0f56) (w 0x1c416585210f4a 0xe6611b87a90092 0x11ce1d483c714d9 0xbb41788a4713b5))) (q (q (w 0x263a262c3e307c2 0xbac161456786ba 0x1b62161ca150c8a 0xd741d083df05da) (w 0x11f40cc8675131e 0xb0c3d781cd057a 0x1e7c3d587ad09b2 0xaa429087a50f6a)) (q (w 0x8dc3d4804900e2 0x239c47d83990f4e 0x1edc33e85e71276 0xc0c00583728587) (w 0x73450a86450bab 0x1e943da84d90332 0x19d415482a70a42 0x1e7c3d583ff0986)))) (q (q (q (w 0x1e9c3db82c30806 0x12403882cb0732 0x159a322c2370f52 0xbbc50d83e508fa) (w 0x19143a487b1023a 0xb0c1fb861108a6 0x1e9c2f3893b0d0a 0x12403882a90732)) (q (w 0x8dc3d487ad0f3a 0x114404e40498f6e 0xe6615e83a08587 0x25c22b3c35d0741) (w 0x4ec1ba464581aa 0x11dc18a83eb07e2 0x2742b282ad0836 0x27602482370f52))) (q (q (w 0x1b5a09dc1e70c21 0x239c35088fb0752 0x4ec04e41e78a8a 0x179c48a82370f52) (w 0x1ed43db87b30a8a 0x8dc3d48221013b 0x88615e83a48277 0xaf431f833d0bdd)) (q (w 0x16a433e850d0f5e 0x11e41d4878d0a9a 0x1edc3da87670f3e 0x18ec47388fb0f4a) (w 0xfdc04e8521114a 0x8dc3d4813b07ae 0x19d418686d88c7f 0x6641978517112a))))) (q (q (q (q (w 0x1ebc0e682bd097e 0xb5c33e84d910e2 0x1eac31f833905be 0x1e943db87b50f3e) (w 0x1724452863b10fa 0x274038852113ae 0x8dc3d4813b07ee 0x1b5e43887ae8c7f)) (q (w 0x4ec21c82750091 0x27403882a70552 0x27631f82370f52 0x25ec25985e30f5d) (w 0x11ec19c82df05ae 0xd9429481e708fa 0x239c35087b70a8a 0x286a09dc2a70f4e))) (q (q (w 0xd9c3d8847d137e 0xe8c43884b306be 0xaf415f80d50f5e 0xb6417184730e0a) (w 0x1d9c3d583a9078e 0x1b5c3d841e78596 0xccc19a82ef057a 0xb7c16b86e300ee)) (q (w 0x11ec2f1c33906a6 0x1ed409d87b303ce 0x239c47d87a50f6e 0x229431d85e70d0a) (w 0x114c3a482c30b4e 0x1ea404e84510f4e 0x114402489c7046e 0x27416182a9054e)))) (q (q (q (w 0x412024c2370f52 0xcc204ec10302a2 0x11dc2b2831d055a 0xafc4df413b8c22) (w 0x33c1d183a7075a 0x43c089874902ea 0x24ec1f083df020e 0xd9447385e711f6)) (q (w 0xb2c3da87670f56 0x107439487a70f4a 0x4ec1fb88e90866 0x1ea402487ad0f42) (w 0xfc2089c7b3046e 0xce428e413b860a 0xf1c4dc83a282a3 0x13ec0a841e78752))) (q (q (w 0xcc6154833108f6 0xfdc219839307c1 0x18cc2e481e70662 0xb0c45289d7120e) (w 0xd9422987490092 0x44c22887a70f4a 0x44e3d982370f52 0x21c43d784bf0a3d)) (q (w 0xb7c16b864d0f62 0xfdc3da84790672 0x10743d384330e52 0x1ea408980710c22) (w 0x275c2e48049046e 0x35c2fb81b68587 0x12a41d2867704ae 0x12fc15e81990af2)))))) (q (q (q (q (q (w 0x136443887af039a 0x23ec08985210f6a 0x35e473886b1362 0xf8c19e811513b5) (w 0xbbc272864d13de 0x1e9438280d70f62 0xea41e382d905c6 0x23ec49d88cf0586)) (q (w 0x1eac47385e713ae 0x1ca41fb82cb0ece 0x184420e87a70866 0x8dc3d4811300e2) (w 0x8b412641158092 0x7362f18070836f 0x276c08d807b02d5 0x26fc3d884dd09fe))) (q (q (w 0xaf415f80d70372 0x1c141af8367073e 0xb6417181e708e6 0x1d9c3d583a9078e) (w 0x148402485870f6a 0x169c08980710596 0x1e9c22987490f4a 0x239c43588fb08a2)) (q (w 0x229448b85e70d0a 0x1ee11b87a9022a 0x10cc394810f0989 0x73403d847b07ee) (w 0x229449d88cf122e 0x1d9c3d585e713ae 0x44c03882cb0092 0x1e9c22987490f4a)))) (q (q (q (w 0x8dc3d4811508a2 0x1ee22a85a88093 0xaf44e583950669 0x275c4678a870f5e) (w 0x1d2422a87a90686 0x1d2422a8a8681af 0x109c21182b28227 0x5e40718132822b)) (q (w 0xaf419a806d02ee 0x233c38281130f5e 0xd0c34089d70766 0x11543d480d707ee) (w 0x248a06bc7a50e92 0xaf418584170c56 0xdfc1a18889075e 0x1c1401d809c8227))) (q (q (w 0x6340c583a90dc6 0x23341a1846308ba 0x24442148729114a 0x35e06b87a68077) (w 0x5d20dcc5c70999 0x14220e6c4550252 0x1edc0f3c7b10686 0xb0e1a18462846f)) (q (w 0x1e92185c8c50b21 0x8dc3d44331857a 0x1a9a19ec0d7046f 0xfc40bb80b900b2) (w 0x115409481cd07de 0xd741758996839b 0x13021bfc3ef07e2 0x1a5c2c040838106))))) (q (q (q (q (w 0xccc036817b0172 0xea41f783f105d6 0x4ca0bdc7a708aa 0x2334232817b1382) (w 0x1e9c4eb88a5119e 0xcc4255417b8092 0x87407582530366 0x4e4099879d04c2)) (q (w 0x2374342837f020e 0x239c2f389b10d42 0xd0c0bd87af08fe 0x1e9c3d884550f66) (w 0xfc446d81768267 0x4a432f417b88aa 0x275c467834302f6 0x1ea419e81330e92))) (q (q (w 0x4ce06b87a70e92 0xec3db83f70cf9 0x1e8406b813307ee 0xee3d387a90f5a) (w 0x117206bc05b03e1 0x226a099c4070756 0x1ea40bdc3431376 0xb64549433d8092)) (q (w 0x9ec282437f8966 0x1ca423281870dc6 0x1a04452840f119a 0x1ea419e83a90686) (w 0x160a1c9c7b70076 0x15ac2c04395899e 0x108e50c83ea875b 0x122213c9bb0a3d)))) (q (q (q (w 0x2754232417b82f6 0xd0c45288cd08e7 0xec3d4817b0752 0x3d40b4403b8726) (w 0xcc425240f5812e 0xd0c1d4847282f7 0x12f42bd88b68727 0x13062b1857e88e7)) (q (w 0x282262c2fb147d 0x9b427b44cd9512 0x169c17d84250a0e 0x143416a426d898a) (w 0xec47787a6884b 0x1594228860e898b 0xec3d384c50836 0x170431844c58092))) (q (q (w 0x171e18a84228a0b 0x14a647386a10a51 0x178e211867b08ed 0x26d420d83bf08a2) (w 0x13143d387a10f5a 0x15aa01dc03b0092 0x158c26644c5848e 0x183e1fb847a899b)) (q (w 0x18c615482ad0ac9 0x18fe1fb8a830a3d 0x1936190831d08f5 0xbac278847d0d0d) (w 0x1934286836507be 0x18fc31983950aca 0x1a3c45288e70d42 0x1242c184bd10fa)))))))) (q (q (q (q (q (q (q (w 0xe563d9803b067a 0x145c2a58341137d 0xce423c464d8b16 0x1b40ae88d08cbf) (w 0x41c2d3865f066a 0x193427d84f1019e 0xe9c25480a5003a 0xe543d782d5057a)) (q (w 0x18fc1f083df05d6 0x18ec48386331362 0x2294473868f0d7e 0x1eac2c184bd10fa) (w 0x1edc19e80490ece 0x1e9401d87b306ca 0x141c266859c803b 0x1eb43d0856511d2))) (q (q (w 0x133c266857c814b 0x74024833d014a 0x150c4db852c803b 0xd942c081b3019e) (w 0xe9c2c184bd0952 0x239c48389b10d42 0x743d782bd114a 0x1243d9803b06ca)) (q (w 0x160c024401d8f4a 0x8de00e8236814b 0x1ca4140c2810141 0xb3400d433d87fa) (w 0xcf4272868106ca 0x1e7c25084d110be 0x1ea417780490ece 0x2294319863b046e)))) (q (q (q (w 0x1ecc01d801d0f62 0x1ebc23f817a8037 0x1ecc47389b10036 0x6e25e801d0f62) (w 0x2920bdc5e90e91 0xfdc541401b8036 0x1394291858a846f 0x1a3c35f8517046e)) (q (w 0xbbc3d9887d10ee 0x1ec427e801b0076 0x1242c184bd003a 0x114c0bd42378f6e) (w 0x1ecc1b283e508ea 0xec00e87b105de 0x1e843d6823711d2 0x229431987a50036))) (q (q (w 0x1242c18049099e 0x129428a84dc8037 0x18ec4d88685065e 0xcc445288e70bce) (w 0xbbc00d87af08fe 0x1ecc01d801d0f62 0x1ecc3cc87a48037 0xec1fd801b0752)) (q (w 0x5ee1778396803b 0x8de268833d0d01 0x1edc00d83a90076 0x294a166c049003a) (w 0xf9406781070726 0xea43d283650746 0x198c00e87b70036 0x2294319890710fa))))) (q (q (q (q (w 0xec0bd87b30076 0xbe017829482f7 0x2840df84b904a2 0x13040bd85a70036) (w 0x12400e87b7059a 0xd941cc401d8f52 0x229448387a502f7 0xec1d4801d0f5e)) (q (w 0x187200ec01b0f66 0x14bc29682930a96 0x33c15b824f043a 0x1a840bd83a30742) (w 0x1eac45288e7120e 0x26d418383a90f3e 0x1e941b287a10f5a 0x1ecc00d8049003a))) (q (q (w 0x5ea166c4d90076 0x11f4294432f80d2 0x16742a1857b06fe 0xb343db850711d2) (w 0x1eb44da83c50a1a 0xcbc3d783650f42 0x6c1d4801d0f4a 0xb3602487b30076)) (q (w 0x35408389e10e91 0x18cc1d183e5019e 0x1ec417788a5120e 0x1e943828365059a) (w 0x6c1d4801d0792 0x6e02487b30076 0x1e84243850d06fd 0x133c30d8a14803b)))) (q (q (q (w 0xe418b8a8c8077 0xb363d0850d099e 0x1e8401c89111519 0x160402443178f5a) (w 0xd0c27d88f0865f 0x12f41718911151a 0x15fc1d487ad0f42 0x284c46684648663)) (q (w 0xd0c23987290d32 0x15fc1d484d10502 0x1ea41fd86808503 0xb2c4f4433d8752) (w 0x1eac26c8023003a 0x6c29087670f3e 0xea43d4832906ba 0x18841a184168653))) (q (q (w 0x223c25281990cea 0xaf41d0864b119e 0xc1c17d89f50f5e 0x8c01c8a0d06ba) (w 0xe63d3852109b2 0x14e21bfc3431355 0x1ebc24482bd0ace 0x21f4347837e8727)) (q (w 0x12f417180390f62 0x6c19e83a90f52 0x101c2f740398f4a 0x2294340863b120e) (w 0x1e7c1cac343057a 0xea43d485210ece 0xe400e87af067a 0x1edc0f387a50036)))))) (q (q (q (q (q (w 0x223c25240398f52 0xe8429d864b08fa 0xe1c1b982bd017e 0xb3401187af06ba) (w 0x155c1d484bd05c6 0x241c1ec40238f4a 0x1ea445283290c76 0x743d782bd0752)) (q (w 0x12401c83d70046 0x15fa011c7a50036 0x8c3d3831705c6 0x6c01c80490aae) (w 0xea411b87a88047 0x155c2bf80390092 0xe4c00d80390092 0x1e8445289070f4a))) (q (q (w 0xe402485570752 0x1ea20f3c0230036 0x6c01c85570662 0x79e0f387a70092) (w 0x1ea40f383f70501 0x12400d80390aae 0x14e41ae879483cf 0x79c3d78489057a)) (q (w 0xe42ab80230f4a 0x12400d87a10752 0x1ec427d836a8047 0x18cc1a1837f0a2e) (w 0x12f443e88a50d1e 0xe63d483fb0036 0x130a0f3c023065d 0xf7c1d783ab05da)))) (q (q (q (w 0x14e433a835d0742 0x11f429084d90332 0x11c00c86b48333 0xd7c1b3833f0676) (w 0x139429888d9066e 0x18cc31d83fb05de 0x66200cc2bd114a 0x12a400c87b11446)) (q (w 0x18cc4d882bd094a 0x239c3d786bf120e 0x12f401c887d114a 0x6c3b3879f0f56) (w 0x29200cc7a907f6 0x1edc3d280190046 0x1edc51181e68033 0x1b5a01cc87d0d7e))) (q (q (w 0xe52023c2b5057a 0x1ec401d87af0226 0x1d9c3cf87ab06fe 0x1a3c3db87a90a42) (w 0x1e94452863b10fa 0x643d380490072 0x28200cc4bd0036 0x642c140398ab6)) (q (w 0xbe200cc0490046 0x5c14e83630a0a 0xcd42f783a10096 0x198c49a890110be) (w 0xee1a1845d0ca6 0x6c01189270031 0x1b5429c40198092 0x1c41e285808047))))) (q (q (q (q (w 0xe4024801b0032 0x6c00c807109a6 0x8b453940398092 0x1c41e28582814b) (w 0xe4024801b0032 0x6e0ed84d48033 0x118a01cc18f0e09 0x932024c34f031a)) (q (w 0x42c2704113843a 0x76401e419982ce 0x8de4f3851c83cf 0x1b8a08ac11507e1) (w 0x15ec0114281831a 0x8c61188270853b 0x2282166c4c30d55 0xec42324317819e))) (q (q (w 0xcbe2a1852c8653 0xcc61a786391231 0xe8219ec3650745 0x4944ee436b86ca) (w 0xf14474847686ff 0xe560ed80fc8727 0x1e8a1cbc41d08ed 0xe4c23c40198032)) (q (w 0xe66283859c8727 0x1d221d7c2bd1281 0x621ecc3e50cae 0x1e841c944178b5a) (w 0x1da420b87b70f5a 0x98a1c9c019007e 0x193c0ef84738b9a 0x1ebc16a817b09ee)))) (q (q (q (w 0xf620bdc7b30a1a 0x5ec3d882ef1206 0x9fc3ce8729022e 0x1c14371836504ee) (w 0xc7418a83510f4a 0x16c43da89b50792 0xea416e80710f66 0xce400c87ad0f42)) (q (w 0x11d40bdc4170f6e 0x16a41c987a70f46 0x23a218ac019007e 0x1eb43d083150b9e) (w 0xe4c0bd84170f6e 0x1e8c00c803f0b52 0x5ee00c87690f4e 0x93a18ac5b50031))) (q (q (w 0xefc2e343d98466 0xb740388769136a 0x16b43db841d0726 0x1eb43d083150f52) (w 0x621c9c17b0032 0xc543d4441792fe 0x105c20e8474862b 0x5ee18a839302f6)) (q (w 0x17a410c896f0dc5 0x22742d687b701fa 0x3541b283a30c9e 0xf2403887050f66) (w 0x1d243d283a9078a 0x5ec00c803f08a6 0xfa18ac0190ed2 0x6418a87a708a2))))))) (q (q (q (q (q (q (w 0xe543db403f82f6 0xfc2c180190b5a 0x16a200cc0190ed2 0xc2c230403f895e) (w 0xd0c335417b881e 0x9ec394840f0f46 0x642d081db0142 0xea43d487b7097a)) (q (w 0xc560ed84d68617 0x15fc1c9c38f0ad5 0x105e53d824c872b 0x8de1a782371231) (w 0x8ca244c2470afd 0x1296126825101d2 0x2682254c40f0c49 0x1e943828047031e))) (q (q (w 0x168412880cf01ca 0x16843c34417882e 0xd3c20b87a2899b 0x2840e982190dc6) (w 0xea400c84890ad6 0x1b8a20bc57f071e 0x2841a784dd8432 0x1ec427e8489099a)) (q (w 0x642bf8543082e 0x105e18587a90f6e 0x254c05081d30949 0x163a252c27504f6) (w 0x1294394840f0d82 0x642d087b30a8a 0x9d40e68952894b 0xfec20787a70e52)))) (q (q (q (w 0x233422e81cd87ee 0xd0c25f851f0d32 0x129400e87a30f5e 0x7600c83a90b42) (w 0x8da252c4bf113d 0x94437180e50072 0x254c05081d30432 0x642d0827504f6)) (q (w 0x103c27485908073 0x1ec427e80390e52 0xea400c85a1003a 0x97200ec7b50f52) (w 0x7201cc5a10a8a 0x763db830b082e 0x9762a7854d0ef5 0x199448a85a1133d))) (q (q (w 0x1684547851e8617 0x15e2274c4cb082f 0x14162d084cb04ae 0x16841a584c90a3d) (w 0x14c4274825c8a63 0x16442a185810f6a 0x19942e489150b1e 0x1d9c3cf87ab0cd2)) (q (w 0x168454880190b42 0x26f405044e98032 0x86a298c581048e 0x40c0bc81d90132) (w 0x13a429889768a97 0xf820e6c019039a 0xecc3d244e9822e 0x1ea40e687b68a63))))) (q (q (q (q (w 0x2e40cd401d803a 0x7b427a40b9805a 0x153624384f8839b 0x153e26484cb0ef5) (w 0x159e218842d0565 0xdca2bcc3fd13c5 0xe344d945c7870e 0x13cc18c83028b9f)) (q (w 0x24dc19945e989f2 0xf4415483d48c37 0xb361668a0a87a3 0x27c21eac86b10c1) (w 0x11240b3461d8a16 0x6343914621821e 0x18fe2c187628c73 0x192e35b89911351))) (q (q (w 0x26a2326c1b3040d 0x195e1a7846788ce 0x228a302c605040d 0x67a335c9af03ca) (w 0x2ec1294677816e 0x19f60e1825084a7 0x84e0ce819b0425 0x5da343c1371319)) (q (w 0x25cc4234697826e 0x1b0648582008d4f 0x13da36ac079040d 0xc8617d83f10642) (w 0xfc236bc5570afd 0x19da214c1290852 0x3a446446d981d6 0xe241f8476981d6)))) (q (q (q (w 0x44a3c3c93906ea 0x80412f87918366 0x9323cac90b0b9a 0x29aa36cc2510db2) (w 0x1e66127824d01d6 0xf9e47683e70b51 0x17aa42fc12702ed 0x13e2031c06300ca)) (q (w 0x1b7a032c4f30632 0x1ba218cc07900fe 0xc6618c875100ea 0xcd243bc9490031) (w 0xd1c28f4889857a 0x228603f8970913f 0x16d41a1861b08c9 0x1d44086872e9147))) (q (q (w 0x103c23048b78f7a 0x19428584f291a3 0x236e4d185a491b3 0x16841fe84e307c5) (w 0x16143e744e38b46 0x190a477c7070f86 0x23c6421800d000e 0x1d1a481c215000d)) (q (w 0x1c3b64911842a 0x5e249cc7c7001a 0xcca4a4c0e30112 0x1b362d183e30d9a) (w 0x24e24b7c3b113c5 0x3431649778022 0x1d6c008875b000e 0x21c04481a892f7)))))) (q (q (q (q (q (w 0x25fe16d82c68353 0x25ba4c6c36500b9 0x1d0a4b7c5a106ca 0x1e0a4c8c3fb07fa) (w 0x265e3e181350262 0x268e394818b0e09 0x168c2d083450ce5 0x26ae28885a88ce7)) (q (w 0x22404280870029 0xfd44fd8304810b 0x26de28684b89367 0x2644399840f1059) (w 0x269e4d388089373 0x1bda4ddc54510a5 0x5ba4e3c6fb0a8a 0x1e4487416f8b46))) (q (q (w 0x272e2d182bd068e 0x13da43ac8750679 0x16402b83210a16 0x168c2d088bc80af) (w 0x40c4c180fe8643 0x276a01bc0e3006e 0x6c2176c2f105da 0x150c0b042f1842a)) (q (w 0xa9c154843882c3 0x25e64dc8978917b 0x185a4c1c8bd0c21 0x11441b9461787ee) (w 0xeec0c782369373 0x1014461875493ab 0x27863ad874f07ee 0xaca4f4c4f50ebd)))) (q (q (q (w 0x22021a9c35106a6 0x27c62bf858105c6 0x15ac1c782a91259 0xa9c1ad492d93e2) (w 0x12fc28c435986b2 0x283629982d486b7 0xf8a509c3650ea5 0x4bc1f74a1585de)) (q (w 0x16b427e899a825f 0x28660f284de9337 0x25ea50dc1bf12f5 0x28762ad826f84de) (w 0x18b2137c22904dd 0xc602f822f0062 0xbec163800506e5 0xdc431642fb8566))) (q (q (w 0xbec15382c50c6e 0x17c01885410716 0x14343ad874f09d6 0xc043164031890e) (w 0x286a17dc5d506e2 0xbec29c85410486 0x19415482c505b6 0xbee243850d0062)) (q (w 0xdbc29c855d0a15 0x19417d82b309e6 0x1d3c3ad850d0062 0xc16344eb890e) (w 0x19417d84eb0606 0xc6243850d0062 0x2a4a17dc229049d 0x121c286874f062a))))) (q (q (q (q (w 0x1d942d589d689d7 0x25ec114853b0abe 0x254c100860103a6 0x1d8c0f681ef0e92) (w 0x4fc01884f903be 0x143427582db0366 0x16541f9455d890e 0x14e42a0898f0176)) (q (w 0x157c50d40bb86e2 0x2fc05c824e8a73 0x2ec0118539131e 0xb1416d855d0c5a) (w 0xc44fa84eb0552 0x121c286875b0e9e 0x121c286826f0063 0x2ec50e853a8177))) (q (q (w 0xc6243850d0062 0x157c26b82a70c39 0x25ec114853b0ab6 0x143425d81d700be) (w 0x2ee0188871090e 0xc425d80b914e9 0x1d3c05d84870a1a 0xb160e2862c84df)) (q (w 0x9bc29d44eb817e 0x143425d80bb09d6 0xb12137c031090e 0x1502162c4bb045e) (w 0x143405d82c504de 0x25ea05dc031090e 0x21c425d81d71262 0xc628684870062)))) (q (q (q (w 0x13cc01880650a15 0xc628684870176 0x2172032c3b10c7d 0x2ee4a188390b66) (w 0x275a137c19b0499 0x1c1a162c47f1122 0x13a2275c7cf076e 0x85c1ab453986ca)) (q (w 0x15761d489d108f2 0x157e38183b70cd9 0xaac2cac94f0b51 0x25ea2aec55d0bab) (w 0x1d8c30ec581048e 0x114c37f8753076e 0x157614383a90aba 0x34008819b0db1))) (q (q (w 0x91c481897b0362 0x1a9a31bc9730b02 0x1c4a31fc82f0762 0x20da3a7c3b1076e) (w 0x22463a7871f0766 0x24c640883bb0e1d 0x18dc448c891103a 0x85414383a90aba)) (q (w 0x3a412989dc8abb 0x14d405f823284a7 0xab41ab40bf8486 0xecc3fd49438552) (w 0x90c12649d18e1a 0x25562888954943b 0x163228bc68f0a2d 0xbf41f64a1f8d3a))))))))) (q (q (q (q (q (q (q (q (w 0xecc3a942fd8836 0x93405b82329443 0x143c2d44a2384a2 0x1ed41db87a4944b) (w 0x11e415982df0b06 0xea431884530da6 0x1ea2515c7ad0f42 0x254c3828a2b0a62)) (q (w 0xa142d0825b0aba 0x9140ec80a08a63 0xea407281010206 0x248431f89108abb) (w 0x93c12080b30362 0x8541d480e50202 0x2ce29882850aba 0x85c2aec2e10079))) (q (q (w 0x11e423a809d042a 0x11e231fc4531292 0x1b4c4a582b305c2 0x18fc3d087ad0c62) (w 0x16841d480b308a6 0x10e2059c531050a 0xb8423c847b08a2 0x39c01e82a70552)) (q (w 0x9f41228101020a 0x85410b897b04f6 0x1d4c173806485c3 0x40408280e7007a) (w 0x85410b897b048a 0x1961d482e10eae 0x1d8c170c3b10ea5 0xa1c032853085cf)))) (q (q (q (w 0x19612d80b312a6 0x1d7a059c27b12f5 0x22d410283331532 0x1b7c3a88319068a) (w 0x254c22c88ed0e92 0x14c615e89a08873 0x18fe1d485831121 0xac424d83cf0af9)) (q (w 0x25e22bec2ab093e 0x19fa369c3f707de 0x13c102467f8b6a 0x18ac4eb82f90c02) (w 0x4cc22e892307f6 0x124c2818885051e 0x22642da851f0a3a 0x19fc1998335056e))) (q (q (w 0xa3e1a185b50882 0x124c14682b70371 0xd0c284828e8373 0x18ae1a9821a85f3) (w 0x19fe03f83431459 0x3e2246c29b0919 0xa6405c40f98536 0x220624d88808173)) (q (w 0x24c2214c4550851 0x1124553474f8e9e 0x24c622a8a429133 0x1d1a4a4c5ad135d) (w 0x16ac4cf47478022 0x26a62d689a8933f 0x24f24d7c4450679 0x114417e493d81c6))))) (q (q (q (q (w 0x273e22489ce85fb 0x1f92515c44f14cd 0x10fc09947e5888e 0x22c622488b08267) (w 0x72344c17d0d11 0x16d4161401d91da 0x263e4b3898e8587 0x192a0f0c44503c1)) (q (w 0x25cc4f8464b8b5a 0xde0d5803693e3 0x224a0dcc2bd0371 0xc4e248938b62) (w 0x281e2d58a06938b 0x1a024f7c44b13dd 0x113c0b946818b6a 0x77622681dc82e7))) (q (q (w 0x8da3bdc4950ef5 0x124c2a742378b6a 0x97624a825c8a9f 0x119a32bc5b50cad) (w 0x15402b44678b5a 0x27562d989d480af 0xc6a270c44d09c1 0x113c373444d889a)) (q (w 0x22562d888948dcf 0xbe23cac2850f29 0xc04742f98b5a 0x17c181408d811a) (w 0x5b2047c4f109e6 0x6c43a3416d88a2 0x4ce2d781328607 0xdaa3a3c2871161)))) (q (q (q (w 0x1104161436b888a 0x11162d8865c8587 0xda32ec4411145 0x11043404037800a) (w 0x139622384e48883 0xbe2335c5ad0cd5 0x1e419a42f9887e 0x10fe21f82bd068a)) (q (w 0x1a0641c81810e85 0x14ea451c7c712ed 0x28ea2b6c38b0ada 0x22c63a5879d12a6) (w 0x17aa4bbc405133d 0x2540e8804503ee 0x114c4ec4045812e 0x3dc048814683a3))) (q (q (w 0x2460c485d70bba 0x168c03982bf0669 0x51e1fb83ee81ef 0x52a0fbc2ed07c5) (w 0x16840bd42ed80c6 0xd1437d417b8b46 0xd1439743ef901a 0x3a450045eb8dba)) (q (w 0x280611f824e93b3 0xabc51bc49d011d 0x7da51dc4991473 0x7de2d1811707fa) (w 0x25aa51ec4db04c9 0x214251fc233000a 0x942521c80d057a 0xaf43a94a45804e)))))) (q (q (q (q (q (w 0x168c2d084a8948f 0x29260e189f08953 0x293600681b10335 0x135a527ca4904a1) (w 0x1d5216dc4b505b6 0x14c247ec75711fa 0xfdc13345318b42 0x27664ec801094a7)) (q (w 0x295642884bf10b9 0x168c1fe81f709d1 0x13c402f81f083ef 0x16842c7405f89e6) (w 0x8ec06388e483e3 0x63407281490e0a 0x8640e986e304a2 0x1d9c13f80fd0e52))) (q (q (w 0x112063c79f0f56 0x44437180f704aa 0x24a438289a30666 0x1b439482190f4a) (w 0x9fc07e86e101ca 0x254c2d1817502ee 0x1e7c3d5876704b6 0xf7a022c107050a)) (q (w 0x48417789ef13b6 0x11543d287a30f4e 0x13fc28080c7008a 0x1eac3b3825b12a6) (w 0x240433785dd0ba6 0x24540f882850f6e 0x147426584c90ae2 0x24d409686690b92)))) (q (q (q (w 0x168c22e86650cc6 0x1eca022c0650b42 0xf8c1b282eb13ea 0x9fc394811709d2) (w 0x16a422a87a50f4e 0x1edc02287b10a1a 0x96c4a9857103e2 0x2454331812d050a)) (q (w 0x172428e84fb0cca 0x1942d1845d0cd2 0x3dc37140458b42 0x1e9c07e81f70432) (w 0x254c22a87a50f46 0xa143d5876704b6 0x8e451e87b0818f 0x4861428555150e))) (q (q (w 0x149c2e181f504c9 0x130c35581210a92 0xf8c1be830d0c4e 0x1eac3b385a309d2) (w 0xd2090c2850f3e 0x33c37087050082 0x33437182511212 0x270c10c81d903a6)) (q (w 0x9f407e842109fe 0x16a4286859d0f62 0x13ec3cf87ab0ece 0x45c09040358e52) (w 0x33401a87a6819b 0x96c4a98729018e 0x24d433785cd0bae 0x1edc2a18663025a))))) (q (q (q (q (w 0x199c435857704ba 0x117433485c90a3a 0x1d9c2d080650b46 0x1edc13f82850f3e) (w 0x1324022857704ba 0xa143cf87670996 0x172428e866710d6 0x1942d1845d0cd2)) (q (w 0x6fc07e40358b42 0x7426085571446 0x96c01a87b50afe 0xd622c84bd050a) (w 0x11622c887f0039 0x12dc299859d0039 0x8dc4d084fb056a 0x3943d28705031e))) (q (q (w 0x288c128824d019e 0x168410d81ab03a6 0x2a3c22c80650b46 0xa14371825b12a6) (w 0x2a3c01a83f7008a 0xbb201ac4bd050a 0x24403985dd018a 0xd9c1f186cd0cb6)) (q (w 0x45c0b7834705de 0xfdc20e87a70f46 0x62430887b10f4a 0x1c140388a87019e) (w 0x1b8c4a58a2304a2 0x8640ec81d30e52 0x3f413e827f0392 0x1eac3b380650b46)))) (q (q (q (w 0x96c4a984530f3e 0x12c429d4073850a 0x28411f824d0123 0x1e8c1a386e30432) (w 0x260c0df8a0e818f 0x3ec063807b0972 0x11e403883c505b2 0x31e229833908ee)) (q (w 0x2042428053013d 0xd1c1e986e305ca 0x16a452587a301ca 0x2704262895f0afe) (w 0x147419c8479018e 0x13f44d486c70b92 0x270c2d086310f62 0x1edc12d895308a6))) (q (q (w 0x114c543828500e6 0x288a063c25b12a6 0x3f60d580cd83a6 0x1c42b282a30c56) (w 0x31c1fb84770c22 0xd43d484530c62 0x1eb412d89530b42 0x271201ac4bd050a)) (q (w 0x1214171812180a6 0x1cc14141f1818e 0xa1420b407384b6 0x1141404035806a) (w 0xd434c88cd08ca 0x1942d185a1151e 0x1cc01ac7a9050a 0x1ca2022c2850e52))))))) (q (q (q (q (q (q (w 0x86a01ac285006a 0x11e423b83f703e2 0x1b84072800f0c56 0x114c318823f049e) (w 0x168402281ab006a 0xa143d6825b12a6 0xd413f801c806b 0x27ac3704045850a)) (q (w 0x31c12880cb07ee 0x7640ed81d31296 0xd413d89c30142 0x18c412d895308a6) (w 0xd614285a1008a 0x4aa022c23f0f31 0x227c023868f10ca 0x12443da84bf0f46))) (q (q (w 0x1664011857f08fa 0x114c31880710c22 0x1b8c0ed87af0b42 0x74c51187a50432) (w 0xa144a98035008a 0xaec4ed404784b6 0x138c329830d0582 0xd3c1fe89e3046e)) (q (w 0x1d9c03285a30b42 0xa1401a87af0f56 0x11c4c14073822e 0x1cc3d4845300e2) (w 0x1043d287050312 0x94436c80cf01ca 0x8640e986e31446 0xd402287a70f42)))) (q (q (q (w 0xa14394825b12a6 0x254c01a80450142 0x243a023c25b050a 0x1b44948347057a) (w 0x33c09387a502ee 0x74c37182510db2 0x7422980a10432 0x1942d1804704fe)) (q (w 0xd402287a10f5e 0x11e12d828512a6 0x25ac00280eb07b1 0x15fc2ab8a2303a6) (w 0x12f425f87b50982 0x246433485c90a3e 0xd3c13f8729031a 0x1ea400e887f0dc6))) (q (q (w 0x254c03285a30b42 0xa1401a87af04b6 0x19ec038842280e7 0x107423b861108ea) (w 0x14404540718f5a 0x24c44a580af148a 0x7640e9841f0252 0x115405082830432)) (q (w 0x18c422a8071008a 0x254c2d0804700e6 0xd6142803504b6 0x11636c81c10335) (w 0xd3c1a182170dd1 0x3ac00a4047806a 0x94a038c8c103a2 0x114c0388085041a))))) (q (q (q (q (w 0x114c12940718dde 0x2243ff820d12c2 0x23040e8859e80e7 0x1c41a380730ffe) (w 0xd410b8047006a 0x135424483d280e3 0x1ce1c682150baa 0x3440183470de1)) (q (w 0x39402d895500e6 0x230423c847702ee 0x85c043833908a6 0x16e01a8071042a) (w 0x1c637783470ffd 0x11c01a821700b6 0x1b7c1a38750808f 0xd41438047042e))) (q (q (w 0x15fc121824e808f 0x90c4f8895c80b7 0x1684128824f0366 0x8544bd867d008e) (w 0xe940678035050e 0x21648d875c80e7 0x12f425f857f0ec5 0x31e114848c8113)) (q (w 0xa1c01a875b1235 0x1d7412380888253 0xd410a897b0252 0x8a41264089850e) (w 0x1d4c15e80728253 0xa1c3a880650b46 0x22428f868f1202 0x1d6c04285a1008e)))) (q (q (q (w 0x932039c287006a 0x216114855b1492 0x22642684bf10b1 0x240c00680110425) (w 0x12920e8c2150362 0x7c602380650b42 0x11c03285a110dd 0x34008862e83eb)) (q (w 0x25f20fbc2151206 0x84e02380650b42 0x1c00680110cd9 0x25fc25d423b908e) (w 0xa06074890484cb 0x1a5a16cc07b00e5 0x1cc22a8035010e 0x114004866c85cb))) (q (q (w 0xb62176c84713b2 0xb941768973129e 0xb6601a821500e6 0x16a172c0091191) (w 0x11da186c67d09aa 0xfdc1fe878308a6 0xd9418680cf02de 0x190c330811705ca)) (q (w 0x1dfc1ab808504f6 0x2415082a30362 0xbb44b989d9008a 0x85410b807300ca) (w 0x2042042c2d9006a 0xb9641a8821135e 0x34244891b09a9 0xd410a808512e6)))))) (q (q (q (q (q (w 0x18dc171848885db 0xa1c4b9800d05da 0xa1e0428035042a 0xd741b2853d10b1) (w 0x45c42e840502de 0x1d04123823f04fa 0x20ac067806504f6 0x211c006881d05b2)) (q (w 0xd410a8085050e 0xa1e11f800c82df 0xd40428215108e 0x3216cc16f049e) (w 0xb644b98a490486 0x2140b78251049e 0x247a042c035042a 0x11741fb83fb0b3a))) (q (q (w 0x147c4118699119a 0x20ec10784bf00f6 0x168c2d0867d04a2 0x2140238065050a) (w 0x34417849d093e 0x21c46082151402 0x5c2043c073006a 0x944022820d0502)) (q (w 0xd410a80730362 0x2022043c0871402 0x129c23e85230a7e 0x219412481b3057a) (w 0x24041d283a306ba 0x168c04380cf0d1e 0x2140fa854300ca 0x10143bd859082df)))) (q (q (q (w 0x20145218825056e 0x5dc39d827d026e 0x744418845304f6 0x20ec3c588af0a0a) (w 0x5bc37987190c5e 0x7d4109837d047a 0x3a407280850b42 0x83410b807301d6)) (q (w 0x233401a820f0386 0x21ac34889150d32 0xe941d182910d26 0x21c067868f1202) (w 0x16420b7c0650b46 0x101411ec58f04ba 0x9f409b8a43104a 0x114c13d81770e76))) (q (q (w 0x1e2c45781d110d2 0x1bcc38c862f1076 0x5bc25f84c90996 0x24541d183a50522) (w 0x1a643488901119a 0x1942d185a10d1e 0x39406780850ade 0x85c03980eb01d2)) (q (w 0xd410781c3041a 0x9f452a416f810e 0x13242b7825d0493 0x12fc3c587e90996) (w 0x13d418088248503 0x25242a7884b06be 0x12fc3c587e909f6 0x92611a856f0492))))) (q (q (q (q (w 0x20942a784010b1d 0x1cec13e813714aa 0x21a4229827b02ee 0x240448a8663115e) (w 0xa0412483a30c8e 0x1fa43c581d1046a 0x1bcc38c862f1076 0x5bc28f851d097e)) (q (w 0x11c03285a30b42 0x39406780850ade 0x85c03980eb01d2 0x83c10581c3041a) (w 0x23ca0b7c087006a 0x207c40782b904ba 0x1cc413e81370ff6 0x2044229827b02ee))) (q (q (w 0x233448a895b115e 0x1a64348825710ca 0x12fc28f82130d1e 0x1de43eb881703e2) (w 0x1bac49088c90e1e 0x6cc10681c302de 0x11c03285a30b42 0x3ac07480e5010a)) (q (w 0x85410b8073010e 0x151440f416f806a 0x5bc4a641f19036 0xe9415e88028427) (w 0x84c18189211076 0x21c06780650b46 0x1a3c4808035042a 0x9342d080470a3e)))) (q (q (q (w 0x31c006404782de 0xb6c02284990d5e 0x3a42b7804712b2 0xd410a8073010e) (w 0x1160b78085049a 0xac424081370045 0x5dc11f894f0466 0x1142d3821101f2)) (q (w 0x96c0fa8543049a 0x3ac0748085006a 0x1160b78073010e 0xd4288883b129d) (w 0x11e0428045097e 0x93410a883b050d 0x3a4075862f02de 0x12fc0398035010e))) (q (q (w 0x1232022c085008a 0x68400686af0252 0x11c02282db0932 0x3a4075821502de) (w 0x1cc042856f010e 0x11441f84035806a 0x257c144862c808b 0x11e003800d0022)) (q (w 0x1d8446582e10951 0x1d943b187230eae 0x15b40df849080cb 0x43c20281e080e7) (w 0x21e529851e810b 0x31e05281d3036d 0x211c42185451091 0x238c2a288f08253)))))))) (q (q (q (q (q (q (w 0x1c00680110cda 0x440d041378252 0x5be24c8007001a 0x66a0f0c2250605) (w 0x7d60d8800d0022 0x20aa108c69d0a59 0x220a109c741080a 0x92614d82970546)) (q (w 0x52406080c500c5 0x4242e040c18296 0x168402440c58216 0x9cc4bd40498b46) (w 0x25ea12ec2190213 0x97436f42818432 0x26244a44285831a 0x1d2a151c9a9050f))) (q (q (w 0x13da15cc03504ea 0x78216cc4f5084a 0x16e43b142ed8432 0xc362d0899f0b1e) (w 0x9cc00381bd0499 0x199448a830c87b3 0x1b7c0db80490ec2 0x25ec12e81d303b6)) (q (w 0x1d2c15c872304e6 0x9c215cc757006a 0xc36115824f016a 0x25ea1f8c2750e45) (w 0x1006126827303a6 0x93a20bc0350e96 0xb611681b7005a 0xd3c23189e71291)))) (q (q (q (w 0x108e0f0824c8843 0x75c01a81090e95 0x168452c41098afe 0xedc4d744258b46) (w 0x24007862c894b 0xa60148a448983 0xb7616f82dd0b05 0x138e01a82770e95)) (q (w 0xfc2282c3c901d9 0x1d2c3ab82b9081e 0x8b41c943f1806a 0xf24076824f00b6) (w 0xd43a5857f07e2 0x15aa02dc4e30eca 0xe3c1ec822d044a 0x1d2c3ad805b0afe))) (q (q (w 0x27c202dc4e3006a 0x76c4bd438f838a 0x15ec1c7824d044a 0xe3e02d80350e96) (w 0xfc200dc2e30035 0x138c3b282510a0a 0x15ec084438f871e 0x187402dc05b071e)) (q (w 0x42402d89bc8213 0x9cc50d892c80b7 0x8c401a874b0eb6 0x8ac126824f016a) (w 0xd43a584e300b6 0x10140af899e80b7 0xc343a541098b46 0xd94084438f806a))))) (q (q (q (q (w 0x13043ad89108213 0xd43a58225071e 0x24544cf438f882e 0x7fc32f833487b3) (w 0x15cc1d48a4712b6 0x1b1449a886510d6 0x12fc2d185a10d7e 0x7fc4f0899e83ff)) (q (w 0x1d243b0805b0ec6 0xa1403241ff8ea2 0x23642d381ff0eae 0xd43a5875d05aa) (w 0x16c3b088cb0eca 0x101447e40658e46 0x260435f899f081e 0x143446c847d0a56))) (q (q (w 0x232c3b2876300ca 0x196391805b0ec2 0xa8a0ffc1db0969 0x278436f83f1868e) (w 0x12d601a874b04ba 0x1d4425a86d30571 0xd743ae81ff0b4e 0x2604295852d12c6)) (q (w 0x123427e858d0d7e 0x7840e980650ebe 0x9d43b288cb0e46 0x9ac3b0838f1502) (w 0x1d6c20b821d045a 0x16c01a874b0b42 0x196228875480b7 0x51a0ffc1c30499)))) (q (q (q (w 0x2404252414786ba 0x105c134805a8573 0x78202dc0350e96 0xe3e1278251037e) (w 0x6da20bc1bf04c9 0xedc44944b58366 0x1014032875689c7 0x16ac2b44065881e)) (q (w 0xf840b0858e8a0b 0x21f431986bf02c3 0x23144cf4523914a 0x13ec4f4453d88c2) (w 0xf7c2c982eb05de 0x1a8c4c086330d7e 0x76c2bf45558a5a 0x14143b185550a86))) (q (q (w 0x1d4c3a8875506ca 0x16a421d806508a2 0x1d9413a872300b6 0x9dc10e827312f6) (w 0x1004116876104d2 0x1d5403489ae8aab 0x9444fd80cf0b5a 0xefc0eb875306ea)) (q (w 0x16042bf86590752 0x16c3ad85431196 0x130626087610eca 0xb643af82ef0ea1) (w 0xf7c2c982eb09f6 0x1a8c4c086330d7e 0x101450987610a5a 0xe542c145578ec2)))))) (q (q (q (q (w 0x15a62d68764872b 0x1a842c781470a59 0x21f447387550d7e 0x169c3b0805b0aae) (w 0x4fc2d387650982 0x9d439185550ad2 0x9dc10e827312f6 0x8b413582690456)) (q (w 0xea453b41478802 0x16bc43e8a090d7e 0x1d9402d85050ec6 0x103c11682850ec2) (w 0x9d439182770eca 0x10040a388ed0eae 0x8ae15e8750828f 0x8f2142c2bd0bdd))) (q (q (w 0xc43af44018d7e 0x11d40ec809c8983 0x153c1da85728aab 0x14aa1dac5ab0ef6) (w 0x3ac3814557943e 0x44381456981d2 0x1c5c0038717001a 0x3400386708ad7)) (q (w 0x9422b8c83f0022 0x229c3a345778376 0x1c0ce459380ee 0x1c4b045998022) (w 0x167e4018011001a 0x1e4177861b08bd 0x6401a879c88bf 0x16e608687328b47)))) (q (q (q (w 0x9ba2e0c1670e8e 0x175600685c3800e 0xc0c0d885d78022 0xc0c00885c28bdf) (w 0x15bc35385c3801a 0xff422f461b8362 0x1f0c3e086e50f7a 0x117e47687cb0e56)) (q (w 0x1e0a2dcc11d0b71 0x18760068011000e 0x18b6330818d0029 0x18de0c6818b0db5) (w 0x1c8a329c5b3110d 0x1caa32fc117023a 0x3543df4691821e 0x1bba349c7070e96))) (q (q (w 0x5234ec183030a 0x20bc30e46a3801a 0x44003862e8c3b 0x23c2355c83b001a) (w 0x235419946af8022 0x1b042d246c7840a 0x1ef41a2845e8d83 0x1cac372818d08b2)) (q (w 0xb0c03f887a88bf 0x1d2c22788b08d9b 0xd42d689d68da7 0x19e601a86788dc3) (w 0x1ffa192c3250a15 0x6e380fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125356406538375),(6,125356406538379),(8,125356406538387),(9,878304192523108507),(10,657604719695413264),(12,95663820357678),(13,15638249689),(14,138553498910766),(17,1099011914909565140),(20,1171591),(22,16308985991),(23,14564253847),(24,1094503917570736158),(26,516155),(27,761195758670258311),(28,37783396492987540009639992),(29,11693284385419381961849657725665087289884282470434),(31,128108608602279),(34,1013430877135913114),(35,8412526041213269426239),(36,12986944727637142249489),(43,76170997623371857770176651),(45,10603716638),(46,316950433268988321034756644893),(47,8781713157805590397102),(49,16616688715103144019930474951534026758),(50,8227959494341302665245),(52,188574834868286),(56,123154966773841),(57,623996742166819326661630435495),(61,15973703839),(62,4722929491653247598654),(65,122056462180487),(66,309521584070549423607439925273),(67,13577817070220769820765),(68,1117025763930816617),(70,95668115996815),(71,8781713157805590659276),(72,9003105614086855344295),(78,121510531637384),(80,98967724818478),(82,1094501165839007912),(87,549711876184923292575420579980),(89,92369581219870),(92,116009685147786),(93,138555109933185),(94,14020102025499160502379),(95,134704335896755),(96,3166841946425577551089311086220187494791651334),(98,123615100178952994481725446),(99,133606099345582),(102,133053390684329),(107,102266259726491),(110,38689205319407381657550910),(120,38689205319407381120532512),(122,389328223416177169592833030571921693089806),(123,100948516031621766676881415),(124,16040878255),(125,16645005533),(126,16241868969),(132,309521584070549423609587408922),(137,1359923),(138,564567761377705758646892470426),(143,1013405584341541008),(144,62871522033747764010164363),(148,1135043461781430389),(149,1612355193965133894),(150,3383643),(151,8191345281055680061597),(153,12987070831177098764368),(155,9298276038910189830261),(157,70730351792736861997449354),(159,1294431),(163,12550651934),(168,202324166312044),(173,38689094629935189986885658),(175,14056842373115293614106),(176,63145348115199028455494670217797918746),(182,1058469622188753101),(183,15235186856),(185,23879015334752606377689105),(189,37782916796574629567397917),(200,80273610948643),(201,1324114368224616454),(203,1458345),(204,556749474090266561228193417926154849067022),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(210,14905419600110310195234),(211,873791246241448070),(212,7158151948349799022735),(216,13087703208),(219,16308986022),(220,297137346941367964621597106216),(227,130871791313366320427556878),(230,8781713157803979694219),(232,1071982067720773774),(238,299607786669183913019509448718),(240,125356876390568),(243,109960827576454),(248,1135040155125456982),(249,8966171564951662182538),(250,1026919682362630278),(251,1035953270701809766),(255,15503605935),(264,1715935237420761138),(265,9150566931049000927325),(272,103366958029716727928578070),(273,1378164161628233746),(277,711625371812421662),(280,1094477525197996179),(281,1089973376486105234),(283,3984933620768070434833),(285,136351522816120),(286,7707632599821088207844081651744802),(292,138554438934723),(297,122056932057235),(302,102814941585438),(306,1071983720075149446),(307,123709958094929),(310,9335110971468977643707),(311,873796194043773062),(320,98966650888222),(322,31243321877582079523831428445331070963849705832482),(323,209465354575952),(325,80273610948675),(327,2535563673064485448080017844461582),(329,194620672491619),(330,14564253830),(334,75264598438093461590319316),(335,14794739153262386675778),(337,68726658138192),(348,124826055505240290765250582),(353,1585320401323024416),(354,316947410622438425180156444710),(355,13423403142),(356,15436669062),(358,4192714342501109059612010883309064809450373186),(361,6937133796325314169927653866561558),(362,16242229475),(364,1090000867967975594),(365,9150657044280012767398),(366,16711819465),(368,711635268088307742),(370,103372086810108639601950742),(371,1116979575516766238),(374,125356876390545),(376,13087703215),(379,12175328513094859710474),(380,309514329519489537057600430094),(381,16308936854),(382,8302021236950171861131),(385,125356406628520),(386,128656552321162),(389,13023964332520536506431),(390,12550750355),(394,16644907208),(395,16308985879),(396,86871082655759),(397,316941063023831003756406980633),(400,240188176162233725026115518486),(402,16913375373),(404,871548477747684348347026112544),(407,1666466560019677234),(408,38689463587336311984619537),(414,103367400751576146292432918),(425,8412728724089973784721),(426,136905506881717),(428,15034097808),(429,1657395039737577575),(437,12618090910408166268998),(438,12470512453668838203410),(441,119860996235410),(442,133055135768722),(447,122056462278803),(450,127243722573444371188432916),(453,133605831123122),(455,127008895361174),(457,1135041812513890484),(458,1135044011537268916),(459,1139534415682822352),(460,1139544861915709645),(470,9298280542512233480372),(471,2089303614924388966931400096956433),(474,511805451490984385436834557390216818393122),(488,136354476007576),(490,1896081971361931352),(492,1878069772211347548),(499,14899470431),(503,1134986279256858705),(504,563008783468060689),(512,8356669707137941661410393692897314),(522,2028478672963555933725056765018140),(523,1071983720075174022),(528,316950432936960440156805136401),(529,125356876300454),(530,106389936675052950703570969),(531,1657461566566563920),(532,1139531115805270173),(533,1878071421747232860),(540,55501394701051332684372759436082290718),(543,100949106403997718168330257),(544,436899747296043070),(546,14020088512500852416604),(550,38688836240377730216181785),(559,4746623645332425949806445384384559),(563,37782879903088682849665056),(569,1950092727471652890),(576,125903880405126),(577,10551947470165694996502),(578,1013397337668722827),(580,16712007861),(581,109962371203209),(582,16242262243),(584,15705358563),(594,103367622207080622914215958),(596,37783211944479808920223773),(602,16308985895),(608,1094501713648107550),(609,14942313105852063088706),(610,138554908754132),(611,316941063171404971189557518358),(614,563013732344135743),(618,128108541313192),(619,136355079848104),(622,95668853391376),(624,67962582269071984779177599206112215050),(625,36574286151890077655482393),(626,38689574245281106435366974),(628,104575551798932480008347677),(629,9150422813659485626426),(642,4612231017210527318078),(644,4722929491653247500350),(645,16913375436),(651,1855553422469431376),(657,4929066279031579845472555744346138),(660,38689906390261073732845630),(664,2089328376143321542761969745133590),(668,856689267271199337875698573341),(670,2596457950851484390714305753579552),(677,8191327241914736124054),(678,8966189605742276329642),(679,309521583849251543470790049826),(681,13724918087124272185396),(682,1013431976445943961),(683,38690238436167346920636466),(686,941344690761965702),(687,74959009283906837427200087),(688,319511),(690,8301953677456122576942),(691,8412728729037172129949),(692,716155913770188824),(693,98967322034200),(694,9298276039463032750258),(696,128654941421674),(699,11745435798),(700,316941969865886788396133883930),(702,136904567423128),(706,16711950489),(713,2596381189500776726809003671412753),(714,15302639791),(716,8412589094906788905098),(719,12080971854),(721,102266259095598),(722,237503102304318),(731,14351864145614343323654),(732,981870484633411611),(733,14499438098204019736582),(734,14499591230488700059682),(735,1013397337601597575),(736,5801308935653081399160779732934670),(737,125357346160808),(738,3947882487389488365582),(739,119861331779730),(740,3481969),(741,1292567181070221326),(742,3547451),(743,68917073748282960992862402),(745,3547409),(746,8412589094907258667154),(747,1026927379749421224),(748,3350811),(749,3514653),(750,3547421),(751,3121439),(753,599231896087876840161686528212),(755,228707009282110),(756,8781708649257623699594),(757,702640713217220636),(758,14499591248083033849922),(759,15302295720),(760,999886538786676883),(762,123709958037712),(763,3350823),(764,517286693199637728055689100903967705489437),(765,3383599),(768,3481903),(770,38689463510757523381862414),(771,262466865186225991416331452422),(773,3350835),(775,123709555343453),(776,123709958095049),(779,123709957054553),(780,80273610948709),(781,16711581864),(782,123157383282784),(783,3285323),(784,86441553689108172293513230),(785,15906717905),(786,316950433269001833483577524256),(787,15052993570294320398402),(788,15503532182),(789,68917073707745065244672168),(790,47153494062834282639663137),(791,1035908187906162790),(792,1013427025824710702),(793,3514715),(795,684626314707345437),(796,5829873742162616893457),(797,3514703),(799,127558382452825),(801,1089951383434608754),(802,316941063023831003756406972430),(804,116560246309013),(805,4612167954169011232794),(806,1360178900847943694),(808,316950432568012044583183843357),(809,36573585135079581041541152),(811,37782879903088682849271825),(812,9187577552375861838018),(814,3579064710502537232398),(815,711654509138894875),(816,702641815480746012),(821,37782879826510994563522574),(822,1116972981198831736),(824,1053922586415644778),(825,240186966904296145429062623246),(827,873796744135131270),(828,576512433309761562),(829,1026940026280878283),(830,15503581334),(831,21269615559049534847039862034416263194),(832,9298167905236373741599),(833,3383659),(834,3416427),(835,8265127720761850642528),(836,86441553801714655652192281),(837,1711438235534524523),(838,136355885244595),(840,6862891406993494630427),(841,837756402310529047),(842,233654811689040),(843,999919524470964363),(846,1008885483583037465),(847,3416435),(848,3449203),(849,68915413302585409808678928),(851,1876088),(853,126455918166118),(855,1089996466230198386),(858,2028448957264014187361744988487686),(859,1414189110826229786),(861,3209999204295301636121),(862,190773858123838),(864,4722789855322632962086),(865,76473561164708137047490754),(867,232756908816962648371078971406),(870,1967626492089806398563699105456150),(871,1013431975707648145),(872,11584965139944509423645),(873,460566288717062330110697537562),(874,11142189238979146334225),(875,139104933011688),(876,106663769268362),(880,233104854466619),(881,1008859096243494927),(883,2596373760651725951946609912168479),(897,684627416971264024),(901,12148129936),(915,299616552156283516705145765958),(931,10551947470165694996494),(935,123155503849561),(948,87421308977238),(950,837749804301860922),(951,1661898639633449068),(952,128658297307310),(953,202326045360208),(955,981870486445580315),(957,309517956149306867213540851746),(959,981864992377716826),(961,1008886590141939808),(963,599230082477696399194557923467),(964,111229957113181941516599339),(966,4722929496601049923646),(968,417831),(970,238048227221546),(972,126455783997599),(973,138550546071676),(1010,104576695564619044209549341),(1071,999886538987913355),(1072,1693419988130259032),(1073,11142112669538808225809),(1074,3383655),(1075,3383583),(1076,1117019166458323040),(1077,3449209),(1078,3088753),(1080,1094503917638443206),(1081,9335169527061367455961),(1082,21269980649851854681295169527417667606),(1083,95668115324974),(1084,86745150360733359738060832),(1085,106691171848117653227094030),(1086,227057741840446),(1088,128108541313191),(1090,194072393007166),(1091,38689205319405182097276960),(1092,100949106390486919353589774),(1093,3383611),(1094,1035907085978312785),(1095,3481959),(1096,136354475475033),(1097,4464634540025644253246),(1098,1855549573910167632),(1099,3023183),(1100,12765561280205473407007),(1101,576517933216956478),(1102,3547423),(1103,1657395038596489233),(1104,316941062728683106823458512918),(1105,102266662355002),(1106,235304079048766),(1107,157788509290558),(1108,2482463),(1109,1458199),(1110,11946606631),(1111,12986944728738331566097),(1113,11142315339769518088206),(1114,91280762353413126405472270),(1115,837756402579128347),(1116,1711436585998581813),(1117,11342651527),(1118,1135028616763613340),(1119,91579599102934788543299598),(1120,123705729663118),(1121,8412728728488691384474),(1123,122056462254233),(1124,80273610948694),(1125,9298275992726473170974),(1126,3514721),(1127,3481935),(1128,871548477895258300936769241117),(1129,316943783365292170086168641550),(1131,86745150360733360006496288),(1132,1135037963753504938),(1133,4722789855323438333994),(1134,3416379),(1135,2580767),(1136,3121499),(1137,1134987379708313724),(1139,230906032537662),(1140,9335079445721964413122),(1141,316941062728683098577054154769),(1142,1835103),(1143,837735507831504920),(1145,14020102025498287890461),(1146,122060556427459),(1147,16980418780),(1148,76472860111866094232944834),(1149,3449175),(1151,209465555796030),(1152,3383639),(1153,125356406595719),(1155,3514711),(1156,87421443276936),(1157,3547439),(1158,2810191),(1160,8412589094907325833362),(1161,16308756627),(1162,3416445),(1163,3514655),(1164,12986944728738331623441),(1165,15504015535),(1166,5771837486),(1167,138550545711150),(1168,12080971862),(1169,14315123807345938333762),(1170,999901932285010067),(1171,139104933011672),(1173,842260551895662682),(1174,76171514204267914326343847),(1175,1139547611231699122),(1177,138550948733084),(1178,3383631),(1179,2892111),(1180,837768498012897338),(1181,3416411),(1182,999886538719502471),(1183,2744607),(1184,198094285153421644000561152017),(1185,14295900304),(1186,1117015863494451230),(1187,16644833409),(1188,202318528995408),(1189,123705729687688),(1190,1482918),(1192,127558852591791),(1193,102266259619903),(1194,127005338452110),(1195,8929260079443331440723),(1197,1612355193964904486),(1202,8818570611658029957323),(1203,16309330130),(1204,28411490926041094410125326),(1205,1035923583082487942),(1206,8486340030308973068315),(1207,2454456317570733495200563322945562),(1208,38689094494794762149871630),(1209,2040037),(1210,12550611091),(1211,14020088512500852285469),(1212,1135030266030686301),(1213,98967322083358),(1217,9298172445126194438300),(1218,6899784929231949152392),(1219,977373487780929670),(1221,13651153631026661179442),(1222,2596457949340327102683570799861789),(1223,9298276039463033012434),(1224,1134992874514653275),(1225,114852675792886373586575389),(1226,1071985919097937963),(1227,8264857502583775559738),(1228,1657395038596636689),(1229,4612167960768430080062),(1230,626466576841461225469628711106),(1231,1711436585998639196),(1232,316941969755201819257287737366),(1234,122060489121946),(1235,1135040155125456974),(1236,208915598762076),(1237,15503966383),(1238,1228851),(1239,12618090910408166268950),(1240,3449191),(1241,8634076146023963771018),(1242,9187505493132019597506),(1243,1058473471284658342),(1244,1013432525933666450),(1245,8929278042715825545322),(1246,16711876777),(1247,2028466290842674116885172300431366),(1249,14899470483),(1250,62871522033746114272919691),(1251,9298248963432396005392),(1252,999886538786611339),(1253,255042247670909146304857948177),(1254,123705729663111),(1255,12765709898993713274909),(1256,83569393999950),(1257,1117016417545855128),(1258,4464598507930089889809),(1259,233105055793214),(1260,125355601158291),(1261,2028466291749516060052333485178886),(1262,122056462254227),(1263,122060488827027),(1265,316941969902793790644325449754),(1266,623996742166823858302160109778),(1269,8191345248066774139019),(1270,15637790864),(1272,136905574105255),(1273,1094503914617913483),(1275,86745150360733360006561824),(1276,21269615559050744104900861743958540310),(1278,86441406115155582617075737),(1279,133605831098555),(1280,1482902),(1281,2842911),(1282,1013431976714674321),(1283,37783396492988639521259576),(1284,38689205319407381657403424),(1285,7627107077052457967525339046019156),(1286,134705611301043),(1288,1071983718934585510),(1290,104576031423286146071388186),(1291,134156727763131),(1292,13355929156955920621615),(1294,16443154598),(1296,711622073411420185),(1297,133053390684326),(1298,15772401839),(1299,1728659),(1300,8412728726838417309849),(1301,86441110967250403264249873),(1302,21269615559049534883933341935431008270),(1303,708130114515660456140170567702),(1304,86441664356061815668711446),(1305,38690238436163497690366014),(1306,5756068777307792465944),(1307,8781708650907428405452),(1308,1071985919300223194),(1309,130857656164570),(1311,599232499111751435999570624679),(1312,134156727894203),(1313,1135033558256771143),(1316,136905573654695),(1318,8412526037914667335814),(1319,136905573654678),(1320,38689094494809606832078874),(1322,1135043460975263849),(1323,38689094494794762149904406),(1326,106390194929471083827028000),(1327,38689205319405182030168096),(1328,1458311),(1329,716157013214765195),(1330,13356023943),(1332,66797874337091978355261472),(1333,126455515504774),(1337,126455783997608),(1346,1071985919098437707),(1347,15772475614),(1348,136904701575337),(1349,136905506963637),(1353,8781695141208057774274),(1355,1711502557166149740),(1361,134156727763125),(1362,136905506832565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313118 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9238bc07f12d1 0xa2402d42e5920e 0x154c30586ac8ecf 0x286211cc2390446) (w 0x1cb4514455389fa 0x8542cf460b8e72 0x1e8c01a87bd04e6 0x263a356c4530ece)) (q (w 0x1cb614d8299054a 0x13dc136850f01ad 0xd1c28440d789e2 0x1d40b3426d8b5a) (w 0x1d4a3cec11d09e3 0x101c261479f80ea 0x5dc09388c8880f 0x1eae22d89a88987))) (q (q (w 0x101a437c30109f1 0x1fc3a944078816 0x21fe1fd84628817 0x59a441c40f0e61) (w 0x49c4e448b180fe 0x5ee0c5817a918b 0x1cc246ac3c90b01 0x11cc2d248e5821a)) (q (w 0x183e1d4860e88e7 0x11e423a842d06a5 0x5c2216c6cf1452 0xdca06fc0df024a) (w 0x3c20b8c5410716 0xdce398840f068a 0x58648a893b02c1 0x2482367c2470505)))) (q (q (q (w 0x2482478c27b042a 0xd3c43f48fd84f6 0x103c078487f8b5a 0x23b4408834f120b) (w 0xb4435a48ed8b5a 0x10c1c180a3002e 0x1184231858f0622 0x52c0a4816702ca)) (q (w 0x176c48b88cd0d7e 0x103c13086151116 0x16bc2218035021a 0x3fc01289868087) (w 0xd4a051c2450202 0x52623a84770782 0xc4601a81e511b5 0x11dc23c84311369))) (q (q (w 0x10c613e89208707 0x69414985490a55 0x79412f41a58cea 0x110e1148a728527) (w 0x14ae4f882431259 0x6e493801b0dad 0x109e34783a9084d 0x152628286171125)) (q (w 0x288a30ac07f0e8d 0x158c51146758376 0x15862b081688e8f 0x8fc0d580a30495) (w 0x222e10c88fc8147 0x1d0a46dc2190861 0x1192487c73f0a8a 0xd14405487b90f6))))) (q (q (q (q (w 0x24a623084630762 0x15141b28211133d 0x48c2ec86408423 0xe9a055c0ab06da) (w 0x1cf2091c28d0522 0x1154399428d890e 0x2644207836d8e46 0xae01582948bb3)) (q (w 0x1be2320c36510b1 0x24a649484610762 0x24c63a085eb0651 0x103c42e83ef0651) (w 0x1ba2194c9291262 0xcd2494c34f0686 0x221c4b8863b073a 0x74400c439d914a))) (q (q (w 0x273a498c06d00ea 0x2214194494f86ca 0x43c4fc49598176 0x257e1a780f092bb) (w 0x25864b9821503c1 0x258e207830b0091 0x275c12886010c99 0x1ffc450897d819e)) (q (w 0x1ea4112882f1262 0x258641c85ad12c2 0x33c12881d303c1 0x24c44b080bb12e2) (w 0x1ea2498c225105e 0x89449887671222 0x25d43ab87e1105e 0xb8c1e747a98dde)))) (q (q (q (w 0xe362c0857f071a 0x5a23c6c3fb0f19 0x1662498c0d500fe 0x189a2ccc1b1001a) (w 0xe6c1f040c5818a 0x340a049618c66 0x258452b41418022 0x25724b0ca09114a)) (q (w 0xf6c1d1495d87fa 0x22945048a57120e 0x1abe42186ae92ff 0xcec20481990c4d) (w 0x16944438a09113a 0x169c18084f48333 0xac421b88f69303 0xfec3764437855e))) (q (q (w 0x71c33749878df6 0x16640a08270838f 0x103420486268283 0x103608e89608813) (w 0x189a4bec97d12e1 0x245c27081990756 0x2294085833f0676 0x1ee43b586d3073a)) (q (w 0x168c3a5807f0f8a 0x66610e86788217 0xcee3fe81170e5d 0x15ca19fc1bf1445) (w 0x1ad21cec4970926 0xc241f141198232 0xfe42f380f11276 0xb40d081708613)))))) (q (q (q (q (q (w 0xe4432441a1845a 0x50207fc10301fe 0x4435141418606 0x9407f4391800e) (w 0x960738a6104a2 0x288a07fc30314e5 0xeae2c1892703ae 0x9ba1fcc3030ba9)) (q (w 0x754128426f833e 0x124e2a7851e83ab 0x125e12f87910411 0x105e2d38487082d) (w 0xc0427c853707e5 0x169c128824d0cee 0x17562d385e889c3 0xa122f4c1b30d81))) (q (q (w 0x12aa142c9351202 0x13f44034627857a 0x340b785d48c93 0x1982351c4550b32) (w 0x1b4e00680070022 0xd0c43e84270881 0xa141bd83a0884f 0xec28f868f1202)) (q (w 0xaf41d88343097e 0xa162d3805e8077 0x15fa0eac1d50205 0xbd41f247918ab6) (w 0x23842c542f58236 0x1d44444875c8b17 0x15fc1e184c49313 0x4340b343c38b06)))) (q (q (q (w 0x86445149918302 0xb8432949a384f6 0x1bac1b9881e85c3 0xbbc087817286e7) (w 0x1d443ce86e89383 0x1cf403f89908f3b 0x26463e588070ebe 0x10fe3e4843f0dc9)) (q (w 0x1b724e4c27d02dd 0x8ea4f0c181030e 0x26243a949e784fa 0x198c44e893502ce) (w 0xc0c0b849898cde 0x27be123853a93d3 0x22cc40349f5847e 0x1a043b249f98f7a))) (q (q (w 0x128c25c884a8d03 0x147428f84db097a 0x6cc1998335056a 0x233c10389f9040a) (w 0x16944eb868f1216 0x1bea4fcc5a710fa 0x27ee37286f50cd6 0x2522507c3730ff5)) (q (w 0x1e43354a138d36 0x28663ff86ef00e2 0x286e0f287950b49 0x25ec1fc810d0e71) (w 0x87412780e501c2 0x97e0d8826304be 0x25ec1fcc0e504a1 0x814100807f0366))))) (q (q (q (q (w 0x79412f86130c02 0x9fc2cf85711146 0x251c4fc425f84fa 0x288c07286d70632) (w 0x76c0e9892904a2 0x184e13e825f0432 0x1ef4395810b0f7d 0x184e30980188217)) (q (w 0x18e64f086390dbd 0x7943ca83431425 0x268c2cf85710f36 0x1c5a4d1c21904f6) (w 0x201c3af873d0302 0x1ef403f874a9427 0xd0c4a48764943f 0x237413188b702b2))) (q (q (w 0x1e54100869b0bfa 0x25220acca1f03ca 0x1d2a51ec8b70686 0x1a0451e85c502d6) (w 0x180c2fd89170d1e 0x1d920acc159040e 0x98c45b8a3d00fe 0x80434d85fd11ba)) (q (w 0x291650f81e50f2a 0x1d943478a3d0b89 0x81c4b485fb0e96 0x3945098159148a) (w 0x25340d98a01019e 0x184c00c89a30506 0x39418c89f882b3 0x6410d81d304a2)))) (q (q (q (w 0x9422fdc9290b6a 0x268e10d861383a6 0x79424b49f981ca 0x179430085e111ba) (w 0x5660ac85fa892f 0x5622fdc2730bdd 0x298c2404a3d84ee 0x94127826b05da)) (q (w 0x9d44ba80e513f2 0x103c1a182a2948b 0x1e6c2b8859f0e72 0x9d410c82730bde) (w 0x1fec20786cc948f 0x1b36067881f0e62 0x6dc12883c312b2 0x51c10d81db03a6))) (q (q (w 0x291413a8a470c72 0x56600c8159147a 0x18721e1c6cd0ea5 0x16b42d246cd84e6) (w 0x86412f88390f2a 0x97e41987c303ca 0x1cd446e810d04c5 0x20e4459827f0bfa)) (q (w 0x27e450c80790eae 0x1f0c0f2825f0dde 0x56400c87ff1066 0x1b3610c86cc84bf) (w 0x9dc0e987a90499 0x1bbc0bf85a70436 0x1cd452287570d9a 0x5660ac825f04ea))))))) (q (q (q (q (q (q (w 0x8fc12fc1d30bdd 0x1f1c072824f04a2 0x1d9a366c03512a6 0x1b3413b801d148a) (w 0x1274142415982b2 0x1e22351c6a302de 0x1724199820505d6 0x16944eb863b1216)) (q (w 0x1ea603c85a7114a 0x256646c849d0b31 0x28f62d3816f050a 0x147c213854f0ec5) (w 0x1d342ec81330b22 0x229446687450eca 0x21f435f89d70b92 0xec40dc4a458b6a))) (q (q (w 0x147428f82f90a06 0x172437d83350266 0x275c3d4863b119a 0x28c2099c5b5114a) (w 0x28e40a041b98302 0x1662523c16f0b4e 0x5bc2d385d51472 0x28e620782c28bab)) (q (w 0x394127823f0d45 0x292e0bf87348d47 0x2724142849d0bdd 0xd0c5224a5384fa) (w 0x1b82522c7510ea6 0x1cac03f82070c02 0x1a0452281810e5e 0x22dc52b4a598b46)))) (q (q (q (w 0x2964522871714b7 0x33c2d186cd0b6a 0x81c454816a948b 0x1d5c39a807f021a) (w 0x33c52287ff0f86 0x253411f81b3049e 0x294c51e823504f6 0x168c0ac86a30d9a)) (q (w 0x2984070819a8d47 0x1cba454c24f049a 0x1efa522c80d0086 0x59c19488e591ca) (w 0x2912529c917119a 0x29ca522c7d31002 0x127454984f304d2 0x5bc0d882ab0936))) (q (q (w 0x1a8c2d382730bde 0x8644fc42ab82b2 0x1a8e15584570937 0x16d43a887a90dbd) (w 0x4cc37547a99252 0x24a43d481870dd2 0x16b446941338632 0x204441c883100e2)) (q (w 0x53427048d38ffe 0xea446c81050536 0x118c23281df07ee 0x219c3008663040a) (w 0x1ea409981690bca 0x105c46985b51252 0x74c1288a23019e 0x6ac2d3827f03b2))))) (q (q (q (q (w 0x86418c88bb0392 0xa5c18081a68267 0x1d7401d8762852f 0x1d443a2874d0ea6) (w 0x18043c482048077 0xec0b485e50b92 0x13642d386391252 0x5fc1d7403b8632)) (q (w 0x1cd44188071021a 0x1f0c3ab86ef1022 0xa5c4a3803b0ffe 0x38429084170dae) (w 0x74c1288a23019e 0xf5c099828303b6 0x22ec0d581590d46 0x168c155849b0432))) (q (q (w 0xc94030403b8d9a 0x69c09e81ef1302 0xa5c2d382770492 0xec45d897508ae) (w 0xaac10c849b011a 0x9f42f7403b82b2 0x103434889608267 0x9fc21b813282b3)) (q (w 0x9261d489bc834f 0x25c20dcc0cf0371 0x131c383429b80ea 0x3544bf42ab8e22) (w 0xa6c37543018766 0x440b789e88537 0x34003877e864b 0x1b5c51143af8022)))) (q (q (q (w 0x295a206c1bf09a2 0x1ccc3e08437821a 0x562155c2ab0602 0x35437e871107fa) (w 0x60437e41598556 0x62c39142ab830a 0x21e2155c2ab0dfe 0x296c180c9310686)) (q (w 0x28b21fec0d50ece 0x1c1c03f8343021a 0xff424dc6fd0e1a 0x7e401d87671122) (w 0x239433f43fd88b2 0x22443b383fd0ff6 0xff622c81f90076 0x22c2270c0d514b5))) (q (q (w 0x1a463fd867f91ca 0x126a1fec27707f9 0x7e401d876709c2 0x1d9c24d830108b2) (w 0x126e22c81f90076 0x1fc1a1898908c9 0xea424d87fb11ca 0x9f409983ab081a)) (q (w 0x1d9c1fe857d04ee 0xff622c81f90076 0x1d443b383430ca5 0x1bfc3b183bb0ec6) (w 0x11640fc803b07fa 0xeac1d48a5e8937 0x51c13e81330936 0x1d9c1fe875b0ea2)))))) (q (q (q (q (q (w 0x11640fc803b0556 0xebe41183ae8267 0x242c44e8561040d 0x4ce13f813287fb) (w 0x3d644e85d301e9 0x11841fb88f70bdd 0x22142b589210766 0x9f422c81f90076)) (q (w 0xd413b88a28937 0x24a444344e184fa 0x15f624d82190ac3 0x15f41d483ab1121) (w 0xec24d81ab04ee 0x288a1d5c45903f2 0x1f240df84bb090e 0x117c33982b5057a))) (q (q (w 0x1efc38380790766 0x86413b86e50f7a 0xd427081ab04fe 0x7e401d85a70756) (w 0x1baa1d5c45508b2 0xe4222fc70f031e 0x63c36e43918de2 0x1b4a24dc6370dfa)) (q (w 0x69a270c56b0316 0x126a0d3c45508b2 0xeac0d3827f0432 0x4cc22c81f90076) (w 0x1c8449887648267 0xeae22c8890834f 0x15f63fd867f0ea5 0x15f231bc883103d)))) (q (q (q (w 0x18dc230866f113a 0x1c3445b89fc8afb 0x176449886fc8cff 0x7e401d81a7081e) (w 0x103c3a045d988b2 0x176645385d88d47 0x1b36397840f1019 0x1d40b445d98bb2)) (q (w 0x1e2649484648de3 0x1b7c21c84fb046d 0x169c0fc831907fa 0xecc40f43fd9216) (w 0x1a8c42e44398e42 0x27f403a86da8d47 0x13c43a947a982ce 0x24c449044f18dd6))) (q (q (w 0x21e64bd856b0b3e 0x142c1f9805f0609 0xab41c3800b016a 0xf3c22b80ed071a) (w 0x16042bf84ad099e 0x25341278a7314c2 0xc162d3823f048e 0xe364e886cd08c1)) (q (w 0xb0a1f9ca390df9 0x10e41f983b30c6e 0x25cc18285ee8c6f 0xc1622c81f90076) (w 0xeac2be85d908c1 0x221422c81f90076 0x125c43c457d84f6 0x127403f82850ae2))))) (q (q (q (q (w 0x25ec0b788a30b3e 0xc142be81f90bde 0xc1622c81f90076 0x282224bc8911411) (w 0x14f4421449d92f2 0x1a9c520840f0776 0x15ac0b7849f0e72 0x9cc13a85ef0f36)) (q (w 0x11640fc803b060a 0x2cc0c2856a860b 0xec18282ab04f6 0xff2182c45903f2) (w 0x1e243378663126a 0x924182821904ea 0x8643c44249860a 0xec12483ab060a))) (q (q (w 0x926442845903f2 0x74c0ed81b70729 0x29741c643fd8356 0x207c0d3880c871b) (w 0xec442838c834f 0xe3622c824903f2 0x18dc03f81c704a1 0xe3431f89d103ae)) (q (w 0xa0c0a381f90076 0x116418281ab0492 0x207c3448742838f 0x25e424b42498e42) (w 0x61c0c786fe871b 0x1b7c0c286da8afb 0x71c10c85d98afa 0x11640fc803b060a)))) (q (q (q (w 0xc1613d85ee838f 0xfec233478992e6 0xebc2cf83430ae2 0x9ec13a8a3d0f36) (w 0x195c42a446788aa 0x224423346578df2 0x11640fc803b0f12 0x18fc4434467838e)) (q (w 0x119c10c892903b6 0x119e22c81f90076 0x115423384590939 0x1264006449d838e) (w 0x8b40d0817104e6 0x20320d0c4551226 0x10ac33248798c92 0x10e42c086370a86))) (q (q (w 0xec24e83a913a2 0x1164233897903f2 0x25e424b81c708aa 0xec0e3845508ce) (w 0x1462215c45903f2 0x275c2e4842710f2 0x12b4156850b050a 0x15fc17183cf097a)) (q (w 0x253412387990b02 0x1e244bc8283047e 0x115422c81f90076 0xfec2204427838e) (w 0x9ec1d7879b0b3e 0x62c397446788aa 0x25e422084978e1a 0x224422a842b08ce)))))))) (q (q (q (q (q (q (q (w 0x11640fc803b084e 0xfec3904427838e 0x119e4c3818f0e22 0x1164448892901ba) (w 0x14664b985fa893b 0x13842b5818b0e71 0x17ee13a827309c3 0x11640fc803b084e)) (q (w 0x18fc06e44278856 0x86423381db1252 0x71c22a842b084e 0x37622c81f90076) (w 0x121c0e3c94d1445 0xb8c14284d5095a 0x13f42c0857f0f96 0x12a40bd854309f6))) (q (q (w 0x1c1c3df872b0766 0xd40fc803b0fa2 0x62c06e84590f12 0x1e2428c87070e56) (w 0xd422c81f90076 0x26a43e5442781ba 0x8fc4fa8799090e 0x1f3448989390fa2)) (q (w 0x10943328915133e 0x11543e087d107f6 0x7e401d87070ece 0x37401a87cf08b2) (w 0xc2c414442b884e 0x1aba185c82b105a 0x10940d0866507b2 0x1e6c2b5823b12f2)))) (q (q (q (w 0x1154215827304ea 0x11640fc803b084e 0x228a0d0c0dd0ece 0x62c395842584f6) (w 0xec0d085fb0e0e 0x37401a845903f2 0xaf425c87c88343 0x19cc0e981db056a)) (q (w 0x1b941d9818f00f2 0xd438387bd0f7e 0x20343248590884f 0x20740f8858e8857) (w 0x14c42154467903e 0x12e416a895711b2 0x119c19089a1056a 0x9340db80cf04d2))) (q (q (w 0x74c0ed892904a2 0x126c2308665122a 0xff413a889112f2 0x11540d08219084e) (w 0xec2d380dd0ece 0x120a06ec45903f2 0x3720d0c3fb13ee 0x2a1c3af40dd8266)) (q (w 0xc8635383028267 0xb4a213c27b0d5d 0x3544738a5711f6 0x28cc28a857285a7) (w 0x2032254c8e710d6 0xb4a180c1850602 0x14560c28a69030a 0x1ff228cc27b075d))))) (q (q (q (q (w 0x21ea0d0c7bd0342 0x14c63b383191252 0x9f44e48303125d 0x134e26983ce8bf7) (w 0x8c44ff84ef03e5 0x3b40058a27016a 0x8b401685a9049e 0x1d9c4508a5a83e7)) (q (w 0xb4e1fb82d28463 0x1d9c277c3b30a29 0xe04166451581ba 0x224c1a5830f10d6) (w 0x194c50488e7097e 0x289c05a83f4859b 0x93412781bd01da 0xecc0d08300816b))) (q (q (w 0x145406a81851142 0xdc407641a18ece 0x9341278541037a 0x145413f8158837b) (w 0x6840c280ef0ece 0x282413a897882b3 0x1d9c06e845909de 0x9dc0ac83b3030a)) (q (w 0x8a4490415982b2 0x3d431e41a194e6 0xc06175865d0666 0x206403f83430cd5) (w 0xc3e40f87bf0ff6 0xd2e12684b10a81 0x22da187c767061d 0xdc60b4816500fe)))) (q (q (q (w 0x5641878a870341 0x297a0d0c1f901ba 0x13be22c87fb1122 0x2d60de84ed0169) (w 0x2fc2c084d30afd 0x262423141bd86de 0xfd41f5810707ee 0x86437581bd0602)) (q (w 0x3bc3b380dd08b2 0x1fec1a1807f030a 0x2a1c05a84ef02b2 0x3bc0d081850ece) (w 0x2d606e81590b52 0xd0c05a866b1031 0x207c3df87fb00fe 0x19aa05ac1590ece))) (q (q (w 0xb0a0d0c075069e 0xfec30a88670cc6 0x203c40f87bf0ff6 0x12c44f7856c837b) (w 0x12b429f42c3849a 0x6140de43018afe 0x261a05ac0b502b2 0x6f62328461069e)) (q (w 0xdbe3e8811d1059 0x1b921f5c27b1499 0x9321fac6ed023a 0x2d2039c1ab00e6) (w 0x3bc06e81f903e6 0x7ce06e8a86816b 0x192a269c1f914e6 0x1ef440686cd116e)))))) (q (q (q (q (q (w 0x192a276ca130e2e 0xc3a277c40f021a 0x8ca187c15909a6 0x2d418780b7047e) (w 0xdc63b38370861f 0x1d9c3de879d0ff9 0x564500892089a7 0x10c3a0430f861e)) (q (w 0x1fd43cb884510ba 0xd0c36645158f9e 0x291229fc46108ca 0x80403f8a1f032a) (w 0x21522a0c767040e 0x1f3c42e86f90342 0x243c430873a8c2b 0x1f440f288568c6f))) (q (q (w 0xcfe0d5833e8cbb 0x1bac3fd8345110d 0x8640ac81850ece 0x75c31f4673861e) (w 0xc3c33981ab1446 0xc3e05a80ef08b2 0x1fec03f834310f5 0x9cc25783948ce7)) (q (w 0x33c33946cd8b52 0x19ce0c281590ece 0x93c0f08a5f1005 0x61418786730ece) (w 0xaa417183ac83c3 0x29cc112839509aa 0x22344e38860875b 0x864298479d8df2)))) (q (q (q (w 0x6b41c78867819e 0x14fe442853e90f3 0x25c403a82190f39 0x21f43588887019e) (w 0x21e41fe861310f7 0x2d418781e10ece 0x1b3421141e1830a 0x224406e842392e6)) (q (w 0xc3c05a80ef08b2 0xeb444846cd83c2 0x3bc22c81f90d9a 0x2d60f0830f016a) (w 0x78405a83fd1121 0x2d60778459061e 0x8120f0c27d0465 0xd0c232866f1216))) (q (q (w 0x20643fd81e500fe 0x2482187c1850f7e 0x8a412886cd83a6 0x19ce3398159049e) (w 0xea422c89271121 0x19ce05a80ef0ce6 0x160c2c084af0e8d 0x1d1e52f87fa895f)) (q (w 0x56406e8a87061d 0x12bc2d4430f8ece 0xcfc4f384af8752 0x2d406e830f0776) (w 0x297c2cf430f8ce6 0x1d1e3b387468777 0x25ac53980050465 0x16042b18a2303ae))))) (q (q (q (q (w 0xea41d581d78b06 0x61407781f90e8e 0xc3c33980b502b2 0x1d7205ac0b504ee) (w 0x1d9c52f4159950e 0x2ca0c2c0b50ea2 0x162428b430f8432 0x12fc449844110fa)) (q (w 0x2d418743ab8686 0x614155857d0dbe 0x2d451080b501de 0x2334254845c816b) (w 0x8a44bd4185914a 0x297c3a842ab94e6 0x9ec2b8445d8752 0x93c44e81b88953))) (q (q (w 0x10c230821d0cde 0x20f4254873d081e 0x1f2c42b87ed0f1e 0xfe01f857e8373) (w 0xc14141855b129a 0x12da28bc0dd12e6 0x9342bf8533005e 0x6fc54484d104a2)) (q (w 0x228a28bc5170afb 0xb0c10e85898622 0x6e42d4853f04f6 0x37454385170ece) (w 0x6fc43382508373 0x1eac4a441b98372 0x7943ca869b0d96 0x9ec25488a30f36)))) (q (q (q (w 0x145e0f285e88587 0xa0c39e872b129a 0x87418845e98ece 0x86412686f50dca) (w 0x61c2f482c3037e 0x37454381b90302 0x215427787408373 0x1d9c47284f08587)) (q (w 0x19ce08787c08bd3 0x288c45185170ae1 0x91c01f451784f6 0x37414186cb929a) (w 0x1d1e0dc833f0f12 0x6cc12780cf09d9 0x145c141894d047e 0x1d9c0dc833f03e6))) (q (q (w 0x141422d850889db 0x1a043a0873d0e7e 0x1d1c28b84ed0302 0xcfc3b3845903e6) (w 0x13f40d241b98372 0x9640d188b9043e 0x132426584070c1a 0x1ac435f869f0ae6)) (q (w 0x281c43e85e7030a 0x1c8438e871f0a8a 0x1c5438087090e0e 0x5bc4ac805e830b) (w 0x124c28e405f84f6 0x69627d82d88347 0x966351895f0df1 0x68640f81a10f7d))))))) (q (q (q (q (q (q (w 0x2a242c087890d9d 0x1baa203c1b90752 0x18541d888190342 0x15c450d88a28343) (w 0x1f3a22dc27b0432 0x1efa161c85d0586 0x2064398881f09de 0x68422d82c30762)) (q (w 0x101c0f981b90ece 0x1bac14786e88343 0x33c29881870df6 0x1d9c3c481d304a2) (w 0x6cc2a041b98632 0x242c1278251043a 0x1194298866f019e 0x24a40dc863903e7))) (q (q (w 0xa3e0ed87888373 0xea41aa897301fd 0x68426c81f90372 0x6e41d4858303b6) (w 0xa3c1ca40ff89b2 0x24b451141b984f6 0x3fc385828f92e6 0x29ca07fc1a103f2)) (q (w 0xc14161c283047e 0x7e44b980ff0432 0x12fc4cc40ff8342 0x1c6443e868f060b) (w 0x2d43b3871f0db6 0x1bac17c86e8880f 0x33c29881870df6 0x86c18c81d304a2)))) (q (q (q (w 0x18217cc76703f2 0xacc17f832709ce 0x53c0a682c905d2 0x27408286770192) (w 0x74c0ec8251049a 0x2340d688bb03b6 0xea42d4821b06b2 0x101c06e845905f2)) (q (w 0x3fc39681f90342 0x18e449481f28193 0xc120f9c0c9029f 0x294c37588170d32) (w 0x29cc10e85150762 0x18e40d0876703f2 0x32407f89330632 0x33410d40c983e6))) (q (q (w 0x7e40a781f384f6 0xec412c414f8192 0x7cc3b386390bd2 0x3244528917029e) (w 0x32607f876703f2 0x20ec0a7c4bf1135 0x167c11d83030686 0x7e413d821914e6)) (q (w 0x864221828284b3 0x1d9c0fc825905f3 0x3fe06480ff0342 0x9665398a3f1445) (w 0x864193ca73047e 0x3240d081f901fe 0x8742c484a88193 0x7e4539822901ff))))) (q (q (q (q (w 0x1b9418886f4880f 0x110c0c386f08887 0x33c10e88a5122e 0x101c0e98251049a) (w 0x86407f8a72880f 0x15c207fc1f904f6 0x29cc10e82290b12 0xc4442a445b83f2)) (q (w 0x3fc20344938f9e 0x3fe06481a10ece 0x1e143f180430e71 0xc0c451879b091e) (w 0x7e45398229043a 0x24cc0d080ff0c72 0x86422d404381fe 0x10e06481a10086))) (q (q (w 0x212a07fc4fd1375 0x2f6428884d017a 0x3243b380fd0a2d 0x24cc19340c98086) (w 0x32402181a103f2 0x1a6c1a789488087 0x2cc10c87950dbe 0xc43af876503ca)) (q (w 0x1f2064c0430e96 0x1d7c0648723081e 0x10c3b287670062 0xcfc02180b280fb) (w 0x26a4099407d80fa 0x1d943b3887d0d7e 0x37403e8723081e 0x222203ec0430eca)))) (q (q (q (w 0xd3c3a88319119e 0xc3c36f87530dc2 0x1f43ae874b0eca 0x76c15540c98086) (w 0x1afc2c785430afe 0x4ce391840f10fa 0x1a3c18282f90dbd 0x324099876310fa)) (q (w 0x1d743b2876703f2 0x1352099c04300fa 0xf2c23086390432 0x150c2c0857f0752) (w 0x103c282858f0ec6 0x198c35f80c90e46 0x1f4099876110fa 0x1d9c02186ff0eca))) (q (q (w 0x1f613f8043816a 0x1b5c00d84d10bf5 0x8240ae8a50816b 0x264410e81b303ca) (w 0x245c485824f04a2 0x8c445285a5019e 0x7e4543810b0ece 0x32606e807d0ece)) (q (w 0x86447b800712d5 0x282444383f71252 0x42e3b381f90762 0x9f4099c2190da5) (w 0x5760c089e10e72 0x94413e81d30641 0x1f411880cf049e 0x9f408541a18086)))))) (q (q (q (q (q (w 0x245c067869104a2 0x1f43b388a50462 0x57402180c90342 0x221a064c07d0086) (w 0x1d6c05a8343095e 0x32406e80430ece 0xb82085c0c90ea2 0x42c3b187510686)) (q (w 0xb32085c0c90ece 0x148405a876305ce 0x1d6c02185870ece 0x42c3ae87590e9a) (w 0x11740eb415d8192 0x75e13e82808343 0x68434783050ec5 0x42c0ae875d10fa))) (q (q (w 0x3240eb86df0c72 0x1d9c0fc804300fa 0x1f61fe83ac8087 0x9cc1a5800d0171) (w 0x8b412786a70b52 0x10a064c1b7037e 0xea454480dd0846 0x10c13a87670a7e)) (q (w 0x9d435189a88217 0x217442a887d0d7e 0x3243b38a870216 0x31a085c0dd0086) (w 0x10c085815d83f2 0x10c0fc807c8343 0x3c41a1880a83af 0x6840eb82098d46)))) (q (q (q (w 0x42c021876704ea 0x9cc1fe86d28217 0x1d020d0c27512e6 0x42c0c081a104ea) (w 0x12c42b6410b8086 0x8b40db85a904e6 0x9440df89208343 0x9cc29f83b10786)) (q (w 0x10c08582750ece 0x19c4207844483af 0x8c647186430cc2 0x57602181d702b9) (w 0x167c39c83431209 0x89413a879b0606 0x10c0eb81f914e6 0xec414d42818ece))) (q (q (w 0x15bc3b380cf10f6 0x75c0ae82810216 0xa0410c82810c26 0x198c1948a0e8217) (w 0x22fc102415d90fa 0xa0639c86d283af 0x1ac4443834f0f39 0x23b440f42ab90fa)) (q (w 0xaac1d886eb0e62 0x18e2155c56f08b2 0xb36021810b04ea 0x4ce39c82730265) (w 0xb340c082e184ea 0x10a085c0430216 0x10c0a3810b04ee 0x42e22c838c8087))))) (q (q (q (q (w 0x221c1f7840f0bd5 0x19ac38d41479412 0x15840c787070e42 0x11644488a8713f6) (w 0x49c0bb806d1252 0x6fc2be872d0db2 0x37402181f90436 0x1f3c27e89d4831f)) (q (w 0x1c1c3e886e50f96 0x86c2be818f006a 0x63e0fc80dd150e 0xb360fc857d0435) (w 0x11641668891028d 0x1082166c18f0936 0x1b943e5872b081e 0x126c16680350fa2))) (q (q (w 0x63e06e8a87031e 0x27ac0bb80570869 0xa8415386d9024e 0x156450683cf0196) (w 0x9ec489857f0b06 0x24a424e888680af 0x1efc4e587bc859b 0xb3401a86e50f92)) (q (w 0x49c0bb8059022a 0xf4439682e90db2 0x3741ac82c900ae 0x9340d681d9031e) (w 0x94431f80eb019e 0x86c0ed845903a6 0x3743b881f90086 0x14fa02bc1f9031e)))) (q (q (q (w 0xfca08ac0570936 0x21f41b986630766 0x1efa164c4390936 0x2742166c7070766) (w 0x15e02b81150592 0x10fc1668937115d 0x1c1c37287bf0f7a 0x15e0c78057006a)) (q (w 0x45644386510bd5 0x63e37e83b30e61 0x15c0f9c1f903e5 0xb3638583948593) (w 0xb3401a89630f9d 0x19a42e4851f097a 0x1f34207834f0092 0xd43e886e50e56))) (q (q (w 0xcc436e404983f2 0xba619886fa85cf 0x1baa173c2e70ca2 0x118c1a786db0766) (w 0x103c2c786c9119a 0x16042a18439031e 0xb3425e82e70752 0xb24024849b03f2)) (q (w 0x126c08a418f80ae 0x21741a7865285cf 0x224424d82e70df6 0xb240248459031e) (w 0xa4137404980ae 0x15e0ba8179024e 0x9ba093ca5505d1 0x15e489805701d6))))))))) (q (q (q (q (q (q (q (q (w 0x63e13d82190361 0xf3a164c8c500ae 0x15fc1808387099e 0x1ea173c22906aa) (w 0x25e4220407b8122 0x2244085849708b2 0x13f40bd410b88b2 0x1c1c3e8872b0f96)) (q (w 0x224403d810b006a 0x91c3cc8a8705ce 0x7e41418229129a 0x10c02482c908b2) (w 0x20434b407b81ba 0x9bc0e286d88217 0x23140c7826e82f7 0x224a0c7c37f0106))) (q (q (w 0x63c02442e78a8a 0x1e620c7c0dd0086 0x8fc4a68247007e 0x103c282403f8506) (w 0x238c330866d006a 0x1d02174c6430eda 0x62c3a1873f0a0a 0x25e444881851412)) (q (w 0x4243e0418588b2 0x1f343e787bf0e56 0x41c0c280350fa2 0xba4040810b02ee) (w 0xa0c11f87990942 0x63c01f89c30106 0x374021804900f6 0x74c3c4403f83f2)))) (q (q (q (w 0x40c0ea803c8093 0xf340248282807b 0x8a415082a5007a 0x93c128802904de) (w 0x5d40bc80551226 0xf34080403d81ca 0x8cc12082a1054a 0x154127802904de)) (q (w 0xdfc072817502f2 0x28c14140498372 0xf6072803d0092 0x270c12781990ed9) (w 0x5d40bc8055020e 0xfc072803d127a 0xfe02180dd08b2 0x16002896b04a5))) (q (q (w 0x1dfa024c0590115 0x33c321876910ea 0x1e4405407b81d2 0x10ec01d408b8df2) (w 0x40607285688077 0x9820c2c50d0a99 0xd4131418f806a 0x75601a86d08373)) (q (w 0x7da119c0351165 0x10ec1f341f79076 0x94e22588888483 0x42a130c44905e9) (w 0x113c38b410b88aa 0xa862d7899284c7 0x21fa152c5b106b5 0xd42e242e9887a))))) (q (q (q (q (w 0xc062d8830485eb 0x1702182c0350cd5 0x5fc4e0430f806a 0xca62da8330864f) (w 0x25721a5c5af0f19 0x113c4504359887a 0xdce01a847286b7 0x17e21c3c43d10e9)) (q (w 0x25cc496438d806a 0xf0e4b9852a8767 0x3d21e5c44f11d5 0xd450c40f58306) (w 0x68e2d581a2879b 0x2852060c1890181 0xd414943d1888e 0xf9e0d5840c8527))) (q (q (w 0xd2a1f7c5ad0a11 0x6041ac434b887a 0xd6e144835a86b3 0x164a06bc50701ad) (w 0xd1419943f3888e 0x103602c8786880f 0x4dc14084fd0541 0x672150c5710f36)) (q (w 0x21820cec0eb01d2 0x1642210c805134e 0x108e32b858f01fe 0xdd41c482ad0275) (w 0x93a09dc40d1366 0x2454211437584d6 0x224423081270cca 0x216a1c4c45912f2)))) (q (q (q (w 0x24542118467067a 0x198c332830b1202 0x3944488147037a 0x11644bc8175019e) (w 0xcf611887f6828f 0x24541c4817b0012 0x10c44881bd0cca 0x108c093400988b2)) (q (w 0x5ec014833c824f 0x6f43328915024e 0x3740bc845912f2 0xec446441278086) (w 0xea408180210cda 0x240728179024e 0x3740a381350262 0x4ea004c03f0086))) (q (q (w 0x40e09c817713ba 0x4d431680211309 0x394492817502f2 0x9d408180090936) (w 0x2601f804301ba 0x24093c9ed0599 0x224403d400983f2 0x5dc0ba808101ca)) (q (w 0x28ca09dc08308b2 0x190c27e854512de 0x19b433888c911c6 0x41c09a81311256) (w 0x19820a3c0830276 0x277404081010316 0x6f6041817702ea 0x190c118836502bd)))))) (q (q (q (q (q (w 0x4c4495866d1192 0x51c0de8107026a 0x116413a810312f2 0x340bd41038106) (w 0xff41d681b1028f 0x40c4b989c304e6 0x10c06e81f90012 0x164442d4009807e)) (q (w 0x119c18584fb070e 0x16448a815d05b2 0x118403d866503de 0x9c06780e51122) (w 0x11644bc817702ea 0x190c4b7811480b3 0x24ac33688c911c6 0x1ee0988135020e))) (q (q (w 0x224403d80eb06e9 0x2402c845912f2 0x40e01f804301ba 0x19b446483b100f5) (w 0x86a03dc131026a 0x40c03d8037806e 0x11640fc897900b2 0x2401f804301ba)) (q (w 0x6740cf827080b3 0x5d44ee8027081a 0x9e09c89a502ee 0x5d409a80370c59) (w 0xde24d80e5124a 0x7e401b812700b1 0x10c01f802704ea 0x25bc504403781ba)))) (q (q (q (w 0x19b446486430762 0x41c09a81311256 0x18ba02cc0830276 0x19541c7886b10c2) (w 0xd940c583e10202 0x198424083b10a8a 0x19b446488e30c86 0x41c09a81311256)) (q (w 0x11644bc8059037a 0x2a1c03e40598106 0x9d4013803700b2 0x10c06e81f90012) (w 0x27cc0394009807e 0x68413780a5026a 0x244c016822d0e5a 0x15bc06480c6805b))) (q (q (w 0x3740fc8009005a 0x9dc004c03f0086 0xde08b8578805b 0x33201fc2370dc9) (w 0x12fc19440598e16 0x1f243e786e500e7 0x1f3c18086e480f7 0x19a401a85c90f92)) (q (w 0x158203ec4611412 0x228a052c07b006a 0x152a064c3bb006a 0x4061d4889101ca) (w 0x5d412580b103c1 0x76424d890901ca 0x2c613f821903a6 0x34003834f0029))))) (q (q (q (q (w 0x32200ac8f70022 0x10c080802d019a 0x9f40fc845901ba 0x22b410340c98012) (w 0x19e4485806d043a 0x39408385a502f2 0x228c27081bd006a 0x9f406480b10436)) (q (w 0x10c06e81f904fe 0x51a058c009005a 0x964064c1b113b2 0x25cc13e8a2303a6) (w 0x10c0fc802d0162 0x2464221402d8012 0x1ef403c84068163 0x8cc40c41038dca))) (q (q (w 0x74c08980b0822b 0x21f41fb8663002a 0xd413e807d110e 0x56004827700f6) (w 0x30c1b185510709 0x17b42dd85bd0812 0x10a42f985f70e56 0xbcc10187c10326)) (q (w 0x136c03c82eb05de 0x132426584ff0a02 0x1ef408180f70662 0x1b943e787cb007e) (w 0x1efc3dc876b0f8a 0x19bc4858667006a 0x24a42328663126a 0x542508929110e)))) (q (q (q (w 0x56021800904ee 0xfe201fc1f90a25 0x9fc10d849b03a6 0x1164080801500f7) (w 0x7e406e80430012 0xfdc47b80c8802b 0x16a401f859f0882 0x8ec1d888a3006a)) (q (w 0x9dc00a821911b6 0x2413e80dd0086 0x9dc03d80a4802b 0x2400a8101150e) (w 0x7e422c80dd0086 0x23dc006862e80f7 0x110444a83f7097e 0x167c01a834310fa))) (q (q (w 0x86411d88a3000a 0x9dc080807b0106 0x11640fc8015150e 0x2413e80dd0086) (w 0x144b980b4800b 0x1cf2002c009005a 0x561888679022e 0x20ca016c5cd031d)) (q (w 0x153c2c6404389fa 0x21ac48a84110ae6 0x239c2f3850504aa 0x1ee2a28035140e) (w 0x172403ec89f0ffd 0x20dc43485730d72 0x1c4266826c814b 0x13f42a286ef0ffe))))))) (q (q (q (q (q (q (w 0x1bbc0528a871066 0x29641b88390a8a 0x147c058c89704a5 0x191439040b580f2) (w 0x232c4e3854500ea 0x1a2c3b240c38ece 0x1d432240c98ebe 0x3de37a871b01bb)) (q (w 0x32407b868b034d 0x169435f889d0186 0x1c62064c76710fa 0x56454386f301ba) (w 0x3243b380c31126 0x1bdc06e871c8187 0x30e3b380c30ec2 0x95412b80630125))) (q (q (w 0x174407980d301a2 0x1d443e829b140e 0x1cc43a9881b0dd6 0x207c3bc88130fae) (w 0x18e3b380c30e1e 0x1be438f80dd1039 0x18c049c7670ec6 0x87413884ea80c7)) (q (w 0x14b40ef8107021a 0x1a841cd82050f52 0x239c4b88601113a 0x151403a89d70b4a) (w 0x1bfc38e87210db6 0x30e3b383b70dfa 0x34c1a480c509e1 0x169414d80f5113a)))) (q (q (q (w 0x1bac1dc83bd00ea 0x204c3eb87310ea6 0x18c061870f0ef2 0x1c42031c7670126) (w 0x8ac3ae40c3931a 0x3261db8720818b 0x227a068c41d0045 0x2a1c41840b18162)) (q (w 0x7ec25340d39066 0x1ffa06ec47f09be 0xd454388d300f2 0x28c2079c6ef0f86) (w 0x286c3a540f581aa 0x21f207bc7670ebe 0x1a3c432868301ba 0x1ffa06ec4fd054a))) (q (q (w 0x20841b28727057a 0x9c08088351022 0xf44484101906e 0x4043e180351126) (w 0x20dc41a88390a8a 0x29600280a4807b 0x292080c9c302f5 0x4d408040a59122)) (q (w 0x1f8405280e502ea 0x7e401e8831106a 0xcfc10d40a5800a 0x7e401e88310207) (w 0x1e0a01ec005014a 0x20c0bb89dd0102 0xdfc46287828103 0x20841b2805d0e6a))))) (q (q (q (q (w 0x20c04089970d0e 0x20d441c8545007a 0xf600288371022 0x5dc289804905b1) (w 0x944134826b01d6 0x209a024c5a9049a 0x37448a873d12ee 0x151443084bf0d66)) (q (w 0x142c0fc804880bb 0x7e410d81d313a6 0x3ac1634049807a 0x76c4c1838f096e) (w 0x86c13a81ad037e 0x206543848d004e 0x29623c85f507a5 0x7e408f80810091))) (q (q (w 0xd5c0524049807a 0xae43e0408193a6 0x267c01a86bf0e0e 0xd403440dd8a0a) (w 0x1c843e8882d094a 0x86a06ec0dd00d3 0x7e4024805980b2 0x44e14384448093)) (q (w 0x1efa093c617140d 0x141401a803909d6 0x13ac06186fc8073 0x1412061c545076e) (w 0xd435e4131880a 0x1cc401a81308273 0x20743df880f11fa 0x41c0844131903e)))) (q (q (q (w 0x101404d850502ee 0x8ec1d78921014a 0x260c09986af0f36 0x9c10c827504e6) (w 0x2302099c03d0092 0x266072894b0132 0x7e44b5894d04b1 0x26409982190106)) (q (w 0x40209dc03d0092 0x51e14181b1118a 0x5663e084050e55 0xfbc2e487ed0345) (w 0xdcc0ca80350dc2 0x21520aec0dd02b2 0x5760ae82130546 0x5743e8865d06e5))) (q (q (w 0x172414881a282bb 0xdcc4eb8529032a 0x151406e8159006a 0xd9409c84e881bb) (w 0x4e641582130f9e 0x217206ec0dd0e82 0x12cc23e80dd00d2 0x1a6098815d0a1a)) (q (w 0x216c37085c90345 0x1fc43c988590f9a 0x3c159837700d2 0x5dc16381070286) (w 0x29406783390136 0x8fc4c1824f09ae 0x51c0d7823504f6 0x864041813b1386)))))) (q (q (q (q (q (w 0x12404c813313a6 0x9ec0a34069807a 0x1ec44986610c5e 0x6441458545006a) (w 0x19b4471876d0abe 0x277c32188c90e06 0x86404180690216 0xf402480990266)) (q (w 0x1d0409c885c807b 0x1a607589cc8093 0x229201cc1270071 0x224438980d505ca) (w 0x2663b388110eae 0x1c7c3b181830125 0x92441640938df2 0x354252409b8eca))) (q (q (w 0x1bb40c18710814b 0x1a2439f40dd8eaa 0x3ae38e881b0ec2 0x1c8c37e81830db9) (w 0x3740758505080a 0x245c04d809300c6 0xa02093c767114a 0xebc2b589210d12)) (q (w 0x9cc093821912f6 0x1d9c452891704ea 0x25e42824133807a 0x4e641b88351072) (w 0xcd405e82b5096d 0xb64246864900ba 0x163418c820503be 0x275c46786010a8a)))) (q (q (q (w 0x1d9c43e86bf0752 0x1761e0867b0672 0x4ee03a817f0c41 0x1d9437d882d0e86) (w 0x13ec02e41438ece 0x15141fb858d08ee 0x50c43e86bf0a0a 0x1763b388a5122e)) (q (w 0x1bdc414813b0e7d 0x1d8a09dc7670ec2 0x20743a0882b129e 0x74c0a1813b00ba) (w 0x86c0d6855503b6 0x229448b85e71276 0x4cc13a81f90272 0x176002803d0ece))) (q (q (w 0x1abc3cd894f1241 0x864170825d075e 0x1d9c2f3893b00ba 0x68a02ec03d04e6) (w 0x7cc09341338672 0x1cba093c03d00ba 0x7c1678725137e 0x101433c83e5014e)) (q (w 0x197c1b289af06d6 0x1df4264877a803f 0xf4c1bb801f0fb6 0x5642c681cf08ea) (w 0x15141ce857307ee 0x8d406180390a0a 0x1ac414189830136 0x239c47d887d0d7e))))) (q (q (q (q (w 0x229448b85e71276 0x1464052856a803f 0x23ec00f827b0166 0x9ec11d401f91ce) (w 0x4c400f80490137 0x109c075401f8ece 0x49c10c801f1052 0x1743b388a5122e)) (q (w 0x7e002803d0132 0x187410f81c90769 0x9ec2c683ff0cf2 0x1f0c2a28505023a) (w 0x20e43ab88210272 0x20dc3c08811106a 0x21f435f86b10fbe 0x2960fc80588133))) (q (q (w 0x281430540a780ba 0x14141fb840508ea 0x5241fb84e88187 0x30c3fc87d10e86) (w 0xfdc0a440c386ca 0x30c41687dd0a0a 0x11da061c283035e 0x1e143f1821f0266)) (q (w 0x10b433c83f707fe 0x1e6c0d8811d0a0a 0x9ec05985191146 0x24ec43e868f0186) (w 0x122059c7670bce 0x2cc42387f7085a 0x26405382190262 0xf43b3805d003e)))) (q (q (q (w 0x227c40440a7800a 0x2ce08186f70112 0x187c14f834105ed 0x140c0d182230c12) (w 0x16441f1835f015a 0x1cfc1fb8235139e 0x86421681490d5e 0x19e40f281e30166)) (q (w 0x216c414811d06e6 0x206c42c87610f9a 0x210c3f987931082 0x7e404c80a70fe2) (w 0x1a3c00f805d000a 0x179c49d887d0d7e 0x1f200fc03d0ece 0x20cc3778a8710d2))) (q (q (w 0x163430e84fd0432 0x21f434786bf04e6 0x20dc41a88390a8a 0x17601e8767000a) (w 0x1d0a03eca350dfd 0x20204cc76502fa 0x26428283f70c22 0x24c13a806300fa)) (q (w 0x1f602e803d0ece 0x5f428283b705a5 0x15ac4bd879b1242 0x86413a82730502) (w 0x29e139823a8127 0x1d9c03e82190126 0x4ba03ec01f007a 0x18c0ee841f06ba)))))))) (q (q (q (q (q (q (w 0x1d9c37b818300ea 0x1d8442c881b0e3a 0x86413986ae80c7 0x7c01e807d00c6) (w 0x14143fb406380ba 0x178c1fb85cf0ff2 0x6b42aa83c70782 0x224c543883a80fb)) (q (w 0x52427e83a9107e 0x1afc1fb858d08ea 0x4dc0d8887d0a0a 0x1f410d823b0f36) (w 0x173c2f1409384e6 0x15541e383c10167 0x24c42187f30d5e 0x7e402e806304e6))) (q (q (w 0x17600f803d0ece 0x20c419f827b0c39 0x151403d88930e6a 0x20e43e188910e26) (w 0x143ef88370f02 0x17405240638ece 0x132414584148127 0x1c0068011028a)) (q (w 0x1d341da40a58506 0x1052061c7530e8a 0x354091837102fa 0x1c24380854e81d7) (w 0xc4c24a84c901d6 0x1de43eb81a281d7 0x8d413d80c301d6 0xac41bb81cf014a)))) (q (q (q (w 0xce41d483d30ae6 0xc4c23b84750c22 0x14142c683f7092a 0x1ac434785450072) (w 0x239c47d887d0d7e 0xe63b388a5122e 0x9ec3a180991461 0x1c843e8879b01aa)) (q (w 0x245c01c8765103e 0xf5c0028767114a 0xf402e8063003e 0x28c201cc0930432) (w 0x26c3a0406382fa 0x1f3c3b180d500c6 0x86401c881d0e3e 0x17445289170126))) (q (q (w 0x1aba01cc03d0ece 0x2254044827b067e 0x1cfc20f84770672 0x1f341db80d500c6) (w 0x1c7440d88590ec2 0x7c0028039106a 0x174452891710fa 0x234a01cc03d0ece)) (q (w 0x7e4377810300ea 0x72c371820680c7 0x10441da854f0aea 0x187411a827b0e6a) (w 0x267c2c680630432 0x204441c87570a8a 0x1ac400287df0f02 0x275c300887d0d7e))))) (q (q (q (q (w 0x1f410d40638ece 0x20ec286805e80fb 0x13f4430842d0ae2 0xfb202fc2830362) (w 0x52433d82990026 0xf0402f81af04f6 0xfdc23b84750752 0x1ac42a2899f0b1a)) (q (w 0x28a423c40138d7e 0x52420c841b06a6 0x4c42487f900bf 0x7e4031807d0432) (w 0x1d9c02e887d003e 0x1f2009c039007a 0x20dc42387f700be 0x1d9c00281f90026))) (q (q (w 0x4e01c801f007a 0x20d43f9805f0125 0x1401c80131086 0xc842eb4013803e) (w 0x15bc13983fd0362 0x76c1ca401f92e6 0x441f540398356 0xf61418a23000e)) (q (w 0xf411f86cb14e5 0x7e401c8973003e 0x33430e40138026 0xce4129403d800a) (w 0x166c133851c80bb 0x245c187405f89f6 0x9dc0664063914a 0x11d203ec01304fa)))) (q (q (q (w 0x24e20e808990e6 0xd9427483f70111 0x24ec02f8093075e 0xd443e85e70d1e) (w 0x10c445186af0502 0x9dc13f803d00fa 0x288a01ec01304fa 0xf44b9827704be)) (q (w 0xa92009c01304fa 0xd1c129403d89fa 0x213c045880b00bf 0xc1203ec81d0df2) (w 0x6840634089868e 0x20cc18887c28117 0x1f2c1f887bc8127 0x1fb420040998fa2))) (q (q (w 0xc4443e88570f1e 0x18441fb8099006a 0x124c0e480810596 0x87404982190886) (w 0x4c04581d3049a 0x2aa04cc00503f2 0xe8c4d4837b07b6 0xbf2052c7bf0f96)) (q (w 0xe8c4138a2906ba 0x45408e87ef0ce2 0x13408380a50622 0x245c102816b0cba) (w 0x1d435f88fb0c02 0x21f447389d7114a 0x22ec1d4876701ee 0x24c04c8555023e)))))) (q (q (q (q (w 0x87411780cf0886 0xa0c1268251028a 0x6ac0d6821903a6 0x4c0458521000a) (w 0x2442d4404d83f2 0x91c4a68a730123 0x4c04588a30452 0x2444a6409983f2)) (q (w 0x7942b88229048e 0xd42d2845b0f2a 0x7e4045804d0132 0xd1c058404d8026) (w 0x1ef425f809180f2 0x1efc3e786e50f92 0x29609187d68133 0xb2c30883f70479))) (q (q (w 0xbfc03580608157 0x22ec514808d033e 0x1860d68555023e 0x18404080ab00f9) (w 0x1e540ca81df014a 0x233c08386bf11f6 0x19e443e88e70b4a 0x72454381f90dc2)) (q (w 0x4c117821d0432 0x2444064061806a 0x207c37d8a5510a2 0x6ac141872d00c2) (w 0x33c126800501e6 0x86404c81d304a2 0x4c045804d150e 0x55c1d3406183f2)))) (q (q (q (w 0x1fc4be835d11f6 0x259c15e867911ce 0x167c3b3875b1076 0x222c16488a30606) (w 0x29cc17c821d0452 0x13454380610436 0x13600981f90116 0x1c6a030c1170c95)) (q (w 0x276a035c819076e 0x2541ef803300ce 0x1042e9893b012e 0xccc080863d0c6a) (w 0x1f041ad82ef0e96 0xb2c30883f7083a 0x1efc38380810312 0x1f2c3b587bb0f8a))) (q (q (w 0xce37287bd00f2 0x259429b899d0f81 0x3dc21784b7064e 0x28a41e382950ece) (w 0x155445d811f0782 0x1cac3de83470066 0x7e43dd87cb0dca 0x33c0ed827f0432)) (w 0x9dc049803f04a2 0x74c126821d000a 0x4c02685a9035a 0x67)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(2,70375254507567),(3,125356406538375),(4,1134977481351872559),(6,125356406538379),(8,125356406538387),(9,1089993164205047855),(10,579403091215312810456960614447),(12,95663820357678),(13,139104933011686),(14,138553498910766),(15,16913473723),(17,1099011914909565140),(18,10470236295),(19,1089993170312716447),(20,1171591),(21,14564253839),(22,238048227246106),(23,14564253847),(24,1094503917570736158),(25,614088989837111619595805343791),(26,516155),(27,316941969865886788397945847837),(28,138555177189545),(29,123160269013145),(30,1657393390470127719),(33,1053965466496508000),(34,1013430877135913114),(35,8412526041213269426239),(36,41875712444604633545733619157891268695),(38,9298276027911583285295),(43,8966117525603417825418),(44,133053390635152),(45,10603716638),(46,12323366350190788861966),(47,12322888959833657188366),(48,37782879880570133010571293),(49,4421951569577415685875874931138574),(50,8227959494341302665245),(52,15100797063),(53,1053925883809448025),(56,123154966773841),(57,36573806509522563509780497),(61,174245343505410949267653364921998176919577),(64,9150598492535309664400),(65,122056462180487),(66,309521584070549423607439925273),(67,13577817070220769820765),(68,37782879822005744863158286),(69,9298276039462764372142),(71,8781713157805590659276),(73,579423645094221696841697083439),(76,74961887156129619344048175),(77,136350717419640),(78,121510531637384),(80,98967724818478),(81,99516071198864),(82,188022797131798),(83,136351992578168),(87,549711876184923292575420579980),(89,4908907692751887070099836564472002),(90,316944085928788467070234124305),(92,116009685147786),(93,138555109933185),(94,940910601112802831001996697702),(95,134704335896755),(96,386577386038278509654456906192164514570246),(98,1035914781552861214),(100,9297843628470816153687),(104,76473561196232234927628500),(105,1008928369436049504),(107,76473229078273864857370779),(110,8043492068451037167649),(111,716158662683549838),(120,38689205319407381120532512),(122,708130115437997659825648148505),(124,16040878255),(125,16645005533),(126,16241868969),(127,8929278042715825545325),(128,1040453572733689994),(132,309521584070549423609587408922),(133,120407194738827),(137,4612231017211399733328),(140,136128068440738034159215693611858126782470),(143,1013405584341541008),(144,62871522033747764010164363),(148,1135043461781430389),(149,1612355193965133894),(150,3383643),(155,9298276038910189830261),(156,5111781311527983705351631355494462),(157,708174850526816272957429399599),(159,1294431),(160,68916815340722097963122844),(161,708177872841365309530366246959),(167,4722911475055714762814),(168,202324166312044),(172,8043618171438351753274),(173,38689094629935189986885658),(176,8458366497383761163935109322858522),(182,1058469622188753101),(183,15235186856),(184,1094498968896159890),(185,23879015334752606377689105),(189,1040438177221984394),(194,1094503917571096746),(199,172627285393434),(200,80273610948643),(203,1458345),(204,806214708352213018),(205,873790146729820294),(210,1090000315997306989),(212,7158151948349799022735),(216,13087703208),(219,16308986022),(220,172627285327898),(227,16241868966),(230,8781713157803979694219),(232,1071982067720773774),(234,1414180314733232157),(235,232751467470038630140557344782),(243,109960827576454),(248,1135040155125456982),(250,1026919682362630278),(251,126455918223462),(255,15503605935),(260,5111781285532536367389752655593504),(264,37783396492987540211163186),(272,103366958029716727928578070),(281,1360145915297783822),(284,4427745561524495081490),(285,136351522816120),(288,1302623),(297,12322888959833724805134),(300,8929260061856380600488),(302,102814941585438),(303,15302295719),(304,12765628834200420605963),(305,2914797253721464234006),(306,1071983720075149446),(311,106662426919046),(320,98967322066972),(322,8707921672963121168558),(325,80273610948675),(326,8966158076141804273692),(327,9298280542513172791476),(329,1414189110826254383),(331,8670956114573656211590),(334,75264598438093461590319316),(336,7707939646129764686938469028823137),(338,202318260568167),(341,343044839668518954534430598206839629266976),(353,9298194943330168930460),(354,316947410622438425180156444710),(355,13423403142),(362,16242229475),(365,9150657044280012767398),(366,16711819465),(371,37783396492993587726450750),(372,12987070831177366765585),(374,125356876390545),(376,13087703215),(378,481917598875992078),(381,16308936854),(385,125356406628520),(388,316941969976580760890507526170),(390,12550750355),(392,4722848419710780194863),(394,16644907208),(395,16308985879),(396,86871082655759),(397,316941063023831003756406980633),(400,98968060362872),(402,1094500068407804072),(407,1666466560019677234),(413,981870485908709403),(415,133056410632361),(421,563013731606028350),(425,8412728724089973784721),(426,136905506881717),(428,316941969865886777400950497302),(429,4722722293080878473238),(438,1004388484850630684),(439,9298140900131283918875),(441,576512433309696026),(447,122056462278803),(449,75264044999740253590274205),(453,133605831123122),(454,63145348290971402350547985950191345693),(456,98967321968656),(457,1135041812513890484),(459,1139534415682822352),(460,1139544861915709645),(469,2596457950851041668856536455831614),(471,119858848399450),(473,9298280542513172742311),(481,9298280542513172734119),(485,38688541092472550863355921),(486,67705159123721245870743599),(488,12765628834750780792858),(490,1896081971361931352),(492,1878069772211347548),(499,1139547610426065065),(501,8412471994168711987334),(503,563008783602286654),(505,316940156034318402448647249937),(506,8043618164834973212688),(517,711616025426518031),(523,8966176092743833821318),(528,113648325292785853818142798),(530,102265856958522),(533,14020660531776807731278),(536,16979918934),(539,316941062101480289272047312918),(544,436899747296043070),(550,38688836240377730216181785),(559,684626314707779617),(563,114857251139428678296633430),(577,10551947470165694996502),(578,1013397337668722827),(580,16712007861),(581,109962371203209),(584,15705358563),(589,702645114417979425),(594,103367622207080622914215958),(602,16308985895),(608,1094501713648107550),(609,67101249760372774210158678),(610,138554908754132),(611,316941063171404971189557518358),(617,5801308944722386598826347350843424),(618,128108541313192),(619,136355079848104),(622,95668853391376),(625,36574286151890077655482393),(626,38689574245281106435366974),(628,104575551798932480008347677),(629,9150422813659485626426),(642,4612231017210527318078),(645,16913375436),(650,5111781294600513032167596247744543),(657,4929066279031579845472555744346138),(660,38689906390261073732845630),(668,856689267271199337875698573341),(670,2596457950851484390714305753579552),(676,4564091843982465051733971778125886),(681,13356005718149585920047),(682,1013431976445943961),(683,38690238436167346920636466),(686,941344690761965702),(690,8301953677456122576942),(691,8412728729037172129949),(693,98967322034200),(694,9298276039463032750258),(696,128654941421674),(699,11745435798),(706,16711950489),(709,12802616916633994494044),(714,15302639791),(716,125356406562984),(719,12080971854),(721,102266259095598),(722,237503102304318),(731,14351864145614343323654),(732,981870484633411611),(735,1013397337601597575),(737,125357346160808),(739,119861331779730),(740,3481969),(741,1292567181070221326),(742,3547451),(746,8670974137219241279626),(748,711652313672720417),(749,3514653),(750,3547421),(751,3121439),(755,228707009282110),(759,15302295720),(760,999886538786676883),(768,3481903),(770,38689463510757523381862414),(771,262466865186225991416331452422),(775,123709017530457),(776,123709958095049),(780,80273610948709),(781,16711581864),(782,123157383282784),(784,86441553689108172293513230),(785,15906717905),(786,316950433269001833483577524256),(787,13208332681419566997542),(788,15503532182),(789,68917073707745065244672168),(792,1013427025824710702),(793,3514715),(795,931007080798501733721893961756),(796,711654512695975969),(797,3514703),(800,9150674997646566547539),(804,128651249950798),(806,1360178900847943694),(808,316950432568012044583183843357),(812,9187577552375861838018),(814,9298212957725321977899),(815,711654509138894875),(822,1116972981198831736),(824,1053922586415644778),(825,8043618117555973234715),(826,1089973376486072489),(827,873796744135131270),(828,576512433309761562),(830,15503581334),(831,47523673768733227796357148460097732639),(834,3416427),(836,86441553801714655652192281),(838,136355885244595),(841,837756402310529047),(842,233654811689040),(843,999919524470964363),(846,1008885483583037465),(847,3416435),(848,3449203),(851,1876088),(853,126455918166118),(854,123710024040511),(855,133052987932786),(858,2028448957264014187361744988487686),(859,1414189110826229786),(861,3209999204295301636121),(864,4722789855322632962086),(865,76473561164708137047490754),(867,232756908816962648371078971406),(870,12080963670),(874,11142189238979146334225),(875,139104933011688),(876,106663769268362),(880,233104854466619),(883,2596373760651725951946609912168479),(901,12148129936),(935,123155503849561),(947,10603716655),(948,87421308977238),(950,837749804301860922),(951,1661898639633449068),(953,202326045360208),(955,981870486445580315),(961,1008886590141939808),(968,136905507012789),(970,238048227221546),(973,138550546071676),(975,711616023278788623),(1010,104576695564619044209549341),(1071,999886538987913355),(1072,1693419988130259032),(1073,11142112669538808225809),(1074,3383655),(1076,1117019166458323040),(1077,3449209),(1078,3088753),(1079,8781708649257690808459),(1080,1094503917638443206),(1083,95668115324974),(1086,227057741840446),(1088,128108541313191),(1093,10537279574),(1095,3481959),(1096,136354475475033),(1097,4464634540025644253246),(1098,1855549573910167632),(1100,12765561280205473407007),(1101,576517933216956478),(1102,3547423),(1103,1657395038596489233),(1105,102266662355002),(1106,235304079048766),(1108,106664574525578),(1109,1458199),(1114,91280762353413126405472270),(1115,837756402579128347),(1117,11342651527),(1118,1135028616763613340),(1121,8412728728488691384474),(1123,122056462254233),(1124,80273610948694),(1126,3514721),(1127,3481935),(1128,871548477895258300936769241117),(1130,136905574064281),(1131,86745150360733360006496288),(1132,1135037963753504938),(1133,16979730518),(1134,3416379),(1135,2580767),(1136,3121499),(1139,230906032537662),(1140,9335079445721964413122),(1143,837735507831504920),(1144,11745337430),(1145,14020102025498287890461),(1146,122060556427459),(1147,16980418780),(1148,76472860111866094232944834),(1149,3449175),(1150,11275575382),(1151,209465555796030),(1152,3383639),(1153,125356406595719),(1155,3514711),(1156,87421443276936),(1157,3547439),(1158,2810191),(1160,8412589094907325833362),(1162,3416445),(1163,3514655),(1165,15504015535),(1166,5771837486),(1167,138550545711150),(1168,12080971862),(1169,14315123807345938333762),(1171,139104933011672),(1172,9664471121),(1181,3416411),(1183,2744607),(1184,198094285153421644000561152017),(1185,14295900304),(1186,1117015863494451230),(1187,16644833409),(1189,123705729687688),(1190,1482918),(1192,127558852591791),(1193,102266259619903),(1194,127005338452110),(1197,1612355193964904486),(1201,37783396492990287110709265),(1202,8818570611658029957323),(1204,28411490926041094410125326),(1206,8486340030308973068315),(1208,38689094494794762149871630),(1209,2040037),(1212,1135030266030686301),(1213,98967322083358),(1217,9298172445126194438300),(1221,13651153631026661179442),(1223,9298276039463033012434),(1226,1071985919097937963),(1229,4612167960768430080062),(1230,626466576841461225469628711106),(1231,1711436585998639196),(1233,11678171280),(1235,1135040155125456974),(1236,208915598762076),(1237,15503966383),(1238,1228851),(1239,12618090910408166268950),(1240,3449191),(1242,9187505493132019597506),(1243,1058473471284658342),(1244,1013432525933666450),(1246,16711876777),(1249,14899470483),(1250,62871522033746114272919691),(1251,9298248963432396005392),(1252,16980402344),(1255,12765709898993713274909),(1257,1117016417545855128),(1259,233105055793214),(1260,125355601158291),(1261,2028466291749516060052333485178886),(1263,122060488827027),(1265,316941969902793790644325449754),(1266,623996742166823858302160109778),(1269,8191345248066774139019),(1272,136905574105255),(1274,16309305525),(1278,86441406115155582617075737),(1279,133605831098555),(1280,1482902),(1281,2842911),(1282,1013431976714674321),(1284,38689205319407381657403424),(1285,7627107077052457967525339046019156),(1288,1071983718934585510),(1291,134156727763131),(1294,16443154598),(1297,133053390684326),(1298,15772401839),(1299,1728659),(1300,8412728726838417309849),(1301,86441110967250403264249873),(1303,708130114515660456140170567702),(1307,8781708650907428405452),(1309,130857656164570),(1312,134156727894203),(1313,1135033558256771143),(1315,581899224122194933014083125404),(1316,136905573654695),(1317,8264843959342521901073),(1319,136905573654678),(1323,38689094494794762149904406),(1328,1458311),(1330,13356023943),(1333,126455515504774),(1337,126455783997608),(1346,1071985919098437707),(1347,15772475614),(1349,136905506963637),(1353,8781695141208057774274),(1355,1711502557166149740),(1361,134156727763125),(1362,136905506832565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1313118 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x561888015104d 0x250c361853511f1 0x11dc23a86110c46 0xc443f78015083a) (w 0x9fc10c81ad0066 0x74c126821d0126 0x1402682770026 0x3ec46183ae802b)) (q (w 0x14ec0838117093e 0xc440f2821d06e6 0x18740d885710502 0x9dc13f89c91146) (w 0x13413e8005002a 0x2d437740158026 0x34c43487ff00e2 0x45c41240339022))) (q (q (w 0x17423c403f8e76 0xe9425583a903fa 0x1ddc19d803f057a 0x23ec4d888cf0f2a) (w 0x239c4eb85a50cf2 0x3ec011847d006a 0x2041548611083a 0x88401f405d8132)) (q (w 0x19e447d87770676 0x35a01fc03511ce 0x23d44ce83570a6e 0x107414b804508ee) (w 0x22ec1d483c7007e 0x33c019805d0aaa 0x934128821d045e 0x86413f81d30132)))) (q (q (q (w 0x9dc26c8005035a 0x1340098015150e 0xac406888f68067 0x259427b403f893e) (w 0xe2c29d859701f6 0x187401f85990606 0x1400a80331392 0x13413e80130b52)) (q (w 0xa9443688608027 0x1e9c0878108802b 0xce3d987b70e52 0x5627e85450029) (w 0x1160e1851105b5 0x1f2437280730f85 0xb9c418404d806a 0x1f0a02ec839106a))) (q (q (w 0x134039c7bf0762 0xf40fb407d806a 0x205c1db8718807b 0x1f241db8014811b) (w 0x1c1c3df87d10f9a 0x4344fe40158f96 0x13f40f887650e42 0x24601a82a51126)) (q (w 0x224c04880ff10ad 0xd431b80bd054a 0x13f4064881e8123 0x244035808d054a) (w 0x1a3c35886bf122e 0x5401a887d114a 0x1ae01a8436802b 0x24041d282bd0f79))))) (q (q (q (q (w 0xedc2a288610d62 0x1f443e687c90d26 0x2463e787070f7e 0x1a3c358889f0841) (w 0x12fc449887d138e 0x1bcc1e588048127 0xd4049896d0eba 0x1c744cf8720812b)) (q (w 0x25c1db8466812f 0x147c19c847107ee 0x12fc43e868f0d7e 0x23404bc3a9006a) (w 0xc6a04ac091012a 0x1c7c3b18741021a 0x258c3954099903a 0x1f443e687c30dca))) (q (q (w 0x7ac46c40ab806a 0xd410440b18a1e 0x218435540b58f9e 0xedc2c686c510d6) (w 0x4dc3cd856b09fa 0x2f613985711242 0x1ac3e74015802a 0x1c7c3b180d5014e)) (q (w 0x5600a881d0e82 0x1ae13980b10141 0x24401a80950131 0x5616a801500d6) (w 0x1ae2d182730141 0x85405880bd014d 0x1b141d883d48123 0xa8411d813703ee)))) (q (q (q (w 0x9cc058891d0c3a 0x96c00e82d5042a 0x4c00e89ab04ea 0x17424d82aa812b) (w 0x126c05a405d8156 0x224410b805d106e 0x11424c891a80bb 0x245c5174099842a)) (q (w 0x22943ab87350f86 0x1d5a03ec07d0556 0x28631c86ef1496 0x2d441b407d80fa) (w 0x33c07280a100fa 0x26402e82830146 0xec4449405d842e 0x8ec09b81f7006a))) (q (q (w 0x23c413d88a30c3a 0x25402e82150132 0x1aca02ec013003a 0x184443083f707b2) (w 0x1c142b28545076e 0x1ed43db87a50f5e 0x1744e980130f66 0x11a03ec2d50122)) (q (w 0x44c3d1834709ba 0x184401383f704e6 0x1ed43db85651306 0x1ec43d980190f5a) (w 0x274c03e8a871356 0xca013c05d0026 0x47c1e387490166 0x18c403582190aaa)))))) (q (q (q (q (q (w 0x643d087ad0f6a 0xa92019c05d0026 0x2c42b884fd0ede 0x9cc10a82d503ee) (w 0x85405381371356 0x9cc48e891f0066 0x9d412d8013004e 0x1724043899e804f)) (q (w 0x218435986b9122a 0x1f242758545097e 0xd43df87d10f9a 0xcc10b80928067) (w 0x17400985a30132 0x1ec3e44047804e 0x214442687190e76 0x264023878b0fd2))) (q (q (w 0x11e01380130b46 0xfdc04b84eb08cd 0x23447f83a908ea 0x26402e8033008e) (w 0xce00980270b46 0x1a433681a90d2d 0x624024801513be 0x1fdc3a0871f0df2)) (q (w 0xa0c0198859103a 0x26410b821500ba 0x5600980270b46 0x8ec09b803509c5) (w 0x23f445181f70ad6 0x26410a801504f6 0x5600980270b46 0xb0415d84130d69)))) (q (q (q (w 0xe944cf836106d2 0x1acc48089150746 0x151402088610d62 0x1ee43b5872b0eda) (w 0x1efc3e887cd0f8a 0x1060bf8a568067 0xce01980350125 0x11e23c855d0209)) (q (w 0x1d744b680350081 0xcc39d86f30f92 0x39c07280470752 0x91405180cf01c2) (w 0xce10b82150506 0x4dc35780350a91 0x9ec48f88a303ee 0x26410a805d0066))) (q (q (w 0x5400980270b46 0x1d8c0bf84368067 0x28c3a080cf01ca 0x8ec37c803504f6) (w 0x54077803311de 0x17422c8215042e 0x5600980270b46 0x22c07c82730ad9)) (q (w 0x207a013c5a9045a 0x15c2019c8390762 0xf610a827b007a 0x1652020c2150135) (w 0x172401e4047835e 0x8ec14188a30dc2 0x26410a8047123e 0x4c01385a3144a))))) (q (q (q (q (w 0x11fc2ab4015802a 0x145441b40278a8a 0x11e0d58674807b 0x182024c10d031d) (w 0x1d7c3918755080a 0xf34419405d8e96 0x9dc00a40618f86 0x1a400985a280d3)) (q (w 0x1ee0cb8a728027 0x248411d83b10c39 0x1ce03987ce80fb 0x21f42cf83431129) (w 0x12fc03488a3006a 0x85430e823b0d56 0x1f400a827d0026 0x4c10a801504fa))) (q (q (w 0x107429c83ae810f 0x9fc23b828107ee 0x21f431988950672 0x228c01a86af114a) (w 0xfc2e1408b897e 0x5bc49081b10116 0x226a045c27d042a 0x22c1d484790672)) (q (w 0x1aac01a84bf010e 0x9f410a88a30476 0x1a60098069002a 0x4a026c2170099) (w 0x1ff2009c0691356 0x21ba034c7bd098e 0x23cc397408783da 0x90409f408b8ffa)))) (q (q (q (w 0x22e324808a811b 0x222048c1df0349 0x16b4045408980f2 0x23408e83e08117) (w 0x2562418a030127 0x1d5a04bc0bb0025 0x26e2ec87130d3a 0x148a009c08d0025)) (q (w 0x28604680350332 0x25a051c499146d 0x235c5154097811a 0x282053c08d068a) (w 0x162c1e840ab822e 0x23841e840b189fa 0x16c400940b39352 0x2f62d8885c816b))) (q (q (w 0x30e13d821502dd 0x202a063c02d0cdd 0x16c442a40c98b62 0x3462d8882a819b) (w 0x213a069c5b10ec5 0xd1c37c40d78b62 0x197c0c740eb8b62 0x2f62d680bc81e7)) (q (w 0x3de397817d0e19 0x3e639789cf0ea1 0x2034403864909bd 0x16d42d6883881f7) (w 0x40e046815a81ff 0x202a082c2190281 0xf43b14113934e 0x4560468164807b))))))) (q (q (q (q (q (q (w 0xe8208fc08d02d1 0x2342304123811a 0x4be0468166824f 0x5aa098c08d02c5) (w 0x2341f14133811a 0x4fe04683a4826f 0xe8a0a3c08d074d 0x2341f24149811a)) (q (w 0x56e046833282af 0xcda0aec08d0669 0x2344b8415f811a 0x596046896882c7) (w 0x16920b3c08d1411 0x2344734169811a 0x62e04685e682d7 0x275a0c7c08d1149))) (q (q (w 0x23452b4193811a 0x65e046838c832b 0x13a200cc08d0031 0x2344cd4199811a) (w 0x67e04682c4833b 0x3c20d0c08d0a51 0x23444940f1811a 0x69604686c68347)) (q (w 0x14120d3c08d0b45 0x23433c41a9811a 0x6f604685228363 0xc420e5c08d0dc1) (w 0x2341f741cf811a 0x586046816083bb 0xc220f0c08d0d81 0x2341b941e3811a)))) (q (q (q (w 0x75e04681d683d7 0x22002c08d0009 0x2341d54009811a 0x7c604684d283df) (w 0x18a09cc08d0271 0x23407a4063811a 0x7ce04688d081eb 0x1942035c08d00d5)) (q (w 0x23405241f7811a 0x560468014814b 0x18920fdc08d0a79 0x2340a741fd811a) (w 0x1a60468068829f 0x160a026c08d0099 0x241c09f408d8792 0x81611483208407))) (q (q (w 0x826539824304b1 0x20343fe836501f1 0x273c39d42138ff6 0xd941098a43057a) (w 0x87e3cf86ea8427 0x69617781e50349 0x7a110ca1d0b01 0xd444e2422384ee)) (q (w 0x4ca115c9830cb2 0x161400a4231922e 0x5543b38862802b 0x8de49d8156846b) (w 0x20c211ec3650205 0x169c15a82bd0972 0x9161b281568483 0x28aa124c35308ed))))) (q (q (q (q (w 0x44a125c15b127e 0xd940d085430b3a 0x1a540c942559012 0x96625e833904af) (w 0x96e54982d70965 0x956243877304a9 0x201a133c1e503d5 0x26443b826704aa)) (q (w 0x1ef40c9811d0b92 0xce406487510ffa 0x9dc089425588fa 0x44e40483650342) (w 0x3240c985c902a1 0x9dc40641518d5a 0x121c0a8864904d7 0x11f406487fd0226))) (q (q (w 0x1ab43fd846b04aa 0xc52089c45108a6 0x169c089825b05be 0x1ab412b41138faa) (w 0x201425f83390192 0x2022089c80b0226 0x1cbc20280a10352 0x9ec3de88b7101a)) (q (w 0x8642cf827304fa 0x1ff4229880b0192 0x5220a8c6ad08a2 0xc0a12ac3b701aa) (w 0x1e8c1278215047e 0x248c2db804f046a 0x200408181570702 0x1ff440187750fa6)))) (q (q (q (w 0x33c374834d0692 0x1d440a480db01b2 0x95e0c986010c66 0x248c2a383171011) (w 0x47408d87bd0b6e 0x1dd43e9880104ae 0xd341a4880b0ffa 0x52406d80d90dd2)) (q (w 0xc64103411b8ea2 0x19f412888770366 0x64c30081a3100a 0x202c22886ad0236) (w 0x1fec0a480cf08a6 0x63a08dc6ad031e 0x95e35681a3920e 0x1ef408e89ad0361))) (q (q (w 0x1d4422887fd04ee 0xb3c0ce425b88a6 0x6762db86071246 0xffc0ce804f03d5) (w 0x200408e809302ae 0x18cc3a887750fa6 0x9d43de404f831e 0x11ec5148307009e)) (q (w 0x18cc12d880d01f2 0x33c06c80db031e 0x95c0a481230236 0x1ff435688030faa) (w 0x114c3a887fb08a2 0x13c1d4847a809f 0x1ef408e8102809f 0x22f40f340d98ffa)))))) (q (q (q (q (q (w 0x9d4012809d04ee 0x364012c46908a2 0x1ab4229875107ee 0x92027c04f08a2) (w 0x19c0a5402582a2 0x1a400b806f13b6 0x1cbc165817f0c42 0x20043ea843311d2)) (q (w 0xfdc3fd88030eea 0x114c3a887bd023a 0x63c48b85db0ffa 0x2032033c6ad08a2) (w 0x1ef408e80670142 0x114c3a883f7004a 0x13c1b288090dd2 0x32408981510e1a))) (q (q (w 0x9622887fd0ff6 0x4cc18c80c30f45 0x1ff43a887bd023a 0x2552033c18f122e) (w 0x77c3d189510056 0x201c07d84d704ce 0x4ac40289e50c52 0x11f403380cf073e)) (q (w 0x11ec1e383c1131e 0x20241ae880b1006 0x544386804f06ca 0x47401287fb0226) (w 0x1ff422987510f7a 0x62c342816b1362 0x9635680c908a2 0x1cbc015c4050155)))) (q (q (q (w 0xd94404880d004a 0x44c0a8870d009e 0x11443fe87fb0192 0x19f440240258f7a) (w 0x43548a0b097e 0x1bc067839b0f46 0x188403481f1002e 0x1d443ba87d302fe)) (q (w 0xd7c1b286e908a6 0x245c3fe87fb06ce 0x11440b5886b031e 0x1cba000c5870d5a) (w 0x202c012800104fe 0x44c0a8870d009e 0xc5c0ca40018192 0x1d4408786e902fe))) (q (q (w 0x202400082750e5e 0x1ab4386804f06ca 0x114c3fd84510ffa 0x60a881130192) (w 0x150c24388611009 0x1132012ca1713fe 0x10aa027c7fd021e 0x324405802504f2)) (q (w 0x12941ae83db1012 0x241c435891504aa 0x63c0b5818b032a 0x354034804f0e5e) (w 0x1ba40008183076e 0x11443fe86ad02a2 0x202c22987510ff6 0x183c04940018192))))) (q (q (q (q (w 0xd944838633135e 0x14bc01686a4804b 0x7fa033c11d009f 0x1d4423e8067043a) (w 0x19e3fd880906ca 0x19c25d8a6504c9 0x11443fe84530b4e 0x13e2033c1c30f7a)) (q (w 0x196a034c5a70416 0x11fc027402d805a 0x55c1758069100e 0x1ef41b2811d005a) (w 0x1ff43fd84530ea2 0x16b4406402d88a2 0xb744408582809f 0x9f4008406988da))) (q (q (w 0x16b42c2880d01da 0x1a40678025031e 0x6ec016821d049e 0x435688030382) (w 0x1ff422987510f7a 0xb640287fb08a2 0x1a62bf83c509a9 0x11c51182430442)) (q (w 0x1a42c0406f849a 0xb4037800080d3 0xb6404806705aa 0x407e820900d1) (w 0x9642c1402d805a 0x1ff40c7802508da 0x1ef422880010ea2 0x114c35687fb1012)))) (q (q (q (w 0x87419788d4804b 0x33c06a824f0e1a 0x1d440b580250d42 0x1fec40483650002) (w 0x114c35684510ffa 0x19e13e859e804b 0xcfc01285ad101a 0x60c2264025805a)) (q (w 0x1ab42cf82190dd2 0x1d443de811d0ff6 0xb622887fd08a6 0x3dc33f85df0115) (w 0x9f413d8487101a 0xd5403483bf0046 0x1ab422881ab0ab6 0x422987510ff6))) (q (q (w 0x3bc0168069804a 0x156c4de859e805b 0x167a037c8d50792 0x203436b808b83b6) (w 0x1c34034802d0b5a 0x96012800100de 0x1ab434482750e5d 0x1d443fd84510ffa)) (q (w 0x1c32016c02508a6 0x2274000802d011a 0x16b4135406982d2 0x26bc06a870c80df) (w 0x1a2046c3a90792 0x1a601286ad00de 0x1a42bd8a170049 0x289c2e3406f8002)))))))) (q (q (q (q (q (q (q (w 0x1632037c45100de 0x16b4324818b122a 0x12d42534093901a 0x121c402816b1362) (w 0x150c40685ad0126 0x1ab40378581124e 0x1a423e84bd0002 0xefc14e406f804a)) (q (w 0x289c4dc409388a2 0x24c2c0855913fe 0x1a4012800100de 0x23454b858080df) (w 0x62c0c78915120e 0x1ab440685ad0c92 0x202400084530ea2 0x11443fe87fb00de))) (q (q (w 0x24c13b80248127 0x11a41cc89b4804b 0x158c04540938b02 0x22e40187d50126) (w 0x23c050c2ad0989 0x1bc012808b0b4e 0x23e000806908a2 0x1bc012808b0141)) (q (w 0x23c285800100d2 0x403480250116 0x16040d1808c811f 0x22c40685ad011e) (w 0x422987510d5a 0x202422887fd00d2 0x22e01287fb00de 0x1c34327889d0059)))) (q (q (q (w 0x1d442c088d5011a 0x11443fe800108a6 0xb63fd806f1012 0x16b401685430341) (w 0x20241b286ad101a 0x11f422887fd0ff6 0x167a016c08b00de 0x134401680930ac6)) (q (w 0x1bc012808b05aa 0x1a400088030faa 0x55c1308118804b 0xadc49d840307fe) (w 0x1b9c0c584e5057e 0x8542f7402d85de 0x1be1238aa280d3 0x1bc045c7c700d1))) (q (q (w 0x254c1ae83650f9a 0x11443e087bf08a6 0x191c0a3408d806a 0x33c0878161057a) (w 0x93c39581590f92 0x22c11f827b03fe 0x254c356805b0b42 0x11443e087bf08a6)) (q (w 0x23604680350fa2 0x1cac38380850f9d 0x8fc13d88a91492 0x236404581ed048e) (w 0x1f340e381c305aa 0x254c02d85a7011a 0x1f043dd87bf08a6 0x21601a87d108a2))))) (q (q (q (q (w 0x1f2a045c2150849 0x43c35680850166 0x56402d87c10e56 0x1f4422989530116) (w 0x227a042c451006a 0x1f2415a8951097a 0x1724467805f02ba 0xd42d081310bca)) (q (w 0x5fc03b8347021e 0x9f42bb88a2811b 0x9f4451408f819e 0x23c04686e50432) (w 0x1f04045872b010a 0xd422889530f7e 0x21622986ad00b6 0x9cc48f408b84ee))) (q (q (w 0x21422987670116 0x6dc08487b28117 0x161c00f81d30f6a 0x43c13a872900d6) (w 0x1e9c3d282750e52 0x21402d876708a2 0x7e10a84530116 0x4a2046c2750109)) (q (w 0x25cc08780b11482 0xa042028571093e 0xebc523814102de 0x161c00f808d04e6) (w 0x16c35680850116 0x7e22984510b42 0x8c01683651085 0x1e143f180a3107e)))) (q (q (q (w 0x127c15782b1091e 0xa2c1b2802c80b7 0x236433881910c32 0x4400680070d5e) (w 0x24842c383250b32 0x16c1d785ad02de 0x24840b7897b0b5a 0xcb40a3405b875e)) (q (w 0x47406781570266 0x9cc11f872b049e 0x7c1b289cf04f6 0x65c13987be810b) (w 0x241c042827b0e62 0x237449d8915122e 0x16c00f818b031e 0x169c2288453003e))) (q (q (w 0x6e40488590810b 0x214c17582730f9a 0x43c20287e5026e 0x24ec48a827b0e7e) (w 0x16c042818b11ba 0x169c2288453003e 0x1cec14689f4810b 0x1c9439b82bd005a)) (q (w 0x62c49d89cf028e 0x7c0c78907014a 0xb41ae806e805b 0x2a9451380ec805b) (w 0x93c53084530b0a 0x10140de408b8452 0x9ec3988229021e 0x115c045881d0b56)))))) (q (q (q (q (q (w 0x207a045c3d702aa 0x22e0d5808b0862 0x62046c1ab0861 0x1c3c0be82631492) (w 0x91c0d4881d0b0a 0x93c12680cf0366 0x55422b827b0e62 0x23440f8405047e)) (q (w 0x9ec398808b1036 0x9d407e408b87ae 0x2f40ca408d9242 0x1bac0bf89210072) (w 0x94451180cf020a 0x1cc408788150d9a 0xf5c0aa808b011a 0x5fc1e5408f8b0e))) (q (q (w 0x128c4db88168123 0x81c44f81b3097a 0x62049c2b500ee 0xbbc40c809311e2) (w 0x1dc1a3815d02b6 0x28601785828127 0x28e3a9821f025d 0x94141808b101d)) (q (w 0x2044387801508a2 0x1efc01a818102fa 0x22e40f85ad0e62 0x14052c2170031) (w 0x207c2d687bf006a 0x42c11540ab91b6 0x2324123848500a6 0x5404189c30506)))) (q (q (q (w 0x2ac40884530026 0x207c2d6808b0ea6 0x20543ec888b11b6 0x864139892080a7) (w 0x37c261405380a6 0x23c401d81870ea6 0x117c375818d0e62 0x17c2041c0531022)) (q (w 0x154463408b824a 0xec04580831192 0x1cc40c3875311e2 0x204422f86eb031a) (w 0x534484408380a6 0x38c0ba81790042 0x1d4c478803b0106 0x63422f81870e62))) (q (q (w 0x8602986eb1022 0x20e07185bf02f1 0x841e480b51039 0x2ae45d88fc8117) (w 0x5fc3a984530105 0x14c37580ab0e62 0xa40bc40838042 0x60c3a984530ed2)) (q (w 0x1bac00180830e1e 0x2ba014c02100a6 0xe0c2c1846f1286 0x217c02a80510026) (w 0xdfc40f88c90b5a 0x1c3c0c4873104fe 0x1bac40a87d91296 0x764014802100a6))))) (q (q (q (q (w 0x22c2aa405183b6 0x1443a981830e1e 0x14601080530dd6 0x1c3c2c280bd0029) (w 0x23f421887310312 0x8402986eb00a2 0x206420b8816802b 0x16c41a382f5029e)) (q (w 0x161447e808d103a 0x1e9413a87bf023a 0x1cc438788f104f6 0x1fec0bf818300ee) (w 0x114400f8753101e 0x14c375801508a6 0x102a00ac0290042 0x63a010c02508a6))) (q (q (w 0x9fc05e40298c76 0xde402586b480a3 0x78c0cc88990152 0x245c09780170c66) (w 0xb440868195031e 0x92a00bc0f102ce 0x80c0c7404b80ee 0x91202ac2bd00a7)) (q (w 0x9dc05e40838c66 0x17602e87648117 0x236103890b02d1 0x12408688df0265) (w 0x2a617184d48093 0x26a03ac07502c9 0xd6c3ff40ab85da 0x8f440840af8eae)))) (q (q (q (w 0x842058c8351042 0x1154408882112f2 0x35440840b39072 0x9a05ac757015e) (w 0x236441d857109fa 0x1abc0b78321008a 0x8742d383030f36 0x9e112822d042a)) (q (w 0x1c4c05980ab0169 0x2441b8835105e 0x9d4013803b003a 0x2ec116821d04d2) (w 0x97a004c22304ee 0x9e004824d04e6 0xe42055c20b0619 0x85c411818105d2))) (q (q (w 0x9c409a813d0eb6 0x2334055819b03d2 0x1ce4207899f0d92 0x1f9c530824d04ea) (w 0x6bc24c8a410d5e 0x127c13b8849035a 0x211c2d980050f5a 0x88c0048027105e)) (q (w 0x9e039804c8013 0x13601a800903fe 0xfdc45180350881 0x1f413e85ef11ee) (w 0x9f410a85ef1006 0x85c37c40ab8012 0x4340c080a70167 0x11543b18035081e))))))) (q (q (q (q (q (q (w 0x1d02053c82b1016 0x8e2053c0a70082 0x7f4056837d0a4e 0x25201bc3fb006e) (w 0x190440e40959156 0x2541ae828300de 0xfec3b1803d043a 0xf600487cf10ba)) (q (w 0x22440728a010505 0x31a01ec009007a 0x2ec01e81f3006e 0x1f3c3a0811710ba) (w 0x63405940378012 0x29c0208741006e 0x2ec00487cf10ba 0x39431c40378156))) (q (q (w 0xa0c10b823f049e 0xf410b849a807b 0xac40118128807b 0xf5c2f7834b093e) (w 0xd410a827b02de 0xf413d879b1146 0x2482011c1a7042a 0xd41fd81670762)) (q (w 0x9ec020c8a30f36 0x8c0d38095842a 0x10610a8040814f 0x1d4c40980170e61) (w 0x5e3eb8779006a 0x1cfa056c0e51401 0x2ce10e822903aa 0x33c08a81610ec1)))) (q (q (q (w 0x22742e680b3049e 0x278c337866506ca 0xd400b83b1024e 0xbec42d40178cbe) (w 0x278c1ac8365019e 0xcc3b28743103e 0x9ec056865f002e 0xd405580370176)) (q (w 0x1d3c01a8166802f 0x5c05580370176 0x2ec01b80230082 0x5e00481a70156) (w 0xf5c00b80a712f1 0x69c05580bb006e 0x2ec04a40178012 0x69c05580370046))) (q (q (w 0xd943df40338012 0x273c1ae806f0f9a 0x4b402080330e56 0x1f441fd81270cc6) (w 0xdc01180bb002e 0xce00481a70156 0x1f2204ac3fb03f5 0x7fc23e81b30c4e)) (q (w 0x1f341148171049a 0x27643df87bd012a 0x198c43280330e96 0x6bc1eb8215024e) (w 0x2ec01b80230082 0x2ac00b87d107f6 0x5c0398009034e 0x73405c40178012))))) (q (q (q (q (w 0x27d4037849107d2 0x3fc0cf40238b4e 0x1c4a019c8311066 0x21c0ef88a90d76) (w 0x20d416a803309e6 0x1ffc40882bd0046 0x1f842d384550eae 0x1cd413e87c3006a)) (q (w 0x20c44a681b304f6 0x187411f824f03fe 0x4e2011c009042a 0x27c405d802b006a) (w 0x1cd40ff80231042 0x8fc4a682471072 0x18743e1827d04f6 0x58a011c009042a))) (q (q (w 0x17240e5403380ee 0x27c44188837054a 0x20e44a682471236 0x20bc00487c304fa) (w 0x85430e802309f6 0x9e01a80268047 0x172425f89290a3d 0xcc40240418326)) (q (w 0x9c02086f30eba 0x8c0048037128e 0x7dc4164027842e 0x1154056836d1122) (w 0x5c013804d02aa 0x28044f880cf006e 0x8fc4a682471236 0x9f413d803d01fe)))) (q (q (q (w 0x8c0fc8009035e 0x167a013c61b002f 0x1f43cd86ab03de 0x9c0558037008a) (w 0x24451803502de 0x8c00b82150b6a 0xa140e78832802f 0xf3c3e182a70a16)) (q (w 0x1564002821d0a66 0xe407f824d0afe 0x69c4de81d303b6 0x17bc00b803b0012) (w 0x288a011c56f0d4e 0xf9c013c1d30036 0x242f780230067 0x1d2011c56f0d4e))) (q (q (w 0xde0aa86ef0136 0xd408b802b0161 0x1f0c41c88210e6a 0x69c05d8979000a) (w 0x1201ec009002e 0x902020c757128a 0x57410384bd0366 0x1bbc0388079113e)) (q (w 0x86430e40458ffe 0x242c31d85c9008a 0xd40b4818f0326 0x251c00287c31022) (w 0x8c0048017034e 0x237410e80f2808b 0x112026c5e1049a 0x9f407f406f84fa)))))) (q (q (q (q (q (w 0xd1c0ae4073808a 0x4c000800880eb 0xd43de82230b42 0x6ec12183208003) (w 0x15bc128824f149e 0x91c2cf407d8026 0x21e00981bb1492 0x15fc17189ab09a9)) (q (w 0x85448882210486 0x93405b87d512e6 0x1f603e80870026 0x71a043c21903e9) (w 0x9342b78219040a 0x29e0e9821a812b 0x15bc10c823f0641 0x6c408381528157))) (q (q (w 0xa0c2b38383063e 0xefc1e289b50196 0x76c4de822f0dae 0x25cc10d80a7038e) (w 0x1ffc2c287bd0faa 0x403e8019000a 0x1f4385821d0026 0x2b4053824c815b)) (q (w 0xcec11e40ad80fa 0x1fec1fb841b0ffa 0x12b45458a051012 0x9ec12384890cb2) (w 0x864055807b0b3e 0x1ef43ff80ad012a 0x1f400c80050faa 0x1ee000801312e6)))) (q (q (q (w 0x9f403ec5b10475 0xca055c0bd0432 0x32403d804f0356 0x7d4511403380f6) (w 0xcc0334007800e 0x93417188808067 0x19e11483550f22 0xce03d8033009d)) (q (w 0x1cc00c80050ffd 0x40198025002e 0x25a019c2770003 0x401980090446) (w 0x88c04580128067 0x601980250002 0x9626081dd0ec9 0x3d2019c45513bd))) (q (q (w 0x11441cb404f82fa 0xfe24c803e80e7 0x75a03dc2230129 0xd40d2408b8512) (w 0x2b62298248812b 0x122051c0150145 0x16c40a74049806a 0x2d601a83f28167)) (q (w 0x12da05cc2130189 0x13440df82510142 0x28e3b380a28143 0x2e2031c03500c5) (w 0x1bc00940b987ae 0x5f4226406f928e 0x1c4c40887c3021a 0xec00280410e6a))))) (q (q (q (q (w 0x5c4a9801d04f6 0x25c22a8009008a 0xf2004c06f0176 0x1bc04b804504f6) (w 0x107405e40098012 0xee00484510026 0x2422880bd0025 0x1d0408687ce807b)) (q (w 0x16c437c40418b62 0x29c346824c808b 0xc7447c82150b3a 0x2ac1ab894300fa) (w 0x1cc23a827d0c22 0x114401e88f50026 0x1f201dc03b0012 0x1e413e8019042a))) (q (q (w 0x16840558045017a 0x1dc4bd403d8002 0x3144ad406f8722 0x1ce3a987630eba) (w 0x1bac37d802d0109 0x223c03980770dda 0x8fc1278193019e 0x9f44a681b30386)) (q (w 0x85401d806f04f6 0x422983190032 0x2401e8013003e 0x1d82037c217005b) (w 0x1d9420280310352 0x974391805d0586 0xb410c827b04fa 0x6403f87550ec6)))) (q (q (q (w 0xec000801f00de 0x2401e801308a6 0x1fc016821912f6 0x400f806f0032) (w 0x2401e801308a6 0xc62e58132805b 0x362ea8a3b0019 0x169c229801f00b5)) (q (w 0x9dc03e879b0026 0xf601d80090002 0x1d5439180650479 0x262a02ec0a30266) (w 0x1963aa876306ca 0xd94087898b0e81 0x1bb40bf873280df 0x196032811f00de))) (q (q (w 0x194407808f0ea5 0x245c0a1813b00ba 0x33c0c5818f0d3e 0x9341288019043a) (w 0x2f40098453003e 0x29c13b8275036e 0x9cc01e8219042a 0xb401d80090002)) (q (w 0x1d4c0498062807b 0x203c37587bf002a 0x16601e805880bb 0x16b40b1406583f2) (w 0x63c08e823080df 0x1bc06e81830dca 0x2652037c5ad01aa 0x1c6428e8235090e))))))))) (q (q (q (q (q (q (q (w 0x2cc2e486010e36 0x1c1c1a381cb0112 0x16b403786db0e3e 0x1efc00a80b480df) (w 0x209200ac80f0dd6 0x233c08e807380be 0x1de2d681930362 0xb1c04e8a1108f5)) (q (w 0xbe2d384b9005e 0x233c03b805f0f91 0x4ca03bc5ad0326 0x63c48b807707ea) (w 0x94410e80cf005e 0x76c0ec88bb049a 0x54037821b014e 0x7c22985a7005a))) (q (q (w 0xec01e85ad0012 0xbe032800103f2 0xd1c05980250eb9 0x19401786df0ec6) (w 0x2400f84530002 0x9ec02d40258b0e 0x114c2d3803b0002 0x854017c009003e)) (q (w 0x1d2c015872280b7 0x1bb2032c5ad0eaa 0x1b92037c80f00e6 0x1bc310802b02fe) (w 0x64c0c788cf122e 0x1b7402f873a8057 0xac467873100e7 0x403280990326)))) (q (q (q (w 0xf42d68453005a 0x9400c805b0076 0x2132015c009003e 0x19602f80750172) (w 0x19437281970ded 0x233c037805d00e6 0x24ec48a85c90c02 0x161c0c5819311ba)) (q (w 0x6402d802b0132 0xb401d8001004a 0x2400f8453007a 0xae10b80258b5a) (w 0x960128219005d 0x7c016864d1299 0x1804141802f8012 0x2400f805b8326))) (q (q (w 0xac0d385870b5a 0x16a012c025007a 0x2400f803d017a 0x362d3800c8057) (w 0x15c202cc21900b1 0xec015827d001a 0x8da015c1f900b2 0x62c2dc836505de)) (q (w 0x25ec45183af1242 0xf4000807d0d5e 0x2401d801f08a6 0x19740d981e080b7) (w 0x17613e894d017a 0x16401584d900b6 0x94004801f007a 0x7c02e402b83f2))))) (q (q (q (q (w 0x16601e80250012 0x215c0c986010465 0x55a02dc0bd0fa2 0x1cac0878133073e) (w 0x22d417782330f7e 0x1760fc82ef02be 0x1d543e085b904cd 0xf4016803b00ba)) (q (w 0x18040c5893b08a6 0x63c48b8193119e 0x176004801f0002 0x24437a82190bdd) (w 0x1d7c3e5873d0b72 0x16c01f805900ba 0xf4229801f004a 0x24000803b005a))) (q (q (w 0x16c43a040598056 0x104025817f00b7 0x34c07580cd05de 0x10605580d1008a) (w 0xfc01d82190649 0x10402c403f8012 0x7c229803d0076 0x35a020c0010012)) (q (w 0x13ec28e851b0946 0x180427a8185040e 0x179417581df0b92 0x4bc0b989410116) (w 0x16e4339404b868e 0xf4016817f0096 0x1040158009003e 0x12e00085a70076)))) (q (q (q (w 0x56c24381df1509 0x1804467873b046a 0x16c41a381930166 0x169c016804b0e82) (w 0xac0008009003e 0x2cc3ae404b8082 0x12c3b184c1068e 0x2400f84530002)) (q (w 0x12e02084d90056 0x245c09980cf1345 0x11436e810f031e 0xec02586df0dda) (w 0x2400f8453005a 0xbc192404b83f2 0x2400f81691216 0x2ac2d3803b1476))) (q (q (w 0xac020804b0432 0x2400f80a50057 0x1060bf8062805f 0x25ec45182810722) (w 0xf4016803b00fa 0xac00c821508a6 0xae004802f003e 0x1d943a180410df5)) (q (w 0xac13e80bd0fa2 0x114c01e802d0076 0xae01780250012 0x4cc06780691345) (w 0x1d941b7818f122e 0xec13f80bd1092 0x7c229803d005a 0x24015827b004a)))))) (q (q (q (q (q (w 0xbbc04186ae805f 0x15c408e803f031e 0x25ec45183af0f36 0x2ac10c888b001a) (w 0x94015827b005e 0x240008453003e 0x4a006c03d0076 0x1f3a012c00d00a2)) (q (w 0x6d4060402b8b62 0xfdc48585dd040e 0x1c7c12986110c7a 0x16844a5881d0102) (w 0x9402d8117008a 0x2a1c06b81d90392 0x3ac0158095019a 0x401680090156))) (q (q (w 0x34401e8215034e 0x1fd400680130076 0x1882004c8450f2e 0x24069817f009a) (w 0x16c02285a10b62 0x2ac01580a7004a 0x34401e8215005a 0x1f400680130076)) (q (w 0x3400980bd04fa 0x360d580270013 0x88c13e801b000e 0x1284004856f0d4e) (w 0x91c4f8894c800f 0x128400382230506 0x5ea003c1450012 0x20b43b280330216)))) (q (q (q (w 0x23ec48b89af009e 0x81c42d85ff0c06 0x6cc1d48a8b019e 0x93c00c870b095a) (w 0x246c244894d0b02 0x1f441418247047e 0x242b786a70446 0x1c843fc81450b42)) (q (w 0x2441c88510b0a 0x1e00385ad0b6a 0x22009c3e70011 0x4c006401b8c36) (w 0x88c006c27d0036 0x1e00480070027 0x1c111800d103d 0x2b2003c5ad0012))) (q (q (w 0x1fc04f87650646 0x6410d862b0916 0x196452482e3077e 0x253412384890b02) (w 0x1fe414185850356 0x1a9c000800d1072 0x16d42d080090ade 0x1c111806d0b5a)) (q (w 0x1d0a003c1450012 0x6c13d80258b5a 0x2411181d3001a 0x4c004400d800e) (w 0x17c486813e8027 0x214403c8a43004f 0x2842d686fb103e 0x15fc00c83a90a66))))) (q (q (q (q (w 0x40ed8215137a 0x944067824d0b42 0x9413d8a2300f6 0x3411180070026) (w 0x9413d801b0012 0x1a52003c0070026 0x3602981930656 0x5dc080862b0241)) (q (w 0x3401087530fb2 0x15bc353806d00fe 0x425e8585000e 0x8fc12780cf05c6) (w 0x86c03583bf0752 0x12244a689f11492 0x2400d82470b02 0x91c524806b011a))) (q (q (w 0x2400d894d0366 0xc8c4e2400d800e 0x2b4080862b136a 0xd44a9801f0f76) (w 0x88c2c2856f0d4e 0x16041df848905c6 0x34004801b048e 0x91c4f88a490436)) (q (w 0x36004801b129a 0x241c0ad83dd0291 0x72c0c781b1119e 0x114c4f580568033) (w 0x5b400c8824803f 0x2241a389b51096 0x214437987eb00f2 0xea42b786a700aa)))) (q (q (q (w 0x1d4a00cc0010012 0x206400f816d002a 0x1f6404489b50ace 0x1a9c00c881f0dd6) (w 0x69c14182190ade 0x2fc10e83c5042a 0xefc0d580b70196 0x15fc29980a10b0a)) (q (w 0x33c01c824d03b6 0x344de81d304a2 0x400380090446 0x1e415e8026802b) (w 0x6637287c90f7e 0x28400c80350029 0x9442bf80cf0a66 0x76c0d383a9049a))) (q (q (w 0x8544de81d30072 0x4111800d0432 0x88c004400d8012 0x36009800c802b) (w 0xf0a00cc6d50ddd 0x242b78a73040a 0x26a00fc1d30026 0x1d5c073835b00f6)) (q (w 0x94436c80cf0cee 0x24000801f049a 0x1c00e80050fc2 0x1bba00fc013001a) (w 0x2a1c419808900f6 0x12439a827b0046 0x1f0c067875700fe 0x88c12886d9043a))))))) (q (q (q (q (q (w 0x1f840048001049a 0x1c00e80051072 0x8600f8013001a 0x15bc35382270021) (w 0x9ec04340118012 0x15bc353817d0e6a 0x1d5c01b80af0012 0x33c07080e90e26)) (q (w 0x7143c18011049e 0x7c01081b3037e 0x34003801d000a 0x2a42bf40118026) (w 0xa3c02382430442 0x3400b89ab0026 0x24111824d0022 0x15bc3538902803f))) (q (q (w 0x5c4d5801f00ce 0x860048011001a 0x19c01082f104dd 0x93412880b7003e) (w 0x3400b89ab0012 0x19c00d401f8022 0x26ac00f81bb0012 0x6e008800d002e)) (q (w 0x6c1d9824713e1 0x4400680171356 0x460048013003e 0xd4408802900bd) (w 0x7e03d80088037 0x83c106824703a1 0x15bc35389f114d6 0x1e400d40218006)))) (q (q (q (w 0x1437787c31062 0x1ec4a68911003a 0x41118021049a 0x1c004856f0d4e) (w 0x2c0078013001a 0x8c543400f8022 0x3c38580610037 0x20e400f80090446)) (q (w 0x1c009801d000a 0x5c4d5401f801a 0x5e007800d003e 0xad438588710725) (w 0x12f40ae857f0b06 0x1e430186050c76 0x1bbc03880610032 0x20e400081b30012))) (q (q (w 0x7400287c3006a 0x4c00780170386 0x2200cc00d000e 0x91c007800d0036) (w 0xc200dc0090afe 0x7e01a807f021a 0x25e441081170161 0x33c00f87570216)) (q (w 0x1cd401a8a8b1402 0x2c00181bf07d6 0x642b786a70022 0x7400380050f86) (w 0x6cc009800f0386 0x24000800d002e 0xfac00d84ad0506 0x440058003037e))))) (q (q (w 0x5c004856f0d4e 0x8e2000c013001e 0x163408884110a4a 0x1adc14985531352) (w 0x6646e8685122a 0x79400c85fd0401 0x1cd400080431066 0x1a9c3e1803507d6)) (q (w 0x2c00180090ade 0x20e40df81b30022 0x5c0e1801d000a 0x4c0068007001e) (w 0x2a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h56 h59 h61 h80 h91 h92 h96 h103 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s1313118 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4106 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u24 24) u55 55),Z2336,Z3540⟩,⟨Z328,(R u94 Z1545 94),Z2511,Z3799⟩,⟨(R (R Z614 u80 80) u92 92),Z1898,(R u56 Z2757 56),Z3920⟩,⟨Z781,(R u34 Z2134 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z3999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1254,Z2361,Z3635⟩,⟨Z406,(R u98 Z1730 98),Z2594,Z3837⟩,⟨Z638,(R u98 Z1948 98),Z2912,Z3939⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2191 u59 59),(R u63 Z3236 63),Z4021⟩⟩,⟨⟨⟨Z194,Z4147,Z194,Z194⟩,(R u82 Z1322 82),(R u63 Z2390 63),Z3706⟩,⟨Z460,Z1766,(R u56 Z2653 56),Z3874⟩,⟨Z666,(R u56 Z2017 56),(R (R Z2964 u123 123) u125 125),Z3959⟩,⟨(R u91 Z960 91),Z2262,Z3327,Z4055⟩⟩,⟨⟨Z244,(R (R Z1470 u30 30) u61 61),Z2458,Z3756⟩,⟨(R u91 Z541 91),(R u98 Z1838 98),(R (R Z2726 u55 55) u61 61),Z3899⟩,⟨Z738,Z2067,Z3001,Z3978⟩,⟨Z1032,(R Z2299 u61 61),Z3462,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4111 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1155 u55 55),Z2342,Z3559⟩,⟨Z343,(R u63 Z1573 63),Z2537,Z3808⟩,⟨Z619,(R u34 Z1906 34),(R (R Z2802 u86 86) u120 120),Z3926⟩,⟨Z788,(R u98 Z2148 98),Z3194,Z4004⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1265 91),Z2365,Z3651⟩,⟨(R u1 Z421 1),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z648,Z1959,(R (R Z2933 u59 59) u61 61),Z3943⟩,⟨(R u82 Z903 82),Z2223,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4025⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4152,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u91 Z1381 91),(R u63 Z2398 63),Z3719⟩,⟨Z498,(R (R Z1798 u103 103) u107 107),(R u56 Z2664 56),Z3878⟩,⟨(R Z694 u30 30),(R u56 Z2027 56),Z2969,Z3963⟩,⟨Z970,Z2268,Z3335,Z4059⟩⟩,⟨⟨Z275,(R u94 Z1478 94),Z2462,Z3761⟩,⟨(R u91 Z550 91),Z1850,Z2732,(R Z3906 u103 103)⟩,⟨Z749,Z2080,Z3015,Z3982⟩,⟨Z1063,Z2313,Z3467,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4115 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1165 88),Z2348,Z3591⟩,⟨Z354,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨Z624,(R u34 Z1918 34),(R u127 Z2850 127),Z3930⟩,⟨Z830,(R u98 Z2158 98),(R (R Z3201 u30 30) u61 61),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1280,Z2370,Z3670⟩,⟨(R u65 Z437 65),(R u98 Z1742 98),Z2633,Z3858⟩,⟨Z656,(R Z1981 u55 55),Z2946,(R Z3950 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2229,(R u63 (R u56 Z3269 56) 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4157,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u127 Z2411 127),Z3733⟩,⟨Z513,(R u34 Z1810 34),Z2682,Z3882⟩,⟨(R u94 Z716 94),Z2052,Z2981,(R Z3969 u103 103)⟩,⟨(R u18 Z986 18),(R Z2272 u107 107),Z3392,Z4064⟩⟩,⟨⟨Z304,(R (R Z1499 u95 95) u125 125),(R Z2482 u128 128),Z3765⟩,⟨Z571,Z1867,(R Z2747 u125 125),Z3911⟩,⟨(R (R Z771 u80 80) u95 95),Z2109,Z3086,Z3991⟩,⟨(R Z1070 u86 86),(R Z2326 u125 125),Z3496,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4119 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 (R u88 Z1225 88) 96),Z2356,Z3613⟩,⟨(R u88 Z385 88),(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98),Z3831⟩,⟨Z631,(R u98 Z1937 98),(R u56 (R (R Z2881 u24 24) u55 55) 56),Z3934⟩,⟨(R u18 (R u1 Z840 1) 18),Z2172,(R u94 Z3222 94),Z4014⟩⟩,⟨⟨⟨Z184,Z4140,Z184,Z184⟩,(R u18 Z1297 18),Z2380,Z3684⟩,⟨(R u65 Z447 65),Z1752,(R Z2645 u123 123),Z3862⟩,⟨Z660,Z2011,(R (R Z2959 u123 123) u125 125),Z3954⟩,⟨(R Z941 u27 27),Z2239,Z3318,Z4051⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4165,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1415 u27 27) u32 32),Z2435,Z3739⟩,⟨Z525,(R u98 Z1827 98),Z2700,Z3886⟩,⟨Z726,(R (R Z2061 u103 103) u120 120),Z2994,Z3973⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2281,Z3449,(R Z4082 u107 107)⟩⟩,⟨⟨Z310,(R u94 Z1536 94),(R (R Z2486 u80 80) u128 128),Z3784⟩,⟨Z588,Z1877,(R Z2752 u125 125),Z3916⟩,⟨(R (R Z775 u80 80) u95 95),(R u34 Z2119 34),(R Z3096 u59 59),(R Z3995 u107 107)⟩,⟨Z1129,Z2331,Z3524,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4107 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1152 u24 24) u55 55),Z2337,Z3542⟩,⟨Z331,(R u94 (R Z1551 u86 86) 94),Z2512,Z3801⟩,⟨(R (R Z616 u80 80) u92 92),(R Z1900 u103 103),(R u56 Z2767 56),Z3921⟩,⟨Z782,(R u34 Z2137 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1259 u27 27),Z2362,Z3637⟩,⟨(R u1 Z408 1),(R u98 Z1731 98),Z2604,Z3840⟩,⟨Z643,(R u98 Z1949 98),Z2920,Z3940⟩,⟨(R u18 Z894 18),(R Z2193 u59 59),(R u63 Z3246 63),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4148,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1323 82),(R u63 Z2392 63),Z3710⟩,⟨Z466,Z1770,(R u56 Z2654 56),Z3875⟩,⟨Z669,(R u56 Z2019 56),Z2965,Z3960⟩,⟨(R u91 Z961 91),Z2265,Z3328,Z4056⟩⟩,⟨⟨Z249,(R (R Z1471 u30 30) u61 61),Z2459,Z3758⟩,⟨Z543,(R u98 Z1839 98),Z2727,Z3900⟩,⟨Z746,Z2068,Z3004,Z3979⟩,⟨Z1037,(R Z2300 u61 61),Z3463,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4112 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1156 88),Z2343,Z3561⟩,⟨(R Z349 u103 103),Z1659,Z2538,Z3809⟩,⟨Z620,(R u34 Z1910 34),(R (R Z2805 u86 86) u120 120),Z3927⟩,⟨Z790,(R u98 Z2151 98),(R Z3198 u61 61),Z4005⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1273 91),Z2367,Z3661⟩,⟨(R u1 Z424 1),(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z651,Z1965,(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨(R u82 Z907 82),Z2224,(R u63 Z3265 63),Z4026⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4153,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),(R u63 Z2399 63),Z3721⟩,⟨(R Z509 u66 66),Z1799,(R u56 Z2665 56),Z3879⟩,⟨(R Z695 u30 30),(R u56 Z2028 56),Z2971,Z3965⟩,⟨(R u18 Z972 18),Z2269,Z3337,Z4060⟩⟩,⟨⟨Z282,(R u94 Z1479 94),Z2463,Z3762⟩,⟨(R u91 Z555 91),Z1852,Z2736,(R Z3907 u107 107)⟩,⟨Z750,Z2083,Z3016,Z3985⟩,⟨Z1064,(R Z2323 u125 125),Z3488,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4116 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1181 u95 95),Z2349,Z3594⟩,⟨(R Z374 u24 24),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3828⟩,⟨Z625,(R u34 Z1922 34),(R (R Z2855 u103 103) u120 120),Z3931⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2160 98),(R (R Z3202 u30 30) u61 61),Z4011⟩⟩,⟨⟨⟨Z146,Z4136,Z146,Z146⟩,Z1286,Z2371,Z3680⟩,⟨(R u65 Z440 65),(R u98 (R Z1745 u66 66) 98),(R Z2641 u123 123),Z3859⟩,⟨Z657,(R Z1982 u55 55),Z2947,Z3951⟩,⟨Z917,Z2230,(R u63 Z3270 63),Z4031⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4159,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u127 Z2418 127),Z3735⟩,⟨Z517,(R u34 Z1811 34),Z2693,Z3883⟩,⟨(R Z719 u80 80),Z2055,Z2989,(R Z3970 u107 107)⟩,⟨(R u88 (R u82 Z997 82) 88),(R Z2273 u107 107),Z3399,(R Z4079 u103 103)⟩⟩,⟨⟨Z307,(R u96 (R u94 Z1527 94) 96),(R Z2483 u80 80),Z3767⟩,⟨Z573,Z1868,(R Z2748 u125 125),Z3912⟩,⟨(R Z772 u80 80),(R Z2112 u107 107),(R Z3092 u59 59),Z3992⟩,⟨(R Z1072 u86 86),(R Z2327 u125 125),Z3500,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4121 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u88 (R Z1231 u86 86) 88) u120 120),Z2357,Z3620⟩,⟨(R u88 Z389 88),(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98),Z3832⟩,⟨Z633,(R u98 Z1942 98),(R u56 (R (R Z2882 u24 24) u55 55) 56),Z3935⟩,⟨(R u82 (R u65 Z859 65) 82),Z2174,(R u94 Z3223 94),Z4016⟩⟩,⟨⟨⟨Z185,Z4142,Z185,Z185⟩,(R u18 Z1302 18),Z2382,Z3686⟩,⟨(R u65 Z449 65),Z1754,(R Z2646 u123 123),Z3866⟩,⟨Z663,Z2013,(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R u91 Z948 91),Z2242,Z3319,Z4052⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4166,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1447,Z2450,Z3741⟩,⟨Z530,(R u98 Z1828 98),Z2710,Z3895⟩,⟨Z729,(R (R Z2062 u103 103) u120 120),Z2995,Z3974⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2283,Z3456,Z4083⟩⟩,⟨⟨Z315,(R u96 (R u94 Z1538 94) 96),(R (R Z2487 u80 80) u128 128),Z3787⟩,⟨Z590,Z1886,Z2753,Z3917⟩,⟨(R Z776 u95 95),(R u34 Z2122 34),Z3111,(R Z3996 u107 107)⟩,⟨Z1140,Z2332,Z3536,(R (R Z4103 u103 103) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u24 24) u55 55),Z2339,Z3543⟩,⟨Z334,(R u63 Z1568 63),Z2513,Z3803⟩,⟨(R (R Z617 u80 80) u92 92),(R Z1901 u103 103),(R u56 Z2768 56),Z3922⟩,⟨Z784,Z2140,(R (R Z3123 u92 92) u128 128),Z4002⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1262 91),Z2363,Z3639⟩,⟨(R u1 Z417 1),(R u98 Z1732 98),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨Z645,(R u98 Z1950 98),Z2921,Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2195 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4149,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u94 (R u82 Z1331 82) 94),(R u63 Z2394 63),Z3716⟩,⟨Z471,Z1782,Z2655,Z3876⟩,⟨Z671,Z2020,Z2966,Z3961⟩,⟨(R u91 Z963 91),Z2266,Z3331,Z4057⟩⟩,⟨⟨Z261,(R (R Z1472 u30 30) u61 61),Z2460,Z3759⟩,⟨(R u91 Z544 91),(R u98 Z1840 98),Z2729,Z3902⟩,⟨Z747,Z2076,Z3007,Z3980⟩,⟨Z1038,(R Z2302 u61 61),Z3464,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4113 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u88 Z1161 88),Z2344,Z3586⟩,⟨(R Z350 u103 103),(R u34 (R u1 Z1663 1) 34),Z2539,Z3823⟩,⟨Z621,(R u34 Z1911 34),(R u127 Z2843 127),(R Z3928 u103 103)⟩,⟨Z792,(R u98 Z2154 98),(R (R Z3199 u30 30) u61 61),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u91 Z1274 91),Z2368,Z3666⟩,⟨(R u1 Z426 1),(R u98 Z1739 98),Z2624,Z3849⟩,⟨Z653,Z1971,(R (R Z2935 u59 59) u61 61),Z3948⟩,⟨(R u82 Z909 82),Z2226,(R u63 (R u56 Z3266 56) 63),Z4027⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4155,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u63 Z2401 63),Z3722⟩,⟨(R Z510 u66 66),(R u34 Z1801 34),Z2671,Z3880⟩,⟨(R u94 Z703 94),(R u56 Z2030 56),Z2977,Z3967⟩,⟨(R u18 Z974 18),(R Z2270 u107 107),Z3339,Z4062⟩⟩,⟨⟨Z300,(R u94 Z1481 94),Z2466,Z3763⟩,⟨(R Z560 u107 107),Z1854,Z2738,Z3908⟩,⟨Z761,Z2089,Z3017,Z3986⟩,⟨Z1065,Z2324,Z3489,Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4117 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u96 (R u88 Z1213 88) 96),Z2351,Z3595⟩,⟨(R Z377 u24 24),(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34),Z3829⟩,⟨Z627,(R u98 Z1932 98),(R u56 Z2871 56),Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2161 98),Z3220,Z4012⟩⟩,⟨⟨⟨Z159,Z4138,Z159,Z159⟩,Z1288,Z2376,Z3682⟩,⟨(R u65 Z443 65),Z1746,(R Z2642 u123 123),Z3860⟩,⟨Z658,(R Z1983 u55 55),Z2948,Z3952⟩,⟨Z936,Z2231,(R u63 (R u56 Z3272 56) 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4160,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1410,(R u127 Z2424 127),Z3737⟩,⟨Z519,(R u34 Z1813 34),(R Z2696 u120 120),Z3884⟩,⟨Z724,(R (R Z2058 u103 103) u120 120),Z2990,Z3971⟩,⟨(R u82 Z999 82),(R Z2274 u107 107),Z3424,(R Z4080 u103 103)⟩⟩,⟨⟨Z308,(R u96 (R u94 Z1529 94) 96),(R (R Z2484 u80 80) u128 128),Z3773⟩,⟨Z574,Z1872,(R Z2750 u125 125),Z3913⟩,⟨(R (R Z773 u80 80) u95 95),(R Z2114 u107 107),(R Z3093 u59 59),(R Z3993 u103 103)⟩,⟨(R u18 Z1083 18),(R Z2328 u125 125),Z3505,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4122 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2358,Z3632⟩,⟨(R u88 Z398 88),(R u34 Z1723 34),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨Z634,(R u98 Z1943 98),(R u56 (R (R Z2883 u24 24) u55 55) 56),Z3937⟩,⟨(R u82 (R u65 Z862 65) 82),Z2179,(R (R Z3224 u125 125) u128 128),Z4018⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4143,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1303 18),(R u63 Z2385 63),Z3688⟩,⟨(R u65 Z450 65),Z1763,Z2647,Z3868⟩,⟨Z664,(R u56 Z2014 56),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨(R u91 Z951 91),Z2243,Z3323,(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4167,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1459,Z2456,Z3745⟩,⟨(R Z533 u27 27),(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨Z735,Z2064,Z2997,Z3975⟩,⟨(R u82 Z1012 82),Z2294,Z3458,Z4084⟩⟩,⟨⟨Z318,(R u96 (R u94 Z1539 94) 96),Z2488,Z3789⟩,⟨Z595,Z1887,(R u56 Z2755 56),Z3918⟩,⟨Z778,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128),Z3997⟩,⟨Z1141,Z2333,Z3538,(R Z4104 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4109 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1154 u24 24) u55 55),Z2341,Z3553⟩,⟨Z340,(R u63 Z1569 63),Z2525,Z3806⟩,⟨Z618,Z1905,Z2787,Z3924⟩,⟨Z786,(R u98 Z2145 98),Z3177,Z4003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4128,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1264 91),Z2364,Z3641⟩,⟨(R u1 Z420 1),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3842⟩,⟨Z646,Z1955,Z2922,Z3942⟩,⟨(R u82 Z901 82),(R Z2196 u59 59),(R u127 Z3260 127),Z4024⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u94 (R u82 Z1332 82) 94),(R u63 Z2396 63),Z3718⟩,⟨Z472,(R (R Z1794 u103 103) u107 107),Z2656,Z3877⟩,⟨(R Z692 u30 30),(R u56 Z2021 56),Z2968,Z3962⟩,⟨Z966,Z2267,Z3333,Z4058⟩⟩,⟨⟨Z262,(R Z1473 u61 61),Z2461,Z3760⟩,⟨(R u91 Z546 91),(R u98 Z1841 98),Z2730,Z3905⟩,⟨Z748,Z2077,Z3012,Z3981⟩,⟨Z1044,Z2311,Z3465,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4114 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u88 Z1162 88),Z2345,Z3589⟩,⟨(R Z351 u103 103),(R u34 (R u1 Z1666 1) 34),Z2541,Z3826⟩,⟨Z622,(R u34 Z1916 34),(R u127 Z2847 127),(R Z3929 u107 107)⟩,⟨Z795,(R u98 Z2157 98),(R (R Z3200 u30 30) u61 61),Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1277 91),Z2369,Z3668⟩,⟨(R u65 Z434 65),(R u98 Z1740 98),Z2627,Z3854⟩,⟨Z654,(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61),(R Z3949 u103 103)⟩,⟨(R u82 Z914 82),Z2228,(R u63 Z3267 63),Z4028⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4156,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u63 Z2402 63),Z3724⟩,⟨Z512,(R u34 Z1802 34),Z2681,Z3881⟩,⟨(R u94 Z714 94),(R u56 Z2031 56),Z2978,Z3968⟩,⟨(R u18 Z985 18),(R Z2271 u107 107),Z3341,Z4063⟩⟩,⟨⟨Z302,Z1490,Z2472,Z3764⟩,⟨Z565,Z1866,Z2739,Z3909⟩,⟨Z768,Z2096,Z3071,Z3990⟩,⟨Z1069,(R Z2325 u125 125),Z3495,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4118 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 (R u88 Z1216 88) 96),Z2354,Z3596⟩,⟨(R Z378 u24 24),(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34),Z3830⟩,⟨Z628,(R u98 Z1936 98),(R u56 (R Z2880 u55 55) 56),Z3933⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2163 98),(R u94 Z3221 94),Z4013⟩⟩,⟨⟨⟨Z175,Z4139,Z175,Z175⟩,(R u18 Z1290 18),Z2377,Z3683⟩,⟨(R u65 Z446 65),Z1751,(R Z2644 u123 123),Z3861⟩,⟨Z659,(R Z1984 u55 55),Z2958,Z3953⟩,⟨(R Z938 u27 27),Z2233,Z3317,Z4033⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4161,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1414,(R (R Z2430 u103 103) u107 107),Z3738⟩,⟨Z521,(R u98 Z1826 98),(R Z2699 u120 120),Z3885⟩,⟨Z725,(R (R Z2060 u103 103) u120 120),Z2992,Z3972⟩,⟨(R u82 Z1000 82),Z2276,Z3439,(R Z4081 u107 107)⟩⟩,⟨⟨Z309,(R u96 (R u94 Z1530 94) 96),(R (R Z2485 u80 80) u128 128),Z3774⟩,⟨Z587,Z1875,(R Z2751 u125 125),Z3915⟩,⟨(R (R Z774 u80 80) u95 95),Z2117,(R Z3094 u59 59),(R Z3994 u103 103)⟩,⟨(R u18 Z1095 18),Z2329,Z3506,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4123 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1242,Z2359,Z3633⟩,⟨(R Z401 u80 80),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨Z637,(R u98 Z1944 98),(R u56 (R (R Z2884 u24 24) u55 55) 56),Z3938⟩,⟨(R u82 (R u65 Z864 65) 82),Z2185,(R u63 Z3235 63),Z4020⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4144,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u94 (R u82 Z1319 82) 94),(R u63 Z2388 63),Z3703⟩,⟨(R u65 Z452 65),Z1764,(R u56 Z2652 56),Z3873⟩,⟨Z665,Z2016,(R Z2962 u123 123),Z3958⟩,⟨(R u91 Z952 91),Z2261,Z3325,(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1469 u30 30) u61 61),Z2457,Z3749⟩,⟨Z539,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z3897⟩,⟨Z736,Z2065,Z2998,Z3976⟩,⟨Z1023,(R Z2297 u61 61),Z3460,Z4085⟩⟩,⟨⟨Z320,(R u96 (R u94 Z1542 94) 96),Z2499,Z3791⟩,⟨(R (R Z612 u80 80) u92 92),Z1888,(R u56 Z2756 56),Z3919⟩,⟨Z779,(R u34 Z2128 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z3998⟩,⟨Z1146,Z2335,Z3539,(R Z4105 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
