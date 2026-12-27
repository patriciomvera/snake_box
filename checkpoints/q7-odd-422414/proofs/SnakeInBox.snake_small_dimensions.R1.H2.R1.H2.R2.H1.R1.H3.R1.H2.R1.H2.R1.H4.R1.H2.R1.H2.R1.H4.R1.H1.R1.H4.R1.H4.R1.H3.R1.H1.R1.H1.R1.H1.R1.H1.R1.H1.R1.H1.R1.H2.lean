import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1319549 : Store4 := (node (node (node (node (node (lf 1138823) (lf 15638012103) (lf 12483584058) (lf 1138823)) (node (lf 102814874558611) (lf 136904298930329) (lf 12885819456) (lf 102814874558611)) (node (lf 102816082665643) (lf 130307900334251) (lf 102816082665643) (lf 102816082665643)) (node (lf 66524279021593) (lf 3350935) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 900812294115631238) (lf 14027432139) (lf 105564793733166) (lf 900812294115631238)) (node (lf 35736342749201) (lf 1843297) (lf 13825163342) (lf 35736342749201)) (node (lf 12685025453) (lf 62129655578672) (lf 12685025453) (lf 12685025453)) (node (lf 68723839311901) (lf 15369109520) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 96216999387271) (lf 62128917192783) (lf 113261912113206) (lf 96216999387271)) (node (lf 123708011454617) (lf 893029) (lf 128657893703776) (lf 123708011454617)) (node (lf 106114751783085) (lf 68727597867123) (lf 106114751783085) (lf 106114751783085)) (node (lf 483359) (lf 95667980976156) (lf 483359) (lf 483359))) (node (node (lf 954848893111279762) (lf 16443449557) (lf 123157785346106) (lf 954848893111279762)) (node (lf 1368103) (lf 127558852591782) (lf 16643981424) (lf 1368103)) (node (lf 133603213598867) (lf 16712106216) (lf 133603213598867) (lf 133603213598867)) (node (lf 1679555) (lf 12885426206) (lf 1679555) (lf 1679555)))) (node (node (node (lf 1204363) (lf 14027399305) (lf 1335382) (lf 1204363)) (node (lf 8117414157133615939724) (lf 50583642456090) (lf 13826023502) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 1126029664987136202) (lf 129205167038635) (lf 129205167038635)) (node (lf 103916399583387) (lf 85771570872336) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 11476787339) (lf 15906611405) (lf 11677679662) (lf 11476787339)) (node (lf 35736342732825) (lf 123710025179297) (lf 13825343566) (lf 35736342732825)) (node (lf 97318524510375) (lf 63779392733234) (lf 97318524510375) (lf 97318524510375)) (node (lf 103916399665309) (lf 85772107743256) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 927820697673220230) (lf 123709085573325) (lf 15369420854) (lf 927820697673220230)) (node (lf 1400995) (lf 2007269) (lf 15033401440) (lf 1400995)) (node (lf 106114751783057) (lf 136905641320629) (lf 106114751783057) (lf 106114751783057)) (node (lf 1581121) (lf 13087506460) (lf 1581121) (lf 1581121))) (node (node (lf 100615582834835) (lf 48384350765078) (lf 12483166266) (lf 100615582834835)) (node (lf 100616656707719) (lf 136904835915977) (lf 100616656707719) (lf 100616656707719)) (node (lf 16443154611) (lf 136905574121688) (lf 16443154611) (lf 16443154611)) (node (lf 1745101) (lf 704542) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1597587) (lf 1663051) (lf 15436374118) (lf 1597587)) (node (lf 1318945) (lf 68725987057755) (lf 1876163) (lf 1318945)) (node (lf 129205167022219) (lf 1941613) (lf 129205167022219) (lf 129205167022219)) (node (lf 138001260109995) (lf 100065222246416) (lf 138001260109995) (lf 138001260109995))) (node (node (lf 13624500363) (lf 43985767284750) (lf 128654538260526) (lf 13624500363)) (node (lf 53328528744465) (lf 1013431976446263456) (lf 1876054) (lf 53328528744465)) (node (lf 792729753094504590) (lf 134706483716275) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 851282596235411612) (lf 102264782405656) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 7674638247921714299016) (lf 1008921229322158224) (lf 133053121708086) (lf 7674638247921714299016)) (node (lf 1417379) (lf 57181517430822) (lf 16242221170) (lf 1417379)) (node (lf 1466419) (lf 1117027413064843444) (lf 1466419) (lf 1466419)) (node (lf 106115489988768) (lf 15369207836) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 119307280507029) (lf 66526963769431) (lf 13087801408) (lf 119307280507029)) (node (lf 127005338427527) (lf 1117020815994978472) (lf 127005338427527) (lf 127005338427527)) (node (lf 1499191) (lf 138004951548090) (lf 1499191) (lf 1499191)) (node (lf 56630687899719) (lf 15435874334) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 11208351879) (lf 129206375243915) (lf 16644333688) (lf 11208351879)) (node (lf 53328528793629) (lf 123709890928797) (lf 16241942642) (lf 53328528793629)) (node (lf 8633913991695749628042) (lf 130307900154029) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126003273486385306) (lf 113259361976336) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 43432789811215) (lf 999913480378728590) (lf 11677958190) (lf 43432789811215)) (node (lf 106113677893777) (lf 133606435250403) (lf 1876058) (lf 106113677893777)) (node (lf 96218677297294) (lf 1126034063570387122) (lf 96218677297294) (lf 96218677297294)) (node (lf 532527) (lf 128653061865496) (lf 532527) (lf 532527))) (node (node (lf 14161207443) (lf 116562394103954) (lf 13087752250) (lf 14161207443)) (node (lf 1876137) (lf 127008828350631) (lf 15435956326) (lf 1876137)) (node (lf 133603213615283) (lf 66528238829624) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 1335326) (lf 1728707) (lf 1728707))) (node (node (lf 972865490711117960) (lf 136904298930389) (lf 123158187999296) (lf 972865490711117960)) (node (lf 11879653543) (lf 59380809154602) (lf 11879653543) (lf 11879653543)) (node (lf 12282380438) (lf 68727262117948) (lf 12282380438) (lf 12282380438)) (node (lf 927851487757353094) (lf 16643981342) (lf 927851487757353094) (lf 927851487757353094))))) (node (node (node (node (lf 1204359) (lf 13490512009) (lf 12886237248) (lf 1204359)) (node (lf 102814874558603) (lf 136903761928345) (lf 133053792796736) (lf 102814874558603)) (node (lf 96218878664843) (lf 138004481728715) (lf 96218878664843) (lf 96218878664843)) (node (lf 1531963) (lf 3326245) (lf 1531963) (lf 1531963))) (node (node (lf 9597722763) (lf 14832738507) (lf 13087653934) (lf 9597722763)) (node (lf 53328528793617) (lf 53332488683552) (lf 123159127523406) (lf 53328528793617)) (node (lf 15906250925) (lf 62129655382064) (lf 15906250925) (lf 15906250925)) (node (lf 106115557187765) (lf 9664593936) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 113811198697611) (lf 53331750412305) (lf 12214517814) (lf 113811198697611)) (node (lf 123708011454609) (lf 1876195) (lf 15033303136) (lf 123708011454609)) (node (lf 97318524526737) (lf 68727597867093) (lf 97318524526737) (lf 97318524526737)) (node (lf 450607) (lf 100066027552796) (lf 450607) (lf 450607))) (node (node (lf 1237015) (lf 14564368533) (lf 15369453626) (lf 1237015)) (node (lf 100617059377319) (lf 127008761233574) (lf 1015920) (lf 100617059377319)) (node (lf 6863008549520194945170) (lf 16712106200) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745091) (lf 548894) (lf 1745091) (lf 1745091)))) (node (node (node (lf 1335435) (lf 15638143177) (lf 1335386) (lf 1335435)) (node (lf 2214846487) (lf 50583642390554) (lf 1597526) (lf 2214846487)) (node (lf 102816082649227) (lf 1126029664987136170) (lf 102816082649227) (lf 102816082649227)) (node (lf 138001394393259) (lf 9663922192) (lf 138001394393259) (lf 138001394393259))) (node (node (lf 13624270987) (lf 8707854109071898132620) (lf 123156980039726) (lf 13624270987)) (node (lf 53328528777241) (lf 123709622460577) (lf 133054732320846) (lf 53328528777241)) (node (lf 97318524510351) (lf 63779392602162) (lf 97318524510351) (lf 97318524510351)) (node (lf 103916399599773) (lf 10200793112) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 114910844559501) (lf 123709085573321) (lf 126456051843126) (lf 114910844559501)) (node (lf 1466531) (lf 1892455) (lf 15436914790) (lf 1466531)) (node (lf 106114751766673) (lf 134706483601589) (lf 106114751766673) (lf 106114751766673)) (node (lf 106115557105825) (lf 113260167282716) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 100615582834823) (lf 48384350666774) (lf 133053390143546) (lf 100615582834823)) (node (lf 127005875314855) (lf 136904835915945) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058197) (lf 16846315755) (lf 12685058197) (lf 12685058197)) (node (lf 1876173) (lf 737310) (lf 1876173) (lf 1876173)))) (node (node (node (lf 873787397950750854) (lf 58829979639883) (lf 15704809578) (lf 873787397950750854)) (node (lf 18144022470681) (lf 53332555816989) (lf 15436636262) (lf 18144022470681)) (node (lf 6862972516324592599178) (lf 68727060930667) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 846779546229620890) (lf 102264245534736) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 918828892453707914) (lf 43435675926542) (lf 11677859886) (lf 918828892453707914)) (node (lf 53330676293649) (lf 1013430876934635680) (lf 15704342614) (lf 53330676293649)) (node (lf 96768768688294) (lf 138005018599603) (lf 96768768688294) (lf 96768768688294)) (node (lf 864795044384964764) (lf 105563317338136) (lf 864795044384964764) (lf 864795044384964764))) (node (node (lf 7674638256168252850312) (lf 1008921229187940496) (lf 136351656640566) (lf 7674638256168252850312)) (node (lf 1482915) (lf 56631426072614) (lf 16644874360) (lf 1482915)) (node (lf 102816619602099) (lf 2039929) (lf 102816619602099) (lf 102816619602099)) (node (lf 12953452704) (lf 136349911810076) (lf 12953452704) (lf 12953452704))) (node (node (lf 119307817394327) (lf 53332287348761) (lf 113262583201856) (lf 119307817394327)) (node (lf 127005875298439) (lf 1925227) (lf 127005875298439) (lf 127005875298439)) (node (lf 100617327796375) (lf 68727329366109) (lf 100617327796375) (lf 100617327796375)) (node (lf 56630687948871) (lf 15704342558) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 11208417415) (lf 129206509461643) (lf 1335420) (lf 11208417415)) (node (lf 18144022437905) (lf 121510263619740) (lf 16644595832) (lf 18144022437905)) (node (lf 11879686315) (lf 130307833233580) (lf 11879686315) (lf 11879686315)) (node (lf 1126002723126591642) (lf 9664380944) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 43433863553039) (lf 999913480378695822) (lf 102266795671606) (lf 43433863553039)) (node (lf 123708011454621) (lf 8634112179769926238370) (lf 1015898) (lf 123708011454621)) (node (lf 1450033) (lf 1099011914909499570) (lf 1450033) (lf 1450033)) (node (lf 532511) (lf 136349643374616) (lf 532511) (lf 532511))) (node (node (lf 12013756563) (lf 14564368595) (lf 113262180548666) (lf 12013756563)) (node (lf 1482925) (lf 127558852821190) (lf 15704391786) (lf 1482925)) (node (lf 102816619585683) (lf 66527433523256) (lf 102816619585683) (lf 102816619585683)) (node (lf 1859779) (lf 11677319198) (lf 1859779) (lf 1859779))) (node (node (lf 1269787) (lf 123709622493337) (lf 15369502784) (lf 1269787)) (node (lf 15637749927) (lf 58830449360938) (lf 15637749927) (lf 15637749927)) (node (lf 12282282134) (lf 68726725247036) (lf 12282282134) (lf 12282282134)) (node (lf 1035937878814244998) (lf 1015838) (lf 1035937878814244998) (lf 1035937878814244998))))) (node (node (node (node (lf 1335431) (lf 14564335817) (lf 1597603) (lf 1335431)) (node (lf 85772310036618) (lf 1008925627771322520) (lf 136352327729216) (lf 85772310036618)) (node (lf 129204361732267) (lf 138004481728683) (lf 129204361732267) (lf 129204361732267)) (node (lf 103916399648939) (lf 3342661) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 11476770955) (lf 15906480331) (lf 113261375242286) (lf 11476770955)) (node (lf 53330676293663) (lf 53332488618016) (lf 15369617486) (lf 53330676293663)) (node (lf 15906349229) (lf 62129386946608) (lf 15906349229) (lf 15906349229)) (node (lf 106115557187757) (lf 133050571571216) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 113811198697607) (lf 62127843434513) (lf 12214550582) (lf 113811198697607)) (node (lf 1008894837687255184) (lf 1908965) (lf 133055940280416) (lf 1008894837687255184)) (node (lf 106114751783081) (lf 68727597867061) (lf 106114751783081) (lf 106114751783081)) (node (lf 450591) (lf 102265050841116) (lf 450591) (lf 450591))) (node (node (lf 47830836387863) (lf 16443482325) (lf 126456320278586) (lf 47830836387863)) (node (lf 96218610196615) (lf 1908841) (lf 16644014200) (lf 96218610196615)) (node (lf 8929061900174174208146) (lf 136905574121688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1679561) (lf 1597470) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1597579) (lf 14564270217) (lf 15033720928) (lf 1597579)) (node (lf 2080595991) (lf 50033282596890) (lf 1597530) (lf 2080595991)) (node (lf 129205167055019) (lf 1126029664986939562) (lf 129205167055019) (lf 129205167055019)) (node (lf 138001394393243) (lf 10939924496) (lf 138001394393243) (lf 138001394393243))) (node (node (lf 11476885643) (lf 1695823) (lf 15369355310) (lf 11476885643)) (node (lf 53328528777233) (lf 1013431976714764496) (lf 13825441870) (lf 53328528777233)) (node (lf 97318524477583) (lf 63228495937586) (lf 97318524477583) (lf 97318524477583)) (node (lf 106115557138589) (lf 95667712540696) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 114910844559497) (lf 941365585509941392) (lf 128655075131446) (lf 114910844559497)) (node (lf 1859747) (lf 57181517660230) (lf 15705350250) (lf 1859747)) (node (lf 106114751733905) (lf 136905641074869) (lf 106114751733905) (lf 106114751733905)) (node (lf 12953551024) (lf 10469720092) (lf 12953551024) (lf 12953551024))) (node (node (lf 83573018345606) (lf 47834259308566) (lf 136351925076026) (lf 83573018345606)) (node (lf 100617059360903) (lf 136904835670185) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443220149) (lf 16846315707) (lf 16443220149) (lf 16443220149)) (node (lf 1026937276964864194) (lf 15033171998) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 11208302727) (lf 129206509478091) (lf 1335408) (lf 11208302727)) (node (lf 18144022470673) (lf 68725718605853) (lf 15705071722) (lf 18144022470673)) (node (lf 8633859947400709554314) (lf 68727060930637) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1126003273486450858) (lf 105562780467216) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 1171471) (lf 999913480378728646) (lf 133052584837166) (lf 1171471)) (node (lf 106113677893785) (lf 1859683) (lf 16643981398) (lf 106113677893785)) (node (lf 96768768688270) (lf 1126034063570518226) (lf 96768768688270) (lf 96768768688270)) (node (lf 532539) (lf 10201251864) (lf 532539) (lf 532539))) (node (node (lf 10403111059) (lf 1728595) (lf 12214829110) (lf 10403111059)) (node (lf 1417385) (lf 128108608643239) (lf 1876092) (lf 1417385)) (node (lf 100617462112403) (lf 66528238960728) (lf 100617462112403) (lf 100617462112403)) (node (lf 1630403) (lf 10469998620) (lf 1630403) (lf 1630403))) (node (node (lf 720660063086346376) (lf 66526426882073) (lf 12885606464) (lf 720660063086346376)) (node (lf 6715398561535624495238) (lf 59380809351242) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100617260679318) (lf 68727262249052) (lf 100617260679318) (lf 100617260679318)) (node (lf 113812943986823) (lf 917534) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13355901063) (lf 927853687049044106) (lf 100067235512366) (lf 13355901063)) (node (lf 35736342749209) (lf 15101321423) (lf 1597564) (lf 35736342749209)) (node (lf 12684992683) (lf 130307430383788) (lf 12684992683) (lf 12684992683)) (node (lf 1548349) (lf 9664413712) (lf 1548349) (lf 1548349))) (node (node (lf 43433863667727) (lf 999912930287337614) (lf 105565330604086) (lf 43433863667727)) (node (lf 106113677861009) (lf 8929260084949279064226) (lf 15369764960) (lf 106113677861009)) (node (lf 62125695688721) (lf 1126033512673722546) (lf 62125695688721) (lf 62125695688721)) (node (lf 483383) (lf 10469228572) (lf 483383) (lf 483383))) (node (node (lf 14161240211) (lf 14832804051) (lf 12482953274) (lf 14161240211)) (node (lf 1876149) (lf 127558852821158) (lf 136355146301546) (lf 1876149)) (node (lf 133603213631667) (lf 136905641238745) (lf 133603213631667) (lf 133603213631667)) (node (lf 11953940565911115726914) (lf 12214255646) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 50029859676187) (lf 136903762026649) (lf 126456722931776) (lf 50029859676187)) (node (lf 15637815465) (lf 138004616012003) (lf 15637815465) (lf 15637815465)) (node (lf 100617260679318) (lf 2056415) (lf 100617260679318) (lf 100617260679318)) (node (lf 14027399367) (lf 11678277678) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1597575) (lf 15638077641) (lf 13825761358) (lf 1597575)) (node (lf 1286173) (lf 50583642456138) (lf 12885917760) (lf 1286173)) (node (lf 102815948431499) (lf 129207851638955) (lf 102815948431499) (lf 102815948431499)) (node (lf 138001394393267) (lf 83572547584016) (lf 138001394393267) (lf 138001394393267))) (node (node (lf 10403045515) (lf 15906513101) (lf 11677646894) (lf 10403045515)) (node (lf 18143888220177) (lf 53332220182560) (lf 128656685744206) (lf 18143888220177)) (node (lf 1433647) (lf 63779392733266) (lf 1433647) (lf 1433647)) (node (lf 106115557187741) (lf 136349106503696) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 783705509597364358) (lf 62128917192721) (lf 123157516910646) (lf 783705509597364358)) (node (lf 1368227) (lf 1941733) (lf 136354475212896) (lf 1368227)) (node (lf 97318524493969) (lf 136905641320661) (lf 97318524493969) (lf 97318524493969)) (node (lf 385055) (lf 105563585773596) (lf 385055) (lf 385055))) (node (node (lf 47832447000599) (lf 48384350765126) (lf 128655343566906) (lf 47832447000599)) (node (lf 127005338443943) (lf 66528037642343) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058227) (lf 16712007896) (lf 12685058227) (lf 12685058227)) (node (lf 1745097) (lf 13825064990) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1335443) (lf 15638012041) (lf 1876131) (lf 1335443)) (node (lf 144132232251097102) (lf 1810525) (lf 15033983072) (lf 144132232251097102)) (node (lf 129204361715851) (lf 1126029114627145898) (lf 129204361715851) (lf 129204361715851)) (node (lf 102816351084699) (lf 95667175669776) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624369291) (lf 43985767317518) (lf 126455514972206) (lf 13624369291)) (node (lf 53330676293661) (lf 1013431976714764448) (lf 15033172054) (lf 53330676293661)) (node (lf 96218744414351) (lf 138005152948403) (lf 96218744414351) (lf 96218744414351)) (node (lf 106115557073053) (lf 100065759117336) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 114910844690577) (lf 1008921229322190992) (lf 12214730806) (lf 114910844690577)) (node (lf 10773348927599370633250) (lf 57181517660198) (lf 1876080) (lf 10773348927599370633250)) (node (lf 797232803100295312) (lf 1103514964915290292) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12953551008) (lf 123155772080156) (lf 12953551008) (lf 12953551008))) (node (node (lf 1253401) (lf 1777753) (lf 12483264570) (lf 1253401)) (node (lf 127005875364007) (lf 1049465172316979368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098981675319574676) (lf 16846250171) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1630279) (lf 1875998) (lf 1630279) (lf 1630279)))) (node (node (node (lf 10134610055) (lf 113813212455051) (lf 16241680498) (lf 10134610055)) (node (lf 35736342749213) (lf 68725987057693) (lf 1597552) (lf 35736342749213)) (node (lf 8633913990596238000266) (lf 68727060930605) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1126003273486450842) (lf 13087408144) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 25840603766799) (lf 936862535504150670) (lf 136351119769646) (lf 25840603766799)) (node (lf 123705863938201) (lf 63229100089443) (lf 15033172058) (lf 123705863938201)) (node (lf 96768768655502) (lf 1126034063570518194) (lf 96768768655502) (lf 96768768655502)) (node (lf 532535) (lf 123155503644696) (lf 532535) (lf 532535))) (node (node (lf 12013723795) (lf 63228026216531) (lf 105565599039546) (lf 12013723795)) (node (lf 1482921) (lf 128108608413863) (lf 128658296356966) (lf 1482921)) (node (lf 133602945179827) (lf 66528238960696) (lf 133602945179827) (lf 133602945179827)) (node (lf 1663171) (lf 286750) (lf 1663171) (lf 1663171))) (node (node (lf 972865490711134356) (lf 66526963769369) (lf 12885639232) (lf 972865490711134356)) (node (lf 8486285992611741450374) (lf 59380809351210) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12282380454) (lf 68727262249020) (lf 12282380454) (lf 12282380454)) (node (lf 127007486173319) (lf 16241279006) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 13356032135) (lf 1053954476615417994) (lf 102266258800686) (lf 13356032135)) (node (lf 53328528793625) (lf 15034212558) (lf 13825130574) (lf 53328528793625)) (node (lf 15906218155) (lf 62129655578704) (lf 15906218155) (lf 15906218155)) (node (lf 68723570860061) (lf 123154966773776) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 96216999387275) (lf 1712209) (lf 13087719478) (lf 96216999387275)) (node (lf 123705863905425) (lf 8929278099347788546210) (lf 126458870415456) (lf 123705863905425)) (node (lf 62126769446929) (lf 2007157) (lf 62126769446929) (lf 62126769446929)) (node (lf 483375) (lf 10940022812) (lf 483375) (lf 483375))) (node (node (lf 14161436819) (lf 16443416787) (lf 12482986042) (lf 14161436819)) (node (lf 1026919682631073954) (lf 1044962122311188646) (lf 16241279088) (lf 1026919682631073954)) (node (lf 133602945163411) (lf 136905574121688) (lf 133602945163411) (lf 133602945163411)) (node (lf 1646787) (lf 12482723870) (lf 1646787) (lf 1646787))) (node (node (lf 50031738740763) (lf 136904298930377) (lf 128655746220096) (lf 50031738740763)) (node (lf 1400875) (lf 130307900334283) (lf 1400875) (lf 1400875)) (node (lf 66524816023577) (lf 2048222) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270279) (lf 12215148598) (lf 14564270279) (lf 14564270279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e2273c20503d9 0xd52274c23d03fa 0x38416744eb85ce 0x13be07d82f089db) (w 0x139e11d822109cd 0x5ea278c10d0271 0xa9a279c06b01da 0xf82058c2470162)) (q (w 0x8f221ec43d038a 0x2841cf44e789ce 0x58400940a1814a 0xb9c16844f58196) (w 0x4d4015830c85a3 0x13e607782dc89ef 0x13ee24381a708dd 0x122e24584090025))) (q (q (w 0xb24269828106d1 0x6f41ef4369858a 0x12342058012837b 0x106c24e80128817) (w 0x11c42018012891b 0x103424780128807 0x11642008012881b 0x7741c083848803)) (q (w 0x9240f641dd8706 0xe0e20780128703 0xe160da81c107c1 0xffe21f83ff0025) (w 0x742207c1030269 0x3ec06f443f8282 0x13f60a080de891f 0x13fe26a841b0872)))) (q (q (q (w 0x13fe27f81450871 0x1026258840901bd 0x106e26a841b01bd 0x12c608580430271) (w 0xf72280c0270271 0x51427e41b7836e 0x73408d819489fb 0xd242474503834a)) (q (w 0x31c1b183670592 0x65c0168194891f 0x141e08681328a0b 0x14261b7810d0619) (w 0xdfa285c2b90615 0x95c1f5450d853a 0x3f406f450f87ee 0x4841b1836702da))) (q (q (w 0x31c06581768a23 0xa041b485110a27 0x3040e781d306a6 0x8d4015804686d3) (w 0x7540fd40478476 0x14560b381768a23 0x145e1ed81c1083d 0x145c0e381bf07bd)) (q (w 0x3bc28a84fc837f 0x3bc17045138a26 0x146e07781388a33 0xf941ef84b10025) (w 0x143e1b6850e8a3b 0xf6a28fc2570905 0x10820dcc3e10372 0x6e60dc81bb038e))))) (q (q (q (q (w 0x14860ea81db05c5 0x148e1f882d107e9 0xdf408585010331 0xff421180128a03) (w 0x122420380128a4b 0xfdc15b83f2880f 0x148e29183f88913 0x149e021810b0269)) (q (w 0x592294c0c701ed 0x4da295c169065e 0x652296c0e3028a 0xd82297c1a302a6) (w 0x5e2298c2c50592 0x14d6034853382b6 0x8f4102822104a5 0xc3415f45378476))) (q (q (w 0x10da29cc00d005e 0x12da29dc42704e2 0x12de1e784c9052a 0x14f608e81250619) (w 0x89e16382270639 0x94e0f381e904a5 0x8ea1acc34106b1 0xc4c17b41f783ee)) (q (w 0x14fe173831e85ef 0xfe22a0c31306e9 0x38416945438682 0x83610680208a8b) (w 0xde22a1c54307f5 0x7f42884547833e 0x69408d81cc83fb 0xdea08cc119022a)))) (q (q (q (w 0x7411d45498626 0x8f40fe82388a97 0x153608d811683fb 0xde217dc2b705f5) (w 0xa5c1bc454f833a 0x33416182bc8aa3 0x154e14b8374857b 0x1556016802f061d)) (q (w 0x4d22abc2470649 0x4d22acc11d0242 0x4ec191455b81f2 0x157e18983228abb) (w 0x7b22b0c2d10909 0xbec23e427f84fe 0x158e1b1848485f7 0xd9a2b2c2e70641))) (q (q (w 0x43c09c456781fa 0x92e12583808ad3 0x5f21c0c36f0611 0xb9c192456b82ba) (w 0x15be0ae819a8adb 0xde2067c1dd019d 0xa541bd41dd867e 0xaee16182ba8ae3)) (q (w 0xa9a2b9c1ff03f1 0x5740bc4575848e 0xdb40ae833c8aef 0x15ee16c82bc8af3) (w 0x13f42bec15502f1 0x15fe12b828889fb 0x73a17ac31305e9 0x9e413f4581816a)))))) (q (q (q (q (q (w 0x84c03e828a84ff 0x5a40b681948b07 0x161e1b6837e8b0b 0xe1e1c380950751) (w 0x11a2adc55b0271 0xcda023c23b0032 0xd9c1a8458982ba 0x96419a833d02d2)) (q (w 0x7e42b981e70402 0xbc22c5c2b906d6 0xd8c178458d868e 0x7b42c6833504b6) (w 0xc7a2c7c0fb06d6 0x108c12c45918482 0xcf40b483508b27 0x79c1748593066a))) (q (q (w 0x10b416d82e30b1e 0x163e15c836b0846 0x163a2c9c29106e9 0xc3c10d82190b16) (w 0xae41b58423085a 0x14f418e42198012 0x9aa2c7c1cf0b17 0x9d4135459580c6)) (q (w 0x914219459783e6 0x166e0e283da8b33 0xa4421c459d883a 0x168604f859f8546) (w 0x244052858f0841 0x168e14982a28b1f 0x16961b581110add 0x6fa2d3c14d03a5)))) (q (q (q (w 0x3e429445a58b4a 0x16ae2d2859c8b53 0x1b22d6c15d037d 0x162c0ca45af8182) (w 0x6fc0f4836b02ba 0x16742d5802d085a 0x6640ce83768b17 0x10e42d283fd02c6)) (q (w 0xcd419e833f0696 0x162c018802f05fe 0x162e188836b0012 0x66a2d2c1f304d5) (w 0xdac27a833d0602 0x10a42c9842a8b57 0xa5c15145b1853a 0x108c2d581be8b67))) (q (q (w 0x16d602a81788b57 0x166c20e815f0b56 0xff4211858b0026 0x10e42d8821c82bf) (w 0x16841ed458b867e 0x9f421583ad0852 0xd1c1b1826f04fe 0x166e0f48423085a)) (q (w 0xdac216858f0b3d 0x163e1ed842903d2 0x163a2cfc1a70b01 0x163e14e842b0a76) (w 0x6541a5853d01bd 0x15ac180833901d2 0xc061b5857902ba 0x6fc21683fd0b2a))))) (q (q (q (q (w 0x1ac18081be8ad7 0xff42b58275075a 0x71420e4301885a 0x109c0f983db0602) (w 0x166c21b858f084a 0x162a180c42f02be 0xbfc19a81e90846 0x4188836b0602)) (q (w 0x7c16e42ff82be 0xc7406a858d05b6 0x7a41b582b9066a 0x57e216815f05fe) (w 0xdfa17fc4eb0865 0xb9c166430186d6 0x57c180456b8866 0xcfc188859282bf))) (q (q (w 0x15ac217458b8872 0x13d608884f48ad7 0x44e0b180090225 0x10920b1c2ff085d) (w 0x73a17fc56b03e6 0xcfc1ba458d8182 0x164e00e817a8b1f 0x8da2c7c58f0671)) (q (w 0x16b42ce41fb83f6 0xdac148858f0b37 0x14a22c7c4390622 0x14a60bb81790036) (w 0x10742a2c54502ed 0x166c19e82b5038a 0x10941ed842703e6 0x163c2158301053a)))) (q (q (q (w 0x163e214842f06d6 0x7c07584f50225 0xd4417582db05ba 0xcf4187816901be) (w 0xc642c782b9066a 0xff40af81ed044a 0x44e1b58423085a 0x7b413f825f06c5)) (q (w 0x7142bb841c82bf 0x96402c83db037e 0x7a4089842309eb 0x2940e884208aef) (w 0x48c09282a30122 0xf6c2168291063a 0x10a41b1853b0872 0x15dc0f6825b04be))) (q (q (w 0x2960898423085a 0x108621181e909e9 0x166415980bf071d 0xc7c14e8425047e) (w 0xb9c1338275075a 0x57c12d825d086e 0x108c216857703da 0x10cc08982550622)) (q (w 0x109c14e842503e6 0x10bc18080a50856 0x47c108830e817f 0x9640f4831d050e) (w 0x13d6175836684cf 0xd240f6831901bd 0x3ac16e431984be 0x17c133457785d6))))))) (q (q (q (q (q (q (w 0x9541b5858b066e 0x10e414880bf0572 0x99e21684230226 0xcdc16d82eb0631) (w 0xdac001805f03f2 0x410c42eb8572 0xc7408f830f043a 0xa74175825903d2)) (q (w 0xae41b582670856 0x10b42118113017e 0x866214830107fa 0xb6c16e801f03f1) (w 0xb6c27782e2803f 0x9640f4831c84cf 0x7e4178800301aa 0x108c180829d003e))) (q (q (w 0xae410c82670226 0x294215842d017e 0x2fe03d828a814b 0x15e40ae82b50a89) (w 0x3ec1774113837e 0xa12133c3670433 0x6c24780130a6a 0x424088817902ee)) (q (w 0x71420e81bf02ba 0xa7410a83db061a 0x108c0f6836b07fa 0x107210ac0a5085a) (w 0x7cc1ed81c50226 0x10bc2138215084a 0xa4421441138602 0xb6e2b58436842b)))) (q (q (q (w 0x5e406b801b01ed 0x57419c835102ee 0xf6c0df81c5083a 0x44c1b5842d07fa) (w 0x27e04f82a281ef 0xeb2089c2910549 0xd8c137827d013e 0x3dc1a3829107b6)) (q (w 0xb940f982cc813f 0x9fc14e835f084a 0x108c216809f0856 0xd1c19a82b503d2) (w 0x109c180836b01ee 0x27e2148439085e 0xb9c166c27506a9 0xc6606081b885d7))) (q (q (w 0xc2c18480310439 0xdac2cd8338866b 0xad417f842e868f 0x10dc211829d066a) (w 0x10ac29d816285ff 0x109c1a3833f05fe 0x10dc18081e906d6 0x27e05280f7013e)) (q (w 0x27c15c859b0679 0x30c0dc409f86d6 0x58e03e828881ef 0xbfe0bc801b02ed) (w 0x108c216815f05b5 0xa74212842f03e6 0x166c19b82b506fe 0x108c0f6825f06d6))))) (q (q (q (q (w 0x57e213809f085a 0x15ea15ec1db0579 0x33415d42db83aa 0x59606581648577) (w 0x96207ac0c701e9 0xb241a7425983b2 0xafe06682be866b 0x45a0fcc1d503f1)) (q (w 0x32408a41178192 0x8760eb821c822b 0x87a1a3c2c906a1 0xb14177421f83ae) (w 0xbc616282f085df 0xc6a18ec2c70639 0x32c295431b858e 0xd46064854c869f))) (q (q (w 0x142a0eac1d50ae5 0x32408c435f86d6 0xff600784fc8233 0x14e220ec3d90a39) (w 0x31c00944ef819a 0x34e0698012818f 0x4a066c0cd0025 0x32c00940c98192)) (q (w 0x34606880128197 0x4a1ecc3d90025 0x105c00944118822 0x105620a8012882f) (w 0x4a1dfc3bf0025 0x104c00944198832 0x4e1c680128827 0x37a002c00501bd)))) (q (q (q (w 0x3c06f400b8016 0x37e20280de801f 0xaea1c1c4910705 0xb0c15f42bb83b6) (w 0x3360ed80cc857f 0xf6206fc49101bd 0x124c208438d87ca 0x101624c841687b3)) (q (w 0xefa208c4970829 0x126c20c43bf8792 0x104e24a84128793 0x13ba009c3970025) (w 0x10840af4397805a 0x5e407a415f813e 0x17c0fc82e301f6 0x7a412c800300b2))) (q (q (w 0xc0414e801f043a 0xae41af83090062 0xdac052809f02be 0x161c0df401f8846) (w 0x27e1b681be80bf 0x29600580050195 0x45207ac02d0229 0x1740cd8197023a)) (q (w 0x84c146415f8012 0xcdc12f833c851b 0xcf40af825884bf 0xbd20afc59b037e) (w 0xad417a42b98426 0xd7e0cf857085eb 0x84c2cd82f504bd 0x105614a858285eb)))))) (q (q (q (q (q (w 0x10b40f682f50865 0xa74212837d0846 0x7c218805f0852 0xad415c405f8872) (w 0xdfc14e815f084a 0x10cc218805f03d2 0x14292401f803e 0xce202fc00b001e)) (q (w 0x914117415f84aa 0x48407e805e8573 0x27c00f843885eb 0x95c0b1401f8852) (w 0xa3c21383db013f 0x10d421482990782 0x7c211842d03da 0x10c41b7841e8533))) (q (q (w 0xde41ba819f0626 0x22402581d0882f 0x2ec159824d034e 0x1f420f83c10372) (w 0xa241ed807b00fe 0x95c14c837f053a 0x9a2025c01f086a 0xf6c13a807f80ca)) (q (w 0x73a044c0b7075a 0x6fc0dc80b7834e 0x12c14a83c10112 0x10d412b84370872) (w 0xf6a025c427003e 0x31a03fc42700fe 0x9bc03f40898032 0x109c12b827b075a)))) (q (q (q (w 0x108c21681ed00ff 0x12e025801f086a 0x13aa126c33f064d 0x12c214427b8682) (w 0xc9e18983768097 0x23a1bbc0fd03a5 0xa5420b441980fa 0x2ec1e084390682)) (q (w 0x10d421b81b90866 0xa641be82af003e 0x151a025c4290096 0x1fc0254299852a) (w 0x10d4211842d03da 0xc54067404b803e 0x4840a7407f862e 0x10a2067c1d3039e))) (q (q (w 0xd3417a404b8096 0xd9c1b181d3039e 0x12c13c842d0372 0x12e211842d03da) (w 0x2ec1e0829502c5 0x58e21483db0372 0x10d40b18257084d 0x10e4214804b003e)) (q (w 0x12e19f8362803f 0x17a0b1c0bb0371 0xad4194405f885a 0xbd612a828884f3) (w 0xb7218ac3410a81 0x66218bc2e30402 0xdfa20bc1110106 0x42418e441f86de))))) (q (q (q (q (w 0x6621c0c30f0702 0x5da210c1a50212 0x84c117449182ba 0x124e14b82a4845f) (w 0x7b224ac2410549 0xd8a13ec28304fa 0x54c0cb4283866a 0x7a400f44998352)) (q (w 0x35c19a41e983ce 0x740ea449b85de 0x13be1a4836283ab 0x65a27ec29f06fd) (w 0x6940e6450b82ba 0x14ae0ae85288a3b 0xa9229cc33f06c1 0x65a29dc247015a))) (q (q (w 0xa411c454582da 0x15361a083788a8f 0x66a190c13b0641 0x544196416182c2) (w 0x15ce12b82688ad7 0xa2a2bdc1ef04d9 0x92413f458b8526 0x9fe12384928493)) (q (w 0xd842c7c2610669 0x168602a806c8b33 0xb3a2d5c29706f5 0xd0c03f45ad856a) (w 0x91c152407f868a 0xf040a68099071e 0x6fc0d181a700be 0x8540e9812107b6)))) (q (q (q (w 0xa8a1a1c433039e 0x10e421583430122 0xeb41398426868b 0xa94123838f017a) (w 0x12c1bc45b18122 0x10cc2d883448097 0x85421c842b0686 0x31a10ac42b0872)) (q (w 0x6621a1c01b00b2 0x4340cd43458216 0x16c614884448857 0x1124007800b07fd) (w 0x16e614982888b6f 0x4da2dbc0050b6d 0x70421d45bb8082 0x96e12d82588b7b))) (q (q (w 0xd4609b83510271 0x87a2dfc1170265 0x89410e45c18442 0x16da2e1c30f0616) (w 0x6b40e744498892 0x39e07381328b6f 0x16e0cc805b0329 0x171622782450721)) (q (w 0xef22e3c2130515 0x126c1b145c9815a 0xb94192449b86ce 0x15ae2b5817c8b97) (w 0x173609081670365 0x8ea2e7c0570195 0xadc16945c18b82 0x174e077817a8ba3)))))))) (q (q (q (q (q (q (q (w 0x175606480c70271 0x8e22ebc53109a5 0xc4c17c4217842e 0x1766092831c85f3) (w 0x14422edc2010a21 0xadc19445dd83fe 0xc2c112830e8bbf 0xec01e838a844b)) (q (w 0xf9c01b8398807b 0x9141924037807a 0x71c0e183dc807b 0xf8405183948387) (w 0x17640cc432588f2 0xd922ecc2250616 0x11b21b2c205040e 0x10ec22b846106d2))) (q (q (w 0x14202443b8762 0x122f0c4d10016 0x2922f1c1450282 0x45a2f2c1450282) (w 0x179e0998117823a 0x10022f4c3ef001d 0x17ae231800b000a 0x17b600580050815)) (q (w 0x4ca0dec1bd07b9 0x2c00280c9018e 0xfbc00545ef81be 0xfbc00245f1871a) (w 0x7142f4c5e90be2 0x9c04444498892 0x16f2044c1350266 0x3c2f545bd838a)))) (q (q (q (w 0x16f62de81bc8bd7 0x2220e1c1c30b39 0x3c2f7459d80b6 0x16762ce81988bdf) (w 0xf941f785ef0202 0x10f40dd81b68be3 0xcae12b832a836f 0xd5a21ec2450abd)) (q (w 0xfe40ae83f70a86 0x17ce007840286af 0x11ec080810b000a 0x1400585f28beb) (w 0x1ac0be45f388f6 0x95c23a417d81da 0x77614a81dc8bef 0x12022fcc2970a99))) (q (q (w 0x7cc16945fb887a 0x8be121822e8bfb 0xc2a0fcc31703f1 0x7cc23a45ff84f2) (w 0x91c254460188fa 0xa4c1ea42438486 0xa4c2bf43d58522 0xe4c2ba84688c07)) (q (w 0x181e1b785c28c0b 0xf541e682970975 0xf561b78114879b 0x17a425dc1a3039d) (w 0x182e0a280de8c13 0xffe1ff81c50719 0x181a089c2470225 0x9cc1514607821a))))) (q (q (q (q (w 0x57e19f815e8c1b 0x183e0f281e70535 0x111a1e6c3cd096d 0xfd2223c3ed038a) (w 0xfa2227c44f038a 0x9bc15744b784ea 0x12ec22442af851e 0x6dc0e18141028a)) (q (w 0x17a407285ba8977 0xf94080810b0192 0x10401f80c68b77 0xf942dd81350266) (w 0x6dc25d81d28083 0x51c06b80408977 0xdb415f82dc8b77 0x6c09b461186de))) (q (q (w 0x18562e78613802e 0x17c230bc17b02ee 0x48c06a80db06de 0x7741f545f1824a) (w 0x1741de83fb0672 0x67409081ab0112 0xf940ae81950336 0xd8c105821880bb)) (q (w 0x79c133408986c2 0x776044833504c2 0x93e12781e504a1 0x65a128c12902ed) (w 0x5a40b68585005a 0x3bc280426786fa 0x47c091813287cb 0x186619882bc823f)))) (q (q (q (w 0xca20f6c22103d9 0x1142e742218912 0x4dc0bb817b0086 0x67c2a483f48c37) (w 0xa441f5419f852a 0x187e09085e88c3b 0xfe2310c3210399 0x9bc311c27106ce)) (q (w 0x2e401280328c4b 0x794101805300a2 0x11b413a83b0804b 0x14610382f08067) (w 0xfe2029c1830b79 0x5b430f4203896e 0xfe41b181cf03a6 0x9bc1d583e904ea))) (q (q (w 0x9d41db461f8382 0x9cc26343b784e2 0xed21dbc3b70776 0x74a1dac4af04ee) (w 0xe1430f83bb828a 0x187e10382ee895f 0x12d2313c2110515 0x5da1dac3b7076a)) (q (w 0x3b403643b782d2 0xee2315c0590c53 0xcf21dcc4c104e6 0x155c1c5433d8576) (w 0x7341fa813b0292 0xcfc148854f0aaf 0xa4099454f85ca 0xfb42a783fa8c5b)))))) (q (q (q (q (q (w 0x9dc1fc836306ce 0xfac1d5826f07da 0x70414c83bc84ef 0x15c0b24299867e) (w 0xfea0b2c17b02ee 0xfac13783630532 0x12bc1c282770176 0x7041d582030382)) (q (w 0x82101c183037e 0xa6c15942778412 0x840f281e70412 0x5ac03b807900d6) (w 0x5040a485e9035a 0x3040e781d3028a 0xfa410786228413 0x1dc03c806b0042))) (q (q (w 0x5040a485e902d6 0xfb40e781d3028a 0xfea107c26f0412 0x155c19f819d0aa2) (w 0x18941fc82e506c6 0x2d41de83e904e2 0x9bc10483ed041e 0x7041f081bd0406)) (q (w 0x6d60c181bf036a 0x2d41c5827f0779 0xfa20dec091017a 0x6b42f480fd0c4a) (w 0x80e0e781d3035e 0x8260d781ad0bd1 0x4da087c10f09ed 0x18c2b9420f8c5a)))) (q (q (q (w 0x9fe0db826f02f2 0xa660b2818702ed 0x12be07e80fb026d 0x13de2ed861f0475) (w 0x7960f2821f09d1 0x173a10fc1c507e5 0x13a60cb81990216 0x2841c580b307d9)) (q (w 0x2ce0ed82be8143 0x8620ecc1d90685 0xdbc2104219858a 0x2860508324857f) (w 0x105a162c0b50b6d 0xdb40b0432586de 0x29600780a482c3 0xe021a1c2c3072d))) (q (q (w 0x14c4044438186de 0x1fe160807e8113 0xc2418580310439 0x29606f80a4843b) (w 0x1472160c55b09ed 0x118c2f543978246 0x97c1a38336882f 0x45e08b813084bf)) (q (w 0x16ca19bc1490b89 0x4430b4347836a 0xd7c1f54421871a 0xb3e17282ce86bf) (w 0x7ae0f582c70439 0x5ea10ec5590399 0x83c21084f7802e 0x3bc10c4421826e))))) (q (q (q (q (w 0x59c1b0836502ee 0x15c1c6436582da 0x153e0bd817709ee 0x43c14a854907e5) (w 0x30c14e804907d6 0xfd41c28183037e 0xfb4076837f0382 0x38c10483bd0aa2)) (q (w 0x10840778089067e 0x7340ce8183037e 0x7041c2805303a6 0xfcc0cf83ea8aaf) (w 0x1564092855706d6 0xef41fd816d0362 0x3bc07180890412 0x6fc1c281cd0842))) (q (q (w 0x67e02981c10306 0x1652104c0ef0111 0x60c0df436b836a 0x3bc0b681dc8aaf) (w 0x175c2ab84210412 0x7040cf8385039a 0x5ea0cfc05306a6 0xc5c17845958412)) (q (w 0x173c0bb42dd85ba 0x4da2e2c017062f 0x704210454f8a9e 0x30c1c5442180a6) (w 0x176e120824507da 0xfe22f5c1d30709 0xd7a168c1c105a2 0xfe41eb83e300fe)))) (q (q (q (w 0x7c427581c107f6 0x3840da818105a2 0xfc40cf83f907ea 0xeac029842101de) (w 0xe1405d83bd0182 0x6d41ad81c10bd6 0xfc40cf83f905ce 0xfd4029842101de)) (q (w 0x2441a3407f8382 0x2c605883aa8303 0xef405c80b50716 0xfb41fd81818302) (w 0x17ac1c281b500fe 0x60203fc1c107ea 0xfa20c0c1c1036a 0x60c0df81c100fe))) (q (q (w 0x60e0aa817480ff 0x91c1c281490715 0x67e2ab807f0382 0x7c61cf82450945) (w 0xb4602280430719 0x554060806d03ee 0x144c0bb817b039e 0x5042f483ef01de)) (q (w 0x152a0fbc29d028a 0x2ec3074347808a 0x14440ff82b1055a 0x75c18b41ff870a) (w 0x8ec11a812d0086 0x7dc14e834703fe 0x14c03f8557070a 0x122416941ff8382))))))) (q (q (q (q (q (q (w 0x8ec11c821b03de 0x4b40768157071a 0x5ec0bc83fd01c2 0x8fc0fb83f103fe) (w 0x5140a085e907de 0x9141f3829d00a6 0x1fc1c281490716 0x7040cf83ed0aae)) (q (w 0x7bc13583e8833f 0x18c0da81c10476 0x5560aa817683ef 0x17a40fb812d05a2) (w 0x1fc2ab81450282 0x7de1c280530382 0xb44058c0690161 0x155c0a4838b036a))) (q (q (w 0xe1402981c100fe 0xd840b4817883ff 0x5a40448522855b 0x174c0bd817901c2) (w 0x1fc0a281410bd2 0x14c2ab83850382 0x7dc11d81ef05a7 0x4b40c182d086b7)) (q (w 0x5042f481f706b6 0x70403f8557028a 0xfea0c1c38500a6 0x5e40b381cf0302) (w 0x155c0a281410bd2 0xfb41c2805300fe 0x6060e08183053a 0x86c1f9855f07f5)))) (q (q (q (w 0x67c09d81ef046e 0xfb40c081ff00fe 0x7de0e08183053a 0xe320ffc1b504d5) (w 0x3b40ff81f70162 0x5241c58053036a 0xfb403f8557070a 0x7040c183e9053a)) (q (w 0xfda058c18100c6 0x2c40bb81570ae6 0xfac1f4818100c6 0x5140a085e9036a) (w 0x14c0e0807f0aae 0x14641f840b1870a 0xb4a0c0c1ef03e6 0x155c2e983f103e6))) (q (q (w 0x6020c1c0530382 0x4ec0c1836b0b96 0x70403f8557033e 0xf9c0e083e900a6) (w 0xca2058c1c10162 0x5440ab83f70a86 0x3bc16e8177056a 0x14c0e081410bd2)) (q (w 0xe1403f8557028a 0x6042b683f08303 0xfe403f819f0276 0x1cc14241818382) (w 0xd341b382ab040a 0x5dc07782090c3e 0x2c41b281cf02f2 0x5140a085e90302))))) (q (q (q (q (w 0x14c0e0807f0aae 0x172c1b04053870a 0x4ec0c0805302d2 0x5140a085e9033e) (w 0xe140e0807f0aae 0xc2c112831c80a7 0x2c600785d480ff 0x51406f85e30016)) (q (w 0x3c1ec41818282 0x5140a085e30016 0x2c00783c88307 0xb8a0cfc4d3000a) (w 0x14c1fa41b583f2 0x8bc1c540538382 0x2120fbc03f07ce 0x9c42d941f980aa))) (q (q (w 0x6940d185ee83ff 0x64c1ea8196844b 0xe32117c00900aa 0x3d40cb42b5838e) (w 0x3d60d180db0a5e 0x153215ac2b50a49 0xdb40ca42d3852a 0x97c07582ba863b)) (q (w 0xfb21adc15d0922 0x71c21c435f8aa2 0xc641f6436587f6 0xdae13a82710756) (w 0x15fa1c2c29906fd 0x10a41eac07d052a 0x14ac07c849087af 0x13441a084d487b3)))) (q (q (q (w 0xd042f043e389a6 0x2c00783c9091a 0x2121e4c3e3000a 0x3c06643fd8006) (w 0x33616180050016 0x292210c0ef05b9 0x3c06344a382a6 0x1472291c0df0016)) (q (w 0xd0426f452b8282 0x84c15c44e389c6 0x4cc07182248573 0x4a40e64225839a) (w 0x155e0d1852f0a97 0x5140e681850449 0x87c226422581b2 0x11361a08328843f))) (q (q (w 0xf0e1de81c50785 0x12ec04885b10549 0x2e42278391048e 0x6dc1e180bb088e) (w 0xa922d8c5bd0976 0x7141c582470122 0x2ec22380b90b62 0x113c2de84bb0786)) (q (w 0x16c40e2861d036e 0x6dc1e180bb088e 0x11122d8c5bd0976 0xfda222c3eb038a) (w 0x17fc22845cb8bfe 0x11122e5c5cb038a 0x17ae2d885d5852a 0x17fe228834108a5)))))) (q (q (q (q (q (w 0x17fc0e2854307ed 0xcde19b84408bff 0xcdc0e285db07cd 0x113c2de84bb0386) (w 0x5140e64337836e 0x43417c821e8c1f 0xbc04242f981fe 0x70c17c805b0332)) (q (w 0x16c4043819d089e 0xfa217cc2110b7a 0xa2c143807d0a1e 0xdd230fc5bd088a) (w 0x187c2d845ff8bfe 0xbe617c82110bd6 0x110622081c507cd 0xc4c1b685eb0bfd))) (q (q (w 0x113c2de836f043e 0x11442bf84428bff 0x17ac2d881c500fa 0x11462de844506da) (w 0x9b22bdc57b0479 0xd34224462380ce 0xaac125852b06c6 0x4431181ef046a)) (q (w 0x143c033857b05a2 0x17fc307837d05f2 0xeac1f781c3033a 0xf740db84bb0182) (w 0x11441f485bd08a2 0xf9c109861e8557 0x87c22284510556 0x16f42f585b106de)))) (q (q (q (w 0x9140e283908557 0x113c2de84bb0bb6 0x142410f4451836e 0x7322bdc3110626) (w 0xbe4227857b0aba 0x30c22881c3033a 0x11040db85bd0976 0x112a155c2ab0a1a)) (q (w 0x165a17cc3f1038a 0xf741fc83e900ce 0x14fc22740678756 0x6da1eec1c508a6) (w 0x312225c19d039a 0x70c2258149037a 0x6dc22785bd0976 0xaac22385b1010e))) (q (q (w 0xebc1398442810f 0xa941238391017a 0x24404381c50546 0x6dc22785bd0976) (w 0x21e15584470bd6 0x56409c80f10579 0x16741ff85e5008a 0x6dc2de819500b6)) (q (w 0x582078c2c30386 0xa5415e83ff017e 0xf0c09980e701ca 0x68c0d381cb0892) (w 0x86c22280f1034a 0x14240eb82110976 0xdbc188810d0616 0x113c189821f0b7a))))) (q (q (q (q (w 0x111205fc1c3036e 0x30c03d84470b16 0xaf402483ff02c2 0x4cc08780e701ca) (w 0x72c22483c3026a 0x12ec0d281a3034e 0xdbc086830b036e 0x70c2de85090422)) (q (w 0xdcc145844481cb 0x1ec2f281590b96 0x16c0cc859d02a2 0xb0c05f80e5032a) (w 0x1424185821103ae 0xc4c10f836f021a 0x113c2de81c30622 0xcdc19140bf836e))) (q (q (w 0x39605f844f0276 0x76c0eb81e10701 0x1144061844683af 0x113c2de84bb0482) (w 0xf7403341db836e 0x9c0cd86190112 0x2fc06180c10092 0x6425d844103b6)) (q (w 0x39c17c81350266 0x69403f81a30892 0xdbc0e181d70b3a 0x111a033c1b70b7a) (w 0x69c1e180670b56 0xdbc05f80870b3a 0x16f40db81c303ae 0xb6411b406781ca)))) (q (q (q (w 0xd0c15e8139044e 0x3c40ac821b0086 0x1fc22481950332 0x12ec0a081450396) (w 0x6dc0e181d706de 0x15c422240e58b7a 0x3942ce81a70786 0x70c1b781d700ce)) (q (w 0x2fc04381b70b7a 0x2fe14a854880cf 0x19c10f8087089e 0xa442a440e5888a) (w 0x3941e180bb088e 0x113c2de84bb088a 0x19c10f8087036e 0x21c2a4844e80cf))) (q (q (w 0x16f4033810d043e 0xa4422240678386 0x1754033408780ce 0x21c22380bb0786) (w 0x19e2de84bb036e 0x3d2043c29d0471 0x5340a585e90946 0x1822072c3ef0292)) (q (w 0x39e0e9814d0296 0x3c602983df037a 0x38c02081430bd1 0x1060bc817b02a6) (w 0x3c41f081a10a91 0xb6a078c53b0716 0x9c1138237091e 0x5dc0ca819b0a7a))))))))) (q (q (q (q (q (q (q (q (w 0x44410d830f061a 0xe5c251415986de 0xaf420e81b909ea 0xfe40ac815d02e6) (w 0x86c138830d061e 0x1ac1c683e90222 0x14d4137836f07de 0x56602983df00ce)) (q (w 0x42415a821b061d 0x128c07780f305aa 0x18941fc80fb03ba 0xdbc1f783e904e2) (w 0xf7c033815302ba 0x5640bc817b00a6 0x14c1ef80670a6a 0x3bc15e830a82b3))) (q (q (w 0xaf20d0c1b90be2 0xdbc251807f01d6 0xd0c18441bd82ba 0x147415f8123005e) (w 0xfbc0de81a106de 0x444033815d06de 0x13f20d0c05307be 0x3c41f9836f02b2)) (q (w 0x14c1ef83ed0756 0x2b4073838a81e3 0x2b605783e10122 0x14c1ef80f10546) (w 0x12c1fc40af87da 0x12e13783e904e2 0x3c629a84f30719 0xfca057c0af07e9)))) (q (q (q (w 0x10c0fb4159864e 0x11341fc41bd806a 0x146c1f881dd0912 0xfdc1f581bd0272) (w 0xdb40a8815307e6 0x6740cc8193064a 0x19c04183ef0096 0xfb402983df0216)) (q (w 0x80a025c0af077a 0xfb402581b9016a 0x12e05783bd0756 0x6f6029859f07bd) (w 0x15d20e1c51b0579 0xfd41f6838b0142 0x6640d584a28143 0x6a40c941db8336))) (q (q (w 0x4e40a181730bd2 0xfc2dd8041026a 0x10608580830012 0x7860d481530325) (w 0x6f40dc80410141 0x14c1ef80670096 0x10605783bd0756 0x14c1ef80f100cd)) (q (w 0x6e2020c0410756 0x2bc1de80410b3e 0x10602983df0756 0x12e0a5814d0945) (w 0x1542050c60d07d1 0x57418e40af867e 0x2ac05b83bc837b 0x6e402983df0122))))) (q (q (q (q (w 0x3cc2c982e08157 0x13ac1aa83f105ca 0x124400d817883ef 0x128c0bc420382ba) (w 0x87e00d80e90437 0xfb402080ab0141 0x286076838c8083 0x146c00b802b0719)) (q (w 0xc2c02e82bd0ba6 0x4341b785f10a12 0x5da02ec05307be 0x17a2055c3ef0946) (w 0x14c1ef80f50a06 0x18405c814e844f 0x734117826300e2 0x17a40d1816f039e))) (q (q (w 0x64a030c05307be 0x73c08d80730b42 0x5e403081a50a3a 0x3ec1b1805307be) (w 0x18604480f306c2 0x128c038c3210a39 0xf7c1f780fb00c2 0xd8417283f500a6)) (q (w 0xaa42ba83ec80c3 0x98e2b983ea82df 0xfdc137806307d2 0x5ec02983df0922) (w 0x5c1c6428b86c6 0x66402d802702f6 0xf7c18d810d09e2 0x6dc07180d500a6)))) (q (q (q (w 0x56c0bb42ab8372 0xb6625b83aa856b 0x3dc1de829707d9 0x9d42b942db8172) (w 0xbe603383fa85c3 0xc26003800d0719 0xd9a00cc01909ed 0x8da102c207040a)) (q (w 0x3f409941f583ea 0xa04036420786ce 0x5dc0a985988637 0xbe402983df0922) (w 0xfb430e8040863b 0xab40ae858e8643 0xa04156c06d02f2 0x14c1ef83610642))) (q (q (w 0xd82192c3fb05f2 0xcd2156c281055a 0x156219bc15d02a6 0x6f41a1c19b004e) (w 0xcdc2c785e906da 0x14c1ef82f904c2 0xdce27383e686ab 0x20c1de80ad0b45)) (q (w 0xd540b6819307d6 0x9bc1b08261066e 0xc7419280e3071a 0xf7c17c82ad07da) (w 0x3b409c40ad80a6 0x36c10f8176855b 0xd84130858f066e 0xf7c1f780ad0406)))))) (q (q (q (q (q (w 0x222056c2f900a6 0x9bc131421f81e6 0x18c10183e907ee 0xbe41ae821f02f6) (w 0x87e056805307be 0xbe4056835d0515 0xc4c0d083f284c7 0xa04036806102f2)) (q (w 0xbe40dc832107ea 0x87c1c6835d07f6 0x782030c0ad04c6 0xd7410441a18106) (w 0x98c17c80ad00c2 0x2b600c82ac80c3 0xd0c0ca41e185f2 0x98e090820e843f))) (q (q (w 0x79c17780ef07ca 0xa2e1bf821f066e 0xf9c1c5813b0879 0x3bc168803f041e) (w 0xcd40f382ef0a36 0x14c1ef828b06da 0x7841c683f507f6 0xbe402e83f301b6)) (q (w 0x1841b1806106ce 0xfa42fe83e68517 0xbc1028201046a 0x64c24d848906ce) (w 0xd341a4826706de 0xfc41b1858502da 0x2ac25180e101de 0x7841c6828b0bd2)))) (q (q (q (w 0xbe402983df07de 0x18410340ab80c2 0x2ae05582f901c6 0x67414c807f02b1) (w 0x3f424881cd057a 0x35c06a84f501f6 0xfd41fd805307be 0x6e41b38363067e)) (q (w 0x56603082f90156 0x7403683690641 0x2ac0dc83fb05f2 0x78413c82e283c3) (w 0x12441fb817b067e 0xcdc0f382ef02a2 0x14c1ef836302ee 0x56403082f906ce))) (q (q (w 0x14c03883de83c3 0x6e41b382e507ea 0x64a038c0610156 0x1c42f484a30346) (w 0xbe402983df07de 0x1c60ac80ab0372 0xc4c038818d0c41 0xf7c1bf841f07e6)) (q (w 0xb941fa83fb00a6 0x18405581b906ce 0xf9c01b82b880e3 0xc841f9829d07d6) (w 0xe2c0ee82d50616 0x6940a58123037a 0xdf429785e90a3a 0xf7c1f781e100e2))))) (q (q (q (q (w 0xd9c1ed83fb00a6 0x6e41fa806105f2 0x17a201bc1590156 0x6940d181dd01d6) (w 0xbe402983df07de 0xfac13f836280c3 0xfc4244824d00e3 0xfdc03081b901de)) (q (w 0x5840c9850f06de 0x5e402a83e90336 0xf7c01b815b02ee 0xfa201bc2f900a6) (w 0xfac1d5806305c2 0xdb429a817907ee 0xf7c17c815b07f2 0x16d40cd40ab80a6))) (q (q (w 0x56c01b80ab0297 0x56602983df05f2 0x5860ad85b50325 0x69c04180a10371) (w 0x28617c805307be 0xfea0f0c2d307d5 0x80601b83f90a9a 0x8041fb85ad04bd)) (q (w 0xa5407583f105ce 0x68c1fd83f50bd2 0xdc1fc81b9034a 0x2841de80e1033a) (w 0x56417c817707d6 0x80602983df0336 0xfda103c2f50671 0x17a42c282070a9a)))) (q (q (q (w 0xdc1fc8295043e 0x2841de807b033a 0x5e400d838d07d6 0x14c1ef819b02b2) (w 0xbe40bb820101c6 0xfc1c540a187f6 0x4fe09d813f0262 0xfbc0d985e50265)) (q (w 0xbe40a981590612 0xfca0d9c05307be 0xc8c1888313061a 0xac01f838b048a) (w 0x56416883e7027e 0x4fc00c838c827f 0x6cc0d3813f87c2 0x2841fa83fb01aa))) (q (q (w 0x56402983df05f2 0x128c0d2813e8367 0xfec0ac83ef0366 0xf7c17c80a107ea) (w 0x177c1f9413f80a6 0x146c27883f10367 0xfdc2a18151027e 0xf7c17c80a102ba)) (q (w 0x88209fc03700a6 0x3bc25183f100ba 0xfbc2a1813f01c6 0xfdc0a88159006e) (w 0xf7c17c80a102ba 0x7841fc413f80a6 0xef41fd83f7006e 0x57409f81b9034e))))))) (q (q (q (q (q (q (w 0xbe402983df0142 0xc9c1fa40a1833a 0xc9a09fc341033a 0x4fc1fb41e18682) (w 0xdb41f983fb027f 0x14c1ef80a106de 0xfd2050c03707f2 0x80601b83f905ce)) (q (w 0xdbc0bb848909d9 0xbe405081bd032a 0x6ca103c05307be 0x2840de83f706de) (w 0x54402983df05f2 0xfda0d9c201040e 0xbe405081bd0442 0x81c0a8805307be))) (q (q (w 0x48c18542358402 0x2840e6425f80fe 0xaf41f0823504be 0xbe405081bd0596) (w 0x8d60d9805307be 0x17425182ab0615 0xf7c0ac82f907de 0x8840dc80a100a6)) (q (w 0x5440d982350392 0xb2c15e8201040e 0xbe405081bd07ee 0xb3202ec05307be) (w 0xfa416f83ab05ca 0x3cc0bd801d00d6 0x1741f8803707f2 0xc4c1fd40f385f2)))) (q (q (q (w 0xef414a83148367 0x6e40e7832102c6 0x6f41fb803707f2 0xfec1f582f90142) (w 0x8061f9805307be 0x13e409980fd05b9 0xfc401b820101de 0x2840de80b300ba)) (q (w 0x17602983df05f2 0xc3c079802f0719 0x1741b7819902b2 0x28402983df07ea) (w 0x1ac16c81f681e7 0x9e4079415985f2 0x1741b7819502a2 0x2840de83f707ea))) (q (q (w 0x150c02983df05f2 0xdc05081bd07ee 0xde17c805307be 0x5e400d80550719) (w 0xf7c016818f02ee 0x17601b82f900a6 0x640bb84af0945 0x122412640a181da)) (q (w 0xfa41f880710a1e 0x5dc0cb80ef0156 0xfbc050838d02b6 0x434085810105f2) (w 0xdc02983df0372 0xdca038c05d07ee 0x174413081ef03e6 0x2ac1f4836706c2))))) (q (q (q (q (w 0x65c070812f06fa 0xfbc008815b02ee 0xf7c08683f305f2 0x28602e803700a6) (w 0xd5a055c5390651 0x2ac1fc82e702fe 0x3b40bb815107ea 0xfc424480a1071a)) (q (w 0x3c41d5807109f2 0xfdc08583e105f2 0xf7c0dc810d0166 0xd82038c03700a6) (w 0x9d41ac40a1859e 0xfec05083f902fe 0x38407185e902da 0xbe407881770756))) (q (q (w 0xfdc085810107c2 0x4342448071030a 0xdc02983df0372 0x2ae07781768143) (w 0x6141f480a107e2 0xdc0dc82f900e2 0xcf2038c05307be 0x12440bc80ef03b2)) (q (w 0x434038815d06da 0x14c1ef81b90216 0x13aa038c03705f2 0xd7a050c3f505b2) (w 0x1c40e9848f0552 0x14c1ef82f90922 0x2841fc837f01e3 0x17a407c80eb07e2)))) (q (q (q (w 0x68c19f83bd07f6 0xce40ce811d034e 0x7641c6819700d2 0x1244101805d02f2) (w 0xbe402983df06da 0x1c2050c071006e 0x4a408a40f380c2 0x65c0e6836f0236)) (q (w 0x14c1ef805d01e6 0x3ce0508071006e 0x4541b7805d032d 0xf7c0e6811b0252) (w 0x176038803700a6 0xfa40e9836b09d5 0x38c07c80eb07e2 0x4740d185430bd2))) (q (q (w 0xf7c07983f900ba 0xfd401b82f900a6 0x17605083f700e2 0x53c07b82db0081) (w 0xbe402e81768083 0x40415f811880bb 0x63c03883ef0946 0xf7c17c805d006e)) (q (w 0x17942a740a180a6 0xc240a9807107de 0x56c1c680a101d2 0x14c1ef82f900ba) (w 0x6140e6807081e7 0xdc02983df00ba 0xfdc2a181588233 0x5ec1fa835302ba)))))) (q (q (q (q (q (w 0x56c1c680a101d2 0x14c1ef82f900ba 0x9bc048816e81d3 0xfe41b381cf083e) (w 0x4540c283f501d2 0x3f406a803701e6 0x464025838b0142 0xf7c1f7805d00e2)) (q (w 0xfb202ec2f900a6 0x91412383e7010e 0x174014803107ea 0x92043c23f006e) (w 0x8dc1be81fb01ca 0x403882f90472 0xf7c0838111001a 0x174014803100a6))) (q (q (w 0x21c1c5823f006e 0x5ec07584a2804b 0x176c07340a182f2 0x1c41fa805307be) (w 0x1b2074c0870716 0x284073c0e7017a 0xe2c07483e7004a 0x1c417c83ef010e)) (q (w 0xf7c08380090002 0x9601b805d00a6 0x5e4043c1850399 0x2840fe837d01ca) (w 0x403882f907de 0x14c1ef81070222 0xdc02e80290062 0x1c402983df01ce)))) (q (q (q (w 0xa602e80090002 0x94088855f07e5 0xf6c014838b027a 0xfd402983df0216) (w 0xa61fd803700ba 0x1b407c80bd029d 0x5e40bb81cd039e 0x4fa05ec1910316)) (q (w 0x3d42f483fb06b6 0x42c03882f9032e 0x4441f9802d020e 0xdc02983df00ba) (w 0x3ac0da40e586a6 0x39c29f83f081cf 0x2cc1f784a3004a 0xfcc0ae83f50366))) (q (q (w 0x41c05e80e50222 0x17400080090216 0xf7c17c803700e2 0x102012c02900a6) (w 0x5dc0e681cf01f2 0x42c0c8818b07f6 0xf7c01b805d020e 0xa603882f900a6)) (q (w 0x5ec020c07300d9 0x128c07e80f906ce 0x2f60cb81cd039e 0x3ac078833f0111) (w 0xef41fd806101f2 0x6140d38177044e 0xa41bf80bd033a 0x41c016802507f2))))) (q (q (q (q (w 0x400481110216 0xbe401b807100ba 0x961f7805307be 0xa6144815f06f1) (w 0x74a01bc59906cd 0x15142c4405d8182 0x14209406186da 0x1c6266800f0016)) (q (w 0x16a05ec0e302f5 0x14064405b8202 0x1420340e5801e 0x39e252800f0016) (w 0x2c00780050819 0xf7c032845c81d3 0x2c00940f18762 0x3a625e80e881e7))) (q (q (w 0xe7a07ac00f0bc1 0x8bc063403d807a 0x6c0b680db04ce 0x4560b4817702f2) (w 0x46623081c107d9 0x9208ec1bb0049 0x155c0bb413d838e 0x14ac0a280e70946)) (q (w 0x4fe1be84a5039a 0x39c071822502ed 0x14c22d81a3034a 0x109408e84730882) (w 0x5240e84159827a 0x56409f415f8186 0x4f42208473084a 0x4fe029845b023a)))) (q (q (q (w 0x8c20acc15d0671 0x3bc08f416f83e6 0x5fe085821e823f 0x74a0c7c28106c5) (w 0x5042044191816a 0x6460c882c5028a 0x8320d9c0bb039d 0x5ac03b8075002a)) (q (w 0x1d606181d2802b 0x153203bc23f0abd 0x48c18641b58522 0x83c30a41238236) (w 0x7de07785d302ee 0x7ee044816903b9 0x38c100c20f0c2d 0x83610785be840f))) (q (q (w 0x87e2a682af09d5 0x48a110c0e302c9 0x540ba402b8056 0x80200ac16701ae) (w 0x156a003c00701da 0x71422a41238086 0x8960228138838b 0x36e06b80db029d)) (q (w 0x90c1cc82410745 0x19c0e282f8844f 0x8d6133800a838b 0xa8c123827109c1) (w 0xdf4282423f854a 0x4040a181348487 0x37c00580e4849b 0x3c005808481cb)))))))) (q (q (q (q (q (q (q (w 0x3d626880f484c3 0x2c133c0c702ed 0x9840cd4275800a 0x592072c37d01ca) (w 0x41c0cc426181d6 0x9e61be8498820f 0x39213fc00107f9 0x6ac08340e5814a)) (q (w 0x3c079410786fa 0x3f401b40f3800a 0x8601080788503 0x99a13ac0a504e9) (w 0xbfc06442898196 0x90e1be81950486 0x170a145c33706c5 0xc4c25442a586fa))) (q (q (w 0x3c1df42ab894e 0x1042157c00b000a 0xae60058005001e 0xd82165c1250615) (w 0x20420142cd8692 0x2640518388859f 0x37c00782748133 0x2642e4838a8147)) (q (w 0x9d609e82148133 0x3341be81eb01c9 0xb4604a83ce83d7 0x5dc17f8069018d) (w 0x9d40dc42d982f2 0xb8600785ec85b7 0xb8215cc4cf0571 0xe8407942e18972)))) (q (q (q (w 0x139414b83d281e7 0x3f42488036852f 0x59217ac0d701f2 0x180c25542f98a2a) (w 0xc2624f83cb0942 0x11b2186c5d70149 0x35c130431180a6 0x79c105828284c3)) (q (w 0x14a40a9803705de 0xf2427584ca8507 0x54c15c819f0946 0x14a407c81cc863b) (w 0x6bc15c432182ee 0x3c1334323858a 0x13842ba83a6801f 0x1a6034857c84cf))) (q (q (w 0x59629881dd02c9 0x137c26d84e30bbd 0xabe1e882ae864b 0x97e28e810904bd) (w 0x12ca194c053082d 0x9cc22e43358772 0xa7409f43378762 0xcf609e859a827f)) (q (w 0x41a0acc36d02b1 0x132c0c141078106 0xd0e1b685888307 0x8ba11ac2c90469) (w 0x54c030422f80ae 0xd561b785d880c3 0x7ea0eec53103b9 0xb1c05241fb8a62))))) (q (q (q (q (w 0xb1e297830b032a 0xf2415783130aa5 0xc2e03882b90836 0xc96270832509b1) (w 0xe941cd857f0739 0xd66029860486af 0x15921adc3130981 0xa541e2435d8626)) (q (w 0x26c1c4435f88be 0x6b40d7819e86d7 0xde61c383aa86e7 0xe060d281a3033d) (w 0xe1e0d281a301e9 0xdae1bc809306d5 0xc34002800b001d 0xd4c0d182f501be))) (q (q (w 0xa02007c1210a62 0x9140b740df81ae 0xa062a4846682df 0x177c00e82df085d) (w 0xc640ad815100da 0x10c41a0817702f6 0x10d428b8215086e 0x51427f80f901fa)) (q (w 0xe1216fc0b301ae 0x73406b821501c6 0x10e217ac13d05be 0x10cc21b843103c2) (w 0x640364319886a 0x5ec0c280570262 0x6c418c80e302ee 0x35c17a805d0176)))) (q (q (q (w 0xb7c0e6819d01aa 0x107c28b42df827a 0xbd616f813d028a 0x11ac23081b508bd) (w 0x7240ce805309f6 0x4cc08681b10622 0x35406b821501c6 0xb4c21441b5839a)) (q (w 0xc6621a84390782 0xbaa1c2c0e30a0d 0x109c21783ad0682 0x10d421984370872) (w 0x2ec0d8838505d7 0x35c09e81b500ba 0xbd40e682df01aa 0x6d420f8260836b))) (q (q (w 0x50418541b585be 0x5042518153097a 0x23c01c830884c3 0xc5426042df86ae) (w 0xb7c26484c50986 0x5e401381fd00c6 0x1ec042827f005e 0x98412881610326)) (q (w 0x98601283cd0292 0x131c25a823f074d 0x117404f846a847f 0x9413083c508be) (w 0x5241e6823f00a6 0x18a40bc409f8122 0x132a11fc16102ee 0x128c1f184d10bbe)))))) (q (q (q (q (q (w 0x94411f426182a2 0x13041ae84be847f 0x8fa128c4c90986 0x9441ac83b5063a) (w 0x131a128c3b50276 0x2d41da825104ce 0x2440a08149013e 0x4f410a81b5039a)) (q (w 0x128c13084cc813f 0x2cc210809e84a3 0x27e09e8215036a 0x9861b7810d058d) (w 0x11a41c9857508c1 0x9c4230426780a6 0x14c133827f88ba 0xc44163c09104cf))) (q (q (w 0x7340a0814904c2 0x4f410a81b5057a 0x9c42b942df813e 0x1174235846108be) (w 0x174c031831100a6 0x85404f82df083e 0x94411f409f827a 0x4f417581cd0a56)) (q (w 0x8fe04f80c1036a 0x11a4232803304f5 0x14c22e846f08d6 0x8fc16fc31104a3) (w 0x53a11fc09f0182 0x98212fc36f04be 0xb7c0e6825f0a56 0x3040da82bd047e)))) (q (q (q (w 0xf0211fc09f0186 0xf6c21a843907ae 0x97e0598421084e 0x5dc00c805700d9) (w 0x1084182851b0ba6 0x107c28b837f01de 0x2ec060823f04be 0x27e0da813d013e)) (q (w 0xabc1e485510835 0x69c0d181a501d2 0x7fc1e2423f833a 0x14c22e846f08c2) (w 0xca212fc09103ff 0x8fc12f81ad035e 0x131c14b837a84bf 0x1374189837309ca))) (q (q (w 0x67412f84e509c2 0x11842fc83c484bf 0x14c11f846f08d6 0x43403f423f833a) (w 0xb7a130c36f034a 0x984188823f016a 0xa6211fc2bd04be 0x8fc077837f0a2a)) (q (w 0x27c0da813d042a 0x106c19382b8847f 0x68c0d280710792 0x946128825f833a) (w 0x94612883810621 0x68c0d2826100bd 0x94615e825105be 0x145c0d181a500bd))))) (q (q (q (q (w 0x3bc29081f680bf 0x304128805f052f 0x6d404f81cb047e 0x98412f409f827a) (w 0x74c15e8145039e 0xddc16e41b5842a 0x14841bf80b30c22 0x6d411fc41f01de)) (q (w 0x6d609e8215013e 0x10841618513039d 0xb441f6425f828a 0xc441338099073e) (w 0x60a133c1d30292 0xae40cf83c909d6 0x99c1da81cf035a 0xb4612f8141028a))) (q (q (w 0xf240c1827109d5 0xb1419180e9033e 0x97c16885810322 0x74c13381450282) (w 0x27c09e8215036a 0x4f418c843681d3 0x64604f81cf033a 0x60c130835d00e1)) (q (w 0x51415c813b057a 0xe0411f81210346 0x68c27f8191028a 0x2dc04f813d039e) (w 0x2de04f81d3013e 0x97c0e7814504a1 0x27c05b813d0a2e 0x11ac13d84688323)))) (q (q (q (w 0x1e20cfc05308de 0x11920dac2b104ee 0x6d4137819f00a6 0x6c40b5801500d6) (w 0x73c0a08149028a 0xf2410f80f4802b 0x6b419184ff0306 0x5040a280e9002a)) (q (w 0x4f405b851704be 0x27c0c881cf033a 0x54029843a802b 0x7240b8819100de) (w 0x74c05b80e90542 0xd2c0f64015813e 0xcec0f281fd0476 0x16422d81ef0576))) (q (q (w 0x165c13583010012 0x5e409680ed00da 0x3c4019815702ee 0x116420b84650762) (w 0xce029846308ba 0x145c0a081450622 0x16609e80150b0e 0x161c28b8149058d)) (q (w 0x164060813d002a 0x16600a85870622 0x1084077833302ed 0x145c0a2805906fe) (w 0x16609e80150b0e 0x38c30d406b839a 0x6bc2c8841708b6 0x11640ff8461035a))))))) (q (q (q (q (q (w 0x119c234846f0626 0xd420c406f80a6 0xcea04fc55908be 0x55c28a81790c56) (w 0x3c404f81b102da 0x1bc05d83c5004a 0x11b4234846505ce 0xaec02c809100a6)) (q (w 0x4f42c385170602 0x11b2035c06b002a 0x2d4060805303fe 0x24400a858700d6) (w 0x161c28b8059052e 0xca02cc015027a 0x11b40e981450282 0x161c02c851700a6))) (q (q (w 0x7da019c13d002a 0x14c22c803304be 0x4f400a85870a2e 0x6bc21f403380b2) (w 0x74410785e680d7 0x82037c25f01de 0xcec12c825b03ce 0x55c0b5806902fa)) (q (w 0x5240a281cf02da 0x5140a0832903a6 0x1bc15d803303a6 0x161c28b830100b2) (w 0x8e200ac015027a 0xd042ef402180ee 0x16608983928067 0x732037c0d70441)))) (q (q (q (w 0x7da03bc1af0282 0x29c1c5409f828a 0x29e1b58379077a 0x13a205bc27f08d9) (w 0x306036801100aa 0x3a60bb81290329 0x15cc24141138946 0x5f60d5819282e3)) (q (w 0x6640cb815b0191 0x4340ad819a8307 0x11dc14684728323 0xdb42b7419788fe) (w 0xc60188546833f 0x60a0dac0e30265 0x18042394183868a 0xbc01381fc8393))) (q (q (w 0x604207800a83a3 0x7f61be801483db 0xf1c1d9809307c1 0x27604e83a88127) (w 0x2720ffc56703a5 0xd6c2614097812e 0xeac05483bc813b 0xf82049c093012e)) (q (w 0xaac1ba4097882a 0x20c04084068153 0x87e083800a8103 0x88611482230a11) (w 0x5620d9c1a70365 0x6f2111c25d04ca 0x86a114c50b005a 0x68410f40bd817a))))) (q (q (w 0x32c00b8138843f 0xab2065c15b02e6 0x98c2804239802e 0x9460ab830c847f) (w 0xd8a12cc2a906c5 0x2cc171425b876e 0x97e0fd817884bb 0x2ca130c17b0ba6)) (q (w 0x8de11b82e3060e 0x98e000800900d9 0x52132c3670029 0x4a411b426786d2) (w 0x2340cb42378256 0xf84046c26d045a 0xcbc1f305e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(3,100617126535303),(5,1026919682631073931),(7,9187347847351838892209),(9,657604719695413264),(10,136354341593271),(12,12282093703),(15,1013422079767593006),(16,549707946806998084767808577584),(18,30),(20,619043468453835616949589475354),(21,9224430480085597937803),(24,999913480378474635),(25,4612231017211399823410),(27,136905439903924),(30,67705159069676401075019824),(32,977369639960068230),(35,67103057766500568564818064),(37,68915893003520062491336849),(40,136355079921832),(41,59),(44,460557220555862567430465732640),(45,9224218816400804126867),(46,123708011577497),(47,869298643609649198),(48,8966135536155247419546),(51,1491069),(52,100617461899411),(53,869290946961080477),(55,1089973376687399081),(56,1053941280395296874),(58,123708011577489),(59,106114617548957),(63,1126029114626900138),(64,7600900817820719300686),(67,869297544433631403),(68,136905574105255),(70,579413970035002278283489837087),(73,105563586494497),(75,58033051509455820983631901),(76,85771571437601),(78,1053965466496508000),(79,8523269566496677159081),(80,8523422685585472848022),(81,1026921332435419304),(82,1026919683100868776),(83,85772108693537),(84,8634004036746570596430),(85,127005875388591),(86,100617059385479),(87,1103450634692558877),(88,4624869764775942602002249773301894),(89,16242262243),(91,1117015865373171770),(94,8412557571358933221526),(95,4612194984015260254237),(96,75564800543955385998041222),(99,873790146729820294),(100,873792345753075846),(101,480377259277109102104450097290),(102,124806650757288),(103,869290396869722256),(104,873793445264703622),(105,873797843311214726),(109,99517682008208),(111,136905439453353),(114,68916999808162835327156380),(115,927840490828922958),(116,75564800543959785789595823),(120,102264782405655),(121,810742502202146832),(122,1089970077414260850),(123,123706736386193),(131,1004405532851937419),(135,9224435015571264102539),(137,5071166958397245167819355738964136),(138,74054934573054055740252334),(139,579413066993516285054074077322),(140,15033909344),(142,65),(143,1067480117562171565),(145,932341341543014539),(158,47),(159,15101321294),(165,9224214310602354802835),(170,100617462005907),(172,1099011913835569335),(175,1013416031648342161),(176,846779546565165203),(177,123706736386205),(178,9187568546273501307060),(183,4169428079254035374094),(184,73147096046285319978876950),(190,6899884019420209848474),(191,9224214307853374431371),(192,8412584591307564245134),(193,619028659481759492426704306310),(199,136905574064281),(200,75566534537902714285932691),(203,58032387408652570108485696),(207,1094477526070542490),(208,6899906541816393212043),(217,123708011667613),(218,824255500577489065),(219,1573046),(220,1573038),(222,1094478076094898346),(223,1523886),(225,8929246549407895470222),(226,182),(228,1035941176878358592),(232,8486502186833526481030),(234,119310837670039),(235,15772180667),(236,116009685147786),(237,619038935314314707081465405594),(238,1121529363558727847),(240,4612231017211802509372),(242,8634076139426289926282),(244,123709353738286),(245,581899223679473075245322403996),(246,68915892971990466314748043),(248,8265069165717538734161),(250,7674777890850203615367),(251,1040438178832842927),(252,85772310077578),(253,1121529363558719655),(254,138005353865399),(255,1121515067424448672),(256,873798944836411558),(257,133603213631623),(258,16711819465),(259,873798944836411561),(260,1121530459916198055),(262,8633913992795529773222),(263,96768768655499),(266,123158255747118),(267,8191291231262745936011),(268,128108541313191),(269,8412557571358731862166),(270,869291496851218574),(271,564568062428483456699435557003),(272,1058467422225785007),(273,1094496219781619895),(274,932341341542989959),(275,113259362132049),(276,9224466514930870706315),(279,6936818040514165268627),(282,9039909001650465210507),(283,599232802154984686535585423531),(284,824254950485975175),(287,8228090126223656927371),(289,67404772626995722361127058),(292,75264044999737504878420162),(293,8412728724089973891266),(294,842269349196734606),(295,123159329751184),(296,8965941876972485673080),(297,123159598211216),(300,1121530462735163553),(301,1121515066753458342),(302,1089999768187879590),(303,9187568546273299849366),(304,1121529360404570262),(305,10201784459),(306,1044957173837734071),(307,1013431974902554777),(314,15033966766),(316,8228090130622240235674),(318,9187505488733100589209),(320,70729023199263308676300858),(321,75264561531073072463200424),(324,873798942822842502),(325,9187451442787652133043),(331,127005875372207),(332,9261355500028149792934),(338,8670987650768647307402),(343,810742502202245148),(346,102816619479187),(348,98967590600816),(349,15705358563),(350,16242229475),(351,1058452027854921882),(352,576949579732901759349121204358),(357,9224430507024706805930),(358,136905507012789),(359,58035339130936130668642368),(361,4612231017210325729309),(364,873798944970449034),(365,1835182),(368,98967590600794),(375,128108541313192),(376,136355079848104),(379,563012083009732650),(380,1089975026156232870),(381,69520318695538267999698986),(383,12282380423),(384,16309379294),(390,810746350761476216),(395,7158160950600714502278),(397,9187491977930661314694),(400,8486371572000851640494),(402,9150675060328057667634),(404,102266662387880),(405,522480784801194034),(410,1053965468308422745),(411,837753100084912186),(414,16308920494),(417,1099011914909311159),(419,8191291231260732743815),(423,1130538209128112274),(424,8633913992245169733770),(426,1058470169796755610),(431,837755300987248698),(434,1425532),(436,1121520015226888345),(448,9150454359204419666040),(449,125903880405126),(450,8670811988390934077609),(451,8929093430319905046642),(474,136354475475033),(477,106114617516192),(479,702641815480746012),(486,15033663581),(490,4612203982418153299997),(492,8966153550553756868782),(512,837749804301860922),(513,864771402066083904),(514,1089951383434608754),(517,80273610948698),(518,1008886590141939808),(520,80273610948720),(522,4612167953620597465117),(523,837768498281513018),(524,3357451553647590817806),(525,98967590600828),(527,15772401851),(528,9150625516330956480680),(533,9224430485583491883162),(542,4612194984014454849553),(581,80273610948694),(582,80273610948732),(584,133603213631654),(585,563003285104230429),(586,508960090381475872),(589,9187568546275514810568),(593,8412557571359201657000),(599,128104850071694),(600,932347938948300939),(631,136905506881717),(632,1058448728514674830),(633,100617059246215),(634,136904701575337),(636,1044962122311065775),(639,869293696008290350),(641,1126006022265520301),(644,1062978718233223343),(645,9224466514930870706330),(646,16779059407),(648,126457260597382),(649,69823878667341090608521391),(650,103916131229862),(651,12483674158),(652,1044962120432017583),(653,1040432130981970062),(654,106115422879917),(655,8929088872837496332352),(656,15503745190),(657,8412526040113757872262),(658,783706608773414958),(659,932347939015483531),(661,106115422871725),(662,869295345141883022),(663,9224241334399477915818),(664,2040037),(665,102816619348115),(666,102816619372691),(667,67708037230182892706070670),(669,508960090381066257),(670,1126029113016426669),(672,563013732679901276),(677,869298093920968871),(682,1126029114626760843),(683,75564985011400523086422183),(684,103915594293390),(687,563012083009585200),(688,74960484874794700739444774),(689,1098997069220085824),(692,1058442130840731787),(693,6752256010986929799250),(694,544997684231667760),(697,517963990832963606),(698,508960090112655377),(699,1121523315976364201),(700,1094498968359362743),(705,3948017612972643049501),(707,16309272763),(710,123708011675801),(711,134706416525492),(714,1121530459916198038),(722,463919145969901590),(723,106114214789265),(724,1035925232752582790),(727,8301904116418201403526),(729,563003285641101341),(731,106115020095645),(732,436899197137166362),(734,1523894),(736,70730351734181270345859210),(738,7158160950600714543242),(739,481935743771074586),(742,864795044317896860),(743,873796744135131270),(745,127005875363990),(747,1876088),(750,126458401448070),(753,8412584591307564245127),(754,564559297937638673671957897362),(759,8412526042313250930856),(761,864790096045736000),(762,58035339234529919429312576),(763,864754356481318976),(764,4612231017210728382493),(765,58033051509449222907101201),(768,1035933472713662528),(771,8670987641421523443850),(773,7195099482442733838508),(775,106115489980585),(777,96768768532615),(781,7637825845460590780582),(787,111606604980250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1319549,get4 s1319549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1319549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x7ce12a81590905 0x49408f81bd0579 0x43428480bd061e 0x11ec108821308fe) (w 0x3b4112411f86fa 0x41c0d5805b01a2 0x2f402dc37d0202 0x14c22b847108f6)) (q (w 0x932068c1b70372 0x7e40cd4107807e 0xdf4080805b02fe 0x5b40ac817080b7) (w 0xb641d980c104e6 0x3b423a837d03b2 0x5cc02d85f300c6 0x115c23c8477053e))) (q (q (w 0x6e4071847100a6 0x7cc2dc4159836e 0x5c602984570ae6 0x5c413782710ac5) (w 0x87c0cd83c700f6 0x16c0ac810b046a 0x11c423d806302e6 0x11d41be805308ae)) (q (w 0x38c23c8477053e 0xe5202dc1b70372 0x2f412684810a76 0x14c22b847b0086) (w 0xf1c14981b70372 0x14cc06340bd81a2 0x11c4076805b017a 0x6dc0dc805308ae)))) (q (q (q (w 0x16e23c8477053e 0xecc12b827304d1 0x173c0ae84f30906 0x6e4029845708e2) (w 0x5dc0318475036e 0x12c40db817b08ee 0x14c22b829f00b6 0x66a02dc4790372)) (q (w 0x180205ec15b00aa 0x100a068c1ef0a32 0x24a083c395020e 0x86a0acc2790a6a) (w 0x3242fa815900aa 0x11c423d81010216 0x6dc0dc805308ae 0x2ac0e4826a8193))) (q (q (w 0x6e4029845702a6 0x16c23a829d036e 0x41a0acc3e10116 0xf1c04980950a6a) (w 0x6e41f0805308ae 0xb3c0ed4093836e 0x5642f98093043e 0x14c22b847b0192)) (q (w 0x6da049c37d036e 0xbfa083c1b9015a 0x24c08381010946 0x6e4029845708f6) (w 0x3441354093836e 0x38c2388200820f 0x5660db81b90126 0x24c0ac80fd020d))))) (q (q (q (q (w 0x11d409f81b70372 0x24e1f0808b00b6 0x120c068825704d9 0x80424880fd020f) (w 0x4fc029845708e2 0x22c02d847708ea 0xf840dc81b701c6 0x52e0ad814a8117)) (q (w 0x32409a803f0806 0x6e40298457000e 0x4d6045837d036e 0x120c11082230535) (w 0x13423f82d30566 0x1e424380bf090a 0x5ac03683c7031e 0x2f40ce81a902da))) (q (q (w 0xbfc0bc80e90192 0x24402d847706fa 0x6dc251809304de 0x17cc029845708f6) (w 0x4d4240808b0286 0x32410f404d8372 0xf1c29a84f30806 0xe5404d80950766)) (q (w 0x115c23d808b009a 0x6dc0dc83e100a6 0x72408f8232809b 0x8fc0bf80ef02e6) (w 0x6dc0dc805308ae 0x11dc14e813f06fa 0x18c047407980b6 0xf1c03e80790436)))) (q (q (q (w 0x13cc201810b043e 0x14c22b847b0a6a 0x11dc0db81b907c2 0x171c23f404d809a) (w 0x121c086807d052a 0x1b40d480bd078e 0x54c0bc82ff0182 0x6e41f0805308ae)) (q (w 0x11dc09f837d036e 0xdf40a5408b80b6 0x1e603c85f28127 0x24c03c80ad0805) (w 0x115c026808b0bea 0x1360db81b900a6 0x5b40c785610901 0x115c238824300da))) (q (q (w 0x38417f817900a6 0x2ac0e4847d02ee 0x16c14e81b9036e 0x65c030851e80f3) (w 0x154086847f0576 0x5e423e8079017a 0x93425185f30156 0x13401a8039072a)) (q (w 0xf84029845708f6 0x4fc1be81b70372 0x13602d847708ea 0x41a030c23900d9) (w 0x5ec24880fd00c6 0x11dc02680e30402 0x11c402d813f08ea 0x6dc0dc805308ae)))))) (q (q (q (q (q (w 0x12041228394809b 0x84c23f8385028e 0x14c22b82330462 0x7da02dc1b70372) (w 0x11c430080d101fa 0xd4278808c80f3 0x95c1f0807900b6 0x38c248848308ea)) (q (w 0x14c22b81b70372 0x16e2e0823c806b 0x16c02282b50805 0xd4239804d0216) (w 0x115c0db81b901c6 0xa6405e407980a6 0x100c0ad816102ea 0x124406b82250246))) (q (q (w 0x115c0db81b901c6 0x11cc03c808b80a6 0x9b203cc1ef006a 0x100c0ad817500c6) (w 0x12442418257008a 0x115c0dc810b036e 0xadc2b5408d80a6 0x13e4288847d003a)) (q (w 0x23425781e500b6 0x43423f80b300f2 0xd4239808b0216 0x1244241804d04ae) (w 0x115c0db81b901c6 0xd623b847500a6 0x106202dc097090d 0x16c1e340798072)))) (q (q (q (w 0x20c20a83c680b7 0x22e029845707c2 0x15642f981a100b5 0x6dc09c81730326) (w 0x6e402984570216 0x4cc09d85fa80b7 0x17cc0d5819302e6 0xe5420a83c70342)) (q (w 0x11dc045805b007e 0xd40db83e1090e 0x6e402984570216 0x20c0be85f280b7) (w 0x20e02984570342 0x128c099802b0271 0xae1b7810b02e6 0x66c01381c30aa9))) (q (q (w 0x16c23f836f0056 0x42c01a81b708f6 0xae0dc805308ae 0x11fc15b85f70659) (w 0xbc23b830f00b7 0x5442e982bd08fa 0x42c241802b02f2 0x6dc0dc805308ae)) (q (w 0x11fc04b84768117 0xf1c2e68125021e 0x22c0ed8183090e 0x5e4251800108e2) (w 0x6dc0dc810b0056 0x14c22b803508f6 0xdbc02d84768117 0x11f40bc81510116))))) (q (q (q (q (w 0x6dc241802b0ba6 0xae0dc805308ae 0x121c23b82950051 0x674041807b078e) (w 0xdb4114815d0336 0x14c22b810b0056 0xae01a81b70372 0x1542bc81910575)) (q (w 0x124420180ef03b2 0x65a02dc36d0406 0x11d423f808384ae 0x3bc23e82bd0c0e) (w 0x6dc0dc805308ae 0x22e241802b045a 0x2cc04182e308f9 0x5c00e84f108fe))) (q (q (w 0x120c0dc805308ae 0x16c0458475062e 0x6e4029845708e2 0x6da015c02b036e) (w 0x5ea041c02b02f2 0xac041815d0116 0x11dc0db805308ae 0xb8c10882fa8057)) (q (w 0x11400e80ff047a 0x11cc02680ed044a 0x2cc23f84830056 0x115c0dc81b700b6) (w 0x4a40aa404580a6 0x115c0dc85f5036e 0x120201ac03500a6 0x7dc23e82b705ee)))) (q (q (q (w 0x6dc23880ff006a 0x121c201847f0906 0x5b40ee40358372 0x12040f084850112) (w 0x20e0ce84870906 0xd40b0817701de 0x11fc02284030b9e 0x115c0dc805b08e2)) (q (w 0x100a01ac1b700a6 0xdbc08680bd0472 0x6e40298457006a 0x1341bf4035836e) (w 0x840178192808b 0x14c22b84810106 0x11fc022836d090e 0x4e428d8173083e))) (q (q (w 0x42c29380430276 0x6e40298457006a 0xac239804d036e 0x7ec01984848043) (w 0x54420f847f090e 0x1342c3848302f2 0x6dc01085d308fa 0x42c23980430272)) (q (w 0xac0dc805308ae 0x3b40ad80c68057 0x84015817b02f2 0x6e4029845708e2) (w 0xdbc2154021836e 0x2c00280b08057 0x8608e80208017 0x1d2017c181026d))))))) (q (q (q (q (q (q (w 0x2ec1dd4035829a 0xce2022c0a30362 0x1361be816d02ce 0x16e1be81050595) (w 0x189a022c4630089 0x14f41e2835f00fa 0x11ac0268045035e 0x941be825504ae)) (q (w 0x117c22e85bd037e 0xa1a026c05308de 0x6bc29e835f0422 0xa203ac05308be) (w 0x6b41e2835f00fa 0xdf403a804502ce 0x117c2de81bf004a 0x1340ce805308de))) (q (q (w 0x6b41ea83c48053 0x3bc15e805b008a 0x94014846b05f2 0x117c22e85bd037e) (w 0xf12014c05308de 0xe4029845f0832 0xeec2db8416808b 0xa02026c0bb00d6)) (q (w 0xd7c234819d0052 0x14c23781bf009a 0xe4c07880448053 0xa42c6815f014e) (w 0x6fc026813f004a 0x44c0e6402980a6 0x116295837d0c1e 0x68c07284ff040d)))) (q (q (q (w 0x12742958045034e 0xa409e81c509aa 0xe3a026c13d0872 0x30c03283c100f2) (w 0x73c1d6809102c6 0x10a409f80250b1a 0x10d202dc13d084e 0x3e421b849105a6)) (q (w 0xf0402f819d001e 0x1940474075834e 0x25403a805d075a 0xd403e838f0072) (w 0x16c0d3805f0782 0x9409e8429084e 0x1340338029027e 0x38c107804880b7))) (q (q (w 0x51401a80070a5a 0x16c0268067053a 0x1760d98028806b 0x19606e81a30089) (w 0xabc14a858300e1 0x17403282e103d6 0x19c02d852b006a 0x9409f8029009a)) (q (w 0xdb42854029853a 0xdb40e08468806b 0x16e267821a809b 0x694010405d81c6) (w 0x7ec192405d80ba 0x16c080819302a2 0x125c0c1803506de 0x17407780ed01c6))))) (q (q (q (q (w 0x16e2a58160806b 0x6f4022825f0029 0x8402d8411005a 0x3bc076805d006a) (w 0x82016c17b099e 0x125c2ac800b0346 0x3b42088027099e 0x2f40cd817701c6)) (q (w 0x6ec1fa4035805a 0x5cc09985e50902 0x133c24b803502a6 0x32a01ac02d017a) (w 0x6640b98139004e 0xb424b8035032a 0xdf400a8020806b 0xaec2bc4035806a))) (q (q (w 0x43424880ef03b2 0x14b4005405d8216 0x133c24b80210346 0x802005c0350202) (w 0x125c005812f0256 0x4bc2e2400b806a 0x19e01684970216 0x54c03ac5e50041)) (q (w 0x133c09b817702b6 0x19e01a8067092e 0x3b4208805b0041 0xd4085800b00ce) (w 0x16c0b682b88017 0x10440bb80e30412 0x14ac01684970b9e 0x61409840358016)))) (q (q (q (w 0x54c25185e50c1e 0xc00d801702ee 0x133c24b852b006a 0x4ca001c021005a) (w 0x24267849700ea 0x5dc0a980030216 0xe40e884a8806b 0x1ec04883a3011e)) (q (w 0x7340c981cf0292 0x82415c82350346 0x3bc07180210a56 0x42c1fa803502e6) (w 0x18c00580030002 0x2240fe4003805a 0xd60018370805b 0x19e0e7800f03a5))) (q (q (w 0x35c03ac20b05dd 0x1b203cc16506c2 0x78c100407b831e 0x9d400b85ae80fb) (w 0x3f4176849b00fa 0x56c0ae84f503fe 0x9d203ec36702e6 0x14ac0d2806d0b1a)) (q (w 0x54c0ad807d014a 0x33a03ec531002e 0x1474295804b0082 0x5c0a9815b014a) (w 0x9d2025c07d0a62 0x1f40a9858f00f6 0x5e0ae815b002e 0x51430781850265)))))) (q (q (q (q (q (w 0x5e0b9804b002e 0xbbc0f3820b0515 0x12e0a9815d006e 0xb6a03ec0170041) (w 0xcac24540838636 0xd8c19f84050816 0x56c0ae81510106 0xbe01780208107)) (q (w 0xe0c0b981530106 0xba03ec07d02b6 0x1f400c817302a6 0xa4010402f8a62) (w 0xbe01782da8107 0x21c09840838106 0x61c1bf40878bca 0x972041c083039a))) (q (q (w 0x37c002804b057e 0x3c0e780bb010a 0x54c0ad815d0106 0x14c403e801d02e6) (w 0x1b2002c021005e 0x56c036400f84fa 0x852017c0050002 0x56c00b8369010e)) (q (w 0x14006817302a6 0x4f4010802f0a62 0x4442aa8354800b 0x140bd401786fa) (w 0x1f605081fa805f 0x140ae802f0a62 0x57403e817a8107 0x14ac16d407d800a)))) (q (q (q (w 0x91c2b684ca810b 0x134c25e80f30842 0x5240a2800b0586 0x54c09e8215008a) (w 0x2e0e6813b010a 0x1fc265803300e1 0x3d4066830d0842 0x5441be80a50836)) (q (w 0xcc0a281b48067 0x61413a815302ba 0x21404180850016 0x19407180a28017) (w 0xdf428182750067 0x5dc1a985d7008b 0x1140bb40658016 0x17e41e840458016))) (q (q (w 0xd0c07a819d034e 0xdf428180dd0586 0x134c16484d501b2 0x1fc07481cc80ff) (w 0x11425e813d085a 0x2e032800b06fa 0x262022c145040d 0x19604881d30292)) (q (w 0x1942db806b0651 0xa8c28b80910776 0x2c029846f0522 0x1960058053016e) (w 0x117a035c1410439 0x20e005807f80a6 0x20a042c227054d 0x822041c12700ca))))) (q (q (q (q (w 0x67423783c5015e 0x20c0e680770402 0x504005805308b2 0x462043c00b0232) (w 0x2cc210408b8016 0x2ac12d856902ae 0x19403f408d81de 0x2c0bc81690b2a)) (q (w 0x22a03fc08b024e 0x16422f40838106 0x166029846908de 0x2440a4808b0016) (w 0x24e0e083ea811f 0x11bc05b85b30789 0x2c03280910126 0x7340d6808b024e))) (q (q (w 0x5b428a8089011e 0xa7a047c08f039a 0x1cc069808d0086 0x55403f80d709e6) (w 0x10e04780ef0a42 0xbc402881f50109 0x212028c08b076a 0x9bc1428253046e)) (q (w 0xc1c028836305d2 0x741a8851905c6 0x1b413180610032 0x55406b808b0016) (w 0x10c055815702d2 0x7dc0a4809100fe 0x10e04780ef0a42 0x5b428980890105)))) (q (q (q (w 0x10c0e981cf0a2a 0x14c4051404381ba 0x186021808700a3 0xeec170805100c9) (w 0x10c0458087024e 0x4405a806c80cb 0x1140d8800702f6 0x184307814501c6)) (q (w 0x21c02180650106 0x2c0df40078016 0xcdc1534011800e 0x7c12582168087) (w 0x7e211842d03d2 0x2041e582950151 0xb40c9833f0942 0x39c20f85570346))) (q (q (w 0x3bc071852b0066 0x71c2528425095a 0x992016c0250042 0x3bc09680410582) (w 0x3dc06d40338036 0x73c0e68033042a 0x8429781a306fa 0x1494013801e8067)) (q (w 0x77417480ef042a 0x6f41be8015006e 0x99c131401f832a 0x71c10a8525027e) (w 0x9e00d80250042 0x106286800706fd 0xcc00f818d004e 0x9401081c700aa)))))))) (q (q (q (q (q (q (w 0x7e00d8173005a 0x77407d80ef00bd 0xdf40d18015006e 0x7c0cf819b0326) (w 0x5cc0128021038e 0x10942868214803f 0x8400f818b038e 0x7841c04027804a)) (q (w 0x77420d838700e2 0x3bc071802b00ba 0x6940d180270006 0x5cc010819d0312) (w 0x13c0184027803e 0x8bc0a782890486 0x4a408d84250846 0x9c0e781cd01f2))) (q (q (w 0x71c00d8173003e 0x4200fc0250042 0x840028015027e 0x9c00f8176804f) (w 0xc6c1248346803f 0x9bc048857508c2 0x145412d8393039e 0x186c02b85e50292)) (q (w 0x11a4231845902ee 0x7c0df805308b6 0x992013c021002a 0x6c11d82c10bba) (w 0x734096812901de 0x8400a820902da 0x177429b402b837e 0xac102824b0936)))) (q (q (q (w 0x5b40e6812d0292 0x118c22c8349069a 0x824077801b00a6 0x6e01081bf002a) (w 0xc04233835f0a81 0x105c03b846f02ca 0x38c104833f0036 0x11a400a802701de)) (q (w 0x7c0df805308b6 0x4fc003401b8042 0x8400f81bf0036 0x98400a401b838a) (w 0x7e020837d06da 0x5e429580e30945 0x7c252802782f6 0x7e01081c50036))) (q (q (w 0x54015c13f0015 0x82016c021038a 0xda015c1c50056 0x354023828305ae) (w 0x7a407b824b00fa 0xcf40a9802b042a 0xb4033817b02f2 0x7c212842d0846)) (q (w 0x840e2801b038e 0xcbc0b2401f804a 0x16542e9817902d2 0x116c020837d002a) (w 0x6c0e2801f037e 0x83200dc0530042 0xfd200fc5ef01c6 0x82c10c402b809a))))) (q (q (q (q (w 0x55c27782cd02ee 0xc628a81ce805b 0xc841ec80df0095 0x5840364033839a) (w 0x148c0d181cd0252 0x140bb80e301da 0x14c41b4852b004e 0xbe0178176800b)) (q (w 0x169201bc43d0035 0x10625384d7066a 0x5401480110029 0x5ba00ac0510023) (w 0x19c0df403b8076 0xc40b682090022 0x73c0e98121002a 0x14c23440458022))) (q (q (w 0x119401d845c808f 0x15dc02380530726 0x145c0bb83610662 0xeec07c80df01fa) (w 0x19c0e980450b4e 0x119201dc0110036 0x14c1c9803902de 0xec012801b0186)) (q (w 0x96023805308ba 0x8e4171830506a1 0x75400080190073 0x17941a7825b00f6) (w 0x174c14b837f00ae 0xa422c80ef0156 0x6c1168053037e 0x9400883530bae)))) (q (q (q (w 0x3bc09e838e804b 0x30c0088025005e 0x42415240298076 0x45416a8015002e) (w 0xaa412c81d706ce 0xec00d822d083e 0x9401780ef01d6 0x68c00a40178022)) (q (w 0x10c2022c51d039a 0x4f41b28433006e 0xa400b80450276 0x9401780eb01de) (w 0x1401940178022 0x1600b80250022 0x3ec1b382a90b0d 0x72c0d1804503ba))) (q (q (w 0x940178017000a 0x9d4002c0110076 0x6400e8038802f 0xbc290837f0b9e) (w 0x4407780ab0ba6 0xd3c03c825a803b 0xc041bf86130302 0x1c00e83530bae)) (q (w 0x15c0178017000a 0x4400c817702f6 0x96c03a8360804b 0x740b2806f02d2) (w 0x5dc00b8005000e 0x732014c011005e 0x942f18033822e 0xbc1a985d70032)))))) (q (q (q (q (q (w 0x1c00e8029005a 0x660088017000a 0x96008802f0065 0xefa019c1410c15) (w 0x24424980490172 0x90401981d3004a 0xa24206848d0822 0xa401680190602)) (q (w 0x8b40bb817b00ae 0x1c00e80110036 0x46200cc017000a 0x1dc1e6802b092a) (w 0x5b4048801f03ba 0xdfc0e681d3008a 0x6c1a985d7025a 0x7400c808901c6))) (q (q (w 0x4400b8005000e 0xb40358014803f 0x7400c80e30022 0x7c00b8005000e) (w 0x15d4137849a803f 0x1034208801303be 0x1042594013818e 0xa6029846e804b)) (q (w 0x1c00f803506fd 0xa2015c017000a 0x8b411380250abe 0x16c034802b0232) (w 0x24409d81490026 0x5e40e781cd00c6 0x7740fd816d069a 0x74044801b003e)))) (q (q (q (w 0x3b40088005000e 0x10a009c0170032 0x89c048806900a6 0x7340a481cf0232) (w 0xc0420f816502da 0x7400c80890026 0x5c0088005000e 0x100200ec01b045a)) (q (w 0x107c076801d00a6 0x1400380190026 0x1408c4013802e 0x27418f401980b2) (w 0xb9424a84c903e2 0x3141e6807306ce 0x107c07180150342 0x42c00180270a56))) (q (q (w 0x4c1a985d7002e 0x2c033801b045a 0x4400c802f000a 0x38c0a480448007) (w 0xc008802f002e 0x560b681ec8017 0xd4c2eb808901c6 0x5240e68013007e)) (q (w 0x6c200cc0030022 0x6428a81310206 0xfc0e681d30172 0x2c00180130292) (w 0x52001c00504ea 0x2242d4812d01f2 0x2e00083530bae 0x5dc01885e504e9))))) (q (q (q (w 0x2440e781d30016 0x441a985d70006 0x4c004800d000a 0x2e01e84c28007) (w 0xa3c0058495008d 0x15a400780230456 0xb8c05982fd0606 0xd8404881d505ca)) (q (w 0x9440e7824f04b6 0x144c0a485e5069e 0x27c1bf813b0282 0x5ec00b8007052e) (w 0x6c1168177005e 0x1400883530bae 0x4c004800d0002 0x3bc13a40018006))) (w 0x71400280030002 0x42 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h79 h92 h95 h107 h109 h119 h120 h123 h126 h128 h136
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1828 98),Z3986,(R u65 Z24 65)⟩,⟨Z650,Z2268,(R Z4075 u120 120),Z650⟩,⟨Z1051,Z2733,Z1051,Z1051⟩,⟨Z1414,Z3328,Z1414,Z1414⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1932 98),Z4019,(R Z190 u66 66)⟩,⟨Z785,Z2435,(R Z4104 u109 109),Z785⟩,⟨(R u82 Z1113 82),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1516,Z3911,Z1516,Z1516⟩⟩,⟨⟨Z332,Z2019,Z4038,Z332⟩,⟨Z822,(R u34 (R u18 Z2560 18) 34),Z4136,Z822⟩,⟨Z1210,Z2966,Z1210,Z1210⟩,⟨(R u63 (R u31 Z1569 31) 63),Z3943,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨(R Z507 u66 66),(R u98 Z2157 98),Z4056,(R Z507 u66 66)⟩,⟨Z917,(R (R Z2645 u119 119) u123 123),(R Z4163 u120 120),Z917⟩,⟨Z1280,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1280,Z1280⟩,⟨(R u98 Z1731 98),(R Z3966 u79 79),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1838 98),(R Z3996 u107 107),(R u65 Z28 65)⟩,⟨Z721,(R (R (R Z2299 u47 47) u61 61) u173 173),Z4080,Z721⟩,⟨Z1058,(R Z2747 u119 119),Z1058,Z1058⟩,⟨Z1481,Z3896,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1948 98),(R Z4024 u109 109),(R u65 Z232 65)⟩,⟨Z789,Z2468,(R Z4110 u120 120),Z789⟩,⟨Z1156,(R (R (R Z2934 u59 59) u61 61) u185 185),Z1156,Z1156⟩,⟨Z1532,Z3918,Z1532,Z1532⟩⟩,⟨⟨(R Z348 u79 79),Z2039,Z4043,(R Z348 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2587 82) 98),(R Z4140 u126 126),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1216,Z2995,Z1216,Z1216⟩,⟨Z1606,Z3948,Z1606,Z1606⟩⟩,⟨⟨Z541,(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z4061 u120 120),Z541⟩,⟨Z951,Z2681,Z951,Z951⟩,⟨(R u82 Z1323 82),(R (R Z3123 u92 92) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1739 98),(R (R Z3970 u79 79) u107 107),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1852,Z4006,(R u65 Z32 65)⟩,⟨Z777,Z2332,Z4090,Z777⟩,⟨Z1069,Z2753,Z1069,Z1069⟩,⟨Z1491,Z3901,Z1491,Z1491⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1983 u47 47) u55 55) u167 167),Z4029,(R u65 Z239 65)⟩,⟨Z795,(R Z2486 u128 128),(R Z4117 u107 107),Z795⟩,⟨(R Z1176 u95 95),Z2947,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1551 u126 126),Z3924,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z402,(R Z2062 u120 120),Z4047,Z402⟩,⟨(R u82 Z902 82),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4148,(R u82 Z902 82)⟩,⟨Z1235,(R Z3017 u126 126),Z1235,Z1235⟩,⟨(R (R Z1656 u95 95) u128 128),Z3954,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z595,Z2229,Z4066,Z595⟩,⟨Z962,(R Z2699 u120 120),Z962,Z962⟩,⟨Z1341,(R (R Z3175 u109 109) u126 126),Z1341,Z1341⟩,⟨Z1754,(R Z3975 u79 79),Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1888,Z4014,(R u65 Z126 65)⟩,⟨Z781,Z2368,Z4098,Z781⟩,⟨Z1075,Z2789,Z1075,Z1075⟩,⟨(R Z1497 u95 95),Z3906,(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨Z309,(R Z2008 u119 119),(R Z4033 u126 126),Z309⟩,⟨Z817,Z2525,(R Z4126 u109 109),Z817⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2961 u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z3935,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2112 u107 107) u109 109),Z4052,(R u65 Z447 65)⟩,⟨(R u82 Z909 82),Z2636,(R Z4154 u120 120),(R u82 Z909 82)⟩,⟨Z1268,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1268,Z1268⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3962 u79 79),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z617 u92 92),Z2261,Z4070,(R Z617 u92 92)⟩,⟨(R u82 Z997 82),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z3200 u61 61) u64 64) u190 190),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R Z1794 u107 107),(R Z3979 u79 79),(R Z1794 u107 107),(R Z1794 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1829 98),Z3988,(R u65 Z25 65)⟩,⟨Z652,Z2269,Z4076,Z652⟩,⟨Z1052,Z2743,Z1052,Z1052⟩,⟨Z1447,Z3496,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1936 98),Z4021,(R u65 Z221 65)⟩,⟨Z786,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4105,Z786⟩,⟨(R u82 Z1115 82),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1527,(R Z3914 u120 120),Z1527,Z1527⟩⟩,⟨⟨Z342,Z2020,(R Z4039 u107 107),Z342⟩,⟨Z823,(R u98 (R u82 Z2577 82) 98),(R Z4137 u120 120),Z823⟩,⟨Z1211,Z2977,Z1211,Z1211⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3944,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z512,(R u98 Z2158 98),Z4058,Z512⟩,⟨Z948,(R (R Z2646 u119 119) u123 123),(R (R Z4164 u120 120) u126 126),Z948⟩,⟨Z1282,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1282,Z1282⟩,⟨(R u98 Z1732 98),(R Z3967 u79 79),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1839 98),(R Z3998 u109 109),(R u65 Z29 65)⟩,⟨(R u31 Z730 31),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z4082 u107 107),(R u31 Z730 31)⟩,⟨Z1063,(R Z2748 u119 119),Z1063,Z1063⟩,⟨Z1482,(R Z3897 u79 79),Z1482,Z1482⟩⟩,⟨⟨(R u65 Z233 65),Z1955,Z4025,(R u65 Z233 65)⟩,⟨Z790,Z2479,Z4111,Z790⟩,⟨Z1158,(R (R (R Z2935 u59 59) u61 61) u185 185),Z1158,Z1158⟩,⟨Z1534,(R Z3919 u79 79),Z1534,Z1534⟩⟩,⟨⟨Z395,Z2042,Z4044,Z395⟩,⟨(R u82 (R u65 Z864 65) 82),Z2594,Z4142,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1222,Z3001,Z1222,Z1222⟩,⟨Z1646,Z3949,Z1646,Z1646⟩⟩,⟨⟨Z546,(R (R (R Z2195 u47 47) u59 59) u171 171),Z4062,Z546⟩,⟨Z952,Z2682,Z952,Z952⟩,⟨(R u82 Z1331 82),(R u127 Z3161 127),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1740 98),(R (R Z3971 u79 79) u109 109),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1866,Z4008,(R (R u65 Z34 65) u66 66)⟩,⟨Z778,Z2333,Z4092,Z778⟩,⟨Z1070,Z2755,Z1070,Z1070⟩,⟨(R Z1494 u95 95),Z3902,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z4030 u120 120),(R Z298 u66 66)⟩,⟨Z797,(R Z2487 u128 128),(R Z4119 u107 107),Z797⟩,⟨(R (R Z1177 u95 95) u119 119),Z2956,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1552 u126 126),Z3925,(R Z1552 u126 126),(R Z1552 u126 126)⟩⟩,⟨⟨Z404,(R Z2063 u120 120),Z4048,Z404⟩,⟨(R u82 Z903 82),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4150,(R u82 Z903 82)⟩,⟨Z1262,Z3071,Z1262,Z1262⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),Z3959,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z598,Z2230,Z4067,Z598⟩,⟨Z963,Z2700,Z963,Z963⟩,⟨Z1381,Z3194,Z1381,Z1381⟩,⟨Z1763,(R Z3976 u79 79),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1894,(R Z4016 u126 126),(R u65 Z128 65)⟩,⟨Z782,(R (R Z2380 u109 109) u126 126),Z4100,Z782⟩,⟨(R u82 Z1103 82),(R (R Z2801 u120 120) u126 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1499 u95 95),(R Z3907 u107 107),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨Z310,(R Z2009 u119 119),Z4034,Z310⟩,⟨Z819,Z2537,(R (R Z4132 u109 109) u126 126),Z819⟩,⟨Z1182,(R Z2962 u123 123),Z1182,Z1182⟩,⟨(R u63 (R u31 Z1563 31) 63),Z3938,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2145 98),Z4053,(R u65 Z449 65)⟩,⟨(R u82 Z910 82),(R (R Z2641 u119 119) u123 123),(R Z4158 u120 120),(R u82 Z910 82)⟩,⟨Z1273,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1273,Z1273⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3963 u79 79),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z618,Z2262,Z4072,Z618⟩,⟨(R u82 Z1000 82),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R Z1796 u107 107),(R (R Z3980 u79 79) u126 126),(R Z1796 u107 107),(R Z1796 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1836 98),Z3992,(R u65 Z26 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2271 u107 107),Z4077,(R (R Z666 u79 79) u109 109)⟩,⟨Z1053,Z2744,Z1053,Z1053⟩,⟨Z1478,Z3641,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1937 98),Z4022,(R u65 Z226 65)⟩,⟨Z787,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4107,Z787⟩,⟨(R u82 Z1120 82),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1528,Z3915,Z1528,Z1528⟩⟩,⟨⟨Z345,Z2021,(R Z4040 u109 109),Z345⟩,⟨(R Z825 u79 79),(R u98 (R u82 Z2583 82) 98),Z4138,(R Z825 u79 79)⟩,⟨Z1213,Z2978,Z1213,Z1213⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3945,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z519,(R u98 Z2160 98),Z4059,Z519⟩,⟨Z949,Z2647,(R Z4167 u126 126),Z949⟩,⟨Z1286,(R (R Z3121 u92 92) u123 123),Z1286,Z1286⟩,⟨(R u98 Z1735 98),(R Z3968 u79 79),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1840 98),Z4000,(R u65 Z30 65)⟩,⟨(R u31 Z736 31),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z4084 u109 109),(R u31 Z736 31)⟩,⟨Z1064,(R Z2750 u119 119),Z1064,Z1064⟩,⟨Z1483,Z3899,Z1483,Z1483⟩⟩,⟨⟨(R u65 Z237 65),Z1958,Z4027,(R u65 Z237 65)⟩,⟨Z792,(R Z2482 u128 128),(R Z4113 u126 126),Z792⟩,⟨Z1161,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1161,Z1161⟩,⟨Z1538,Z3922,Z1538,Z1538⟩⟩,⟨⟨Z398,(R Z2060 u120 120),Z4045,Z398⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4144,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1225,Z3007,Z1225,Z1225⟩,⟨(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z3951 u109 109),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z1654 u92 92) u95 95) u128 128)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4063,(R (R Z560 u79 79) u107 107)⟩,⟨Z960,Z2693,Z960,Z960⟩,⟨(R u82 Z1332 82),(R u127 Z3163 127),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z3972 u79 79),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1881,(R Z4010 u120 120),(R u65 Z117 65)⟩,⟨Z779,Z2339,Z4094,Z779⟩,⟨Z1072,Z2767,Z1072,Z1072⟩,⟨(R Z1495 u95 95),Z3903,(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨Z300,(R Z2005 u119 119),Z4031,Z300⟩,⟨Z815,Z2488,(R Z4122 u107 107),Z815⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2959 u123 123),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z3929 u107 107),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨(R u65 Z443 65),Z2064,(R Z4049 u126 126),(R u65 Z443 65)⟩,⟨(R u82 Z906 82),Z2624,(R Z4152 u126 126),(R u82 Z906 82)⟩,⟨Z1264,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1264,Z1264⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3960 u126 126),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R Z612 u92 92),Z2233,(R Z4068 u107 107),(R Z612 u92 92)⟩,⟨Z964,(R (R (R Z2721 u55 55) u61 61) u181 181),Z964,Z964⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z1779,(R (R Z3977 u79 79) u120 120),Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1900 u109 109),Z4017,(R u65 Z129 65)⟩,⟨Z783,(R u127 Z2416 127),(R Z4102 u126 126),Z783⟩,⟨(R u82 Z1107 82),(R (R Z2805 u120 120) u126 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1500,(R Z3908 u109 109),Z1500,Z1500⟩⟩,⟨⟨Z320,(R Z2010 u119 119),Z4035,Z320⟩,⟨Z820,Z2538,Z4134,Z820⟩,⟨Z1192,(R Z2964 u123 123),Z1192,Z1192⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z3940 u79 79),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2148 98),(R Z4054 u107 107),(R u65 Z450 65)⟩,⟨(R u82 Z914 82),(R (R Z2642 u119 119) u123 123),Z4160,(R u82 Z914 82)⟩,⟨Z1274,Z3111,Z1274,Z1274⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z3964 u79 79),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z622,Z2265,Z4073,Z622⟩,⟨(R u82 Z1009 82),Z2731,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z3255 127),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z3982,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1837 98),Z3994,(R u65 Z27 65)⟩,⟨Z671,(R (R (R Z2297 u47 47) u61 61) u173 173),(R Z4078 u126 126),Z671⟩,⟨Z1057,Z2745,Z1057,Z1057⟩,⟨Z1480,Z3895,Z1480,Z1480⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1943 98),(R Z4023 u107 107),(R u65 Z231 65)⟩,⟨Z788,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4109,Z788⟩,⟨Z1129,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1129,Z1129⟩,⟨Z1529,Z3916,Z1529,Z1529⟩⟩,⟨⟨(R Z347 u79 79),Z2031,Z4041,(R Z347 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2586 82) 98),Z4139,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1214,Z2994,Z1214,Z1214⟩,⟨(R u63 (R u31 Z1573 31) 63),Z3946,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨Z522,(R (R (R Z2191 u47 47) u59 59) u171 171),Z4060,Z522⟩,⟨Z950,Z2652,Z950,Z950⟩,⟨(R u82 Z1319 82),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1736 98),(R Z3969 u79 79),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1841 98),Z4004,(R u65 Z31 65)⟩,⟨(R (R Z746 u47 47) u143 143),Z2329,Z4086,(R (R Z746 u47 47) u143 143)⟩,⟨Z1065,(R Z2752 u119 119),Z1065,Z1065⟩,⟨Z1490,Z3900,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1982 u47 47) u55 55) u167 167),Z4028,(R u65 Z238 65)⟩,⟨Z793,(R Z2484 u128 128),(R Z4115 u107 107),Z793⟩,⟨Z1167,Z2945,Z1167,Z1167⟩,⟨Z1540,Z3923,Z1540,Z1540⟩⟩,⟨⟨Z399,(R Z2061 u120 120),(R Z4046 u120 120),Z399⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4146 u120 120),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1231 u120 120),(R Z3016 u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),Z3952,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z1655 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z565,Z2223,(R Z4064 u126 126),Z565⟩,⟨Z961,(R Z2696 u120 120),Z961,Z961⟩,⟨(R Z1337 u92 92),(R u127 Z3165 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1746,(R Z3974 u79 79),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1882,Z4012,(R u65 Z125 65)⟩,⟨Z780,Z2345,(R Z4096 u120 120),Z780⟩,⟨Z1074,Z2768,Z1074,Z1074⟩,⟨(R Z1496 u95 95),Z3905,(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z308,(R Z2007 u119 119),Z4032,Z308⟩,⟨Z816,Z2499,(R Z4124 u109 109),Z816⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2960 u123 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z3931,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨(R u65 Z446 65),Z2076,Z4050,(R u65 Z446 65)⟩,⟨(R u82 Z907 82),Z2630,Z4153,(R u82 Z907 82)⟩,⟨Z1265,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1265,Z1265⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z3961 u79 79),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R Z614 u92 92),Z2242,(R Z4069 u109 109),(R Z614 u92 92)⟩,⟨Z966,(R (R (R Z2722 u55 55) u61 61) u181 181),Z966,Z966⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z1791,(R Z3978 u79 79),Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1903 u109 109),Z4018,(R u65 Z130 65)⟩,⟨Z784,(R (R (R Z2430 u79 79) u107 107) u109 109),(R Z4103 u107 107),Z784⟩,⟨(R u82 Z1109 82),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1510,Z3909,Z1510,Z1510⟩⟩,⟨⟨Z329,Z2011,Z4037,Z329⟩,⟨Z821,Z2539,Z4135,Z821⟩,⟨Z1202,Z2965,Z1202,Z1202⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3942,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2151 98),(R Z4055 u109 109),(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2644 u123 123),(R Z4162 u120 120),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1277,(R (R Z3118 u123 123) u128 128),Z1277,Z1277⟩,⟨(R u98 Z1730 98),(R Z3965 u79 79),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z634,Z2266,Z4074,Z634⟩,⟨Z1023,Z2732,Z1023,Z1023⟩,⟨Z1413,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1413,Z1413⟩,⟨(R u98 Z1827 98),Z3984,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
