import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1247297 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15436914790) (lf 90119) (lf 90119)) (lf 130853629149326) (lf 139103322218709) (lf 3309875)) (node (lf 96217938911367) (lf 680003) (lf 1071984270166769830) (lf 3424627)) (node (lf 50031738740763) (lf 14832771277) (lf 16040943791) (lf 86871887822876)) (node (lf 1482921) (lf 16443416787) (lf 16712007896) (lf 128654538260526))) (node (node (node (lf 4765048839) (lf 136355146301546) (lf 4765048839) (lf 4765048839)) (lf 133603213598867) (lf 1843423) (lf 3162439)) (node (lf 5570224147) (lf 1026937276964864194) (lf 136905372803241) (lf 3391869)) (node (lf 1286173) (lf 1071978771065127054) (lf 132507124990160) (lf 10603487262)) (node (lf 8486285992611741450374) (lf 66526963769431) (lf 210015311609918) (lf 136351925076026))) (node (node (lf 5033287691) (lf 66524279119897) (lf 1013431976714764496) (lf 3490139)) (node (lf 17044108140551) (lf 13490512009) (lf 130307900137643) (lf 95667175669776)) (node (lf 10671546511) (lf 16175079633) (lf 133605831098546) (lf 138549069316126)) (node (lf 129205167038635) (lf 1008925627771322520) (lf 3482023) (lf 16241942642))) (node (node (lf 774704907479523466) (lf 2072763) (lf 1908965) (lf 3309929)) (node (lf 10330573011789929414664) (lf 14698504331) (lf 132507057873101) (lf 10939990040)) (node (lf 1843357) (lf 133605361361107) (lf 139104664576181) (lf 15704809578)) (node (lf 1941677) (lf 53332555817037) (lf 3440927) (lf 15369715802)))) (node (node (node (node (lf 1335431) (lf 16108003440) (lf 1335431) (lf 1335431)) (lf 62125695688721) (lf 139103322218653) (lf 3391803)) (node (lf 6420178585566483398790) (lf 1728707) (lf 62129454243913) (lf 3309941)) (node (lf 120407060603019) (lf 15906480269) (lf 1974385) (lf 10469531676)) (node (lf 1876149) (lf 52232775721043) (lf 14020102025498824900700) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 7852171315) (lf 1843297) (lf 3244363)) (node (lf 10403111059) (lf 12027664485213765386246) (lf 9150634525732254580904) (lf 3506557)) (node (lf 1279072873654419468) (lf 53331750395921) (lf 64329148424243) (lf 10603749406)) (node (lf 7046832169) (lf 66526426865689) (lf 8658067569) (lf 14630469699))) (node (node (lf 10403045515) (lf 1414164371814629418) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 47830836371463) (lf 14564270217) (lf 1071986469458690218) (lf 123154966773776)) (node (lf 999886538786652302) (lf 132505178546321) (lf 66528306159669) (lf 12483584058)) (node (lf 129204361715851) (lf 51133398278171) (lf 3244301) (lf 14630469718))) (node (node (lf 17043571204107) (lf 1482909) (lf 1612345848116297798) (lf 3457387)) (node (lf 17044376608787) (lf 5436448843) (lf 130307900154029) (lf 13087473688)) (node (lf 1008893188419813520) (lf 981901281160872082) (lf 9150688575524852891828) (lf 16643981347)) (node (lf 26941189349391) (lf 68725987057749) (lf 3178789) (lf 133055537627226)))) (node (node (node (node (lf 1597579) (lf 16913309820) (lf 1597579) (lf 1597579)) (lf 63225878454323) (lf 1826911) (lf 3522875)) (node (lf 10035244958226898321416) (lf 1646787) (lf 66528037642281) (lf 3408249)) (node (lf 120409073901723) (lf 14966988943) (lf 13577380161132188991568) (lf 123155772080156)) (node (lf 56628003266567) (lf 48934106488855) (lf 1711436585663037532) (lf 119859250413626))) (node (node (lf 92918464454791) (lf 16443154611) (lf 12987084341976450695256) (lf 3359063)) (node (lf 14161240211) (lf 15503777927) (lf 59930564976683) (lf 3408255)) (node (lf 34636696870935) (lf 62127843385361) (lf 1666395641519685682) (lf 123155906297886)) (node (lf 127554691580040) (lf 66526426767385) (lf 8657969249) (lf 1876035))) (node (node (lf 13624369291) (lf 11584834533905444192282) (lf 8929260084949279064226) (lf 3514795)) (node (lf 10268893319) (lf 58829979607051) (lf 1941613) (lf 128652524994576)) (node (lf 1302681) (lf 63227757764691) (lf 68727597867061) (lf 14630469667)) (node (lf 8633859947400709554314) (lf 12765570287955624935450) (lf 3522833) (lf 15435874390))) (node (node (lf 25840603750407) (lf 2072733) (lf 128108608643239) (lf 3408241)) (node (lf 32437539397651) (lf 6241787981) (lf 9298226494919463764140) (lf 10201374744)) (node (lf 1368227) (lf 6241820755) (lf 13872528070710125199448) (lf 11677491246)) (node (lf 11142112670088899674126) (lf 68725987057693) (lf 3326245) (lf 15369764960)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 16308936883) (lf 6376087639) (lf 3178821)) (node (lf 1543675923) (lf 1876169) (lf 132506789404841) (lf 3506553)) (node (lf 8043492070650799079562) (lf 1071978771065159878) (lf 132507192107217) (lf 131951865233436)) (node (lf 127004935774343) (lf 12617996332616565440534) (lf 139104597410012) (lf 126456320278586))) (node (node (lf 1138699) (lf 1458342) (lf 15101321433) (lf 3539287)) (node (lf 954862087519248530) (lf 7047159881) (lf 1630361895557480490) (lf 3539327)) (node (lf 10551960982613777367054) (lf 14027432081) (lf 133605898215603) (lf 128653464518686)) (node (lf 58827831861259) (lf 136904298930377) (lf 3260675) (lf 15704342595))) (node (node (lf 24740957921293) (lf 102816283967642) (lf 860261) (lf 3408231)) (node (lf 1253401) (lf 15772262603) (lf 68726792478765) (lf 138548129792016)) (node (lf 10537345169) (lf 63228026183699) (lf 139104933028083) (lf 1876003)) (node (lf 7315234829) (lf 999920078253801626) (lf 3490077) (lf 16643981398))) (node (node (lf 11745239183) (lf 4228243487) (lf 127008828350631) (lf 3506545)) (node (lf 32437673615379) (lf 14027432139) (lf 1974511) (lf 131951596797976)) (node (lf 10773348927599370633250) (lf 7852499029) (lf 136905641238745) (lf 123156980039726)) (node (lf 131403384971431) (lf 139103322218715) (lf 3457327) (lf 133055940280416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342629) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 130853629116558) (lf 123709890928797) (lf 3326259)) (node (lf 10671480967) (lf 811075) (lf 1071983720075411622) (lf 3473779)) (node (lf 85232590957988797898440714) (lf 15906513101) (lf 1958119) (lf 10940022812)) (node (lf 1876137) (lf 14832836821) (lf 136905574121688) (lf 131953073193006))) (node (node (node (lf 10134560903) (lf 138554169589866) (lf 10134560903) (lf 10134560903)) (lf 8929061900174174208146) (lf 1827035) (lf 3211591)) (node (lf 3422773267) (lf 1630279) (lf 132506789159081) (lf 3416479)) (node (lf 1279038238836817932) (lf 1071978770662473870) (lf 132507124957392) (lf 10940039198)) (node (lf 1384489) (lf 53332287348761) (lf 1958111) (lf 138550948364346))) (node (node (lf 5033385995) (lf 66524279021593) (lf 1859683) (lf 3539291)) (node (lf 47830836387863) (lf 14564335817) (lf 131407411962027) (lf 102264245534736)) (node (lf 14966579351) (lf 16174948497) (lf 2007157) (lf 11677319203)) (node (lf 129204227498123) (lf 1117012018828214424) (lf 3514795) (lf 16643981379))) (node (node (lf 918828892453707914) (lf 12550774941) (lf 1941733) (lf 3359083)) (node (lf 14563877015) (lf 15772246155) (lf 132507057873069) (lf 95667712540696)) (node (lf 1253521) (lf 120410819158163) (lf 134706483601589) (lf 16107044899)) (node (lf 15906218125) (lf 68725987057755) (lf 3473695) (lf 126458467762266)))) (node (node (node (node (lf 1597575) (lf 16242221170) (lf 1597575) (lf 1597575)) (lf 62125695672337) (lf 8265136760400524181660) (lf 3440955)) (node (lf 1187857) (lf 1859779) (lf 66527500755017) (lf 3342709)) (node (lf 120409073885339) (lf 8707854109071898132620) (lf 62129722695761) (lf 13087506460)) (node (lf 1026919682631073954) (lf 48934106587207) (lf 1711438235534524524) (lf 12482797626))) (node (node (node (lf 11208417415) (lf 136355683172466) (lf 11208417415) (lf 11208417415)) (lf 7852204085) (lf 53332555800657) (lf 3342667)) (node (lf 12013723795) (lf 12027736542807803314182) (lf 9150666052578913616040) (lf 3539325)) (node (lf 1286299) (lf 62127843418129) (lf 63228563054643) (lf 13087522846)) (node (lf 11342766217) (lf 66526963769417) (lf 8658067553) (lf 14631329882))) (node (node (lf 11476787339) (lf 1414164371814629402) (lf 106994141370980030466244642) (lf 3440993)) (node (lf 10256524826167014998022) (lf 15638012041) (lf 8781713157805590528170) (lf 9664503824)) (node (lf 10671595665) (lf 8855446076609772716176) (lf 68727329415253) (lf 1597603)) (node (lf 129205167022219) (lf 52232909905995) (lf 3326221) (lf 15033172054))) (node (node (lf 25839664226315) (lf 2072757) (lf 1612345848116297766) (lf 3539307)) (node (lf 17044376608779) (lf 6241755211) (lf 139104396091597) (lf 10201251864)) (node (lf 319523) (lf 1089987672217763986) (lf 9298262528114529304756) (lf 16644333688)) (node (lf 34637904994343) (lf 53332555767837) (lf 3195173) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 128658296356966) (lf 1335443) (lf 1335443)) (lf 11289668610479358230546) (lf 6510338139) (lf 3162431)) (node (lf 10035389090457605750792) (lf 1745091) (lf 108807751456828358694338600) (lf 3424633)) (node (lf 120409073868947) (lf 14966939847) (lf 13577380161132188991536) (lf 15369207836)) (node (lf 11745435815) (lf 12617996333166656897094) (lf 16980549869) (lf 123157785346106))) (node (node (lf 110512261177481) (lf 2007221) (lf 12987084341976450695248) (lf 3408215)) (node (lf 14161436819) (lf 1035937878814244998) (lf 1630362445917470794) (lf 3441023)) (node (lf 10551960965571011592206) (lf 62128917192721) (lf 1666395090623021106) (lf 10604027934)) (node (lf 1400875) (lf 136904298930389) (lf 3162371) (lf 1876163))) (node (node (lf 13624500363) (lf 12550824107) (lf 8929278099347788546210) (lf 3539297)) (node (lf 10671546515) (lf 12175256454401242972170) (lf 68727060930667) (lf 131951059927056)) (node (lf 15100797081) (lf 63228026216531) (lf 112434528969722038816768052) (lf 14631067738)) (node (lf 8633913990596238000266) (lf 120410684874907) (lf 3211543) (lf 15704342614))) (node (node (lf 9961448974183116652550) (lf 1135009372759752860) (lf 131407277777063) (lf 3441009)) (node (lf 50029725442067) (lf 5436448781) (lf 9298240007367613317292) (lf 15369175064)) (node (lf 1400995) (lf 7852433491) (lf 13872528070710125199416) (lf 13087653934)) (node (lf 11142112670088899641358) (lf 68725718556701) (lf 3359023) (lf 126458870415456)))) (node (node (node (node (lf 1543626759) (lf 138553901154406) (lf 1543626759) (lf 1543626759)) (lf 12550824083) (lf 6376087583) (lf 3195205)) (node (lf 3422724115) (lf 1745101) (lf 136904835915977) (lf 3187075)) (node (lf 8043618172539944263826) (lf 999913480043151502) (lf 132507057856721) (lf 133051376877596)) (node (lf 11745419399) (lf 1777753) (lf 1056863) (lf 128655343566906))) (node (node (lf 1006739467) (lf 1458326) (lf 15101321425) (lf 3359067)) (node (lf 1237015) (lf 14027399367) (lf 131407546245347) (lf 83572547584016)) (node (lf 86441664369572064459407374) (lf 15101206729) (lf 134156727894226) (lf 131951999451166)) (node (lf 102816082665643) (lf 123709622395033) (lf 3293443) (lf 15705071722))) (node (node (lf 42333143965709) (lf 1532085) (lf 893029) (lf 3424615)) (node (lf 48929945346069) (lf 129207314784459) (lf 68727060930637) (lf 85772107743256)) (node (lf 1286297) (lf 102157552558725185994768402) (lf 136905641320661) (lf 15435874339)) (node (lf 1417387) (lf 990912328639266970) (lf 3522845) (lf 16912449622))) (node (node (lf 96217938911371) (lf 1432179320012783646) (lf 1071984270166999238) (lf 3539313)) (node (lf 50029859659795) (lf 14832738507) (lf 16175194287) (lf 133051108442136)) (node (lf 1384611) (lf 7852433429) (lf 136905574121688) (lf 11677769774)) (node (lf 131403384938639) (lf 123709890977949) (lf 3506479) (lf 136354475212896))))) (node (node (node (node (node (lf 1138823) (lf 15705350250) (lf 1138823) (lf 1138823)) (lf 1071952929991475342) (lf 139103322218701) (lf 3211577)) (node (lf 11745222791) (lf 1630403) (lf 1908841) (lf 3506547)) (node (lf 120407194837147) (lf 15906611405) (lf 16040911023) (lf 95667980976156)) (node (lf 1482925) (lf 16443449557) (lf 2072701) (lf 133052584837166))) (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 3825639475) (lf 14967070879) (lf 3342663)) (node (lf 5570453523) (lf 56630687899719) (lf 136904835670185) (lf 3441021)) (node (lf 1279072873654468628) (lf 1712209) (lf 132506990739664) (lf 95668115193886)) (node (lf 3825541159) (lf 66526426882073) (lf 1949918) (lf 704579))) (node (node (lf 5033517067) (lf 1405154423310975000) (lf 63229100089443) (lf 3318163)) (node (lf 47830433718279) (lf 15638077641) (lf 129207851638955) (lf 9664380944)) (node (lf 14966579343) (lf 132506252353741) (lf 68727597867123) (lf 11678277678)) (node (lf 102816082649227) (lf 1794139) (lf 3547567) (lf 16644595832))) (node (node (lf 918828892453732493) (lf 16980074669) (lf 2007269) (lf 3391851)) (node (lf 972861642219094152) (lf 8634058123378647646346) (lf 139104127639757) (lf 102264782405656)) (node (lf 1843353) (lf 133604958691475) (lf 139104933028053) (lf 16107462768)) (node (lf 1433647) (lf 53332555816989) (lf 3490079) (lf 128657491050586)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 62125695639569) (lf 9298154428528259072156) (lf 3473723)) (node (lf 26939175837705) (lf 630857) (lf 66527500754985) (lf 3252619)) (node (lf 120407194820755) (lf 14027415751) (lf 70926084186161) (lf 10469687324)) (node (lf 1368103) (lf 48934106587159) (lf 1711438235534524508) (lf 13087752250))) (node (node (node (lf 13355901063) (lf 138554706460786) (lf 13355901063) (lf 13355901063)) (lf 1482931) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 14161207443) (lf 15503794375) (lf 1925227) (lf 3359103)) (node (lf 1302559) (lf 62128917192777) (lf 1666395641519816786) (lf 10603905054)) (node (lf 15637749927) (lf 53332287234073) (lf 8658034801) (lf 15033172035))) (node (node (lf 13624270987) (lf 1414164371814563866) (lf 133606435250403) (lf 3473761)) (node (lf 10268893331) (lf 1663051) (lf 1071986469458493610) (lf 15369109520)) (node (lf 1302685) (lf 1728595) (lf 68727329415221) (lf 704547)) (node (lf 6862972516324592599178) (lf 12765570287955625001034) (lf 3326223) (lf 827478))) (node (node (lf 25840603766799) (lf 1417373) (lf 1612345848116068390) (lf 3285391)) (node (lf 32437673631771) (lf 7315497035) (lf 139104396091565) (lf 119856968712216)) (node (lf 417827) (lf 1744981) (lf 9298276040562678857908) (lf 16912769148)) (node (lf 34637770743847) (lf 68725987057741) (lf 3227941) (lf 138553095848026)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 11289920812058490978322) (lf 6510338135) (lf 3350935)) (node (lf 14026940559) (lf 1679561) (lf 136905372803303) (lf 3449251)) (node (lf 120409073868939) (lf 14966939791) (lf 13577380161132188794928) (lf 126454307012636)) (node (lf 11342766215) (lf 12617996333166656897046) (lf 16980549853) (lf 12483076154))) (node (node (lf 900812294115631238) (lf 12013854871) (lf 12987084341976450662480) (lf 3424599)) (node (lf 15944596496403) (lf 1646665) (lf 1630362445917470762) (lf 3473791)) (node (lf 10551960982613777399830) (lf 15101206733) (lf 134706483716275) (lf 15369224222)) (node (lf 32438747504683) (lf 123709622493337) (lf 3195139) (lf 15435874371))) (node (node (lf 7453250302387237781643) (lf 12550824091) (lf 1876069) (lf 3162467)) (node (lf 10671546503) (lf 12175328511995280900106) (lf 62129722712109) (lf 133050571571216)) (node (lf 1302673) (lf 50033618214931) (lf 112434676543674628493180980) (lf 15033172003)) (node (lf 3288703019) (lf 999920078253867210) (lf 3522841) (lf 16107044950))) (node (node (lf 9731956875) (lf 4228341807) (lf 128108608413863) (lf 3457393)) (node (lf 32437539397643) (lf 7315628109) (lf 16175194347) (lf 126454038577176)) (node (lf 1466531) (lf 5704933397) (lf 13872528070710125068344) (lf 11677646894)) (node (lf 11142112669538808283150) (lf 123709890978005) (lf 3408175) (lf 128657893703776)))) (node (node (node (node (lf 4764852231) (lf 131957099724906) (lf 4764852231) (lf 4764852231)) (lf 16308986035) (lf 6376054815) (lf 3293509)) (node (lf 1812127763) (lf 1876173) (lf 136904835915945) (lf 3219847)) (node (lf 8043618172539944263818) (lf 1071971074081079438) (lf 1085498367919587536) (lf 136349911810076)) (node (lf 15503581351) (lf 53332287348821) (lf 1056831) (lf 131953878499386))) (node (node (lf 2885787659) (lf 1360022) (lf 15101305049) (lf 3391835)) (node (lf 17044108140563) (lf 14564270279) (lf 130307900334283) (lf 85771570872336)) (node (lf 10671579287) (lf 16174948553) (lf 134156727894194) (lf 133051511095326)) (node (lf 96218878664843) (lf 136904298930329) (lf 3326211) (lf 16107044931))) (node (node (lf 9887797121270329483274) (lf 1532077) (lf 958565) (lf 3457383)) (node (lf 31337759301641) (lf 120410282221707) (lf 68727060930605) (lf 86871619387416)) (node (lf 15100780697) (lf 102158438002440724053245970) (lf 136905641320629) (lf 15436374118)) (node (lf 15906218155) (lf 999919527894007962) (lf 3359007) (lf 123159932829786))) (node (node (lf 10671480971) (lf 581699) (lf 1071984270166999206) (lf 3359091)) (node (lf 32437673615371) (lf 15906480331) (lf 16040943847) (lf 136349643374616)) (node (lf 1482915) (lf 14564368595) (lf 16712106216) (lf 15369355310)) (node (lf 96218677297294) (lf 139103053766869) (lf 3522863) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 16107044965) (lf 1204359) (lf 1204359)) (lf 62125695688749) (lf 123709890863261) (lf 3359035)) (node (lf 11745353871) (lf 1663171) (lf 66528037642343) (lf 3539315)) (node (lf 120407060603027) (lf 14832738445) (lf 1958063) (lf 102265050841116)) (node (lf 1876141) (lf 16443482325) (lf 68727329366109) (lf 136351119769646))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 3557187605) (lf 1826975) (lf 3162443)) (node (lf 12013707411) (lf 56630687883271) (lf 8855486620552901755048) (lf 3473789)) (node (lf 1279072873654468620) (lf 62128917192781) (lf 1990771) (lf 102265185058846)) (node (lf 3825606697) (lf 53332287332377) (lf 8658067577) (lf 1597526))) (node (node (lf 11476770955) (lf 1531963) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 47830836371475) (lf 15638143177) (lf 1071986469458690250) (lf 119856431841296)) (node (lf 122606218043535) (lf 132506252353737) (lf 66528306159701) (lf 12482723875)) (node (lf 129205167055019) (lf 51133398278219) (lf 3383707) (lf 16913031292))) (node (node (lf 1171471) (lf 16980074653) (lf 1892455) (lf 3441003)) (node (lf 1269787) (lf 1679437) (lf 139104127639725) (lf 10201096216)) (node (lf 1843345) (lf 133605361344659) (lf 139104933028021) (lf 16241680498)) (node (lf 26941189349415) (lf 68725718605853) (lf 3522847) (lf 131956025983066)))) (node (node (node (node (lf 1335435) (lf 16644874360) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 9298167940976408625308) (lf 3506491)) (node (lf 44533509398541) (lf 11953940565911115726914) (lf 66528037642313) (lf 3375481)) (node (lf 120407194820747) (lf 16040730827) (lf 62129722499121) (lf 119857237147676)) (node (lf 56628003282983) (lf 52232775721031) (lf 1711438235534458972) (lf 12482953274))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 12148170901) (lf 12986944728738600517712) (lf 3277139)) (node (lf 12013756563) (lf 13490512007) (lf 59930565173291) (lf 3383707)) (node (lf 17044242358287) (lf 53331750363153) (lf 1666395641519816754) (lf 119857371365406)) (node (lf 15637749897) (lf 66526963769369) (lf 8658034785) (lf 15033983072))) (node (node (lf 11476885643) (lf 1414162721943142426) (lf 8634112179769926238370) (lf 3490145)) (node (lf 10671562903) (lf 58829979623499) (lf 1071985919098699946) (lf 126453501706256)) (node (lf 15100797085) (lf 50033618231379) (lf 68727597867093) (lf 1335382)) (node (lf 8633913991695816810658) (lf 12765570287955625000986) (lf 3375377) (lf 1876054))) (node (node (lf 25840603750411) (lf 2072749) (lf 131407277777123) (lf 3375473)) (node (lf 50029859676187) (lf 5167996941) (lf 8855504637150434525356) (lf 123155503644696)) (node (lf 811043) (lf 5973385299) (lf 2039929) (lf 102266258800686)) (node (lf 11142112670088899674150) (lf 53332555702301) (lf 3309861) (lf 15033213024)))) (node (node (node (node (lf 873787397950750854) (lf 133056342933606) (lf 873787397950750854) (lf 873787397950750854)) (lf 12550840499) (lf 6510338079) (lf 3547567)) (node (lf 936828446616682632) (lf 1745097) (lf 132506789404873) (lf 3473785)) (node (lf 6862900449933387776138) (lf 16040681615) (lf 13577380161131920359472) (lf 128653330300956)) (node (lf 15503532199) (lf 12617996333166656798742) (lf 16980484317) (lf 15369453626))) (node (node (lf 900812294652502150) (lf 11946737814) (lf 12987084341976316444752) (lf 3490135)) (node (lf 29139004497941) (lf 5973352521) (lf 1630362445917274154) (lf 3506559)) (node (lf 10551960982613777399822) (lf 16174948557) (lf 134706483585203) (lf 126454441230366)) (node (lf 58827831894059) (lf 136903762026649) (lf 3227907) (lf 15436636262))) (node (node (lf 15944059559947) (lf 12550758555) (lf 827491) (lf 3359079)) (node (lf 711652314142883974) (lf 14698520779) (lf 68726792478797) (lf 136349106503696)) (node (lf 1843359) (lf 63227757748243) (lf 112434676557187076642734132) (lf 15033720928)) (node (lf 7315267629) (lf 999920078253867162) (lf 3244315) (lf 16241279062))) (node (node (lf 9731956871) (lf 4228341791) (lf 131407143526567) (lf 3482023)) (node (lf 50031738724379) (lf 7315496973) (lf 16175194343) (lf 128653061865496)) (node (lf 1859747) (lf 6241853525) (lf 13872528070709319761976) (lf 119858445107246)) (node (lf 96218744414351) (lf 123709890977997) (lf 3440943) (lf 131956428636256)))) (node (node (node (node (lf 4764917767) (lf 133056611369066) (lf 4764917767) (lf 4764917767)) (lf 16308920467) (lf 15101321435) (lf 3342661)) (node (lf 3422740499) (lf 1876181) (lf 136905372803273) (lf 3375485)) (node (lf 8043618171440365453450) (lf 1071978771065159822) (lf 132507124990184) (lf 138548935098396)) (node (lf 15503515783) (lf 53332287348809) (lf 778303) (lf 133053390143546))) (node (node (lf 2885804043) (lf 11946737814) (lf 15101272273) (lf 3440987)) (node (lf 47830433718291) (lf 15638012103) (lf 130307900334251) (lf 86871082516496)) (node (lf 10671579279) (lf 14027399313) (lf 134156727763122) (lf 136350046027806)) (node (lf 102815948431499) (lf 136903761928345) (lf 3350935) (lf 16107724912))) (node (node (lf 86321394720907) (lf 1532061) (lf 1876195) (lf 3506535)) (node (lf 48929945346057) (lf 15772377291) (lf 139104396091627) (lf 10200834072)) (node (lf 1286289) (lf 102158438020455122562727954) (lf 139104664576213) (lf 15704342563)) (node (lf 1417357) (lf 1810525) (lf 3408159) (lf 14630559834))) (node (node (lf 11745222795) (lf 614467) (lf 1044962122311188646) (lf 3391859)) (node (lf 50029859659787) (lf 13758980237) (lf 1958123) (lf 138548666662936)) (node (lf 1417385) (lf 14832804051) (lf 16712106200) (lf 126455514972206)) (node (lf 130853629149350) (lf 139103053766861) (lf 3162419) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c636482090ef1 0x20ce13e828308d1 0x5ae0b5816f08d5 0xc7a41ac2c30541) (w 0x7c241bc3230576 0x1abc32b483980da 0x177635785dc8caf 0x20ee3f984870ff5)) (q (w 0x19ca41ec6950d25 0x11ea41fc6930d2a 0x1abc2f94841889a 0x210e34a864a8be7) (w 0x121c2b848458d26 0x21262ee8646908f 0x1ab42d0484b8272 0x1abc356484d8b8e))) (q (q (w 0x21462d08647109f 0x195c3474853886a 0x181e357860690ab 0x215e40a83330d9d) (w 0x197242cc3330d7d 0x213c347465d8b82 0xf5242dc5a1109f 0x6b4255485d85be)) (q (w 0x218617c883490bf 0x218e35686af0cdd 0xce619c833f0541 0x179a19fc6470869) (w 0x87411d48658b8a 0x21a60cd823c90cf 0x17cc337486b81a2 0x1f9c1f2871890db)))) (q (q (q (w 0x21c635b85a090df 0x179c2d085c50d71 0x17e433b85e290e7 0x21de151832290eb) (w 0x8ea43cc2a30641 0xa2c263487b8176 0xccc21a487d850e 0x104c20a87c890ff)) (q (w 0x1f2c20c87dc9103 0x40409b48819102 0x22160cb88149107 0x5a443c1b703e1) (w 0x17fa444c1750442 0x5e410a85e90d36 0xafc23a84a88bff 0x222e43a813688eb))) (q (q (w 0x14fa446c4df0a39 0x97c3d1488f8ab2 0x1a8c324489184e2 0x225621988938d42) (w 0x225e3d3874f002d 0x1f1c3c4807b002d 0x171c34f48998eda 0x2276328864e9137)) (q (w 0x1cba44fc8490865 0x1abc31d48a18832 0x183a451c6470c77 0x1a8c30448a58b86) (w 0x1902454c5df114f 0x1d4c00b48a5914a 0x18ec34f47538f56 0x1db43e380169157))))) (q (q (q (q (w 0x1d5c3d78016915b 0x1e343a480168eaf 0xa3c2df861e8e93 0xcec15045bf8be2) (w 0x1acc2d045f187ee 0x101420082a0915f 0x22c616b83d8880b 0x6740ff48b387fe)) (q (w 0x17e62e085f8916b 0x5a45bc07d0ead 0x10543d3874f00fa 0x17cc34f48b9916e) (w 0x22f604387789177 0x22fe3ab82e100a9 0x23063ba84150ef1 0x46e08e800d0235))) (q (q (w 0x1f6a08ec3350541 0xf52461c741083a 0x92a462c2870512 0x11942cc48c7841e) (w 0x1a5431a48c988c6 0xe5c466c5e11197 0x23463578630919f 0x8022fec5c50bf9)) (q (w 0xffc15041bd837a 0x234e468864687ff 0x179246ac6a30d41 0x6b40c548d78b86) (w 0x170c327843291b3 0x1f3c3a7818a8b87 0x236e30c828e8e9f 0x1db6408876d0315)))) (q (q (q (w 0x23760e2807f0409 0x15fa46fc2e107b1 0x105439848e18ab2 0x157446c48e3883a) (w 0x5c42bf858108ca 0x1e4c20a878e91b3 0x1de40e2875691cb 0x23a60e381fe91cf)) (q (w 0x522475c1c70999 0x1692476c087084e 0x224c21b48ef8a0e 0x23c62ac853c886f) (w 0x1692479c44d0991 0x105421948f58842 0x23e6351863c91ef 0x23f61e788fb8c66))) (q (q (w 0x23fe2d585a70ff5 0x240639885af0e7d 0x240e2d685b10ff5 0x2416392841d0ee9) (w 0xc8418c804d0111 0x241e14282b28113 0x1f3e39a841d0f9d 0x4e2484c22d0471)) (q (w 0x242e3928775119e 0x243639282770edd 0x243413c82750e4d 0x2286450872c921b) (w 0x228420e841b0f91 0x243e17083d49143 0x2446395841d0f4d 0x5a489c19d0409)))))) (q (q (q (q (q (w 0x141c395872711ba 0xa14145848291bb 0x245e243846c922b 0x246639f841d0fb1) (w 0x246e3a28773002d 0x238c3e584170e59 0x1cf4222873891c7 0x247e22287f4923b)) (q (w 0x1f7205cc22f0171 0x14ea117c71101de 0x802490c45f08ca 0x4e2491c07f038a) (w 0x249613c81f310ea 0x148a493c1710341 0xb142544929835a 0x80a495c5210a3e))) (q (q (w 0x3b438a492d8326 0x1ada497c7990e6e 0x17962f286b78ca2 0x209a498c8730271) (w 0x240e48187f70b5e 0x24ce23084650af9 0x33449ac21b0475 0xb0c1638522926f)) (q (w 0x17062e086749273 0x19d63ba83a10f0d 0x1c443fe83e70fb9 0x76c0f084cc9277) (w 0x118c18184f2927b 0xa5c14d834a927f 0x198e35786629283 0x6dc12649438d1e)))) (q (q (q (w 0x251e34a8680928b 0x19f2305c52f0c16 0x226c33e49498d5e 0x252e34785769137) (w 0x1a42278c46309e1 0x1a6c2d9494d91aa 0x5e400185e90b67 0x25462a2873e929f)) (q (w 0x19624a9c6a30cfd 0x1d0233fc67f0d46 0xaec483495192a2 0x19c646a867092ab) (w 0x4343ab49578b1e 0xc8c4aa831e92b3 0x256e35185f492ab 0xdfc20746098c12))) (q (q (w 0x5fc0c0827292bb 0x1e840db878692bf 0x258e19e82a092c3 0x11422e2c5c50c21) (w 0x1a7a228c17708be 0xb7c19149658c0e 0x25a616f888092cf 0x25ae19982090a2d)) (q (w 0x150c2cc496d8b36 0xffe1fe83fe92df 0x25c629684d112dd 0x1834334c6770cd1) (w 0x25ce0ed82008cef 0x19de25b86770499 0xdaa4bac6a30cc9 0x1a5433349778702))))) (q (q (q (q (w 0x171412446818d02 0x21b643681f092f3 0x12e40f8895b0cc9 0xa241ee46658b3e) (w 0x1a6c316495b850e 0x189a4bdc6190c5b 0xb4c30c86278d36 0xfd42f8497d851e)) (q (w 0x25fe1a084408be3 0x260604180871235 0x8ea4c1c4d30b1d 0xac0a44985841e) (w 0x134c28a49878106 0x262e34a865a9313 0xc7a4c6c3f70541 0xc6a4c7c0870a0e))) (q (q (w 0xa824c8c027005e 0x19f429649938772 0x215423545c78b8e 0x26361fa898c8cfb) (w 0x12ca4cac1db03f9 0x12142c0497192e2 0x47619d811c932f 0x134c0f888bb0b1d)) (q (w 0x22ee2cf859b036e 0x266628380870645 0x5a4cdc0af0475 0x1862370c6e90dc2) (w 0x16ce14780030b66 0x1ba62828501089d 0x26762ca82330ad9 0xa820bdc17b002d)))) (q (q (q (w 0x87411f4347868e 0x268610e8258933f 0x268e0c081a10471 0x16622dfc5bf02f1) (w 0x10643bb49a5870a 0x117c22749a78eea 0x60c01982a0889f 0x19e632886788067)) (q (w 0xf5c4d4c3870a75 0x72c4d049ab86c2 0x13fc16f8318935b 0x23ce27e88f2935f) (w 0x4d44d8c8490861 0xf7417d83d69367 0x2bc12a8116936b 0x10740618134936f))) (q (q (w 0x26ee10e85409373 0x177a23cc47908a1 0x213c2ba49bd8d46 0x26fe2a2884f8b42) (w 0x1ac24e0c8510861 0x22a412649c391f2 0x271e07689c59372 0x12ca4e4c1e10b31)) (q (w 0x234c21a49cb89a6 0x9dc09a48d3872e 0x26f431e49cd8202 0x4041e889cd137b) (w 0xd541a785b2939f 0xeec1da82a0869f 0x264e1d9899286ab 0x10d21a3c345068d))))))) (q (q (q (q (q (q (w 0x3b409a49d19092 0xe8c46749d384ee 0x802467c9b90186 0x12418f49d58a0e) (w 0x228c21849d780a2 0x179409b49d9879e 0x185431545e58b42 0x276e00182d50b7a)) (q (w 0x193a4eec21d0edd 0x87429e49df8cf2 0x1224196851093c3 0x278e17184ce8913) (w 0x1e224f2c44d0b46 0x169c4f3c78309be 0x210c21849e98b5a 0x19c18e46358c6a))) (q (q (w 0x1044469890b064a 0x1de43ba84270b46 0x21944dc48438842 0x1c1421a80ef0ca6) (w 0x15418e805f064a 0x1dd42d1841100ea 0x10843bc84230eee 0x144202fc4270e4a)) (q (w 0x1e0c32784870cf2 0xc741928343086a 0x1dfc2d1841100ea 0x4e233cc4210ef2) (w 0x19c4f5c395119a 0xc94194831d069e 0x279a4f6c5a30822 0x4d24f3c5b10b56)))) (q (q (q (w 0xf944e049d193a2 0x27c624c847c93df 0x62c27989f3832e 0x14ec0e185630abe) (w 0x1df43a2844d13ca 0x4d24f2c5a30536 0xebc21849f590e6 0xa9415389ec93ef)) (q (w 0x233c4e886c113db 0xedc37180c300be 0x14ec25f857f0736 0x1dec3a187710ab6) (w 0x1ddc3bf80390822 0x1de421387250846 0xcbc21a405f8842 0xf84357828f0c8e))) (q (q (w 0x187c2d089c10d5a 0x31c00185bd0c2a 0x1dec3a187710192 0x210c4f689d0919f) (w 0x1dc433c86c1119e 0x1044268877b0e86 0x10843bc877f0072 0x1ddc21387250202)) (q (w 0x1e1c33a88438846 0x24343bc810100be 0x109c21087770e4a 0x1dbc3ba836d0846) (w 0xf7c4e0405f935a 0x1dcc159805e919f 0x30c4e8405f93ca 0xe6c1db890d0dc6))))) (q (q (q (q (w 0x156c29f857f043a 0x274639280e70822 0x8743b7890d1085 0xf8c2c485430a7e) (w 0x137c32887890d52 0x19e421a834b0c9e 0x10441b6829b09a2 0x1de42118777084e)) (q (w 0x1e1c33a83250842 0xc743bc832513a2 0x1dd42d184270842 0x59406b434b8092) (w 0x17a421c23b0cf3 0x27943b982b30696 0x264c4f3877880bf 0x27a43c3855b0afe))) (q (q (w 0x1dcc3be805f0697 0x18da02fc2e30536 0x273235bc5a10d6e 0x1ac42d049d190e6) (w 0x279e1f889c093cb 0x133c44481dd0399 0xd2a4f6c5a30a82 0xd2e14d87730efa)) (q (w 0x1e0c24283250a45 0x19244238571085a 0x162435086a30d22 0x1dfc2d1841107c6) (w 0x24344f3870493f3 0x10941ed8113020e 0x104433a89f90eee 0x10843bc49f98f0e)))) (q (q (q (w 0xe1c3c489f913f7 0x14fc2a1855b0abe 0x27b4226834b043e 0x1dcc02f801709a2) (w 0x87c00b49ed8e8a 0x1dcc25e85410e8a 0x274202fc05f13da 0x27b6392876f121a)) (q (w 0xf943c482670e09 0x8744f6426787c6 0x109c3bb87250186 0xedc37184110846) (w 0x156c29f87750afe 0x96412f811893f3 0x144dd821d097e 0x1a8c4f24119800e))) (q (q (w 0xf8c4fec5890d42 0x27fe2a1855f0f12 0x2702500c1950479 0x139c3c48a0387c6) (w 0x27b405d8a010316 0x864486877d0e8a 0x46448689ff0a7e 0x19d43bb841109a2)) (q (w 0x108c21384210ef2 0x1a8435186b08233 0x187e30f828e93db 0x1a8435186490861) (w 0x8f2502c58913ff 0xac11c4a07831a 0x282e34f858a9413 0xd2c02f89f90231)))))) (q (q (q (q (q (w 0x46627f85a480bf 0x16821a5c3b30afd 0x194431b49f9921a 0x16844f6858e941b) (w 0x22260e5888893db 0x944507c5c50d71 0x20fc2884a118b42 0x1dfc3c18487108e)) (q (w 0x17e02f81189427 0xa618f80290631 0x110250ac55b0afd 0x65c23e4a17864a) (w 0x16ac1a587789433 0xc6401482b28697 0x287642481369437 0xace2d182b30639))) (q (q (w 0x287e0e680050096 0x1141a780c91399 0x122412883d1079e 0x19bc2f386110c7a) (w 0x1ac435786170d46 0x4042d086ad0d72 0x109c3ba8725121a 0x16a43bd87430ee2)) (q (w 0x8743b783e30826 0x1e0c17384d1041e 0x13943c484e10efe 0x1df43b9805f0542) (w 0xe6c21846118232 0x96c2b6823911b2 0x1df421385a1121a 0x1a8435186b10c92)))) (q (q (q (w 0x184429f85430b12 0x134420983e30232 0x13843c185a909d2 0x17c15084e50f12) (w 0x732308c77d0ee6 0x243231ec04b1112 0x216c42346a182ae 0x8ec01589268d47)) (q (w 0x40450846b18472 0x288610e890c90b7 0x1de4511c4210231 0x108c1ea46118c22) (w 0xc1417e86110eee 0x1df43b9805f0542 0x289624e8a188c23 0x1504118818b0ada))) (q (q (w 0x184422684fd0a76 0x17c15084e509d2 0x17e3b9877d0e8a 0x15fa308c8a30865) (w 0xa841be8a278702 0x28ae27a85a49453 0x289e1508993144d 0xf0a516c1570e49)) (q (w 0x1682517c44102ca 0x1a6c30c486390c6 0x8ea30cc28f0caa 0x219c4864a318a6e) (w 0x19d42a1857e9467 0x1a7c4e085890736 0x28cc2d086ad0d5e 0x1ddc1b483e3015a))))) (q (q (q (q (w 0x13443b98423084e 0x16c408c841100be 0x13943c4829b0f06 0x16140f084f29467) (w 0x19143444a358efa 0x8ac14785550c3a 0x14442b88577064e 0x16c4337868f0912)) (q (w 0x9844864a37890e 0x1abc35685a11473 0x109c51a8789146e 0xe042bf87870cea) (w 0x28cc150836d06fa 0x1df43bd87710b62 0x17c26885270ee6 0x1e0c08c84110efe))) (q (q (w 0x28ce243846886db 0xdb608c836d13f5 0x28a251ac37d0afd 0x1df43b9836d09c2) (w 0x232c1ca4a2980be 0x4c451dc64b146f 0x4c64e089d90862 0x19d409884270e49)) (q (w 0x10441a683e31452 0x1e241b087770232 0x1384150877509be 0x17c3be877306da) (w 0xe940b286e29453 0x46451489fa947b 0x27a42bf87869453 0xa841be83811452)))) (q (q (q (w 0x1dcc3be836d09c2 0x2b411d436d80be 0x28fe27e85a49453 0x12742c04a4186da) (w 0xa84274818a9487 0x290c2bf83810aba 0x340e684ce948b 0xa841b482fd09d2)) (q (w 0x291c0568866948f 0x291e27e844d06d2 0x2916523837d1489 0x291e2ae82190a79) (w 0xa842748a250316 0x1dcc3be874506c2 0xdb427e844d00be 0x156451a82a09493))) (q (q (w 0x29141b64a4b89ca 0x1df43b9805f1492 0x150c5024a458e8a 0x28163c483e30826) (w 0x281429e80b306d1 0x281622683c50ee6 0x292628886710b11 0x2862526c2190315)) (q (w 0x281250cc4fd089a 0x1df415084e50cea 0xdb402f84d10ee6 0xb8c00b4a05948a) (w 0x133c23d847d005e 0x13f40bf81dd0956 0x6641588482805f 0xcfa0ccc2e3002e)))))))) (q (q (q (q (q (q (q (w 0x18c418f86af064a 0xa8c15883930c7a 0x133c50c81ad0906 0x29340cc84fd089a) (w 0x14f401784fd089a 0xd941c087750cea 0x1dcc3be8745140a 0xdb4226805f069a)) (q (w 0x120a0ccc413148a 0x162a19fc47b10be 0x2cc3c4853d0a86 0x1df4150836909ca) (w 0x113402f84d10ee6 0x93242fc3c506da 0x22240d9876f0202 0xac43928a39099e))) (q (q (w 0x11343b984270626 0xbc29e84f309fa 0x217c14d83650702 0x1abc328869f0c1e) (w 0x19d41c986310c6e 0x1d1420981990eea 0xa8c02f834d0ee6 0x113427e8a45067e)) (q (w 0x5a017c77d06da 0xd9c1ec804f0052 0xbf42678303060a 0x113427e83610542) (w 0x1d1401787770846 0x1df41b6805f0ee6 0x1de42108a40805f 0x12542bd402f805e)))) (q (q (q (w 0xf8c33a81308333 0x109c21087250ef2 0x1dd44d38199147e 0xd841be83810eee) (w 0x137c27087890542 0xd343b9877d005e 0x15ea017c36d00be 0x12544c982a10702)) (q (w 0x16ac3c1877909c2 0x1e1c52587890b52 0x1df41b6802f13d2 0x1662017c05f0ee6) (w 0x404128405f8ab2 0x6664c282508263 0x1ab435786470865 0x18c61f1836d8b42))) (q (q (w 0x1e243bc840500bd 0x1dcc3be85a90b62 0x217e26185408c6f 0x27a616d83f707a9) (w 0x1604502c1ad094d 0x15fc2a1858c9433 0x291610c853e9483 0x150c2be4a4b8aba)) (q (w 0x12142858589149b 0x8fc05d8138949f 0x1dc03a8017043e 0xa8c0c6831d00ce) (w 0x196c527846908d6 0x1a54360869f0bce 0xc9419986af0c2e 0x18c435686b90d66))))) (q (q (q (q (w 0x1dfc3c187450b42 0x179e3b9877907c6 0x236400b89370781 0x72c11d82390056) (w 0x179c486821d0382 0x1c9426384cd0886 0x1d14213842105b2 0x18dc3be87730542)) (q (w 0x168c208802f0f06 0x18c608083d08bcf 0x1dda2f3c5e70231 0x4642f38a4f8846) (w 0x13341298a1e8bcf 0x14fc17d8301127a 0x179c3c4855900be 0xbc3a281190b46))) (q (q (w 0xbee3be87730542 0x14ea2f3c61d051d 0x211c23485430886 0x1abc34a868f0cb6) (w 0x121c2d686ad0d66 0x1504118856c8c3b 0x54c1e1465b8a76 0x211c1ef896e82a7)) (q (w 0x16b4323868f085a 0x1ace42285708787 0x21161f185ad1381 0x8ec0c0802b0341) (w 0x87429f856d0472 0x16142138845121a 0x10443c3877d0e8a 0x76c03b863c8343)))) (q (q (q (w 0x150c18e86c10a7e 0xf0c42383250666 0x187435782a30d1e 0x16b43b987450d5a) (w 0x94c29f43c3899a 0x192c13384308c3b 0x150c2b886930d2a 0x13341e189f90c3a)) (q (w 0x121c2d6842705b2 0x6843c485a30822 0x1e1c3c1877f0cea 0xf0e35a85a08343) (w 0xbec08c81a113f5 0xbc3be87730542 0x14820d0c119149e 0xa840d084f5066e))) (q (q (w 0x6863be802f0ee6 0xbee0c680bb0479 0x13d430ec4230b49 0x1ab64bd828e8c7b) (w 0x15fa320c6510c81 0x4541ee46af9326 0x211650785a08d6b 0x15fc1cd8a211381)) (q (w 0xf8c208855b084e 0x25ee1cd857e92df 0x6842ad896f0a7d 0x25be08c89fb0232) (w 0x17c4fcc3830afd 0xbc4b78a0f8f12 0xd2a4b7c1a10ab6 0xd2e2ad8a0f0ab6)))))) (q (q (q (q (q (w 0x4641a5896f149d 0x1e0a1a5c1a1005e 0x28f44b7c77f0d46 0x287e10e86a0941f) (w 0x293e1f1864b0861 0x1662422c8450495 0x1de4200c55f0802 0x29462d385af0f12)) (q (w 0x280c3c488cf0b31 0x28843bc867514a2 0x108c21384210eee 0x1e1c08c84110a7e) (w 0x294e01781a10696 0x211c3498695149d 0x147a349c77f0f06 0x194434c8571090a))) (q (q (w 0x1484192842d0c9e 0x108c3bb83e30d26 0x1e2421087790cea 0x104452985430abe) (w 0x1e1c52881190b46 0x68601781a10696 0xd2e2d089c3079d 0x732202c4050b31)) (q (w 0x1692327c25303b6 0x10844bf4693883e 0x1504029864e8d2b 0x1134263874511e6) (w 0x6860d084fd005e 0x8ea28ec4950a39 0x1d16056864f8166 0x8ea4bfc195047d)))) (q (q (q (w 0x16b43c349c39412 0x109c2d246378c6e 0x114614584509413 0x11e2053c0a70171) (w 0x5dc22740b9850a 0x88e0ba8222889f 0x15a21b4c28906d1 0x11942b5447988ca)) (q (w 0x114e0bb84528ad3 0x73a0e6c1730399 0x5cc0e941cf82e6 0x7460b981d083a7) (w 0x11d21b5c28906d5 0x11942b6447588c2 0xb9614382e48ad7 0x2182277c46309dd))) (q (q (w 0x1184253456d850e 0x12ae23084aa894f 0x12a2279c46309e5 0x108c45944a988c2) (w 0x22ce213898e90c3 0x25da4c0c07d1301 0x109c4cc49778512 0x1ba60bb86e8931f)) (q (w 0x211a4ccc3871339 0x11742aa48478b5a 0xb5613f82d48aab 0x124a169c27f05a5) (w 0x11742ab449388b2 0x154e22e85528aaf 0x84a10ac16d0429 0xa041af421382da))))) (q (q (q (q (w 0xd6e140835a86bf 0xaaa1aec28106b9 0x9f415442ab84fa 0x11260b784488553) (w 0x112a223c16f088d 0x22e4471416f82de 0x22e628389228897 0x261a487c423121d)) (q (w 0x106c4e64923884e 0x26760688a00930f 0x21fa42ec42310b9 0x5b42ff487f8b62) (w 0x5f60be89a282db 0x237213fc27f13b5 0x105446945ff8e46 0x237613b89c691a7))) (q (q (w 0xd3a4d1c4131405 0x104c4ec434f8502 0x242e482890a938f 0xa2ddc5bb0005) (w 0x16d400145bd8b7a 0x16de2db80028b6b 0x5e2001c5b90005 0x17ac0bc45b98bd2)) (q (w 0x17ae2f681788bd3 0x9ea0bcc5ef02f1 0x186c147427b8c26 0x168635c85a0851f) (w 0x17422ecc6510bb1 0x185c2ea45d18c2e 0x176e30b85da8bab 0x18822f6c69b0ca9)))) (q (q (q (w 0x1a6c13d45ef8d36 0x16d634e85b484f7 0xa3a2f4c69d0bd1 0x1a342db428f8d3a) (w 0x17ae34685ea8b6f 0x16ea001c66d0005 0x19142f345bb8c8a 0x172e30a85ca8bcf)) (q (w 0x180a2e6c6150b99 0x18542de46038c2a 0x5c60b880168b7b 0x5a0bbc177002d) (w 0x5d400b417382e6 0x184e391801682eb 0x5a30ac75d002d 0x1d9400b46178ece))) (q (q (w 0x188638180168c37 0x5a322c76b002d 0x240c540178ec2 0x3e007818a8013) (w 0x62a009c0130315 0xa0c224418b8e96 0x111e14184468893 0x11220b7c28302dd)) (q (w 0x115c223428388ae 0x5be22b816e888f 0x114a224c28b089d 0x6b423a445388be) (w 0x11d622f86e888af 0x5da328c4651331 0x1ecc0c541778516 0x184e39586128317))))))) (q (q (q (q (q (q (w 0x185a30ac7b70c29 0x1efc30d46178f82 0x188638586208c37 0x5a322c7c50c89) (w 0x9d44a240178f76 0x19b620d89ce8cab 0xc62346c5ab1345 0x28f4509469b8546)) (q (w 0xc943c0878309a6 0x1dd427c869d8b4e 0xe1c22087890f0e 0x150c1c2855f0ab6) (w 0x288c3b9844f0a76 0x134c20287888d73 0x1dcc243851109a2 0x101651187810efa))) (q (q (w 0x13e43c18a270f0e 0xa841c083c30b82 0x1ba63bf87730efa 0x29442d685190f05) (w 0x146451387868a33 0x14f41928a1f0dd2 0xdf41c089a70882 0x288c22786b906fe)) (q (w 0x14663b9877d0542 0x14ea35cc0f70495 0x1ba65118773089e 0x1c1228cc5190b49) (w 0x1692381c3e702c2 0xe14220870b861e 0xd841fa853b07aa 0x113c3be82a10a32)))) (q (q (q (w 0x14f228cca230ee6 0x113c391c3690166 0x240ba474b8ee6 0x4044dc475d801e) (w 0x5740a786e30e4a 0xd142028782829f 0x106c516415d864a 0xa6c511874a880b)) (q (w 0x1c12374c6e90a32 0xf7c20383cf01ee 0x1ae40a787048e97 0x21c44f288d7114e) (w 0x1d8619a8440829f 0x16fa3b2c4f90a41 0x2772245c48b091a 0x287c3ba89a7029e))) (q (q (w 0x1dcc2278541041e 0x7420a7ca230eee 0x1d9e12c848d83b6 0x16323b5c00d0162) (w 0xda23dbc84d0d3e 0xda23ddc29b0ed6 0xa6c0a785371452 0x1d920a7c6e90a32)) (q (w 0x1e243c184eb068a 0x1d963c385a70b5a 0x113c4dd47c18a32 0x16423e2ca230ee6) (w 0x235412683d10962 0x177c4a2c8a711f2 0x1c1408089b907ce 0x5940b087250dc6))))) (q (q (q (q (w 0x1f143b7877502ae 0x1e043e085590f12 0x16742cd85431446 0x26662dd86008f8b) (w 0x26c11380c1042a 0x1c9409286e30cda 0x1d0c3b8815702ca 0x16440dc84b101ee)) (q (w 0x171434f86b9049a 0x190c31d80f70bb6 0xf7c203874b0e0a 0xd342a187810eee) (w 0x18cc1ca409b8f12 0x40406183e7128a 0xe6c39286e30e0a 0x1dd40ab816502c2))) (q (q (w 0x1eec3b7809b0882 0x1e242d48783068a 0xd3429b87650ab2 0x53c2cd859d0f8a) (w 0x1e0429386e90a86 0x26e3bb85191446 0x53e1fb82d707a9 0x246c08882dd07b1)) (q (w 0x8e411d802b01ae 0xfdc50f86a102ca 0xb7604d83670a32 0xfdc14d815d145d) (w 0xb74426866f0f0e 0x1dfc04d8519029e 0x11041a28a0e82bb 0xb5c27c8a1a880f)))) (q (q (q (w 0x101c1cd896f068a 0xfdc3b9815d0a86 0x26c0a782dd0eea 0x11020aec7870a32) (w 0x574482833502a6 0x26c28c83f70536 0x5761fb876082a7 0x1c9416b89810635)) (q (w 0xe4c1ca82a30186 0x12c619a86b7080f 0x12c42c8c1571209 0x5741cd83bd0dc6) (w 0xd9c3ba82dd02a6 0x146404d814f069a 0x1e0a0a9c7c1029f 0x57618183450c6e))) (q (q (w 0xbf431b85250f05 0xb7629d83d50af2 0x1c944dc80e71161 0x101c31c886502ae) (w 0x1b8c16e834d06ce 0x11041cd83bd0eea 0x166c2ce815302ba 0x288c3b9844f029e)) (q (w 0x26e28c809b07ee 0x26a20a7c2610f11 0xe042a0415386fe 0x108404d415d8a7a) (w 0xb7628185a48137 0x1c921a2c4f70b49 0x1341724407826e 0xf0a258c3210632)))))) (q (q (q (q (q (w 0x1e043c189cb0cd2 0x1a7c38185888a33 0x18de0f084ee8c67 0x16f2374c2dd0135) (w 0x3260648703818e 0x22ac1e8474b8272 0x1d9647c89e48ec3 0xda2374c4210dd1)) (q (w 0x67c11e47bb815a 0x19c42c547c181aa 0x1f162a189e08ce3 0x246a4a2c4390b49) (w 0x268e00780130012 0x26e24d3c34d0a7d 0x1b8c38289a981de 0x27b24e6c16502c2))) (q (q (w 0x1e043c189cf89a6 0x87c069823a93b3 0x17841d28a3693b7 0x1c944dc86e293bb) (w 0xf5a4f6c15702ca 0xe540738a01869a 0x123624689a09407 0x1962507c8731371)) (q (w 0x22ac1e7465991aa 0xf3c47d83949427 0xd4c1d280c311f7 0x287e27c85a49437) (w 0x1b8c0778a1b0ee9 0x1e140ab81650e4a 0x1ddc20187050dd2 0xa843c383df07ea)))) (q (q (q (w 0x1ddc20287730efa 0x1dcc3be82a107ea 0x10161a987748807 0x1df4150838713f1) (w 0xf3a201c4030ee6 0x1b8c07789b9137a 0x26f60ab81650e4a 0x27e607b8a130b19)) (q (w 0x163435c8529079d 0x354069891a8a53 0x28de0ee84f2945f 0x29462638a4f899e) (w 0x286c1f38a390f11 0x1b8c0ab872501de 0x1e140b0870502ca 0x1c92529c7750dd2))) (q (q (w 0x235c52ac157139a 0x294c52bc77510e2 0x30c4ee4a538f0e 0x55c3928353139a) (w 0x5c24e6c1650dc6 0x83c43d49dd804e 0x21c4506839494b3 0x179c3304a5b8186)) (q (w 0x297606183948cc3 0x1c2e20f870b07a9 0x169427f85030d39 0xf6234ec41f0a8a) (w 0x4442778a5f85be 0x1e242cc8a3903c2 0x1dd438583810d3a 0x1ba43c286a10882))))) (q (q (q (q (w 0x100c3b9877d0542 0x250c4e5469d883e 0x1c2e2a28445108e 0x1dfc28182b1067d) (w 0x21743c084530e16 0x1e1c3c2877d0ee6 0x53c1ea82cd0f06 0x14435081131236)) (q (w 0xe6c1be83d507ae 0x1df415086e90d3a 0x107c3c384030ee6 0x21e2028ca530eee) (w 0x4cc0a7c39700ce 0x19ac33388651196 0x1e0426884450966 0x30c27c885d0a42))) (q (q (w 0x39c21f81570e4a 0xf541eb86e3059a 0xe6c1be83b50eea 0x1441a2877f0d2a) (w 0x100c3b9877d0542 0x1ddc20f86e90f0a 0x21944f6405194a6 0x107c1eb80e70b42)) (q (w 0x1b8c52d8a2c867f 0x28f419f834d02ca 0x246a19fc4030eea 0xed61e989d70052) (w 0x294c3bb833f0f0d 0x27e2028c59100a2 0x15143c4433f87ce 0x137426d85be8b23)))) (q (q (q (w 0x43c086891a8b7f 0x1a7643185108cd7 0x1e24431c5650afd 0x18cc1a985c690f3) (w 0x15fc22285430eea 0x1e0c28184d30efe 0x1e1421086950b4a 0xa841d984030dd2)) (q (w 0x1ddc02887730efa 0x13ba2e3ca230f02 0x15942cc81e10d2a 0x100c51185c70f12) (w 0x1dcc3be82a10766 0x289c1ea45c780a2 0x107c22085a5061e 0x1441d984030b8e))) (q (q (w 0x1463b9877d0542 0x58438283e71379 0x1894155440386a6 0x18dc2cc45c78b7a) (w 0xb7c52846338aca 0xf9c07b85289287 0x272e1f383ce8a53 0x8cc23c49d781de)) (q (w 0x27364e6877488f3 0x1c1223cc4790b31 0x268a4f6c3e504e2 0x27e613589a38efa) (w 0x14b21aec6ad06b9 0xe0c4d243c7878e 0x145c0d385728d5b 0x134c2c449a58922))))))))) (q (q (q (q (q (q (q (q (w 0x111e223852e944f 0x131a420c4fd1081 0x294627e8a3d889a 0x15c42bb822b0aa9) (w 0x8642b0853c8aab 0x5660ac86e294a7 0xe4c1cb80a106bd 0x296e212834486bf)) (q (w 0x29862cc838108f1 0x298e1ca834d0a75 0xd6a532c9850a61 0xd6e297852d014a) (w 0x12ca446c4f51119 0x1632175c2f505d6 0x151451342f593fe 0x289e2a1853c93ff))) (q (q (w 0xafe24182bf08f9 0x10c2533c21d0a7d 0xfc42184a3b9476 0x29ae085870514d3) (w 0x2232536c89f0269 0xdaa537c2c3058e 0x27a4538c3d90162 0x107c14d83f705b6)) (q (w 0x27a6061893085b7 0x10323b5c0b30ed5 0x15143db4a7382c2 0x29de275847894eb) (w 0x289a53cc21d0471 0xfc42194a278886 0x133c1828a3694f7 0x19842494305898e)))) (q (q (q (w 0x6a415c83e907da 0x144428a8433086a 0xf0c43885c1113a 0x14b42c384b28353) (w 0xf5c1ec834d059a 0x10941f88705020a 0x124e449858e8573 0x1b8a2c3c3f10866)) (q (w 0x25c2330c7750746 0xf5c1ec834d059a 0x28de27084c692e3 0xa8253ec4950b01) (w 0x20d253fc3bf076e 0x160241ac3830602 0x15a42bf4a81893e 0x29c653883d49507))) (q (q (w 0x213433789970a21 0x24c06f8138950b 0x37e08383d68127 0x1e0a083c99708d1) (w 0x265e242849f0a22 0x251c2964a878b02 0x8cc2b44a89915e 0xa5c14d80509517)) (q (w 0x2a3e22884c6951b 0x2a4625381810ad1 0x170a549c5670afd 0xa822e1c6a9064a) (w 0x27043bc43018602 0x1c8e391853a952b 0x1e0a54bc21d0d61 0x17b42dc4a819502))))) (q (q (q (q (w 0xb3434d416f82de 0x18ec1c983cd0d37 0xa6c5384a9991a2 0x2a52182c943060a) (w 0x138415049438736 0x116022897c9537 0x25f62c484b50a96 0x2a760338981080d)) (q (w 0xa8454fc2d714e1 0x2a861df83b707fe 0xaaa551c39b1381 0x16f413f8625051a) (w 0xf3c00f8043013a 0x9fe1ca8393079a 0xf74073866b080d 0xa8c0338393069a))) (q (q (w 0xa3618c831f0052 0x246a203c8630541 0xb5203ac07700ea 0x249a03bc8db0c4e) (w 0x155a312c4a1092a 0x155e29685330452 0x2172313c5650541 0xa82335c3870702)) (q (w 0x134c4be46338c66 0x1a7c3b8877b0a32 0x1e044f28975109a 0xba44cb497d8f06) (w 0x2a961998432932f 0x14bc553c20f0471 0x6342bf85431553 0x262c222848508d6)))) (q (q (q (w 0x16043c288af128e 0x2aae3bf81190f02 0x2aaa083c38b020d 0xc121c5c94305ba) (w 0x277c28a430585be 0x9fe1a9827e8a2b 0x133c4a1c04b063d 0x2a3a555c4ff05c6)) (q (w 0x28da547c2cd08ce 0xed251bc4ff05b2 0x21741ec83b58162 0x21da556c2df09fe) (w 0x39c0588393153a 0x13fc42e83d9069a 0x15142c6487785be 0x144c0ea84b4955f))) (q (q (w 0x179c0d2817909aa 0x151c2a4857708d6 0x25bc243832d064e 0x1d0c3b8877b0f06) (w 0x2134347866f088a 0x27944ba88af1316 0x10b450f81a58efe 0x1e1c42686470cea)) (q (w 0x188a0eac7850f02 0xb740ea428f851e 0x7561c587790232 0x15c21c5c26f13f1) (w 0xd4c54c4623929a 0x9fc54783cc93f3 0x18ec46884ad06a6 0x5b6112816c84ff)))))) (q (q (q (q (q (w 0x1dba547c3650541 0x74155499f933e 0x2ac62a187229533 0x298a559c0af07ad) (w 0x25bc4388543141a 0x2ad608c878094c7 0x23843c4811913b1 0x1e1c54a839b03aa)) (q (w 0x7542b7867483ab 0x75650f8779152a 0x148a4b1c33712c5 0x13e4150833d093e) (w 0x8861108258952b 0x290255bc0ff00ed 0x1a341cd884d0d3e 0x1de421187770f12))) (q (q (w 0x19d43464ab983aa 0x1ddc3c487791572 0x2ada55cc1d50846 0x1d941e683cf05d2) (w 0xe7442686470866 0x1dec25689c1073e 0xe6255bc3530ee2 0x1d2c2de812f003a)) (q (w 0xc9c16880fb0c3e 0x190421983cd079e 0xe7432388d7141a 0x27044268871073e) (w 0x1d0c3b8877b0f02 0x1dd455b878306a6 0x10c413f8646803b 0x114451b840684ff)))) (q (q (q (w 0xc944468495093e 0x1dcc42686470866 0x9fc1cd86750efa 0x1e143a1877109be) (w 0x179c344427f8eea 0xf342ab82cf0733 0x21c44f2864112a6 0xe7453e877f088a)) (q (w 0xe6c1d08675073e 0x7413f87811382 0x1dc43bd878506a6 0x109c39287750b46) (w 0x762c284230eee 0x19d213fc37d10c5 0x2704203c39b11c2 0x1de40ea8ab9003a))) (q (q (w 0x12d42448044803b 0xf0c28c89750b82 0x1dc43bd844513ca 0x1163c0878309a6) (w 0x232c1cb8a991261 0x10409b41d5915e 0x12260dc80fd096e 0x236c2f780c903a9)) (q (w 0xfa4215832d0c3e 0xac419140c987da 0x4244a0891b00ea 0xf6453884510162) (w 0x2ab442e82df060a 0x28020eac42309fe 0xaac3b7839314d6 0x236c00084890bde))))) (q (q (q (q (w 0x1dec21a832d0192 0xfa41ef87430ee2 0xf8c3bb842307da 0x191c2698779003a) (w 0x21c450688d7109a 0x19d2000c9e512ea 0x41cd842b150a 0x7543c0804509a6)) (q (w 0xfa41ef87830eea 0x1c141f1877707da 0x1e143bc801d07e2 0x234443b40018f12) (w 0x10d4329864710ca 0xf7c55683250ef2 0x1872064c423003a 0x741f1877709f2))) (q (q (w 0x600087890ef2 0xccc43f83a10351 0x114269884d0c8e 0x1e043b8877b0f06) (w 0x1140a586c0808b 0xf6416f877514b6 0x1ddc1ef8423020a 0x1c143c280010e4a)) (q (w 0xf8c1f483ed07e2 0x1163bc8789003a 0x27944ba89530571 0xf6416f8781088a) (w 0x108c1f88705020a 0x741f1877707be 0x1143bf41a98ef2 0x1e1400087250352)))) (q (q (q (w 0xb3428c40018f12 0x119c2818283051a 0x21c450688d70846 0x37e1b380de808b) (w 0xc9419686190089 0x1e0c4268647086a 0x3241a287710ef6 0x1dd429383ed07d2)) (q (w 0xf8c3bb84230002 0x11600e87790f12 0xd341ca80c302b1 0xfc039415987ae) (w 0x1c940ac80e7026e 0xc6c166814b096e 0x18b41af82a3054e 0x187c46d80750b9a))) (q (q (w 0x134c43f832d0d82 0xfa43b8877b0f06 0x108c06f852707da 0x235c1ef83f10e0a) (w 0x27944ba8871141a 0x21343238435064a 0x1ddc00080c90f02 0x1dfc3c4801d07c6)) (q (w 0x1ce3bc8775008a 0x1c943a580fd133d 0x19c4c08a9d004e 0xa8c15283210c3e) (w 0x1dec1ca83930176 0x284203ac7430ee2 0x574001820f007e 0x2841af82a10c5e))))))) (q (q (q (q (q (q (w 0x4d409b82a3055e 0x2a743b787250642 0xf5c073810b020a 0x246c00c8075069a) (w 0x13e414682e105ae 0x283421a832500e6 0x2134438864711ae 0x1143bf80c9089e)) (q (w 0x1d0c3b8877d0ee6 0x1dd429383ed07d2 0x1c14211800101be 0x1e241f1877707e2) (w 0xe00e83df0ef2 0x2134269866f150d 0x1e0454a82a10f06 0xf5c16f82d706c2))) (q (q (w 0x1e243be877307b2 0xfc12640458846 0x229c06381370b7a 0x21c44f289f511ae) (w 0x1dbc48d87250032 0x39c0858109020a 0x19d41cf861f008a 0x37c001839b0856)) (q (w 0x1c1421180010eea 0xfc41f483ed0eee 0x1dc43bd878907c6 0x741ef87790e86) (w 0x132417181cc8003 0x1acc21a4003898e 0x116196848f007f 0x14c2039ca0d0d09)))) (q (q (q (w 0x27b400e40758a86 0x31e00087770ef2 0xb7206fc29b14ed 0x31a082c0c70846) (w 0x6e43b741098c3a 0xd6c1ab82610b7a 0x11a423585430042 0x12cc268850b0b32)) (q (w 0x236c166862d0972 0xd341b883d50c3e 0xf7c3a187710ef6 0x42e22282eb078a) (w 0x14b41bc83990aad 0xbac0d2832d0216 0x25d44a9898b086a 0x21344f288af0c8e))) (q (q (w 0x13e43c08783088a 0x1de43b8877b09fe 0x108c0008585003a 0x1e14082877f018e) (w 0x41c2ab410b8212 0xe841cf85e70d12 0x1dc43bd87750cea 0x1e14222839b0b0a)) (q (w 0x254c4c582eb0efe 0x11144f288af12ea 0xddc08484ff0f02 0x1e14082877f0216) (w 0x41e000801d0ef2 0x150c2ac896f0f0d 0x21841da83d48217 0x145a0a5c42305ae))))) (q (q (q (q (w 0x566199887f13be 0x39c12a88450edd 0x78410784ef10c2 0x13e408585990a7a) (w 0x324084810b889e 0x31c3ba8105080e 0x1de43b98001020e 0xe52000c01d07be)) (q (w 0xd4c1c9401d86a6 0x32647a8000818f 0x27aa082c54512dd 0x242a083c0c306a6) (w 0x1dd418c80c30546 0x1df43b9899305ae 0x426392839b0842 0x9320d2c3531379))) (q (q (w 0x55c08441a9914a 0xc7c03383bd0dc6 0x16ca084c42105ae 0x7c152854b017e) (w 0xd4c063852d072a 0xe6c1de87750dc6 0x6e63a187710ef6 0x73622083df13b1)) (q (w 0x251c16882cf0372 0x21c44578519141a 0x4742108785088a 0x1dcc3be8001151a) (w 0x13fc3c085030efe 0x6e63c480c909f2 0xee40eaca730881 0x10840dc86e9052a)))) (q (q (q (w 0x1df40008a8d023a 0x14620dcc7770ee6 0x11142a289ff078e 0x251c3bb84f90f06) (w 0x1e1c4f288d5115e 0x1e04281877f0372 0xa0e064878909fe 0x2a341cd8ab112dd)) (q (w 0x1dcc281844f09f2 0x6e43c380c909fe 0x75400082830f0a 0xa0c3c286e9052a) (w 0x4546811d0842 0x29c20dcc7730efa 0x1e1a0eac99307ee 0x1dcc1cd81d5020a))) (q (q (w 0x42108a8d0efa 0x111428c82cd0372 0x1e04281877f0f0a 0x32427c878909fe) (w 0x16044cb897c820b 0x27fc0288787056a 0x41422083df07ee 0xf0c28c88d50b82)) (q (w 0x10843c2844513ca 0x1df40008a8d023a 0x134c281877f0ee6 0x13e43c184ff0f02) (w 0x6e41e287890192 0x298c0618a2c820b 0xeec3c387750dc6 0x140c227839b0772)))))) (q (q (q (q (q (w 0x32427f84f90ee6 0x73400081050dd2 0x1e2406484ff09f2 0x4546811d0842) (w 0x2082c7730efa 0x12c20dcc77714ae 0x73614a82bd14de 0xfe44c9863708f1)) (q (w 0xfe45568441153e 0x2a3408e81050372 0x421087730efa 0x1dd44f4872483ab) (w 0xc8403383550dc6 0x13e40a58051057a 0x6e41fc844103aa 0x1df4546811d020a))) (q (q (w 0x55c00084210ee6 0x140c08541d58002 0x2ab41cd81d50192 0x4140dc83f90882) (w 0x45468421023a 0xe2a000c77d0ee6 0x41629180c98942 0x16c43c185af0f0e)) (q (w 0x15f2085c5ab0f12 0x13ac0dcc2a1070a 0x1dcc16180c90a3e 0x1e0c2d787870efa) (w 0x42c2d587890b62 0x147c2c985828217 0x16bc3c3810b0192 0x16ac3c485b10f06)))) (q (q (q (w 0x164c2be410b8ef2 0xa0e2e2824c83ab 0x1e1c082c4f90209 0x1e0c2d587890b5e) (w 0x15942be428d8b62 0xcdc19e82a10192 0x1e1c3be8773051a 0x1e0c2d587890b5e)) (q (w 0x3242c142ab8b62 0xaae1558000855f 0x6960b081a50e09 0x1e242d48a1f0f05) (w 0x232c52e42b98002 0x29540ab85e10e4a 0x1dd4371878506a6 0x1ddc1dc83bd0dd2))) (q (q (w 0xb3e1cd82ab0ef2 0x1ddc37489cd0f09 0xaac3bc82cf0f0e 0xb4427c81cc85a3) (w 0x1e1c2d687830682 0xaac3bc8001059e 0x6943ba41cd8572 0x1de41ef87770f0a)) (q (w 0x73422088e10556 0x69615c82ab0ef2 0x232c1e8869b072d 0x30c2ef85e111f2) (w 0x3bc3ba83a514aa 0x55c27c86e30e4a 0x1e1c2d6878302ca 0xf7c2048705034a))))) (q (q (q (q (w 0x7343bb80010882 0x69615587790572 0x4742d688630f0d 0x40d283410f06) (w 0x1dcc15c877d039a 0x8ea0d2c2ab0ef2 0x13e408441cd8446 0x16a43bc87831326)) (q (w 0x4263be87730b56 0x1e242d881050f05 0xfe43748a9e820b 0x1de41dc89930766) (w 0x1dcc0848789020a 0x4160d280010efa 0x6e2084c3351325 0x1e0c3c483370192))) (q (q (w 0x4243bc85b10b56 0x1df43b981050586 0x241c04441058002 0x45c29180070932) (w 0x243c1eb838b04c2 0x5840ab82a106fa 0xd0427c814b02ce 0x2263be877307f2)) (q (w 0x222084c11707ad 0x1e243c184f91272 0x16bc2d385ad0ef2 0x69400081050f0e) (w 0xa842b282ae8113 0x1e0c3c48337067a 0x1dcc2d885ab051a 0x16a454041058efa)))) (q (q (q (w 0xfd41fb87890542 0x1df43b9844107f2 0x21e20a5c1050ef2 0x4741a087830b52) (w 0x1dcc08287790296 0xfe434a41058efa 0x16b43bc87890f06 0x4143c385af0b4e)) (q (w 0x22600081a50112 0x168c00084390215 0x75428f41058112 0x42d889fa8217) (w 0x100c3c2414b8112 0x1e0c24a849f0136 0x107c3bb87750296 0x22400085ab0ef2))) (q (q (w 0x26e08287890b02 0x1e0c04d80c90215 0x26e04485a30296 0x26c3c385af13f5) (w 0x1692000c0010112 0x97c486408988e6 0x10c2064c14d0137 0x52e1f881058926)) (q (w 0x1e0426980c90e0a 0x1e0c000859d09fe 0xe6c3bc87890b4a 0x97412d89a2834b) (w 0x75651087848373 0x6b44eb823906a6 0x18ec06481b90e0a 0x1ddc13384310c8e)))))))) (q (q (q (q (q (q (q (w 0x108c3ba8725121a 0x42ce81a5084e 0x6961cd87790f12 0x15f4133c3850ad1) (w 0xaae5108238851b 0x21fa157c4d31569 0x163215cc3330a2a 0x15f2167c8d5149a)) (q (w 0xb3c32442d18466 0x32438283f10862 0xe6c3c480010b3a 0xbae1f882f4859f) (w 0x167406483198e0a 0xb3c3bc43358002 0xabc2c742cf834a 0xfc4218864911aa))) (q (q (w 0x42ce80c90e0a 0x1632157c39b0ef2 0x269412085bf07d2 0x170446a883d0aea) (w 0x21fc32686490c96 0x56c36086e30666 0x1d0c3b8877b02be 0x42ce8545008a)) (q (w 0x42ce85450632 0x21041898a3c808b 0x167417543138b46 0x41626981048633) (w 0x14f40c6844308d5 0xd5651082ab066f 0xc4c3bf8487084e 0x163c26884d30f02)))) (q (q (q (w 0x191c324865711aa 0x15141f887850862 0x32419a87050a86 0x1e0c000859d055e) (w 0xb3c3c3839b0ef2 0x16fa0d2c789034a 0x2aba157c5510a9e 0xb3e32488d50b3a)) (q (w 0x16fc2f68225088d 0xfb424784d311b6 0x15c4423858b07d2 0x16742a2858d0aea) (w 0x192446a86471292 0x1622189c64b107a 0x42ce8545008a 0x12441218576808b))) (q (q (w 0x123c28b435b8b3a 0x1dfa1afc59d065a 0xaac247819706aa 0x24340dc81a3055e) (w 0x150c3a187710ef6 0xd5607b83ce8557 0x9ec08c84250eee 0x16e415a81a1069a)) (q (w 0x544371835b055e 0x15443c282ab025a 0x1e042bf8787008a 0x1c142a184d309ba) (w 0x20f406483350b1e 0x192c31d865711aa 0x1dec21886470c92 0x42ce87430ee2))))) (q (q (q (q (w 0x1e243bc81a50f06 0x6861d18774808b 0xccc36081630cc1 0x1674520427b8866) (w 0x1aa444e827a8557 0x9ee000859d0556 0x23542c682af0b1d 0x6e421981a30c92)) (q (w 0x544360890d0666 0xeac1d786e302c6 0x1dec022827b0f0e 0x42ce87430ee2) (w 0x1e243bc81a50f06 0xfc40648704808b 0x1de43c48001008a 0xac0568170808b))) (q (q (w 0x9ee0e38258834b 0xaae24784910b7d 0x3e607c80fd0b79 0x14ea07ec3e5138d) (w 0x113415ac38506fa 0x31c1a988fc866b 0xf6405883d486e3 0xe7e043832086ef)) (q (w 0xb921d5c37d0f75 0xe642aa43b585f2 0x15dc42a846c8733 0x28f42268a4e8777) (w 0x3bc20d8136878f 0xfb620885a487d3 0x260a201c5810e7d 0x287a203c65512ca)))) (q (q (q (w 0x10dc4c144098822 0x2a442bf44378666 0x19fc29644478b02 0x119e2f58628889f) (w 0x12d2244c17f1255 0x19a4289846b03ce 0x79e2cd85c10cba 0x12464c481b710d9)) (q (w 0x152249c1e70d4d 0x5d224cc3d9060e 0xdfc18044b18156 0xaec180c3dd07b2) (w 0x263c1da83208577 0xfb628383ec876b 0x812263c19d0479 0x263a275c17302e2))) (q (q (w 0x93228ac285050e 0x4643fa45198c12 0x155608789588a97 0x7c42abc6090491) (w 0xc8c15d831e8aeb 0x249c0c081cc8577 0x5544184323847a 0x101a2c1c3ed11c6)) (q (w 0x82436145b987e2 0x150c33885128b9b 0x17ae2c0857f090a 0xaa22f6c933101d) (w 0x14c213ec27d051e 0x17f40f7428f92a6 0x16dc2e4805c8553 0x17be2ca8a8a8b93)))))) (q (q (q (q (q (w 0x7d2304c1e109e5 0x167c2ba45578aae 0x18661f688c08aeb 0x22ec30ec1190fa5) (w 0x10440a6870d07e2 0x1864104841511c6 0xf74073824c8c5b 0x18de2ac857c8c5f)) (q (w 0x2b40a4466186d6 0x9fc3304675821a 0x156429d427f8cea 0xb3433284450fae) (w 0x121c3ec827f0c5e 0x229c337896d090a 0x6dc0f885f50be6 0x140c22487d30fa2))) (q (q (w 0x167c20885a50232 0x18b43ed8209082a 0x105444088e311ca 0x354258427f8c32) (w 0x35406988968be7 0x134c4ab89888c5b 0xdac4d687d30c5f 0x1ad41ec83df06fe)) (q (w 0x1f6c069862d05c2 0x9fc088814904c2 0x2204471859b0822 0xccc30c8209082a) (w 0x10443a283dc84ff 0xc5e18b85a48cc3 0x112c09f84110cc2 0x2204471827f0106)))) (q (q (q (w 0x1996208811884ff 0x9fc33ac1550d89 0xf6213fc41511c6 0x19fe35a836b06fe) (w 0xf7c130862f0fb5 0x44431682e107b2 0x166c0aa86c50666 0x52420a86650fa6)) (q (w 0x44413f80670822 0x19d2317c88111c6 0x9bc03246758412 0x5540a68307081e) (w 0x76c0e7430791c6 0xf641bf830700aa 0xfb431682e107ba 0x186433a862f1102))) (q (q (w 0x19c2088149082a 0x187425688e304fe 0x93202ac4150822 0x7ba13fc1b70b3e) (w 0xc1e30685f9140e 0x18742cf81b704fe 0x104402a80e7027a 0x105433a862f11ca)) (q (w 0xaea02ac8e30c32 0x220420884ff12d2 0x20c330844a84ff 0x20e4718881027e) (w 0x186420881b70a95 0xc5c041444b80aa 0xe9442343178822 0x14f42a185590ff6))))) (q (q (q (q (w 0x11244c1836b0ffa 0x140c1ef837f0fe6 0xb8415d83d907ba 0x1fd406a80d30eae) (w 0x39c18b827f0292 0x229c46a883d049a 0x7c410785f50bee 0x167c2cd84110aea)) (q (w 0x1ebc3f886191102 0x54437787cb0b06 0xc5e225805511c6 0x249c0bf859504e5) (w 0x83c0be853d0472 0x238c0a6824707da 0x12b627f85030892 0xfb40e78065117d))) (q (q (w 0x1ff4430826f1102 0x924303869f1306 0xf7c1bf836b095a 0x35406983d907ba) (w 0x167c2cd8411027a 0x5540a682471102 0xc5c033844b11c6 0x19602a84ff0fea)) (q (w 0x52407383070499 0x18642cf841100ca 0x112c02a88e30b06 0x10442d2831700ce) (w 0xc1e0c68aa680cb 0x17f42e281ef0492 0x8f42f98238862f 0x248c069875687db)))) (q (q (q (w 0x93410780e70476 0x7bc2fa88a70492 0x18642cf83ed031a 0x238c02a85830f5e) (w 0x220403282e10896 0x112e4a6858a80cb 0x248c0d2864f0ead 0xf641eb82e107da)) (q (w 0x44402a87af0822 0x220403288e511c6 0x96411a8148895b 0x7bc0f981b300ce) (w 0xdfc1b54575831a 0x34c10e82e10d6a 0xdfe11e823907da 0x1fd44b4808304fd))) (q (q (w 0x166c13087fd1306 0x17d446a83df0fe2 0x1ebc256837f0aea 0x19447288810222) (w 0x238c30c80550b06 0x1fda02ac4110b3e 0x15602a87d5082a 0x152032c53f0ff1)) (q (w 0x5fc13940558812 0x3544af89268107 0x2a6a13fc23b0472 0x134c2c5437f9272) (w 0x12b60ab8054882b 0xaf448345759142 0x15c02c894e8b07 0x3cc05a81248be7))))))) (q (q (q (q (q (w 0x1866222852e8bef 0xbf626482fd099d 0x1e7439d80ed0e31 0x13d427184c88c3b) (w 0xbf430484c88c5b 0x18be4bc85a08c13 0x16741f2861107a1 0x4b40ea46118b3e)) (q (w 0x5943c941d584f2 0x2430b464f8dca 0x1d22330c80b001e 0x19d63cb800f0012) (w 0x240b9817103fd 0x271a0b9c18b001e 0x1244ee46858742 0x271a344c20103fe))) (q (q (w 0x4c33a469b86a6 0x5ce00981728ceb 0x1cd4004800f0c25 0x1632359c7350026) (w 0x1d2e1f385430ec2 0x13c23b0c4fb03fd 0x1eee28f85230606 0x21561a98545067d)) (q (w 0x11aa19fc353067d 0xd4c342486d8cae 0x13ec24446858b3a 0xf8c1f2871e8913) (w 0x3f62ce80fc90ef 0x1c1a43cc5050b49 0x147a440c79307ca 0x13f4240488d89be)))) (q (q (q (w 0x229626184488903 0x21dc38783f10fd9 0x22ee2a2881e90ef 0x22fe36c85450da9) (w 0x230627a84f70891 0xf9c1a9859f11f5 0x238e31a801c91b7 0x23962cf859d1475)) (q (w 0x103247dc543134d 0x24ea206c295052e 0x134c39c487790ee 0x94015820291fb) (w 0x8e425885a31217 0x1d2c3974923847a 0x1c043a081130a7e 0x99407386890162))) (q (q (w 0x1cac10e825904c6 0x15fc1638a048227 0xa5c50c474b8afa 0x24ee3a58569070a) (w 0x1cda4a6c5a90b15 0x121c289494f88d6 0x89404f821292af 0x25661a9872c813f)) (q (w 0x1aca1a3c3470881 0x25b6250896984d6 0x134c4b7ca230e71 0x150c19283e71492) (w 0x25f639d84850b52 0x1ce426986710a21 0xc944be872f0cd6 0x1cec2d484850a86))))) (q (q (q (q (w 0x4742b287410682 0x1c02335c7350e56 0x11a2335c66b02c2 0x134c34e444f889e) (w 0x6dc25a46718b52 0x25f61f1872e8d3b 0x15744c0c1970d65 0x1aca4cbc44d0a76)) (q (w 0x13f42ae899f944a 0x108c55549a5889a 0x14f410c899e934f 0x267e22684fd134a) (w 0x28f430982d9151d 0x1cac4cf81dd0386 0xab415884fd0e6a 0xa841b28612933f))) (q (q (w 0x267c26782fd05c6 0x113427e87350e56 0x11f24cfc2ad0562 0x13a44cb86b3093a) (w 0x157415082d914a2 0x1cac4cf853b0ab6 0xab422684fd0e6a 0x184c4d3836889d3)) (q (w 0x1c8c119856a932f 0x139432d899706ce 0xa6c16c8a510606 0xe4a181c44d0e6a) (w 0x1cc41f183a10c6a 0x1d041e385a70d2a 0x16b4317463589fa 0x243431a84df0e76)))) (q (w 0x6cc44481c90e4e 0x184c1718a51099e 0xd841b2872f1142 0x1cb427e872b069a) (w 0x574107833502a6 0x153889a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,71939794188743396533059756),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,103367400751576146292432918),(20,1071978771065159815),(23,8966185102140568354862),(25,7822338328240803946633),(31,316949224343213745701196070992),(34,9298240000217162956846),(40,8301953677456122576942),(42,1835103),(47,1139547611231781084),(50,9003020029747459407968),(57,3039575),(58,1666466560019677234),(59,262473514573386303199385239562),(65,1135009372759728284),(68,128108608602279),(73,389328223416177169592833102629515731017742),(77,95668116103231),(79,1378133375638200343),(83,116560246309013),(92,133056142303399),(99,103367400751576146292432966),(100,11678228543),(111,9335169527061703000269),(124,123615100291544634567647238),(126,29319808829438024038457370),(130,316950433158366406686995611736),(131,2332709864653637165282656061169678),(132,4503239691824393495605553306681482),(133,1139547611097579752),(137,330794008973270714922545562014961956896798),(140,1925342),(141,981886983952629915),(142,1026944424327389378),(152,94904034426425421198606367),(165,38690238400128653357416477),(167,6937173411010628383534143615713295),(169,330793511405292413068802075581175497801758),(172,316946806048821131826755403793),(174,133605831123122),(181,196819561537571),(182,34458075464564892649193490),(183,282282369181081190045405478946),(184,873790146729820294),(185,8781677098768579002536),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,1035927432044331142),(197,107214464712872),(204,11585230852322524217370),(208,783679667449479193),(210,950366185211486346),(212,1562783159517790234),(220,102816015515694),(222,1071952930192605323),(230,1089973376485867666),(231,1053944579064430763),(232,1053937981860438154),(233,1053944578930204810),(234,806239998461861919),(243,8620303888645783627377463232553007),(265,1378133375302656018),(266,1378164161628233746),(272,1094477525197996179),(273,1089973376486105234),(279,8265123215508995563547),(307,1135041812513890484),(317,1058448728716075162),(318,30226318708690562383929350),(319,76170812975762943304261788),(321,1950092727471652890),(326,9298280542513307263156),(327,1878064824006098994),(340,15975159617400802197542),(341,20771641885508748347590385332159676450),(343,20771641895413477735266988153133924386),(345,569519823360473813782172385414),(346,133605831155925),(348,316946806196395084416431816721),(349,589328375662899812824071225486),(351,1071983720075436198),(359,13023964332520536506431),(360,16712007861),(361,1486237360156401674),(362,1486246156249423882),(365,1090000317541212365),(366,1892574),(370,1053962173263995018),(373,38690238436157450376380445),(378,38690238436157450376413272),(381,319511),(382,1071985919098724522),(384,564567761377737284944198647962),(385,614091710400100363940287004702),(386,623994928667427484913911972059),(387,417831),(393,3936251688831021646868734085245998622092623906),(395,15975159623448183300138),(396,37783211944483109133082653),(401,73148498426724169733521542),(411,108207863961089858591326311),(412,1026937277300359313),(415,2596457949340327102683570799861789),(418,16175128798),(419,596756016009306079611686912194),(421,38689094629935189986885658),(423,2028466291749516060052333485178886),(426,104575551798932480008347677),(429,113643491664796120766554137),(430,2312442308819152052944432278290450),(431,111225640025571810890735664),(436,119860996235410),(437,133055135768722),(438,4722803383716721328190),(440,284754622187009192525403045914),(443,999920078253801619),(447,596759038766635525146922352834),(453,139099899232302),(460,4192714342501109059612010883309064809450373186),(463,8781650092565521096863),(469,119861331779735),(474,4827792908710909779705099315167370),(477,316949223900487379383126261798),(481,233105055793214),(483,623995230898882388571541045450),(500,10551947471814895312910),(502,106663769268362),(511,9335079443522806939842),(512,1139544312227045589),(513,1044953871409938462),(514,783689563188650030),(515,316950433158366403935867363354),(516,1974367),(518,1135028616763613340),(522,14020102025498824941675),(539,316950433158366406686861361169),(547,623997044361407791259610415304),(548,15705358563),(549,1697927436652413036),(551,35063091988392191936053318),(552,16242229475),(553,133056612294850),(555,136355079839911),(563,12212194965348715659298),(570,131406874820783),(572,9335169527061367455956),(576,1058473471284658342),(580,74962293209726508034547885),(581,20106703344301110340738612848971055138),(582,8966171564951662182538),(584,21270183513565901021192847237761589262),(585,7727877866085110128723784175968303),(588,549711573695407633816995610763),(595,1080992019110232232),(596,1117020816129196200),(597,1117024664621220008),(598,1302623),(600,873796744135131270),(611,15503581334),(628,75264598447103408348577822),(629,71938244391981243870298246),(631,1080994218401956012),(632,1135037413930401964),(633,1135039063399170220),(650,13087662239),(652,1364624775913488410),(654,9187564047075276284112),(660,517286693199637728055689100903967705489437),(677,123160201347168),(681,13724918087124272185396),(682,8265127720761850642528),(683,18740527145033272645697550),(692,1135041812513849524),(693,1135043461982617780),(694,1026940026280878283),(698,1785951),(705,126458401448070),(707,38690238400128653357350941),(712,9297942706013082640430),(720,237503102304318),(729,2028448957264014187361744988487686),(730,14499438098204019736582),(731,14647012050793696149510),(732,2596457948433337603560623577473050),(733,14942159955973048975366),(734,15089733908562725388294),(735,20771479616325677961960456857401491490),(736,3481969),(737,14057360306864053272668),(738,3547451),(739,252561531298705554139634548742),(740,1541626551262151097847801211600902),(741,3350797),(742,6862837375892594237487),(744,3547409),(746,3547417),(748,3514653),(749,3547421),(750,3383583),(754,4722789855321559089166),(755,14942313105852063088706),(756,14499591230488700059682),(757,75263601840979988016103472),(758,1876088),(759,134706416558292),(760,8412728729038447321282),(761,16616688715103144019930474951534026758),(763,10478165015062468829203),(764,3481903),(766,3547439),(767,52896629638821512430960670),(769,3350835),(771,3383611),(772,9298240007917839073450),(773,1418697662014439474),(776,29319808793404828972982298),(777,711649014735487006),(778,1035908187906162790),(779,1089951383434608754),(780,13651113095330943262770),(781,1080944184179867760),(782,8855274911783164182555),(783,15052993570294320398402),(784,702641815480746012),(785,14056995511447220715608),(786,9187564044322335940742),(787,76473745672681269380055234),(790,1085496717980573866),(791,4722789855323438333994),(792,104575551798932479471476767),(793,5132066196407620016681475903127746),(795,139104933011688),(797,3383643),(798,16175161563),(800,3514715),(802,1116972981198831736),(807,102261024309272),(808,16645005533),(810,1414189110826229786),(811,3383655),(812,3121511),(813,76171477315282266889027794),(814,3481959),(816,8929034874177625145458),(817,3383659),(818,1925215),(820,3481963),(821,75264672225069206068248606),(822,3394610777814538117142),(824,37783101309060161110409278),(826,8412553066109837049914),(827,32644945066127222806757402),(828,1013396787711590534),(830,1697914241036337190),(831,599230082477696399194557923467),(832,3039595),(834,299616249703458678613350015002),(836,8781523973632133652626),(838,563003285842886718),(841,15973753051),(845,316947410253454002462005059610),(846,13355929156955920621615),(848,123707541798975),(849,316949224343254281396377288766),(854,139104060383445),(855,9187577552375861838018),(856,126455783997608),(857,810742502202261534),(858,8191340772507713495179),(859,188574834868286),(860,11584965139944509423645),(880,684627416971264024),(884,1094498417932353582),(897,1012661248707141040212998701062),(901,309521584070648513799190675530),(913,1099011914909565140),(930,1728659),(932,837749804301860922),(933,9187577558973267345575),(935,98967590600790),(937,981864992377716826),(939,1008886590141939808),(942,68915929865480813025755282),(944,132502896591014),(946,190773858123838),(947,8633918497494601515146),(949,1053958323832209555),(950,1135006073687965820),(987,4722929496601049923646),(989,9298244511517399384236),(992,15503450247),(994,133605830910069),(999,15369224287),(1048,8264925050529462878257),(1049,196819561537603),(1050,1026942225639678146),(1051,1071978770662498446),(1052,91276186993368266130579473),(1053,9150621011627119288416),(1054,3449209),(1055,3088753),(1056,1094503917638443206),(1057,1013407783297630342),(1058,4722789855323438333978),(1059,13872496542763753201752),(1060,2892063),(1061,13023824688490857283598),(1062,227057741840446),(1063,38690090862203211029659704),(1064,194072393007166),(1065,4722803383716452892734),(1066,2596457950851484377201857268244509),(1067,8855473062466563088465),(1068,5829819707767476854814),(1069,316941063171404971190765568031),(1070,129207382008018),(1071,8966194109340494217387),(1072,139102919434394),(1073,139104932790485),(1074,3547423),(1075,16308986006),(1076,11745280135),(1077,11745304711),(1078,1860043827621675046),(1079,8855419025868775497821),(1080,235304079048766),(1081,157788509290558),(1082,2482463),(1083,1135030266030686301),(1084,15503966383),(1085,1458199),(1086,130857723322563),(1087,12987016787982040104977),(1088,8264979100320718872634),(1089,86441664500193498298048526),(1090,1080956830509564006),(1091,91277847263391892245962766),(1093,11179150281119902154766),(1094,1139543212849717480),(1095,1139547611231568050),(1096,10537107514),(1097,3121505),(1098,14056995498251604688976),(1099,80273610948694),(1100,76168193357941247314985006),(1101,3121523),(1102,3514721),(1103,10589007612394208985168),(1104,14631026783),(1105,2892123),(1106,131407076417707),(1107,3416379),(1108,2580767),(1109,3121499),(1110,1134987379708313724),(1111,230906032537662),(1112,999920078253826202),(1113,114362766712991),(1114,130857387286698),(1115,8264857497636577525856),(1116,12550791307),(1117,8929278042715825545322),(1118,1008893737302753326),(1119,9298248963432396005392),(1120,16175194339),(1121,138549069316191),(1122,122060556427459),(1123,1414228693446254618),(1124,16980418780),(1125,3449175),(1126,2810143),(1127,8154037394664548139070),(1128,3383639),(1129,38689205292383034577305622),(1130,3416445),(1131,3514655),(1132,1121529912374952103),(1133,2535585954171803855494223958851606),(1134,3209999204295301636121),(1135,999920078253408395),(1136,139104933011672),(1137,2596433184796368979650289248952342),(1138,29319845722928921511976982),(1139,67706745750898610778406958),(1140,1071985916481233062),(1141,8781713157803979792559),(1142,96217939001494),(1143,1818799),(1144,1139547611231699122),(1145,1094504467595583658),(1146,1949921),(1147,12987084341976316436560),(1148,3416411),(1149,133602609111123),(1150,8633787863964255625246),(1151,136354475286653),(1152,1117015863494451230),(1153,136355549806721),(1154,95668115595310),(1155,126457260597382),(1156,1482918),(1157,130853628993671),(1158,102266259619903),(1159,120960977617035),(1160,13087522911),(1161,1071983716652630158),(1162,130857387450534),(1163,13208413754460270542886),(1164,136350046027871),(1165,783706608773414958),(1166,8929278060856559296542),(1167,8634085096041432768608),(1168,16309330130),(1169,1004409381276926090),(1170,28411527860064937010446350),(1171,1035923583082487942),(1172,1085498366040023207),(1173,74962293218737005958824104),(1174,130853629141134),(1175,8486340030308973068315),(1176,4722789855321559056398),(1177,2040037),(1178,12550586515),(1179,12550611091),(1180,132507124834505),(1181,623997044361407791260415459495),(1182,130857655943341),(1183,1135039063399211180),(1184,1080987070167130256),(1185,8781650092565789499531),(1186,15973753049),(1187,3449203),(1188,3383667),(1189,15200693644016407478328),(1190,1711436585663078508),(1191,108207347069409139836108830),(1192,9298275992726473170974),(1193,3416435),(1194,8781686129059389620358),(1195,111225898316026438285582384),(1196,711631969150722078),(1197,122060489121946),(1198,9298167940976341516444),(1199,138550948733084),(1200,9150422825756194070571),(1201,1085492868750647490),(1202,3121467),(1203,8781708647058667782286),(1204,1139505275000307742),(1205,111225898279992692725637137),(1206,76473745654669617501814814),(1207,123705662193694),(1208,61484137663793644405439341881795108962),(1209,130853629173902),(1210,3416427),(1211,134706416476306),(1212,1950092727471718442),(1213,16712106073),(1214,8043492053604476100638),(1215,97867877499015),(1216,8523206504555947999262),(1217,14020102025498623565916),(1218,1228851),(1219,1288079525166702614),(1220,111225898334040836727767088),(1221,3449191),(1222,8412728729038447247554),(1223,111063963394207),(1224,999913480042897543),(1225,9187505493132019597506),(1226,96218878623886),(1228,11326598117525976858630),(1229,10403102867),(1230,11342651527),(1232,133603213525146),(1233,810743601982406702),(1236,86441553801714655652192281),(1237,8966135555399117086874),(1238,1094503914617913483),(1239,1058467972921295046),(1240,10589007612394208985176),(1241,2596388618048186536242780907454486),(1242,999919527894032538),(1243,806231205188165770),(1244,10551929457416385806361),(1245,133605831098555),(1247,316950433453550339013697060920),(1248,4722803383716721393726),(1249,1458311),(1250,26296424238618794373890073),(1251,38689205310399632647012378),(1252,139104597278893),(1253,104576695506072249255043098),(1255,38690238422652149052440638),(1256,38689094625415645897154582),(1257,10551960980964509982742),(1258,11745443982),(1259,104576695506072249255059485),(1261,16308756627),(1263,3023201),(1264,134156727894203),(1265,1071985919098437771),(1266,228707009282110),(1267,38690238350587407786033181),(1268,38689094607401245508575246),(1271,38689205319406831901589533),(1272,8892402627248079052966),(1273,1085498367583994025),(1274,4722789855321559089174),(1275,106390195037559124554121241),(1276,68626223045590196864723267606886940759),(1278,38690238436163497690366014),(1279,940873120095347694268727517276),(1281,6937133796325314169927653866561558),(1282,8855486620552901755047),(1284,1949855),(1285,1855553423610380396),(1286,3514711),(1287,38689094607401245508583449),(1288,38689094494809606832078874),(1289,14056842373115293614106),(1290,136905506881749),(1291,1013431976714764369),(1293,2454456316664039130489589294383129),(1294,13023824688490857316366),(1295,1974494),(1297,1925345),(1298,1121527164602957993),(1299,133602609111139),(1300,14161428627),(1301,16175161566),(1303,783713756471443502),(1304,134706483585174),(1305,13208413754460270772294),(1306,136905573966035),(1308,139099899150399),(1311,15772475614),(1312,14020647011082321240156),(1313,136904701575337),(1314,134156727763125),(1315,136905506963637),(1316,316950433269073898775002185808),(1317,136905506832565),(1318,16712007797),(1320,1094504467595583690),(1321,139104530219189),(1324,417815),(1327,1058467972988493978),(1328,9335169527061367455955),(1330,1666414333284737106),(1331,134156727763131),(1332,106390195055573523063570461),(1334,2596388618048186500213983888490518),(1338,38690238458685344117915710),(1340,16308986022),(1341,106390195055573523063504925),(1342,136905372786904),(1343,9187505488733100589209),(1345,9298280542512233480372),(1348,38689906390261073732845630),(1349,138554908754132),(1350,1013427025824710702),(1353,139104932790453),(1355,1094501165839007912),(1359,8929224051753676865741),(1360,5132066197011861538537759328190617),(1361,8006463442074871758910),(1362,106390195001530327535157265),(1363,1359923),(1364,1666423129377759330),(1367,14020102025499160502364),(1369,8191345281055679996051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1247297,get4 s1247297 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1247297 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1c0ee89f30d65 0x113427e8a51099e 0xb8c10f86128393 0x14ec2b1855f0392) (w 0xc0c150815d02a6 0xac415684e90e7e 0xa8c22687350e56 0x72610c823a82a7)) (q (w 0xab627084970541 0xab42558295078d 0x14f40ae855d0ac2 0x70c52886b30432) (w 0x6b439a872b00a6 0x210422684fd0906 0x69451841c382a6 0x113427e81530906))) (q (q (w 0x184a181c72b0386 0xd960598335833e 0x70c1b283030a79 0x54c22684fd0906) (w 0x120c10f83348607 0xcd41818540866b 0x54c22684fd0386 0x139c52986b28387)) (q (w 0x54c4208483035a 0x13f422681c30992 0x13f40e186088607 0x572181c303089a) (w 0x18b415686b30432 0x6b439a872b0606 0x13240a988410906 0x54e27e844d0386)))) (q (q (q (w 0x70e18d85a30639 0xab61cd83a10805 0x18a181c4f90a45 0xb0404b815f008e) (w 0x22542c642c1852a 0x16bc417431b87e2 0x10ba18ec8ff0ffa 0x166c1f289a91092)) (q (w 0x8e219ac3a30b3a 0x140c253436582e2 0xe9437243c789f2 0x13ec2d244038f42) (w 0x125e1d2872c885f 0xe9437744e78e7e 0xe8c3fd44e98742 0x1baa2aec4e90dfa))) (q (q (w 0x1f642afc7cb075e 0x2cc11145618aba 0x5c2059c2310a6e 0x47a29bc10d021e) (w 0x4f4100804f1336 0x46a08fc14d027e 0x46e123811f0256 0x46a08fc2310471)) (q (w 0x21a444b411b8a0e 0x1cb409e810d021e 0x21a4370412b8746 0x1b7409e810d021e) (w 0x4f44348554827f 0x4ae09f812b0e62 0x23ba09fc5051225 0x46c0958555883e))))) (q (q (q (q (w 0x226c2c5411b84ee 0x158e1d1872c8257 0x1b742aa86358e62 0x1964235455584ee) (w 0x155421288ee8cb3 0x8f40fd85a48aab 0x265413941fb8292 0x8d411882230ab2)) (q (w 0x140422485408d2b 0x23642ad836912e6 0x13ec4b981729083 0x8cc434c9331276) (w 0x8e40ce88410326 0x504123814d0d2a 0x15842bf81fb01a6 0xe6c2aa81570236))) (q (q (w 0x9bc00781709083 0x169427d8a050522 0x64c0ce88410ace 0x3540a086950472) (w 0x53412381fb01a6 0x15842c0857f1266 0x46e1cd81570236 0x1564111826f0025)) (q (w 0x25cc46c41fb8462 0x67411881fb10d2 0x50c496823d0476 0x15fc08d85a3028a) (w 0xe6c0ab85611266 0x12c0ff411b848e 0x18d631a86dc83f7 0x134c106846705a9)))) (q (q (q (w 0xb562ce8a490a2e 0x23c03b84d30bd5 0x17041cd82d5056e 0x1de2ce858d0d4e) (w 0x9cc0f0866b0a41 0x141c03b873b0466 0x15c02c80b706ea 0x4941aa83d100b6)) (q (w 0x1a7c2ed863b024e 0x16141f3858d0d56 0x1c842cf859d048e 0x1c0407b87330e52) (w 0x15e242854304ee 0x88a02cc26f12d9 0x16e11e82390156 0x64c03bc26f0d65))) (q (q (w 0x1d042ac856700b6 0xe6c2bf858100ae 0x1afc0b0872f0dba 0x91c2aa863502ce) (w 0x1aca02bc11b04ee 0x139a047c05b0326 0x9dc08d86dd00ae 0x55c0d0877880af)) (q (w 0x91c02b890d0dc6 0x46e0a8805784ea 0x1cfc0d0c3a10e59 0x16342e1852085ab) (w 0x1d0413983f103c2 0x1c0427d80590466 0xc6c3a043758a86 0x150c11986b304de)))))) (q (q (q (q (q (w 0x23c2ac82728637 0xccc18d818102fe 0x1cfc2bf83750e76 0x1c0439683a1055a) (w 0x1cc40b1815b0d7e 0x167c2ce839b02ca 0x46c486827700ae 0xccc53d4057848e)) (q (w 0x58c0ad86bf0e02 0x9b413486b28237 0x7ee0fd820288cf 0x1eec2be838506fd) (w 0x1cc299437f8b02 0x23da039c353003a 0xb3419283d11146 0x141c043898f0642))) (q (q (w 0x1582273c419084e 0x15ea2aac39b0b02 0x119414f84610782 0xf5c43b42998532) (w 0x1bc2de457b87be 0xa2c22946358c3e 0x11d6145847488a7 0x17ba0d2c2890349)) (q (w 0x118450245ef870e 0x210628088ea8d2b 0x157a28ec4f70a39 0x106c31844e989d2) (w 0x18c62d489888abf 0x4623aec0130eb9 0x169c55748898846 0x228e2d48982912b)))) (q (q (q (w 0x223200ec4190039 0x106c4eb488d89ea 0x220e20d888291d7 0x196a022c0550089) (w 0x106450d465b9242 0xa06140835c91ef 0xc021aec5a9080d 0x16c42dc430192b6)) (q (w 0x16e6499874a880f 0x26fa351c5ad0d45 0x16a4524474b8b4e 0x16fe22d85be91ff) (w 0xaaa15cc5b10571 0x13fc18242ab88b2 0xbae2d582ea860b 0x41a157c45b055d))) (q (q (w 0x109c1da41078836 0xaee21182ba876b 0x122a20dc5b1086d 0x16bc01f443788b2) (w 0x46e2d8811a807f 0xc5a22dc5a90bd5 0x108c4d7431784ea 0x17ae0c5875c8917)) (q (w 0x31a3aec2771105 0x16b44ff40c78832 0x12260c384889107 0xdc22c3c5ab0b0d) (w 0x108c18243718832 0xed604383b4860b 0x124208dc1510235 0x10c4cc44918b52))))) (q (q (q (q (w 0x27406282290426 0x14cc29683cf079a 0x167c2228353003a 0x19d63cb8674813b) (w 0x15ae0ae856b0a79 0x45e0028007022d 0xf5a3cbc35301f9 0x8cc0b9491387be)) (q (w 0x3c405a81229243 0x25b607b869a8247 0x16744b6498387ca 0x1114235496d80ae) (w 0x7840b989a29313 0x263e291852108c2 0x52e2cf859d0295 0x74a4cac427143d))) (q (q (w 0x130402981dd83ba 0x265e04388b30402 0x52a4ccc1450b49 0x7ec0ee499f80ae) (w 0x248c2d241dd83fe 0x21403f8613002a 0x119c4968193010b 0x1484268899f0e02)) (q (w 0xc94123890d09f6 0x269613b89950e82 0xd1a4d3c90904e5 0xa5c210848b081a) (w 0x1abc22b84a9058e 0x8cc2708613002a 0x6740cd82730302 0x14842718735134e)))) (q (q (q (w 0x91c48684fb0a46 0x35c11d434784ee 0x269c0cd8347001a 0x14842718273045a) (w 0xd1e123890d09f6 0x2432206c29509e1 0x1cc42108247085e 0x115e4ca8277134a)) (q (w 0x9ac0ee819302e5 0x148422b84ed09be 0x2654486873509f6 0x115e1928277048e) (w 0x5cc245c22d0475 0x13b627d897289c7 0x249a4d2c0af0445 0x147a4d3c223000e))) (q (q (w 0x8f24d7c46108c6 0x22d424449bd8282 0x22d627d81e103b6 0x13ec0ce81931255) (w 0x80c18885a4937f 0x275e012823c939b 0x1cd429089bf1399 0x21410149cd89f6)) (q (w 0x265448684fb010b 0x16924ecc24704ee 0x103425449dd8876 0x6742918347081b) (w 0x1d042c3873102ca 0x167c39a817304d6 0x119c38089cd09a2 0x13ec45a89d90326))))))) (q (q (q (q (q (q (w 0x265422b8247121a 0x161c39889dd04ee 0x5cc380826b0e82 0x13444ec819308ce) (w 0x115c2cf88b5139a 0x243427d82770e6a 0x27721a3c247132a 0x265448684a989f6)) (q (w 0x15b42654587848e 0x15fc23583b7123a 0x1cdc228831b090a 0x25438081690a3e) (w 0x7840ed818d033a 0x16c0bf84ed04da 0x243427d8735011e 0x10d43238657048e))) (q (q (w 0x9dc4ca85870e62 0x167c22b859d00ae 0xd0c0b4408f868e 0x9a4271857f01c6) (w 0x23c0c081850466 0x13ec13b87350b0e 0xd1c1238995121a 0x15fc4a28730811f)) (q (w 0x1d043808233133e 0x1642688467131e 0x9dc29185210942 0x265448684fb04ea) (w 0x184a02cc347048e 0x38c11d821f00fe 0x2540ff81690336 0xdd427681db0afe)))) (q (q (q (w 0x13ec25084670d66 0x16404784a90e62 0x9dc4ca8247121a 0xc6e1a3859f0b3a) (w 0x150c2ac858b0e81 0x167428f857d09a2 0x8b419b823886eb 0x125418d87370466)) (q (w 0x195c46a8375090a 0x1cc421a86470c92 0xd1c02c808f0952 0x115c4ca890d09f6) (w 0x9dc123859f0b3a 0x167c18c405980ae 0x23c47a8730811f 0x150c0c984670e02))) (q (q (w 0x2434042819d0b72 0x9dc02b8059048e 0x6742dc85590e82 0x9dc123890d010a) (w 0xbac3ab431980b2 0x25cc040807b1132 0x9cc4ed8157008a 0x9d4123859f0242)) (q (w 0x150c18c805900ae 0x1882090c2330ab2 0x9cc4b9808100f6 0x276c0ab814d008a) (w 0x91c2ac82330242 0x1ee18c805904ea 0x80a040c19d0b71 0x8f2090c081137a))))) (q (q (q (q (w 0xe2c0d685a50286 0x15f40ab8121008a 0xc6402c827500f6 0x8ec11889a480f7) (w 0x14c4aa41218292 0x24b44b989208633 0x91c48680850102 0x15bc2f6805904ee)) (q (w 0x65c2dc431b9412 0x91c4cc890c866f 0x8cc03b893a868f 0x214040819d0326) (w 0x17b418d83471332 0x15bc02c827700f6 0x1ee07180d680ef 0x1114042c4ff0f01))) (q (q (w 0x150c2ac87850a5e 0x191c3bf85b91292 0xe2c43f820f032e 0x1de4360823d0476) (w 0x1a840aa8141008a 0x167c283890d0f06 0xc6e02b8275048e 0x1ddc1a3c3e512d9)) (q (w 0x1c143bc87850eea 0x62c0b8437584ea 0x64c434826f001e 0x25dc1eb83750a0a) (w 0x17bc06a813d01a6 0x168c123805b0242 0x5340ab856f0bda 0x141c02243758466)))) (q (q (q (w 0xc6c13a83750ab2 0xad41e0431b82ae 0x204253818100b6 0x15f4163850508ea) (w 0x134435683c086eb 0xccc32685c10a22 0x1b04022877910fe 0x121416383750f06)) (q (w 0x55c18d857f0afa 0x167c2ce815102aa 0xc6e02b8275048e 0x91c18d85071219) (w 0x12aa03bc07700b2 0x1cba15fc47d057e 0x8e218dc7310d26 0x7ec11e80250962))) (q (q (w 0x14141bac9150406 0x2ac0a086128717 0x80c11e8239004a 0x1afa22bc27703f6) (w 0x35a254c73102ce 0x141c22b44ab804a 0xc4c115816e88af 0x5be325883d108e)) (q (w 0xc4e40d8487105d 0x1f721ddc59d0775 0x23b408687cb018e 0x276c0698a0d0ff2) (w 0x14c23681710cbe 0xe7c45982010546 0x22f421385070a2a 0x15c13a883b0fe6)))))) (q (q (q (q (q (w 0x6740cd818d00ee 0x132e192815708ae 0x4342b6c3e50d8d 0x34c44e88ed0862) (w 0x14c23681710cbe 0xe7c45982010546 0x109c04385070a2a 0xccc36b86bd090e)) (q (w 0x167c2ce84cb10ae 0x63403b805900ae 0x53422b819d0336 0x2092236c32502aa) (w 0x1f543f3834713b6 0x186c06988ed021a 0x141c459820100a6 0x11b438c87f7010e))) (q (q (w 0x115c0cd8059064a 0xc621a3c14d02ae 0xb3c3f5446d884e 0x10d430887ed0fd2) (w 0x1fe2265c59f0b3a 0xdc63e587dd06e2 0x1c3438789f90e35 0xdc421a84cb0c8e)) (q (w 0x102c4ed847910ee 0x241c4cb8295052e 0x167c2ce82a3061a 0x55c03b8057048e) (w 0x4340738347029a 0x34c0a48955059a 0x1454100846d02e2 0x67421380870a0e)))) (q (q (q (w 0x1c3a186c4570336 0x1674386871109ce 0xf44455889486e3 0x1fec3ee87f90ffa) (w 0x11e443b83710996 0x2504260840b13b6 0xc341cf83b505f2 0x39c0868955059a)) (q (w 0x11b40b880d30292 0x21c28385150402 0x16402b859f084e 0x115c0ce819b00ee) (w 0xd1c0aa814d02ae 0xbe62a282ea8403 0x48c05f808d01c1 0x75c0bc85bb016a))) (q (q (w 0x145c28885770456 0x194c2ed85d5007e 0x20f41ad864d0b82 0x167402b84350c96) (w 0x9bc4b4408d8b3e 0x38621088ee816b 0xc841f284230e5d 0x1afc0af80790e02)) (q (w 0x10d443f8431064a 0xeec34c82a3113a 0x9dc2cf859d0aee 0x48e283848700ae) (w 0x1e439784230641 0xa8c19286bf07ca 0x245c21a887f0862 0x1a3c34c8657113a))))) (q (q (q (q (w 0x15c13b859f0b3a 0x5bc43641d78a0e 0x10c426984dd0c8e 0x167c2ce83f1133e) (w 0x145a0b7c48700ae 0x1b742e0816310b2 0x10c41ad81a70c9a 0x16740eb83f102de)) (q (w 0x1c8439480570b3e 0x48c24382770e66 0x144415282ae82df 0x193432b85c1122e) (w 0x21fc121803f0c8e 0x56c35f86dd0666 0x1d040b7870102be 0x3843988123016a))) (q (q (w 0x63402b859f0b3a 0x121c39087290326 0x67439b80770e7e 0x164100873b08ae) (w 0x9dc100872d04ee 0x48e2a3861e807f 0xfc12384271219 0xe4153808c82df)) (q (w 0x167405d8a2f11a6 0x1dc43bd874300ae 0x544371814d0e0a 0x24340aa86c10666) (w 0x121c12386a10ef2 0xfc3c180770f0e 0x93a0ebc27500b2 0xa9c257808d01ea)))) (q (q (q (w 0x634107891708d6 0x1d0c0eb823d0476 0x53438287710ef6 0x191c32b86530b8a) (w 0x1dc3c384870a22 0x19342e0859d0666 0x15c0aa86c110fe 0x167c48681510dc6)) (q (w 0x1a843bc80590f06 0x1dd401f8275048e 0x1dfc0428275007e 0x169401f82750a06) (w 0x55c022403f82de 0x16624a857c80af 0x5c203bc2a5069d 0x13aa042c3ed0336))) (q (q (w 0x8ea046c0d301aa 0xf020b7c57d0462 0xbf427941d781c6 0x121c41542018992) (w 0x4c275424f902e 0x3c009864484eb 0x266a13bc80f0012 0xb8c4aa42a381a6)) (q (w 0xa8c47642a7800a 0x14540438085011a 0x23626982b8810b 0x1fe43ee801d0f95) (w 0x1f5c2a287da8547 0xc364a083c085fb 0x52a190c253046d 0x94c11c434789a2)))))))) (q (q (q (q (q (q (q (w 0xd6e0c98761069f 0x96c00981930471 0xdc627d89af04ba 0x9b411c81930ce9) (w 0xdc4055803f04d2 0x52c3d1439f8156 0xed601f84d109be 0x263c0a5826b0f45)) (q (w 0x13440f2803f0326 0x7721ddc4fb0a42 0xd0c29083bb076a 0xe8c1cf870702d2) (w 0x1b943c784fb0f26 0xfc06680ab06e2 0x77427d88f483bb 0x13b403f874883bb))) (q (q (w 0x13ec485803f04ba 0x8d4421437183ba 0x13ec485874903f6 0x35a1cfc03f03ba) (w 0xd1a1dac4fb1216 0x15fc3d089bf0742 0x1e4c1da80e30f1e 0x9ac38387a3073e)) (q (w 0x64c33a823304d2 0x26bc01f874903f6 0xdc40ee84fb1216 0x96c1ad817283bb) (w 0x13ec4d7837103ba 0xd1e20f83d883bb 0xd6e1a1834102d1 0x25a184c30900c5)))) (q (q (q (w 0x96c0b9437180f2 0xed60c9839f84ba 0x13ec1ddc9af0ec2 0xe7c0c9823687db) (w 0x13ec4d783ed04a6 0x26bc27143ed83ba 0x115e0c981dd09f6 0x1fc4b180150e91)) (q (w 0x16342a1857f076e 0xfc4219864911aa 0x167c2ce80d90c9e 0xfc0cd84fb135e) (w 0x27740b4446d864a 0x1e8c383809508da 0x9bc45a826d131e 0xfc22b818509da))) (q (q (w 0x64c1f684fb03ca 0x2a2a04ac1dd047a 0x7762c0857d070a 0x17ac13083ed8942) (w 0x9744998217043a 0x11b604a890d08af 0x13d44dd876b01ad 0x27741e044799182)) (q (w 0x15a423c85231272 0x16042be838501c6 0x189423cc25b04c2 0x11b411d82390056) (w 0x184a236c095121a 0x1a12257c91b04f2 0x1c143bc877501de 0x9e43c287870eee))))) (q (q (q (q (w 0x25412d890c8983 0x26e04a809a8997 0x1c0439883af0295 0x9e43a086dd0e7e) (w 0x13440b48349005e 0x1cb4156814a8693 0x9e43a087010e62 0x148c268833d005e)) (q (w 0x8e454b81ad0a3e 0x11b410e856b089a 0x13d404a890d0996 0x4c257402f8136) (w 0x23a19ec009001e 0x1cc439e89510342 0x138e3a0873f0e02 0x138a273c3af011d))) (q (q (w 0x11b401788770982 0x243413080950136 0xd04290402f812a 0x13d44ee409b89ea) (w 0x22541d286228683 0x1b7439683e712a2 0x1cfc39787010e7a 0x128c02882790e82)) (q (w 0x148a028c59d090a 0x26c27080510682 0x9840b2816108da 0x132c4d7825d067a) (w 0x25448684f5005e 0x29e421d892880a3 0x97419e80510b4a 0x132c04a890d005e)))) (q (q (q (w 0x1aca017c4f5135e 0x23dc3ba405184f2 0x14602889a28137 0x132c04a890d04ba) (w 0x18ec20288ea867b 0x16742a2858d0d3e 0x11221a0c3e704f2 0x29e4202c56b032e)) (q (w 0xd043c281d50877 0x1e1c3bb87890e0a 0x87421d41d584f2 0x6b427c87ba8683) (w 0x14c2260c17f0877 0x252411c820f12b2 0x1cf44a8858d0d3e 0x1674380872f07ce))) (q (q (w 0x7541a084c10e82 0xbc19e82610192 0x132c2368095121a 0x1a7c4a48aa8805f) (w 0x287a0eac73d12a2 0x16341f88731083e 0x1cdc4a8891d03aa 0x16743a087010e7a)) (q (w 0x2434130802f08da 0xf5a0eac0950192 0x1de420f8a8d06d6 0x1a7c2c683df07e2) (w 0x86c12a852f1292 0x1e142ce8239041e 0x1e143bf8545088a 0x1e1c3c087890e0a)))))) (q (q (q (q (q (w 0xbc23681d504f2 0x254064890d04c2 0x75427b89f083ab 0x974130843b08a6) (w 0xba0eac095121a 0x9e43bf433d8c7a 0x9e43c4443b8e6e 0xcf40ea44c18e82)) (q (w 0x1b740b2873083ab 0x5ea19ec3a50742 0xd2412c8937022a 0x147c29189dd097e) (w 0x6540d684f50516 0x87453c83410ad6 0xbc265846d03aa 0x254064890d04c2))) (q (q (w 0x254486825d00a2 0x3bc46d40518996 0xdac04ac9b50eee 0x1dd410d82550176) (w 0xe6c21c8239047a 0x15f4357857f035a 0x1dcc3be85690f0a 0x1c1412d859d151a)) (q (w 0xee446c41d58192 0x268c0ea8a790dd2 0xd021a4c25d04b6 0x162a1dcc90d1446) (w 0x167426984450cb2 0x3bc1f3809a88db 0xea413e409b8eee 0x841748331074a)))) (q (q (q (w 0x11a42598511108e 0x195c33185c1107a 0x162c34f86a70d4a 0x1e04269844508da) (w 0x167421d84871446 0x1e1c3bd84c10f06 0xf9c47b40218f0a 0x169420f809a8877)) (q (w 0xee43c280210a06 0x1c144d186c10dc6 0x32412d816702ca 0x1c941a4878704ba) (w 0x86028890d0982 0xee204dc3310b7d 0xcde4868a79066e 0x1e140ea85450f0d))) (q (q (w 0x97412d89a3066e 0x130439280210a86 0x2042010c051121a 0x756407880b0a8a) (w 0x191445685450cc1 0x754004800f0026 0x3c0098176866f 0x17aa0bbc45f0012)) (q (w 0x4c0b84349842e 0x15a21dcc18b001e 0x226c29844cb8702 0x20a42a2882489d7) (w 0x1c741f387ea89db 0x8628380208a23 0x60c12983b503fd 0xb5c4c98440876b))))) (q (q (q (q (w 0x161e4a8873c8a2b 0x16f22eac42307b9 0xc7a074c0eb01d2 0x235445140eb8842) (w 0x167455246118c92 0x167c08d46238b3e 0x236405c46118c22 0x24f4024893f0386)) (q (w 0x133c266823904b2 0x2e627f81cb05c6 0x290c31ec25d0691 0x1cfc05c821d08a2) (w 0x72c17183a1099e 0x161406886130e5a 0x1c9c49b839b0e6a 0x12ba05cc4ff007e))) (q (q (w 0x67c23881c113c6 0x6b449d8349033a 0x1cb41d082ad0e7e 0x87427f87350b0a) (w 0x8f401f8727042e 0x1c9c49b80b90476 0x65c22840b9807e 0x97410e83490402)) (q (w 0x1c9c0e587350b0a 0x142405c42e3807e 0x1cc436e86110e72 0xd4c29f873c8173) (w 0x174c06544af869a 0x10c079801f0b6a 0x3f44728393079a 0x10c4323863b11a2)))) (q (q (q (w 0x23a00fc59d0b3e 0x1ca400f84af0a86 0x1cba00fc72d0e42 0x1ce400f80439112) (w 0x24ea00fc6dd0c22 0x32e068823d033e 0x161449d84fd05c5 0x1c9c10b821d0e6a)) (q (w 0x7402140f3807e 0x3cc11e80bb0e5a 0x234439f80cb0c26 0x1cf42188647059e) (w 0x7c10e82170436 0x142430887390172 0x1c9c2c2859f0b3a 0x1b743988735007e))) (q (q (w 0x7c028873a803f 0x2e60ad86dc803f 0x1c9a00fc01f0e02 0xe5a065c03f04be) (w 0x191c2df88d1054a 0x10c40a583510a9a 0x1cdc1d188e5011e 0x2ec271849d0e5a)) (q (w 0x654018823d0362 0x167412e83490346 0x1ca439a85850b3e 0x1cf4028873b0e42) (w 0x1c0401f8727043a 0x32c0b4801f0e62 0x8e2018c01f01b2 0x96c12e8009032a))))))) (q (q (q (q (q (q (w 0x184c39a803f0e4e 0x5a2018c6130062 0x253a079c01f01b2 0x14f40a981eb0886) (w 0x1cf4247835f043a 0x150c15786570b82 0x23c323864d059e 0x167c2ce83af0862)) (q (w 0x68c39287210e52 0x1ce412e825b0d66 0x1c9c028873b09a6 0x35c11e40fd807e) (w 0x7ae002857d035a 0x2dc2e5805d0251 0x1aac2df861f0bb6 0x23c2c683ad074e))) (q (q (w 0x3f439f81eb0a86 0x1ca42ce84db09ba 0x14439d87330e42 0x96c35981a30072) (w 0x36401f872704ba 0x1742b1814a80bb 0x1c0401880f30116 0xc6065801f0e62)) (q (w 0x86c11d80a904b1 0xfc393803100bb 0x1cfc29f893a8063 0x52c04780fd0a86) (w 0x2b40cb872d0746 0x1c04359823b0472 0x161412f825b04ba 0x1c9c10d80510e6a)))) (q (q (q (w 0x2de00f8731007e 0x3cc45185c3012d 0x6ac025804704be 0x96c12e86b303a2) (w 0x1c9c2cf859d0472 0xc4028873b007e 0x1c9a023c7390e62 0xc4023803f04a6)) (q (w 0x29e4015823a808f 0xd2411d40cb843a 0x3f6015819501e7 0xe8c47283530085) (w 0x3f411e80bb0e5a 0x70430980cb0e7a 0xfc39380470396 0x7c01880b70e6a))) (q (q (w 0x277c318401f8e62 0x184a018c3330866 0x131c09f8025009a 0x1324166811308a2) (w 0x167c2ce81e11082 0x140401f8727038e 0x11e1a482388087 0x1c9c12d825d0d65)) (q (w 0x96c359404d807e 0x15f40d6804c816f 0xfc12e87268227 0x2a402486128347) (w 0x1c9c11f8259004a 0x125c36e41ab807e 0x167c2ce89f683d7 0x12d43318a0a855f))))) (q (q (q (q (w 0x6ac0fe42e3888a 0x4544e5872e8357 0x18ec0d5819b0c26 0x2c42c587010d3e) (w 0x26ec13180e7069a 0x167c2ce821d1342 0x134c23a803f0e4e 0x13ec39d85010e72)) (q (w 0x6ae1d2801c8163 0x98e00580110c25 0x1602013c02713ad 0x1c9a162c2c50586) (w 0x35a1afc03f04c2 0x85c1464393877a 0xfc3938a790472 0x97c38043cd86be))) (q (q (w 0x1c9c398801f07e2 0x8741334497807e 0x12be06b823b02de 0x1c9c2be8497077a) (w 0x136e1af8741007e 0x12be1de84af0af9 0x137610e82170ad1 0x142612c804912e5)) (q (w 0x1d0413386b30162 0xd7c1c284dd0a86 0x15f4119803f0e4e 0xf3426d81930c26) (w 0x61407e8238879b 0x15f41c2826709ba 0x1c9c39a83cd0196 0x16e21e6c35f007e)))) (q (q (q (w 0x247226dc19f00a2 0xf5c397807309fe 0xf0421e84390b4a 0x1cf41cd859f06d6) (w 0xfc400f454d8e5a 0x1c042a683b30e62 0x127439b825504be 0x32c16381a30d66)) (q (w 0x83c11e80d10176 0x15e426d8239042e 0x136c0fe803f0e4e 0x15e41af8741004e) (w 0xfc2ff81a3879a 0x136c1c9849689b7 0x68c1af8741047a 0x68c2bc81128347))) (q (q (w 0x66c0fe4113879a 0x2c42b441a3804e 0x150c11982970d66 0x14142c0857f094e) (w 0x7ea058c35f0e82 0x137414b84a7033a 0xd7c01f87270a12 0x14405881a30c26)) (q (w 0x15fc08985810226 0x8cc2bf40b18226 0x2c608980b10d66 0x2c40d1c19303fd) (w 0x19ac22040b18a0e 0x1cbc1f3801f079b 0x7e2c0857f07ae 0x134c23681ed05c5)))))) (q (q (q (q (q (w 0x7c2d182010e72 0x97c2f783810e02 0x1cf42b4845104aa 0x6b439b8a790472) (w 0x16740c0817f1486 0xd7c3a0803f0e4e 0x150c028873b0e4a 0x2c42c084850afe)) (q (w 0x59424b401f8226 0x7e00f804c8163 0x97412d89811275 0xfc393873500a2) (w 0x8ec05482210227 0xd7c00f821b0472 0x225200fc03f0e4e 0x136e2cf83e71426))) (q (q (w 0x153601f805d0e4d 0x125a26dc35309b5 0xac51c87411086 0x125e2a682390476) (w 0x184c2838509016d 0x1c9c2a6823b0056 0x8e424b8193007e 0x7fc01084e2816f)) (q (w 0xfc393821d003e 0x2dc1af825f03ca 0x1cea010c03f0e4e 0x197423584870912) (w 0x78448e852f0d06 0x6741a487370086 0x2544010818d0326 0x7c39f873506be)))) (q (q (q (w 0x87439e820f0a9a 0x8601f8727016e 0x1ce4021c4ff0401 0x1cdc228848708da) (w 0x1d0439f818d032e 0x1cec00f873d12a2 0x1144021435f80a2 0xf9c18d404380a2)) (q (w 0x252434f889507e2 0x13f430484430a5e 0x1d04028873f0086 0x1c0400f873d12a2) (w 0x15c405881ea8087 0x1cfc2ce847d090a 0x247439b8503003e 0x1a944a4883d0a5e))) (q (q (w 0x114c269858b0d3e 0xd241af80430e72 0x9743a089510e76 0x8451c805104be) (w 0x2dc107821d0e7a 0xfc393859d0e6a 0x121c236401f803e 0x1acc0cb87370043)) (q (w 0x14412e825b0e76 0x15140c6803f0e4e 0x862a280208087 0x120a058c2090d7d) (w 0x67c11e802d0a06 0x44c021873e816f 0x1cc20cfc7410e7a 0xe6c257831b811e))))) (q (q (q (q (w 0xd0429e88d90a86 0x72c39c8449033e 0x1d0411d802b0c26 0x65c12f87011472) (w 0x7e412d86b3035a 0x7c01f872703b6 0x13fc0e8419f8472 0x76c0cf800d06bf)) (q (w 0x94c00f823903f2 0x67e01f8727003e 0x1cba206c40d0f75 0x67411c446d883e) (w 0x125e33e88468913 0x14439d81eb090e 0xe6c21c831a89c7 0xfc3938a7911b2))) (q (q (w 0x138c39f85a50637 0x1d0435981970e6e 0x96c22185430e02 0x14fc0ed825f04c2) (w 0x69430980cd0a82 0x29e4065823b031a 0x67c00f803f0e4e 0x1c9c130811289c7)) (q (w 0x1cba27ec4e3007e 0x235444a83e7060a 0x1cb419e88470d22 0x65c39c873708a2) (w 0x1d044a886b30086 0x97c130825b0e02 0x1c9c27e873f03b6 0x14439d801f007e)))) (q (q (q (w 0x244a021c4e30e7a 0x10c11c44e3869a 0x7c01f872704a6 0x6ae46881aa8087) (w 0x67c19980eb0e61 0x12c02980510e76 0x3ae192801f0086 0xc7c0e182c10565)) (q (w 0x6fc0088005033e 0x12c029803f0e4e 0x1afc192801f0086 0x65c1a442b381d6) (w 0x35a160c23b047a 0xacc160831f82c6 0x1439a80eb0d7e 0xfc39381bf001a))) (q (q (w 0x8ea075c01f0086 0x7c01f872704a6 0x10c0068005063e 0x1cf41a689ba8567) (w 0x1c9c2cf801d072a 0x1f1448e431f807e 0x2ec1608737108e 0x20f425a8443063e)) (q (w 0x19bc33988d10cc6 0x6fc0d984d30c62 0x82407581cb0e72 0x71439282b30d7e) (w 0x14439d803f0e4e 0x12c0cf82bb0e5e 0x13c39a80530022 0x1d02025c01f0086))))))))) (q (q (q (q (q (q (q (q (w 0x10c0e2804b1472 0xcf401f8727003e 0x150c2dc404b8e5a 0x1d0408981970636) (w 0x98411c804d0e02 0x1cfc2d2825304be 0x14402181bf0096 0xfc393801f033e)) (q (w 0x103c26283da803f 0xa540e885410e5e 0xf0400680ad0d1a 0x7c21c80d70e62) (w 0x10e071839b0e82 0x12e0d2885f03a1 0x12c026c00d01ad 0x38c13380430b4a))) (q (q (w 0x97c2c0857d070a 0x6b40c9819504c2 0x96c35982570476 0xf2c296404384ba) (w 0x198c4a4884d0972 0x169c1f388950d3e 0x14b444d88948097 0x1ad41ec834d07be)) (q (w 0x24744a8804b0e5e 0x14c39c83410e7a 0x6cc3a0801f0396 0xd7c0cb87370e7e) (w 0x12e35981930b46 0xfc41f3846d0e61 0x3ae2d38a74809f 0x7ac2438543092d)))) (q (q (q (w 0x694066873b0a7e 0x12fc4d6817b0a3e 0x15ac1a0828b0886 0x104402780eb0e7a) (w 0x10c39f804b0b4a 0x1d0412f8701003e 0x6b40ca818d04c2 0x1acc11d81970e6e)) (q (w 0x10e12b825d04b6 0x12e1e788fb0b19 0x21c442686410d3e 0x7c1a08665009f) (w 0xf9c12e825b0d66 0x9843a0825f0e02 0x2474243846a8227 0x169427c81190e76))) (q (q (w 0x3ac34f84110cae 0x169c089873d112a 0x1cdc0c6801f0ade 0x1cbc1f380e7032e) (w 0x8ec0548613022a 0x97412d86b3032a 0x97c380804304b2 0xbd2089c2610e82)) (q (w 0x1cec02a87310b52 0x11e41cd84af0a86 0x44c39f85810afa 0x184c08a872f07ce) (w 0x8ec02182590152 0x9843a0825f0e02 0x1acc0d68193032a 0x2252021c25d04b6))))) (q (q (q (q (w 0x8e2089c4311126 0x1adc00e40438086 0x26d405d85a90e5e 0x1cb41b5823d0e76) (w 0xe6c1d981ad0942 0x25442bf857d0d5e 0x1d0400f87350a86 0x1cea0cfc2630e7a)) (q (w 0x254c4f285a9143e 0x168c39e801f0a62 0x16020dfc73d12b2 0x74625081cb851a) (w 0x16a42d3873b0e7e 0x138c29841eb8e82 0x1cbc34f89470b1a 0x7c0df884d115e))) (q (q (w 0x1d040cf85a30e7a 0x17bc1e6419f8b46 0x10c10e857f0b02 0x22820dfc8f50b46) (w 0x264c1d9836b136a 0x168c1318735037e 0x95447a81eb033e 0x10c107821d0436)) (q (w 0x98412e825b0d66 0x98e1be836a837f 0x252439b86190e71 0x225434f85030232) (w 0x1a0a159c5a307ce 0x121c269861903ce 0x1c9439d8739123a 0x1cf407084f91112)))) (q (q (q (w 0x1cbc28187410e6e 0x254439e87410566 0x7ac0cf81bf0e7e 0x1acc12f870111ea) (w 0x984107825d04b6 0x87439e82550436 0xe6c520419f8086 0x16ac42689c10d3e)) (q (w 0x12741468a42837f 0x3ac0df873e83d7 0x87439e8741003e 0x1c04130874107e2) (w 0x67c02a873104be 0x13fc39c40438086 0x121c249858a833f 0x6fe26985a90a8a))) (q (q (w 0x14ba146c50311e9 0x46437b412b8256 0x3c00986e08567 0xaee37980090de6) (w 0x4c0078009002d 0xfc3b74017900a 0x3b4387431b8002 0xc8a18fc1370eba)) (q (w 0x1a0429741d783ae 0xd9219ec4450d3a 0x4c007835f8012 0xd7a1bec5eb0316) (w 0x17b400785eb0026 0x9bc1afc18b0ade 0x3b438b438584d6 0x128427c810a8767)))))) (q (q (q (q (q (w 0x6dc33b410b870a 0x243ab4385807e 0x214a1e5c00f0026 0x40438043cd8b5e) (w 0x3bc383443981ee 0x1c9c061878e88db 0x21d43ae44798dca 0xf2a249c03f03e2)) (q (w 0x2430a43cb8fe2 0x125e400800f0026 0x1ce2257c0130cc1 0x12fe0db86d100da) (w 0x1682249c06d0925 0x16a41e142a98552 0xfc42244c5807e 0x13f613c801e89c7))) (q (q (w 0x8542a986030d15 0x150c4bd42298452 0x196a284c58d0862 0x14fe14582890526) (w 0x4da0d4c1a907a1 0x154e080854d80da 0x1cb2249c1b70925 0x28a42a0459f80da)) (q (w 0x19a425a45b5843e 0x172e1f184328b87 0x24c21dec3bd0afd 0x3b438645d38176) (w 0x134c2e184c48bff 0xa0e14185a08b87 0x1332304c9630a41 0x5741b442d985b2)))) (q (q (q (w 0x23e402543698a82 0x9b43a7404b91aa 0xa6c1fb8a9e899b 0x9a426643f7883e) (w 0x16a419985ca899b 0xccc1f8836c8b97 0x18462d480550f96 0x26400d82b70b65)) (q (w 0x1634179803b06f6 0x4dc09a84310866 0x227434f8127024a 0x183c30385d911ae) (w 0xfc07683f10496 0x29b201dc5ab082e 0x105c01f810107c6 0x47422040998b56))) (q (q (w 0xdee20f83d685e7 0x105e02a83f91141 0x162a20fc26f0e9d 0x1b122ecc69d144e) (w 0x6dc317460782be 0x9ac20f4631807e 0x1c403785ba883f 0x137c27a85208c97)) (q (w 0x196e31887d28cb3 0x11fe240845308fd 0x12a240c87503e1 0x92232ec3e30202) (w 0x28c0b6465f836e 0x28e01f824d0492 0x8e40fd890b0961 0x170a0b6c19d098e))))) (q (q (q (q (w 0x8c449d45c3888a 0x7ec491466b8b72 0x126c1df85808ce7 0x27944ba84b8877f) (w 0x64c02d4677888a 0xbce43182f28cfb 0x7d417dc2fb0271 0x6dc28c88868d03)) (q (w 0xf8c4d885528a33 0x147a341c5ab007e 0x7642e4437f86fe 0x2f406082f7007a) (w 0x274c093824d0b1e 0x21942ed85c511aa 0x3b401f86530c92 0x1c6c2a2871e807b))) (q (q (w 0x7661a98530824f 0x66e005819b0ce5 0x40a17bc68d0e5d 0x7d2081c5b70bae) (w 0x6cc2e4c13910ea 0x8ec12c818d0176 0x13ac44a45d78472 0x1fe2275c54506a6)) (q (w 0x1f7444a86858096 0x177c08a88d510ee 0x2ec06881350eae 0x24dc07387fd0476) (w 0x177c46a85088d17 0x1b1a284c5dd0c8e 0x148a346c06d0846 0xccc41446918942)))) (q (q (q (w 0xdfe250837e8d27 0x16042a1839b05d5 0x108c3f642eb8afa 0x15fc4a380748d33) (w 0x271c1e7839b0c7e 0xd203ac0ef06a6 0x12841a440358596 0x1a9e2c086a184ba)) (q (w 0x10c4199839b0fce 0x24cc36388510866 0x1c6403a88248d5b 0x1af403a86d48d6b) (w 0xe6c35386b48d6f 0x16ac49984310b96 0x29022e5c21d041e 0x172c32488d50b56))) (q (q (w 0x15f40d6863c8b97 0x172c0718267047a 0x87410b86ad0d6e 0x24cc0b1815b041e) (w 0x8cc00742678b56 0x5c412d818a8b97 0x16042bf81ad0b96 0x8e412e80e301a2)) (q (w 0x1a9e49989370476 0x251c3508a4d0a61 0xf3c2d8863f1052 0x1fb41a980ef00ea) (w 0x874133882d0e3e 0x56c43b86a7041e 0x1c0a03ac4231266 0x4dc09a801b00d2))))))) (q (q (q (q (q (q (w 0xd4c475864310ca 0x20ac3f5861f01de 0x1f0c40687690e3a 0xca419783a1073a) (w 0x5ca034c4330862 0x1b4000825d125a 0x2144034426780ce 0x3bc34d4069843a)) (q (w 0x1b1c36a83a10653 0x1a41cec6d70d7a 0x108c10e831d10ee 0x21dc19487ec80d3) (w 0xe84211882d0e3e 0xc7410e8069105e 0x1fac07789f480d3 0x5da194c3a10e3a))) (q (q (w 0xda40b889ad0682 0xe721a0c2390a7e 0x16341a081d504ce 0x4e409a80e704b6) (w 0x194c324886511aa 0x2ec12e83290862 0x1a418e88770476 0xca607789b283ab)) (q (w 0x1c7c41787ed0742 0x344211887703aa 0xc74034823b0176 0x24dc0b1815b00ea) (w 0x1d6199836c80d3 0x1a60a880690085 0x97449983b50691 0xfc4167862283ab)))) (q (q (q (w 0x1c4c404876d059f 0xd2413b86610d9a 0x87410b81d5076a 0x1a2412c41d584ba) (w 0x62c0b8c171038a 0x75411c819304b6 0x144022886b04ba 0x56c49b806909fa)) (q (w 0xfa2034c15102c6 0x108c3ee418b90e6 0x1fc4133818b03ab 0xdfc1a4418b842e) (w 0x62c2d487f704ba 0x62e3fe87af0fe2 0xfa41a9828f0bbd 0x1fec2a281d5051f))) (q (q (w 0x83c3f882670316 0x8743fc87fd042e 0x9741da81728317 0x85c0c584fd0ef2) (w 0x172a0b9c7310fe2 0x62e2c0857f035a 0x99c12c85d711cd 0x34412d87f10d16)) (q (w 0x1de2133c9370476 0xf2c0c9826709fa 0x62c18e87fb04b6 0x97407180d10eae) (w 0x24dc0b9823b0472 0x1fc438886c90e62 0x56c0b1815100d2 0x5ce21187ea80d3))))) (q (q (q (q (w 0x13720c5c4310742 0x17bc2bf4267870e 0xe1e2d487f68683 0x15f41c182c70781) (w 0xf8c47143838afe 0xed61f187b6873b 0x187a0e0c1c10c59 0x139416c443381d2)) (q (w 0x1274145844914fe 0x168c2ac86370e46 0xb6649983b70846 0x172e320838d079d) (w 0x18d22ebc8cd0039 0xd641b782e900e2 0x21941e783d107d2 0x16844e088f9056e))) (q (q (w 0x3bc1f289e506da 0x200c3dc875f06b3 0x8e2316c81f0e2e 0x172c4fa4635835a) (w 0xca22e5c9c110e2 0xf241ca432987ca 0x21c44e089f5141a 0x12be40584ae8793)) (q (w 0xa7414f840b1191 0x20a41f187e6853b 0x1b641f186c6853f 0x18fe4be87408817) (w 0x198638c80ef0fcd 0xfbe1f783eb0c3d 0x172a344c86507d1 0xe8417b468b8202)))) (q (q (q (w 0x109c211873f0e82 0x83c43d89d28d37 0x138a35ac5090d5b 0x65c02d46b7841e) (w 0x117422c85708d83 0xa2c142847a88b3 0x23e417483d0850b 0xf861f089e506da)) (q (w 0x1f5a22ec3490d61 0x1d343e4870d06b2 0x1ac223dc7a50f9a 0x24cc1df84a50bd6) (w 0x2a4c2c0857f0c4e 0x16a1dfc93314fe 0x16044708627835a 0xd960ba83648d9b))) (q (q (w 0x1a2a370c3e50d15 0x1ba63f5882f07c6 0xda2379c9611041 0x4ea381c23b019a) (w 0x21c446b84e314b2 0x92418381f48277 0x1d0e26e857e860f 0x1d2621184270e5d)) (q (w 0x18823afc18d0551 0x1d8600780090026 0x186a270c4e10a39 0x147600780090026) (w 0x186e41183e30fc9 0x168c26481db0005 0xe5403b83968993 0x4c60db813080ef)))))) (q (q (q (q (q (w 0xedc53f896309c1 0x5d2270c4950b02 0x1a24321476b843e 0x1ce42a986d08c87) (w 0x9ac0bb46898f36 0x227c1f4477184de 0x2c439d477387ca 0x16c42d588288163)) (q (w 0x1e740db881c8ef7 0x6dc18b85a08f73 0x194c0db89788f77 0x229c0db83068f8b) (w 0xc1e2f185f90bbe 0x1e722abc1b70aad 0x14402245cd8b9a 0x168c3d3837e9007))) (q (q (w 0x1b0c07686bc8f4f 0x1e3a402c61d0412 0x1a243f245ff8bfe 0x2106222869c8d13) (w 0x1b43b948438e2a 0x1f243ea87738666 0x1a4362870d0e5a 0x21163bd85a302c6)) (q (w 0x109c3a483e50e01 0xe6c16c82a290b3 0x9ca42fc4231486 0x218e2d1815b00d2) (w 0x1cfc42c83a11381 0x56c0858423005e 0x9ac1be4869884e 0x56c14e886d84de)))) (q (q (q (w 0x1afa43dc42310eb 0x172a443c73b00ea 0x1dca236c68b08da 0x1f5436284fd0b62) (w 0x1dd4386872d0f92 0xf942a986bc8b97 0x21c423688d71102 0x1a34076813a8ee7)) (q (w 0x21a43b987910e1e 0x109c211802f02b6 0x6b4553486984c2 0x2084453888d0496) (w 0x1b42a983070bbe 0x1fac36b87a101de 0x224e2d789010e3a 0x1e3c2ff806d0275))) (q (q (w 0x224c434872d0d8a 0xbc085800104c2 0x58c0ad84270846 0x216403a402f90f6) (w 0x109c0ad873b0d7e 0x2126424831e90d3 0x1b1c346889390fe 0xe6c3b987910fce)) (q (w 0x226627e81810d9a 0x226244dc0e30479 0x22660b1815b04c2 0x1b1c34683a11125) (w 0x1dcc3c887e70fd6 0x98421384fd0846 0x58c21188691132 0x21ec21384fd02b6))))) (q (q (q (q (w 0x9243ce4773805e 0x223c13081b3041e 0xd4c41288e105b2 0x229c47c83cf069a) (w 0x198403683e90bbe 0x1cec3f386d30e32 0x1dcc2d8890310de 0x21ec0b1842309fa)) (q (w 0xb66017842702b6 0x109c16c8a390001 0x108c0b1802f0b96 0x1e4a017c15b084e) (w 0x1b2403682610276 0x56c211822f02c6 0x1de4213873109fa 0x18d4446413b805e))) (q (q (w 0xc1c12587f5041e 0x177c45382610f26 0xe6c13086cc85b3 0xe43f9819100ee) (w 0x2ec066817510be 0x6340d9823d0472 0xefc0f981f105ce 0xb643fb89031062)) (q (w 0x17842f188cb0bf2 0x58c364806d07d2 0x21d40c0817f133a 0x8bc38884fd0276) (w 0x1de439887cb0fba 0xbc3f787550f5e 0xbe213842302b6 0xbac24a86b70d61)))) (q (q (q (w 0x1a201cc7010872 0x13f434d40778b46 0xe409dc4270e5a 0x1d2439680770e4e) (w 0x109c0ad802f0e82 0x13f40b188868073 0xe421384230c7e 0x14242a94039805e)) (q (w 0x11b43ed86c50f1e 0xb66213816309fa 0x1fb43468509063d 0x13f421182d90f22) (w 0x1a9a16cc42702c6 0x24cc16c825d0692 0x19742ef42d982b6 0x11ec01d8553041e))) (q (q (w 0x1e943e686c50f1e 0x11b438687db0e9a 0x1a34424818a85cf 0x13f417387910f92) (w 0x11ec10e804a8317 0x1c3407781370bbe 0xb9e3e4806d0fb6 0xb640c580770d8a)) (q (w 0x56c43b803902c6 0x108c017842709fa 0x1ea435a803a8073 0x1c3c3f687df0ea2) (w 0x1b449842d98f22 0x604431872c85d7 0x21121dfc42702fe 0x13f443182730f4e)))))))) (q (q (q (q (q (q (w 0x11ee0c1817f0302 0x172e0bf818110c5 0x172c36282e70315 0x56c43b83bf08f6) (w 0xbc211803902c6 0x1ac201cc42709fa 0x229c41184e1118e 0xfa43d185df060e)) (q (w 0x11ec38f807701de 0x58c36c806d02b6 0x1f1c3a087ed0fb6 0x16ac18e877b0bda) (w 0x108c27e80390b5e 0x201cc02f084e 0x83c342418b9006 0x23e446a86b90a52))) (q (q (w 0x1e4a173c9e5114e 0x1f2c2d182e700d2 0x56c388822f10ee 0x1cc421187dd0ffa) (w 0xbc0c5803909fa 0x24f43fa4069884e 0x1dc1e58793060e 0x21dc1e882cd0b46)) (q (w 0xd341a987f91496 0x4dc2ef88f911d6 0x58c364806d045e 0x13f43fe815b0e22) (w 0xdfa03bc7dd0e62 0x16a43fb807702fe 0x1f2c3fe8069063a 0x62c01c87f10f5e)))) (q (q (q (w 0x168c2118427005e 0x1bb44e886e4805f 0xe8c06183c88073 0x1de17586c480d3) (w 0x4c00780090ea5 0xc1e199885285cf 0x65c24e863700b5 0x1fac194871c877f)) (q (w 0xf4607689f48793 0xe4034870f0f22 0x1bb41f2846c8073 0x11ee01c80c30db6) (w 0x138638689ef0f91 0x984214856108f6 0x79401780388b97 0x1bb201cc4230852))) (q (q (w 0x11e406186db0dc2 0x10a40f2802f0072 0xe6c270842309fa 0x984135886d0d9a) (w 0x108c13885cb053a 0x10a40f2802f09fa 0x13861d189c08073 0xe439686dd10b2)) (q (w 0x9c427e81e5005e 0x202428e40398852 0xb9e3f082e68a3b 0x24a17dc2fb03e5) (w 0xe2049c8650ba2 0x154c3624039884e 0x4e403686c28b97 0x1c342a9803c8ba3))))) (q (q (q (q (w 0x1bac3ed874d0f4a 0x794017813b0f1e 0x21941e2842910ee 0x10a443b84310ca6) (w 0x10a42b045e3878a 0x18fe1f8871c8c6b 0x214421883e30fb5 0x154c4dc86ba8cbb)) (q (w 0x1b409c45538202 0x154c23c85d08cc3 0x197409d88730aa7 0x158421481e5005e) (w 0x174621481e5005e 0x172e3c785cb0e59 0x1d0436e83a305ed 0x1ac217bc5cb0aa6))) (q (q (w 0x11365238219089a 0x1bb43e4868d13d1 0x20a41f887188aa7 0xb6643b82d88b97) (w 0x197623683a30db9 0x108c205887f053d 0xe8c3ed429f8862 0x18fc41746858dfe)) (q (w 0x198606186608c7f 0x4dc4dc806d0d75 0x1b142a6872c8d37 0x1d2421482d88a9b) (w 0x2a8c2bf42d98846 0x1a9e211842910ee 0x1a9c35ac5611381 0xbc134823310ee)))) (q (q (q (w 0x1a9e211842903ca 0x17fc4c380db0249 0x1974375878f0e1a 0x36e21481e5005e) (w 0x176c06d85630db9 0x14242a1858d0d56 0x10c41cd86850afe 0x36e21481e5005e)) (q (w 0x1c32092c35b0a41 0x1d343d2878f007a 0xbc23686eb0fb6 0x8a232ec42903ca) (w 0xd5435c85f706e6 0x1c9c380858d0a52 0x235432e87410dba 0x19242ed85c50c76))) (q (q (w 0x22c06d86530c8e 0x9b443b82d902d2 0xbc2b7893306fa 0x1a9c211842903ca) (w 0x9b443b89c081b7 0x2742114c42905ce 0x133415d86750186 0x11b42f142d984da)) (q (w 0x158411482d910ee 0x108c35380db0276 0x36e21481e5005e 0xfc41d781131015) (w 0x119438985ed13c2 0xdf43b682bb02ee 0x36c12d825f04ba 0x36e21481e5005e)))))) (q (q (q (w 0x10d414f83250d21 0x212c14f41138b46 0x1f241bf83a30186 0x1d2434687ab0dda) (w 0x10a40f2802f0b46 0x8a6211818302fe 0x44c34283e30a11 0x8a417b85dd0c8e)) (q (w 0x108c21481e5005e 0x79401785528227 0x44c09d85d10852 0x36c12f815f0846) (w 0xa244dd81ca81b7 0x168c1bf84a10516 0x44e0c1817f0302 0xbc37684e10f91))) (q (q (w 0x4ee214887703ca 0x1a142bf85430769 0x26a438f42298736 0x270214fc6ff0fb6) (w 0x108c43b813b0452 0x10a406d81e5005e 0x108c43b86b48277 0x79401780db0276)) (w 0x106c41040db8852 0x9dc6d7104e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,71939794188743396533059756),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053941280395296874),(14,12618090910408166268950),(15,10603716638),(16,309521584070648513799190470694),(19,1171591),(20,1071978771065159815),(23,1008928923755683934),(24,2596457948433337603579868051013649),(25,7822338328240803946633),(26,1049431081818857606),(28,9335056874389191245871),(29,2535548817783202240660741470543901),(30,3936255772883612713417317975465829321886867472),(31,516155),(33,12550651934),(34,1135039062526509102),(35,1026923530921771174),(37,8458366497383761163935109322858522),(38,711652314142826630),(39,4929066279031579845472555744346138),(40,16174530623),(42,1835103),(43,1135039059170943022),(44,136905574195431),(45,133053390684326),(46,12550750355),(47,1139547611231781084),(50,9003020029747459407968),(52,316941969976580766388065656857),(57,284755831186615783449415794710),(58,38689795628729639025229841),(59,356565420408792416817902772246),(61,977367990692626566),(64,1121530463741403303),(65,1135009372759728284),(66,130853629059210),(68,128108608602279),(70,309519165923789314619617968145),(71,4612208489316382924829),(73,71946372038738822674740844661039046670),(74,166139306600632962362445406180170251921519744001482774),(76,37782510941179011878084630),(77,20771479616320842147974504603294384145),(78,2268352339660451890939053325606752926706107787283620184089),(79,1378133375638200343),(81,777460802746692388027088846888),(83,116560246309013),(88,8855148803289835233310),(89,134704335896755),(90,139099496497182),(91,15503999111),(92,86871954931736),(99,12618090910408166268998),(100,11678228543),(101,16308985991),(109,623989183244022815502792900655),(111,9335169527061703000269),(112,1843375),(116,123615100178952994481725446),(117,4612231017210527318078),(121,1026923530921771158),(124,123615100291544634567647238),(126,1026923530921762951),(129,1825580289944514897476308764278790),(130,316950433158366406686995611736),(131,284753715345052500267926495246),(132,4503239691824393495605553306681482),(133,16980582641),(137,9298280541962947223721),(139,837756402579759239),(140,1925342),(141,106391117392786004835549214),(142,1026944424327389378),(143,16443154598),(144,74055635675429094902907022),(145,1010195646379969729036085166146),(146,8892402629992294613144),(147,9298248970029465772060),(149,38690238436167346920636466),(152,777458686794480180998057615391),(157,5030631863651944920435835599028312),(159,127005338452110),(165,4612172460519363960861),(167,6937173411010628383534143615713295),(169,1094503917570736158),(172,316946806048821131826755403793),(174,133605831123122),(181,196819561537571),(182,130857387442351),(183,136904768397462),(184,589318098501976340886476439686),(185,136354408104026),(186,873796743799586950),(187,124806650757288),(188,14905419600110310195234),(189,873791246241448070),(190,1035927432044331142),(197,9298167915134260592686),(204,11585230852322524217370),(205,130856850415751),(207,131402243588126),(208,711635268088307742),(209,130853629149353),(210,116009685147786),(212,232760536037143350028437635098),(213,124826055505240290765250582),(220,102816015515694),(222,1071952930192605323),(223,2535600816706752625042970685202479),(224,1085496717980688557),(225,114362766901390),(228,16308936854),(229,1135044011537268916),(230,1089973376485867666),(231,1053944579064430763),(232,9298280542513910939817),(233,1053944578930204810),(234,123160268374106),(235,40213812381365274687422437673395175558),(236,13651113095329869389874),(238,138555177189608),(243,8620303888645783627377463232553007),(245,9298280542513239851177),(253,130853629116555),(256,76171182144862937689718954),(265,1378133375302656018),(266,1378164161628233746),(272,1094477525197996179),(273,1089973376486105234),(279,8265123215508995563547),(295,9150675058121249792105),(305,133055471313042),(307,1135041811104358579),(314,39549157744366023161490262293113553030),(315,1116991675178483832),(317,1058448728716075162),(318,30226318708690562383929350),(319,76170812975762943304261788),(320,282280555275775397087943393298),(321,4722789855323438268442),(322,130857454854339),(326,1892577),(327,2353044267738901815593413902573582),(332,136904567423128),(334,1139536614840287388),(335,708177870553942005196874301471),(337,103372086810108639601950742),(339,8781708651456915161227),(340,38689094494803559316799526),(341,2535600816102142132265419658395682),(342,8560000872274643836958),(343,12987052816778924646425),(345,122055992098840),(346,133605831155925),(348,34156139337734042256015377),(349,810742502202212376),(351,74962256325246109491724454),(352,1040456870798917782),(354,16711819465),(359,309521584070648508298947698705),(360,16712007861),(361,1486237360156401674),(362,1116979575516766238),(365,1090000317541212365),(366,1892574),(369,316950433269082905974458343466),(370,1053962173263995018),(371,981883686357368922),(373,38689094494803008487079953),(377,626472923923402159353352618178),(378,38690238436157450376413272),(380,37783396492990289191567389),(381,747802225392739267450788634638),(382,1135040155125456982),(384,68916963058805820916039834),(385,16175136976),(386,9298249016216605442267),(387,38689795628729638756794385),(388,1067447680156934282),(390,72543814295618803889012880),(393,9298276032309361516649),(395,1950091077466054698),(396,71939572769237477339783302),(397,102266259095598),(398,138555109933185),(399,708167594684214037983493611534),(400,102815814172822),(401,73148498426724169733521542),(404,2596388618048149642754633488375830),(410,319417849944453044246726025241),(411,76171477310752275358351477),(412,1026937277300359313),(414,287236849716500806075570077743),(415,2596457949340327102683570799861789),(416,136905439813848),(418,16175128798),(419,1013430877135913114),(420,1026923531391565992),(421,38689094629935189986885658),(423,12550758566),(426,104575551798932480008347677),(428,1427404239212061086554714628394816128761978909),(429,1085482419765870744),(430,37783101309053561691562010),(431,136901278662824),(434,106662426919046),(436,1094498968896159890),(437,133055135768722),(438,4722803383716721328190),(440,936844939492425864),(442,130857387286694),(443,999920078253801619),(445,1013430877135978650),(446,125356406571176),(447,623997044324505294811948220585),(449,1121530462668038296),(450,3984978645767281827866),(451,1080987064529297504),(453,15503581350),(457,75263934283211826116313222),(460,4192714342501109059612010883309064809450373186),(462,2596457949037431564993260029665302),(463,1071982068190535848),(469,119861331779735),(473,8633778846316015902747),(476,8412526040113757872262),(477,1085498364630786218),(478,136905574064281),(479,9335174024610325102761),(481,233105055793214),(483,131407277523112),(484,337596332612828941804275562976774621224982),(485,1008905284121591904),(486,4464548966684519170110),(488,38689094494809605556903958),(496,38689205319406831163392026),(500,10551947471814895312910),(502,1135044011537342633),(503,123314123386407213708361757),(507,133056008249549),(511,9335079443522806939842),(512,1139544312227045589),(513,9150422813659485626426),(514,623996742166819326661630435495),(515,309519165923789295375412863002),(516,1974367),(517,9298140877039728304144),(518,5111781311226268844893320796012712),(522,14020102025498824941675),(523,139103053267039),(527,16979918934),(535,16175055023),(537,16617053857906804222867422093791944710),(539,2454431560583041301546289728946210),(540,711654509138894875),(541,2535600816705940878192147867844633),(547,623997044361407791259610415304),(548,15705358563),(549,1697927436652413036),(550,9187573052621572128936),(551,35063091988392191936053318),(552,16242229475),(553,16242262243),(555,136905372426419),(556,1693423836756484184),(557,9187451394953929654320),(558,8486529197437449765032),(563,92369581219870),(566,30907715274839433682184922111112888351),(570,16040878255),(572,837756402310529047),(573,36225235799608472908314981974929817631),(575,1089998668676251814),(576,10588710347877613125646),(580,15503605935),(581,1482902),(582,8966171564951662182538),(584,2535581007247054731934273276076046),(585,32342123247851515010080785),(587,1035926881885814886),(588,549711573695407633816995610763),(595,1080992019110232232),(596,86867861291024),(597,711652314142883983),(598,1302623),(599,1089970077414260850),(600,873796744135131270),(607,70727990267133884027461647),(608,1135002774213197887),(610,1909594969065898043),(611,15503581334),(612,8707921672963121168558),(613,1135041812513841332),(614,11275575382),(621,309521584070549423609587408922),(622,1135041810500378803),(625,576512433309761562),(627,37783396497493886738079769),(628,123155503849561),(629,37783396492987540211163186),(630,9298249016208954138736),(631,1080994218401956012),(632,1135037413930401964),(633,1135039063399170220),(638,10603716655),(644,86749614612427828932362332),(648,9150566931049000927325),(650,5050884559977448767572166194061506),(652,32341053336695239856046094),(654,1080962878159519856),(660,517286693199637728055689100903967705489437),(667,8080547694432385982598),(671,138555110088899),(677,123160201347168),(678,708149460354197973971184771098),(682,127558382452825),(683,32341053336696339367772174),(686,1117015863091470423),(687,12765561280205473407007),(688,136354475475033),(689,711622073411420185),(692,1135041812513849524),(693,9298276039463032750258),(694,8043428987816261165072),(698,1785951),(701,76170591776981236353024093),(705,126458401448070),(707,9298276038908713017374),(712,9297942706013082640430),(719,711616023278788623),(720,237503102304318),(729,2028448957264014187361744988487686),(730,16309305491),(731,14647012050793696149510),(732,1121530463741853863),(733,14942159955973048975366),(734,15089733908562725388294),(735,2535581007851665260734022372622370),(736,3481969),(737,309519770608105091763198713898),(738,3547451),(739,252561531298705554139634548742),(740,232751467470038633439092195342),(741,9298239962829606887517),(742,8855274904080005603375),(745,5571493222693795520526),(746,120410617757850),(747,10588949062300115591190),(748,63145672633752686882221461071406260271),(749,3547421),(750,3383583),(754,4722789855321559089166),(755,14942313105852063088706),(756,14499591230488700059682),(757,1026919683100868776),(758,1876088),(759,16443654365),(760,8412728729038447321282),(761,16616688715103144019930474951534026758),(764,3481903),(766,3547439),(767,837755298369495067),(769,3350835),(771,10536796176),(772,8892402629996992692418),(773,1418697662014439474),(776,67704458093391702225297425),(777,711649014735487006),(778,1035908187906162790),(779,1089951383434608754),(780,13651113095330943262770),(781,9298212975316300472413),(782,8855274911783164182555),(783,15052993570294320398402),(784,702641815480746012),(785,12987016787981905682449),(786,9187564044322335940742),(787,1089999215412019369),(790,329432214262717984281660011362979900940319),(791,4722789855323438333994),(792,4722848419710780194863),(793,5132066196407620016681475903127746),(794,136349643186265),(795,139104933011688),(797,3383643),(798,125356876390568),(799,9298275991627162722397),(800,3514715),(801,12802450248807460610062),(802,1116972981198831736),(805,122406174417886809864421391),(807,102261024309272),(808,16645005533),(810,1414189110826229786),(811,3383655),(812,139104396075216),(813,70726883237324324298178607),(815,11585037197538547351599),(816,708130115438011178870867435537),(817,3383659),(818,1925215),(820,3481963),(821,623997044361407791260415451303),(822,3394610777814538117142),(824,37783101309060161110409278),(825,1071979319881228454),(826,837768498281513018),(827,316947410622438425180424880170),(828,1013396787711590534),(830,1089973376486072489),(831,599230082477696399194557923467),(832,747802225392739266900697276430),(833,2535541389237194631481143540834321),(834,1134990677303369817),(836,47524647472956074956047890093449920559),(837,2596388618048186549767325765558303),(841,9298239945236414078993),(842,1080992019110232231),(844,138553431392346),(845,5801145523941118382712246482755610),(846,13355929156955920621615),(848,9187564044325959983283),(849,36574286196931022201487422),(854,10551960980965852176413),(855,9187577552375861838018),(856,126455783997608),(857,810742502202261534),(859,806214708352213018),(860,11584965139944509423645),(864,1089998115900391593),(870,9335174016363987894441),(884,343045836346057546080616512256338788048927),(889,9150639005139001606187),(897,1094498968896159897),(901,309521584070648513799190675530),(913,1099011914909565140),(929,9298280528218313679027),(930,1728659),(932,14966013982),(933,37783396492988639521259576),(935,98967590600790),(939,1008886590141939808),(942,1288079525166702606),(943,50477375758766090744094762),(944,8412526040113757782044),(946,190773858123838),(947,8633918497494601515146),(949,1094481374092542086),(950,1135006073687965820),(952,16980402344),(957,138554572284001),(971,284755528844466903999616098330),(987,4722929496601049923646),(988,8855491099955487432747),(989,38689574254272361227747375),(992,15503450247),(994,13023883235287892377647),(999,15369224287),(1026,4868238866329340970683740094455835),(1048,8264925050529462878257),(1049,196819561537603),(1050,1026942225639678146),(1051,1071978770662498446),(1052,91276186993368266130579473),(1053,9150621011627119288416),(1054,3449209),(1055,3088753),(1056,109412029912708484048576559),(1057,7342801776092326170950437161000988),(1059,13872496542763753201752),(1062,227057741840446),(1063,38690090862203211029659704),(1064,194072393007166),(1065,4722803383716452892734),(1066,2596457950851484377201857268244509),(1067,8855473062466563088465),(1069,316941063171404971190765568031),(1070,129207382008018),(1072,139102919434394),(1074,3547423),(1075,16308986006),(1077,11745304711),(1079,8855419025868775497821),(1080,235304079048766),(1081,157788509290558),(1083,1135030266030686301),(1084,15503966383),(1086,130857723322563),(1087,12987016787982040104977),(1088,8264979100320718872634),(1089,114852565094406983399596124),(1090,1080956830509564006),(1092,1925339),(1093,11179150281119902154766),(1094,139104396075240),(1096,10537107514),(1098,1711436585998639196),(1099,80273610948694),(1101,14563983513),(1102,3514721),(1104,14631026783),(1105,1711436585461702748),(1106,131407076417707),(1107,3416379),(1108,2580767),(1110,1134987379708313724),(1111,230906032537662),(1112,999920078253826202),(1115,8264857497636577525856),(1116,12550791307),(1117,8929278042715825545322),(1119,9298248963432396005392),(1120,16175194339),(1121,138549069316191),(1122,122060556427459),(1124,16980418780),(1125,3449175),(1127,8154037394664548139070),(1128,3383639),(1130,3416445),(1131,3514655),(1132,1121529912374952103),(1134,3209999204295301636121),(1135,999920078253408395),(1136,139104933011672),(1137,2596433184796368979650289248952342),(1140,1071985916481233062),(1141,12765709898993713274909),(1143,1818799),(1144,1139547611231699122),(1145,1094504467595583658),(1146,1949921),(1148,3416411),(1150,8633787863964255625246),(1151,37783212016548400826384464),(1152,1117015863494451230),(1153,136355549806721),(1154,95668115595310),(1156,1482918),(1157,130853628993671),(1158,102266259619903),(1159,120960977617035),(1160,13087522911),(1164,136350046027871),(1165,783706608773414958),(1166,8929278060856559296542),(1167,8634085096041432768608),(1170,28411527860064937010446350),(1171,1035923583082487942),(1173,74962293218737005958824104),(1174,130853629141134),(1175,8486340030308973068315),(1176,4722789855321559056398),(1177,2040037),(1178,12550586515),(1179,12550611091),(1180,132507124834505),(1181,623997044361407791260415459495),(1182,130857655943341),(1184,1080987070167130256),(1185,8781650092565789499531),(1187,3449203),(1188,3383667),(1189,15200693644016407478328),(1190,1711436585663078508),(1192,9298275992726473170974),(1193,3416435),(1195,111225898316026438285582384),(1197,122060489121946),(1198,9298167940976341516444),(1199,138550948733084),(1202,3121467),(1203,8781708647058667782286),(1205,111225898279992692725637137),(1207,123705662193694),(1208,61484137663793644405439341881795108962),(1209,130853629173902),(1210,3416427),(1211,134706416476306),(1215,97867877499015),(1217,316947410253449497213042909213),(1218,1228851),(1219,1288079525166702614),(1220,13208386729564038815782),(1221,3449191),(1222,8412728729038447247554),(1224,999913480042897543),(1225,9187505493132019597506),(1232,133603213525146),(1233,810743601982406702),(1235,599232499111751435999570624679),(1236,86441553801714655652192281),(1237,8966135555399117086874),(1239,16175186149),(1243,806231205188165770),(1244,10551929457416385806361),(1245,133605831098555),(1248,4722803383716721393726),(1249,1458311),(1250,26296424238618794373890073),(1251,38689205310399632647012378),(1252,139104597278893),(1255,38690238422652149052440638),(1256,38689094625415645897154582),(1257,10551960980964509982742),(1258,11745443982),(1261,16308756627),(1264,134156727894203),(1266,228707009282110),(1267,38690238350587407786033181),(1268,38689094607401245508575246),(1273,1085498367583994025),(1274,4722789855321559089174),(1278,38690238436163497690366014),(1281,6937133796325314169927653866561558),(1285,1855553423610380396),(1286,3514711),(1287,38689094607401245508583449),(1288,38689094494809606832078874),(1290,136905506881749),(1291,1013431976714764369),(1294,13023824688490857316366),(1295,1974494),(1297,1925345),(1298,1121527164602957993),(1301,16175161566),(1303,783713756471443502),(1305,13208413754460270772294),(1306,136905573966035),(1308,139099899150399),(1311,15772475614),(1313,136904701575337),(1314,134156727763125),(1315,136905506963637),(1321,139104530219189),(1324,417815),(1327,1058467972988493978),(1328,9335169527061367455955),(1330,1666414333284737106),(1331,134156727763131),(1332,106390195055573523063570461),(1340,16308986022),(1342,136905372786904),(1343,9187505488733100589209),(1345,9298280542512233480372),(1348,38689906390261073732845630),(1349,138554908754132),(1350,1013427025824710702),(1355,1094501165839007912),(1359,8929224051753676865741),(1360,5132066197011861538537759328190617),(1363,1359923),(1369,8191345281055679996051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1247297 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72a114c1430475 0x109c06d42d988e2 0x50c12e82c081b7 0x8ec10e893a85ef) (w 0x44c0a182f7047a 0x16a089c1830302 0x109c27e42f79212 0xbf42c640db81b6)) (q (w 0x36a1b9c7db0fb2 0x28fc39c40398072 0xed62f685ea81b7 0x22bc4fa88cb1405) (w 0x53a238c0c30837 0x53e45789311196 0x20f44fe850b0ae1 0xc940a744e1915e))) (q (q (w 0x233c238414f90a6 0x1f9c345879c88e3 0x1f9c104808c8aa7 0x16141f1840b0c36) (w 0x1dc42f588f0811b 0x17462ac89c904d6 0x18dc47082c7078d 0xad425283c0878f)) (q (w 0x11242f1c63711c2 0x26ec261848c8bef 0x343a280a90442 0x32c2d2823b01ae) (w 0x1dc415a4221843a 0x18dc47082c70782 0x13f41d184708987 0xde41cc44718072)))) (q (q (q (w 0x1a8c19682f1107a 0xf344e088af090e 0x1b6403681068733 0x137c001461b8fda) (w 0xd14137845109ea 0x13e40af808c89bf 0x27040a787ed10ee 0x10a4238811900d2)) (q (w 0x30c1d184fd0072 0x197601c8a1e89eb 0x20a43f3839d1049 0x13d613084f4873b) (w 0x1a360c086c108a1 0x15040ca836701ad 0x4221b3c2390476 0x57c3634109921e))) (q (q (w 0x1f9c429833308f6 0x1694034847109f2 0xe8c06c84fd0072 0x9b4386447189ea) (w 0x1e943e6878f0076 0x11ee3a787db0e9a 0x13d611c84770a81 0x83c01d84cd0e19)) (q (w 0x1e943a681e50d62 0x82424846918f9a 0x181c248c06d0666 0xd9c107803b0e1a) (w 0xb743e984490d22 0x1f343c787d51112 0x13f43ed874d0f4a 0x11c406c8039143e))))) (q (q (q (q (w 0x1a460af895e8c0f 0x2941d383ad0501 0x191c09883cf0862 0x177417488a711f2) (w 0x261c33680990bbe 0x11ea04cc10107c6 0x2ec11d820f0432 0x1e3c08c87d30132)) (q (w 0xe43e487db0f9a 0x23434940a58a4e 0x23621a84310816 0x4c63d181010fd9) (w 0x181c23884fd0149 0x1e3c04c87d2814b 0x2663e487db0f9a 0x1a22140c03905b9))) (q (q (w 0x40436142e989fa 0x4e409a806d0d8e 0x13f405d8098879f 0x464303852708e2) (w 0x155434140998072 0x1f243ed878f0d8a 0x26411e81ad0852 0x181c23880d90d22)) (q (w 0x101411c4099814a 0x88404c40a58302 0x26606c803903ca 0x1ac2202c039147d) (w 0xd72303c1e50502 0x1da336c3f101da 0x1e3c01d870d02be 0x1f6c3a687a50f9a)))) (q (q (q (w 0x11c4303820f09fa 0xe41a246078176 0x5be0b781ca8d07 0x1894003822d0445) (w 0x224335462583ca 0x8ec11e816f0c4a 0x1c72044c0391266 0x1da4406882f0076)) (q (w 0x1f9a312c7a10f86 0xccc036879d0eba 0x214421884350816 0xbf4351440b90e6) (w 0x1f642b087d50fa2 0x13f421484050d13 0x11c404c86070112 0x1c32202c65d01b2))) (q (q (w 0x270436283f102be 0x1f4c2b087d50922 0x1a4e21487db0f1e 0x49e09388470e29) (w 0x1a9e3d181b71045 0x22432e84050d25 0x11c406c84fd0c0e 0x170c41340898132)) (q (w 0x20ac40c88210de6 0x1b02202c7a1105e 0x134c42045c38302 0x1b4c36a86d90d86) (w 0x1ee40fa46078da2 0x25d4303806d10fe 0x279442b889d0bfa 0x10141e688710b42)))))) (q (q (q (q (q (w 0x1a4449d840b1112 0x170c32e818309fa 0x60402d818d03ca 0x1552202c0890132) (w 0x10140c0805b035a 0x26406c84290112 0x24cc12e845c8113 0x97410b874e880b)) (q (w 0x22434184710d62 0x11cc0e5440b83ca 0x2a0a22ec5a504b6 0x72c2538297058e) (w 0x2002239c6b1042e 0x9dc1a48337108e 0x211a2aac2170a3a 0x1b5c42b86d3117e))) (q (q (w 0x15540c3863c8c0f 0x213434784730d62 0x13f4205828103ca 0x4122aac0890132) (w 0x20b440f871b07e2 0xbfc1708062820b 0xf7c43b809707b2 0x214c4e08067064a)) (q (w 0x95405d81691262 0x6bc11e823904be 0xe421481cb1276 0x60c0bf818109fa) (w 0x25a17fc65d0502 0xb5c0bd80630046 0xf5c1ec874505c2 0x181c12f8877118a)))) (q (q (q (w 0x24c4073806700da 0x5fc21480bb13ea 0x27041ef8853064a 0x8e01c884d0d1e) (w 0x97c12a88df10ed 0x8ec0ca821b112e 0x27041ef8023047a 0xe4214828105fe)) (q (w 0x155432e847109fa 0xbfe06c80990112 0x16f22aac0d90c69 0x4e407d80ff00e2) (w 0xc9c432861f026a 0xf8c2c488ff0d56 0x1f4c3e487d509a6 0x1f6c3a687a50f9a))) (q (q (w 0xa04239856081f7 0x36421481e50816 0x3fe17f80890132 0xbfc04c83ed0aa9) (w 0x290c2b0440b81fe 0x3ea2aac39b0852 0xe0405d83d70232 0x8f411c85ef04aa)) (q (w 0x24ec24285430ad2 0xe6c01c85810afe 0x15542b081830302 0xe9c1d680ff0816) (w 0x10a404c808905fe 0x22623880d909fa 0x252a04cc65b0f1d 0x9ac11140fb909a))))) (q (q (q (q (w 0x18dc24e84c281ff 0xd9c107809885ff 0x1f2204cc449083e 0x13f43c7809913a2) (w 0xe9e43983ce8703 0x156447083ab0a75 0x1c5419487e2875b 0xe408c83808817)) (q (w 0x22423880d90176 0x6dc42d43818502 0x4643c787d30f92 0x15562ac85b8883f) (w 0x83c08c8099083d 0x11c406c84fd0476 0xe0414080890072 0x1ac400382228133))) (q (q (w 0x159c02d81ad124e 0x9f21c0c5810afe 0x11a4386819107d6 0x1b14285815f08d6) (w 0x262c19983270d3a 0x2704222832d12ea 0x1f4c4f288af10a6 0x1f5c3e887d50f1e)) (q (w 0x64601c81190f9a 0x8ec07f87451565 0x3e4074870684fb 0x5ac41983790c3e) (w 0x116419684870d46 0x1c41e4886f0816 0xe9c4fa893102be 0x22bc4c5884d0d1e)))) (q (q (q (w 0x3a642989c105e2 0x158207cc8810f21 0x10a40c8839b0702 0x26414081e501b2) (w 0x1974044847109fa 0x1cda044c08904c2 0xae435f4099947e 0x10c20c8c73b0162)) (q (w 0x1c0410783f10f8a 0x644348815f0d62 0x1d0427e81e509a6 0x22432e873b0e4e) (w 0x46439c41918502 0x158c04480390322 0x138421641918112 0x1aca193c871113a))) (q (q (w 0x17da1bcc6b10432 0x238416384a70232 0xe9e08584290c6e 0x6dc34e850f062d) (w 0x25d408c8739123a 0xe6c42985a113ca 0xa0439b83a70702 0xe40f2810b0e76)) (q (w 0x22439380d909fa 0xd9c39743a78322 0xa0c3188439041e 0xde439c81b704e2) (w 0x7941378a2b1182 0xa0e2d2872709fa 0x1ccc39484fd0731 0x1cec29383af0b0a))))))) (q (q (q (q (q (q (w 0xe406c81910506 0xe9c39f82810e6e 0x189c29243678112 0x134405a81810793) (w 0x137c39c891d0d3a 0x2d639b872703ca 0x5e40da8207062d 0x151c2a482430bce)) (q (w 0x121c351832d01f6 0xc9417880b50e76 0x1ca401c83cd1382 0xebc0c887330e42) (w 0x1cf44f289750b42 0x1cdc27e872706ce 0x2241d3873f0502 0x6461f68404816b))) (q (q (w 0x22604480430169 0x3b40368a1d10fd 0x2d63cd87170da2 0xae4361866d0d79) (w 0x101c35e41b589a6 0x6d410488050d86 0x1b41048518836b 0x1e8c38f86d901da)) (q (w 0x6dc3af41b5836a 0x201c01d8718840f 0x20a43ce87bd0ec6 0x25d410785d88573) (w 0x21344f286310d3e 0x13f42ff854c85e3 0xd9e01d86bc865b 0x12542c080e302dd)))) (q (q (q (w 0x3b403685e4874f 0x6d627e81b4875f 0x19521e6c06d0d01 0x1b5a1f5c5df114e) (w 0x1d6413863f00ea 0x1f9436384910f21 0x21dc23685530fda 0xe408c44078852)) (q (w 0x24cc49d805a8817 0x10b6243896a883f 0x1bc436d86ad0075 0x16a234c6e70dbe) (w 0xfaa236c6b1134e 0x11a636d846901da 0x17f41e6815f0d75 0x11a443885a111ae))) (q (q (w 0x1b9437f86f7036e 0xf36205808909fa 0x11a636186310da1 0x1c52238c15b0799) (w 0x1d6c3da87ff0076 0x422248c7991036 0x156c0598295081e 0x87c2c0857f094e)) (q (w 0xe6c0da80b4843f 0x197415c8407043e 0x13f401c842908f6 0x1ac410782190816) (w 0x6d6140847103ca 0x1d643d8803b0e25 0x17ac33a876d08aa 0x13e4495403b841e))))) (q (q (q (q (w 0x86401d818703c2 0x11c40f286b1036a 0xd9c361403b8502 0x5ac41986cb0db2) (w 0xec15c8487085a 0x2134457866f1316 0x124427e81b50c4a 0x11c40f286b1041e)) (q (w 0x58c238895f0502 0x13b430c403b879a 0x22ea0c3c825103a 0x151420a41b589a6) (w 0x205440d88171026 0x1ac4116846c843f 0xa040f2895f0573 0x2e201dc4710076))) (q (q (w 0x1cea05cc03b0112 0x1c041f88345139e 0xe40a987390172 0x54e01d874109fa) (w 0x213434f88a301b5 0x1d0427e83a70e76 0x36c075873e81b7 0x1cf405c870107e2)) (q (w 0x1b7427e803902a6 0x36e01d87410112 0xab410784a10d61 0x79439689c10c62) (w 0x28ac39c872709fa 0x6844e041538072 0x54e27e81530e7e 0x1cec42686470235)))) (q (q (q (w 0x2e438083f102a6 0x1d0404486dd09fa 0x9c401dc03b01b6 0x27d452c8a108173) (w 0xaca08dc1b701b7 0x8ec1078251036e 0x27d42d080bb0b8a 0x1b6c07684fd0072)) (q (w 0x22437286dd0172 0x23842aa889a82a7 0xa241ff85d08343 0x11bc1db853b0e46) (w 0x15640d0849d0936 0x36a0d0c63711c2 0x1c7407681190de6 0x17b427c81a10f42))) (q (q (w 0x54c05c84fd03ca 0x36e01d80390b4a 0x3a44e083df0835 0xab61d0856f01d3) (w 0x187407687090731 0x58c05a42b3925e 0xacc50887b9036e 0x13f4426868f08b2)) (q (w 0xab405d823b041e 0x2e42c284fd0742 0xec01c852702a6 0x102c140865d01b6) (w 0x1f4c2ff811a855b 0x102c05c84fd055a 0xab610481588237 0x1e643c783a10731)))))) (q (q (q (q (q (w 0x46c3ca878b0f3a 0xec293858509fa 0x36e140865d01b6 0x1e8438e83af0dad) (w 0x1c3a08dc10b02c6 0x1f92159c9d3130e 0x2ec0cc43678c5a 0xc7c15981b7025e)) (q (w 0x1e7c1ac87908333 0x1d1c3ca878b0e0e 0x21c446b83670332 0xe020ccc5a10b8a) (w 0x1c74430895b14fe 0x235c4fa89d301ce 0xe021b3c5ed10e2 0x207441080b50736))) (q (q (w 0x4bc0fa40b583ca 0x58c05a81b704a2 0x8ec11e820f031a 0x17142fe83670176) (w 0x79408d81990b42 0x2a841c040b58072 0x66405a878d0f42 0x13f405c80390bda)) (q (w 0xec0a980db0502 0x1b5a05ac40b03ca 0x58c196411b82c6 0xf7c05d827c825f) (w 0xe41d089c101d2 0x66432e812f0ade 0x235c0a980b90076 0xa0427e840b10e2)))) (q (q (q (w 0x25c205ac0db016a 0x6842d240db888a 0xb541cc40e98216 0x3a439f8a1f0e76) (w 0x161427e80390a4e 0x1ca439a81530076 0x2d414087370e66 0xf9454f872e825f)) (q (w 0xedc53f89c107be 0x1cac39a83810736 0x19bc216873e8333 0x1cdc39d884d0332) (w 0x1afc140812f0cba 0x54c05a870102c6 0xe40f2803b0172 0x228c37b403b89fa))) (q (q (w 0x97c36d83f10232 0x64437c884d0d3e 0x1bfc37e82810442 0x22427e803903ca) (w 0x3c0d240b58076 0x169412e825b09ea 0x65c10e823b0bda 0x172c4e040b994f2)) (q (w 0x1c641ac87e6825f 0x1ef43b18807104a 0x66626989fc82a7 0x29203ac16300e9) (w 0x38c2c081a18232 0x29e454b823b035a 0xa0401c81e5043a 0x1b6213ec03b016a))))) (q (q (q (q (w 0x2134199869f0b1a 0x15ec1eb815306da 0x15fc2a1897704ce 0x8f412a816301c6) (w 0x11cc0c0893b0472 0x7944998191126e 0x56c27e80390852 0x287c03a41538076)) (q (w 0xe413e815302b6 0x1d614080b509fa 0x40a05ac0eb0df5 0x97c01d410386ae) (w 0xfc411080b482a7 0xe40f281530db6 0x22437f803b09fa 0x11dc2b5408980ea))) (q (q (w 0x87453c85a504b6 0x54e1f88712816b 0x79410e81a1152d 0xa0403a856f0072) (w 0x54c44141a18076 0x1db428e80170bd6 0x213434f825d095e 0x1ac410b8a1f0816)) (q (w 0x2240ad84fd03ca 0x1d414081a10076 0xe8403b41538072 0xec27e80bb0046) (w 0x6840a980750ade 0x1b52011c65d0502 0x10b424386d11312 0x83c0c6821f030e)))) (q (q (q (w 0x1974011823b047a 0x254c426869f0cde 0x102c457898b13ca 0x1d414081a109fa) (w 0x7c2011c08902c6 0x1c4c3b040759116 0x181c19985ca8113 0x213434789c110a6)) (q (w 0x1c3430887da82a7 0x54c1d086c50faa 0x17520c3c56f0852 0xea0d0c3d912ba) (w 0xec021802304c2 0xa1c17083648047 0x9f60a680228077 0xb5637c83a30fa9))) (q (q (w 0xd6635e83330e31 0x1e7410483f10061 0x1e8c361879b0e0e 0x279c1ac4031807e) (w 0xc1c414436790a6 0xd9e1b383078db2 0x1c321ccc42b0f6d 0xdb41f886db0746)) (q (w 0x1a142bf85430732 0x9f432e83670736 0x10a42b083668733 0xc413e865d0732) (w 0xc632e827d0816 0x9f636c82ad1051 0xc21b3c8290626 0x8c0a8802302aa)))))))) (q (q (q (q (q (q (q (w 0xb1427885248063 0x128446c83c1052a 0x33c202825d0472 0x2304433856b02ba) (w 0x16941a28a2b04b6 0xd140c84399843a 0x78e0f18308874f 0x27ca017c411005d)) (q (w 0xfc125430989ee 0x93601f824c8497 0x922128c03f04a1 0xfc35c4249807e) (w 0xede2118966875f 0xa9a0cdc5a30335 0x6040f542a789fe 0x5b6282816c83d7))) (q (q (w 0x19ca1e6c5ad12ad 0xfc28c43ff8b46 0x103e23086a0880f 0x10b21f6c10b07d9) (w 0x26bc495442b8b5a 0x2162838084885b 0x6a218fc03f063d 0x201405841a9807e)) (q (w 0x11be01f8a1088ab 0x1520acc5b102b1 0x104c194447182c2 0x104e20988e28653) (w 0x14a2092c4f90249 0x24cc49d4477807e 0x6fe22281be88f7 0xdfa248c9330cd5)))) (q (q (q (w 0x16ac284437f8216 0x13862108a1e8937 0xeda04ec03f0139 0xfc32f43b789fe) (w 0x13d60c086cc89e3 0x1ca1dfc181077d 0x60c1bf40738832 0x1066208849a86ff)) (q (w 0x188432282f91159 0xf7c52f42f98c2e 0xd9402981c28937 0xf0414882bd058a) (w 0x236405c85b90ab6 0x96453c80cb0ade 0x15aa05cc21d04ba 0x169405c80b5114a))) (q (q (w 0x50409e825904b6 0x8740a8823b13b6 0x7ac22e8046816b 0xec33f8364808f) (w 0xab436840b992b6 0xe743ea41eb9146 0x23432488d503d6 0x76436341eb84fa)) (q (w 0x227431186d50d8a 0x1a7c3548949109a 0xb542bf85430b1a 0x21dc0f5839b0d0a) (w 0x34c10784ff0172 0x8f411c80bb01aa 0x9740238473035a 0xa642d281dd090a))))) (q (q (q (q (w 0x2d40a88155029a 0xe401180310cba 0x13b20ecc1e50852 0x4ec2c6858f036a) (w 0x7ae19986068277 0x23432488d50275 0x2361b3842910ee 0x1584140840b0172)) (q (w 0xe405a81d902a2 0x19740a681550852 0x8c06980d50062 0x86c03e81748173) (w 0x2e40a4823b004e 0x534205808d12b6 0xc432e80b502aa 0x5440ec85610072))) (q (q (w 0x23614084290046 0xc409e82550475 0x984018c08d0046 0xd64199856c811b) (w 0x2e64e0885310de 0x12bc04489830ce9 0x1c5a09dc2e70e9e 0x1f920ecc71b1086)) (q (w 0xf943f187e91082 0x121c0ac41d983b2 0x1e643d086c30412 0xfc2e181598f3a) (w 0x1b0a13ec0b90276 0x1e743cc87a10856 0x2704326803f0b82 0x13bc53042818862)))) (q (q (q (w 0xa041ef83d710c2 0x27214cc27d05ba 0x191c468863b1292 0x1b943c880f9055e) (w 0x1e643cf87470f42 0xfc3cd878f0f16 0x76204ec4290ac2 0x25d419283c909a2)) (q (w 0x27044f2885301f2 0xc242148561013a 0x165c304409d88a6 0x25244b884f907fa) (w 0x1e64222895b0cc6 0xe5404f853281f3 0x199c2bb88cb128e 0xc0c30184b3090a))) (q (q (w 0xfbc166834d09a2 0xcbc1ec83d70792 0x10c421a83df064a 0x111407c86470d1e) (w 0x1e543d087070d86 0x1e3c3c587990f3e 0x114c18481830f36 0x1f4c06d87d0813f)) (q (w 0x8dc05d83950fae 0x128c15083630446 0xd3427c8523035a 0x25d419280df07ae) (w 0x214c1ef88cb128e 0xfc4e088af13ca 0xc2404e895b013e 0x9bc14c84530306)))))) (q (q (q (q (q (w 0x10a40a8856104d6 0x234011814d02aa 0x185204fc0390062 0x4c0078009088a) (w 0x251c4ba88c912e2 0x270445789e507be 0x12bc00b803f068a 0xa6404f813b0cea)) (q (w 0x5540a6808d0072 0x10a401181510ac2 0x27e018826f04d6 0x2e424d803f1381) (w 0x137c51f8159007e 0x27c018803903ca 0x15840aa814d011a 0x27e214802302a2))) (q (q (w 0x2314111897f02f5 0xa04087810d07be 0x6040bf85c304fa 0x1e4429b823c81b7) (w 0x1c1c0ac87970f82 0xfc3c7878d0f3e 0xb7435840df81ce 0x37c05c810d01fe)) (q (w 0xc401c81e501b6 0x15840aa814d011a 0x27c09e842902a2 0x4340e640db8046) (w 0x5440a68181013a 0x137c011809f027a 0xe4046803101b6 0x9ac09d409d83ca)))) (q (q (q (w 0x10a40a88561029a 0xc4137808d0046 0x232400440df813a 0x8dc4e0892707be) (w 0x9ac33a8223007e 0x158406f810d068a 0x27c09e842902a2 0x2340f280390046)) (q (w 0x27401880db04de 0x1e4409e8970813b 0x14b410783530476 0x191c33189490a5e) (w 0x1b0c3cc887f088a 0x1e6c3c7879d0f3e 0xf5c3a2803a813f 0xfc05c853707b2))) (q (q (w 0xf042ca8291013e 0x6542a185650736 0x170c02d85b90702 0x5540a684290302) (w 0x11b204fc10b02a2 0xe4046809f05ba 0xc404e802303ca 0xc401c826b0232)) (q (w 0x11a443f881c811b 0xec1ec409d8c62 0x8ec1b4813d01aa 0x191c1ef809d041e) (w 0x11244ed884d0502 0x5442b08159007e 0xe413081550852 0xb740118031011a))))) (q (q (q (q (w 0xe408c865d0072 0x17c25d8448813b 0x156426183830bc6 0x54404e809f85fe) (w 0x2342d280230852 0x1fd201cc0390062 0xaac2c5408d89a6 0x20f446a83f30ae2)) (q (w 0x22bc4f280eb0482 0x2762a2803f0e96 0x17041e684d30a95 0x20ec3f985710d2e) (w 0x79441882dd0ff6 0x5543fd87fd0a8a 0x5443e5855d0ff2 0xe43fb81570072))) (q (q (w 0x90c04d40b982ae 0x144c28b85510a9e 0xbc204dc5710aee 0x1fd206dc03f09a6) (w 0x26c41d80db147e 0x131445785c1107a 0x2e405a8793007e 0x1b240f287f71062)) (q (w 0x1bbc3fd87ad02aa 0x1f2c0a8855d0eaa 0x287c01c81570ffa 0x83c1a2827e8137) (w 0x1fd426a81788173 0x90c2a381190bce 0x15c419583310482 0x1eb4289851701f6)))) (q (q (q (w 0x22bc41e87ef0eaa 0x11f206fc3c30b82 0x6dc154818d0a06 0x20ec51f87f508a6) (w 0x1e4c01f80df090a 0x7943fb883104c2 0x1bbc3fd81550d92 0x55c3fc81510aba)) (q (w 0xd143f940df8072 0x1f2c50f80de81f3 0x37e01c81570136 0xf3407d84d50145) (w 0x140c3f9883b031e 0x21342d0866f0b8a 0x1fbc3fd81b70552 0x794418854b007e))) (q (q (w 0x28c50f87f68147 0x149c2d282610f26 0x1f2c2ae809b01be 0xe40ab815502a2) (w 0x20c403682fa8137 0x58c051c1e50d92 0x1bc1ab85c681bf 0x4e41ca839700e2)) (q (w 0x1a8c2b880c3091e 0x1fec3d6855d0dde 0x2194426868f0eaa 0x37c45788cb0b42) (w 0xf0c2d085f910ca 0x1c601c87fb0a8a 0x2ec300864b0271 0x83c112823b0426))))))) (q (q (q (q (q (q (w 0x2194544852f06ae 0x37e45789470b42 0x91c06f844501f1 0x1fe43e587550f5a) (w 0x84421b40df8072 0x14bc26b84d906a2 0x1514222869d1512 0x22bc4a383c30cd2)) (q (w 0x15c406f879301f2 0x1fd4426884f0d1e 0x15143e587550f5a 0x28ac01c87fd0ff2) (w 0x2ec1c68a6481bf 0x1b44578931128e 0x37c2b081630d92 0x1c43fb87fb0a8a))) (q (q (w 0x1f2c39887fd0ff2 0x1c601c809b09fa 0x3b4377815b0e21 0x27a437f40df8186) (w 0x254445f854500da 0x198439d40f989fa 0x3fe27e86f90da6 0x1b6c086c06d13d1)) (q (w 0x43437b413b8d7a 0xa3410f41598da2 0x219407c80ff0d46 0x13f442685a10d3e) (w 0x1b3c08686f482f3 0x3fc3518099147e 0x13f42d080f910ca 0x43437d409982f2)))) (q (q (q (w 0x13f404c873d0daa 0x90c2f980908133 0x37406080bd0482 0x213403b874b0b9e) (w 0x1b143ea806d0412 0x1e94386872d0fae 0x1bac3ed874d0f9a 0x1f62048c4fd0132)) (q (w 0x1cfc36b86fd021a 0x246048809989fa 0x3b410782590805 0x1a6c29881b301ce) (w 0x21944a3838d03e2 0x168445789310bf2 0x151403682090786 0x1bec37f86f90d76))) (q (q (w 0x13f41d286db0dba 0xcac219854c817b 0x1dc04988650182 0xec403682090b42) (w 0x1cb436287d50752 0x1d343e687a50e1a 0x26404880bd0dd6 0x10ec37a407789fa)) (q (w 0x24bc3f1881b0e2a 0x1de50f80768123 0x1da049c33f0dd9 0x1c40b0816702ca) (w 0x194453340718136 0xe5420d8793069a 0x27d4506822f01da 0x1b2203bc71110e2))))) (q (q (q (q (w 0x24c403b806d02be 0x13f42b086ef0186 0x1c404d87310f96 0x3b43c940778072) (w 0x235c11d8137043a 0x1b449888710176 0x58c0ad86c90e22 0x13f401c873100ee)) (q (w 0x1cda03bc0710136 0x134c1e68099851a 0x25bc50f80ff0162 0x21c442688d70cde) (w 0x1cb439f874109fa 0x299c328841a817b 0x1b41a686c70d86 0x283446b8139072a))) (q (q (w 0x219c23c40c190e2 0xe9435d40dd8176 0x4e4060806d0dae 0x1a6c07780ed01ba) (w 0x13f4438813b11ae 0x5840b38165017a 0x30604d807100ee 0xcb206ec3a50dfd)) (q (w 0x24c446b80bb10ce 0x1b1403684fd10e2 0x1c404d80bd0182 0x1dc0b2816702c2) (w 0x11bc29584b880e3 0xb341308727036e 0xfe41eb83d501ce 0x741ca872f069a)))) (q (q (q (w 0x21c450680390e62 0x1cf439c83c30cd2 0x494058407789fa 0x2a241528122817b) (w 0x18ac1698353018e 0x2f40f8806b0b7a 0x19dc34e84d105da 0x1ccc3948721123a)) (q (w 0x1cb436e83a50d7e 0x16842fe8871141a 0x13f439e83c30cd2 0x1c9c04c8739036e) (w 0x2fc0b3816104c2 0x1cfc1d28077018a 0x1cc40b286dd00e2 0x1ae04d872d0072))) (q (q (w 0xf3426884ff0005 0x19bc2e1868d0e6e 0x2c439d884d0d66 0x9bc13084df04d6) (w 0x1c427e81e500d6 0x1cfc01c873102ce 0xfe439140038136 0x13442a184010b32)) (q (w 0x2c439d83cd0d46 0x112439b828309fa 0x984426866f074a 0x59c0b286dd0006) (w 0x1cb439f80390e62 0xa3404d84fd00e2 0x288c04d80390e62 0xe04d80390e62)))))) (q (q (q (q (q (w 0x1ae07682610f25 0x1bbc0ad80778e22 0x235c49881370186 0x1ac4dc409990e2) (w 0x58c0af86ef0e22 0x235c04c806d0d92 0x1ae01c87cb10e2 0x1b0a04cc26100e1)) (q (w 0x2fe076847905d6 0x235c196869b0276 0x59404c80c190e2 0x13f4035816102ce) (w 0xe00180710136 0x235c49880df026d 0x2fc34d406b90e2 0x13f4438813b11ae))) (q (q (w 0x12d40f6846a80e3 0x9740234099888a 0x213404c87f31266 0x144c33786570cc6) (w 0x7742698831090a 0x1fe43fe83a70fee 0x11e01c87f503ca 0x20c413f83450fed)) (q (w 0x16843188317041e 0x11c3c9803f036e 0x794001814d02aa 0x1e4a023c0390fea) (w 0x1b43fb806b074e 0x17e40f286c90146 0xe443888d70786 0x144c0f484b48133)))) (q (q (q (w 0x72c2698445090a 0xb7412d87f70fe6 0x24c44e98793074e 0x57c37787110186) (w 0x19a446b809902c6 0x1cc41e188710b82 0x7943fa804709fa 0x1fe43fe87cb0006)) (q (w 0x81a023c1190072 0x9843c9805b007e 0x1fdc418826b0fea 0x79400180470216) (w 0x27d204cc1190072 0x1cc437780c300ee 0x5540b1815f09fa 0xe43e580470132))) (q (q (w 0x8841cc80b4808f 0x8ec12e88d901c6 0x1fda03bc21d14f2 0x79406d86310172) (w 0x53401c87930ffa 0x1cc4036806a8133 0x1b2408c87f50132 0x1dc3c9803f0f96)) (q (w 0xe40f28003008e 0x26606189d280d7 0x57c39886ef0e22 0x235c035815502c6) (w 0x1dc3c9803f10e2 0xc02387cb03ca 0x27c2d2406b8072 0x24cc023806b01d2))))) (q (q (q (q (w 0x134c0cf40478006 0x1ae3a080b10a26 0x19c44c983df142d 0x1b1c0ac83f71146) (w 0x1b407786d909fe 0x1ac49889f50276 0x170446b869f01fe 0x13f41e18871109a)) (q (w 0x2ec2d280d70016 0x6b411c823d0436 0x6440ee8473090a 0x59c0b0893303ca) (w 0x11c0ab800302ca 0xc5c26880bc80ef 0x1ce448e81b70d3a 0x1abc119841e8137))) (q (q (w 0x26c16d8a2b013f 0x171434f84770e5e 0x1cdc38086690c82 0x1cac3a0873d0e4e) (w 0xf0c43885a1109a 0x584499807700e2 0x13f4001816502ce 0x1c616e804702ae)) (q (w 0x5bc207845d0921 0x2ec196823d0476 0x1b4438893111ae 0xc038872d0d8a) (w 0x55c27e816702c2 0x6dc4b74071808e 0x16c393818d0552 0x55c27e80b104c2)))) (q (q (q (w 0x1c203bc16704d6 0x13f4060409b84c2 0x58403b809b0147 0xc085815702ca) (w 0x1c6038804702ce 0x291c10780830d61 0x1ce439381b70492 0x11242d080a30b8a)) (q (w 0x58408c84fd03ca 0x55c038822102ce 0x794001804702ca 0xc5c1a280b080ef) (w 0x28c39c8727036e 0x58403b8a3f0b42 0x1c411084fd02ce 0x794023816502ae))) (q (q (w 0x1c9c05887ba80ef 0x20e05184fd0e72 0x264c04dc2890a75 0x166404184e50976) (w 0x16944708559087a 0x1c411080770216 0x59c0b0893303ca 0x11c0ab800302ca)) (q (w 0x1ee410486d08007 0x11140394047836e 0x1b940d5879080e3 0x3ac44a803f0d3e) (w 0x100c04986da80ef 0x1f9a041c545074a 0xfc3b2409388ee 0x14443d0835306aa))))))))) (q (q (q (q (q (q (q (q (w 0x28e38e882f0fd6 0x2d607d874b0625 0x2e63a0829f0fd9 0x1f5c39e89a90e35) (w 0x21dc07540bd8df6 0x2fe3fd87f90ffa 0x1fa438d806d07d1 0x30627e873d0daa)) (q (w 0x316134826d04ed 0x31e12e825b04ed 0x36e12e825b095d 0x1bda06fc0f706b9) (w 0x112074c7d3074a 0x4aa075c00311de 0x134c222818d154e 0x1e243bf80210a8a))) (q (q (w 0x1e0c00087870f02 0x12ac0fe40f98f0a 0x8e411e82530156 0x55c13980f90326) (w 0x604075816502c2 0x3ae16e800302fe 0x3e61e6883f108d 0x225c32283a105f1)) (q (w 0x112c42340ff8eae 0x48e07784da821b 0x1f4c3e884d305c5 0xbf43ed87d70faa) (w 0x1e441f180768277 0x22443cf879308f2 0x104a03bc03f0f1e 0x1cbc398874107c6)))) (q (q (q (w 0x10d40f5839c82b3 0x20f446586470546 0x1cf20b7c5e10bba 0x5660b7813902b2) (w 0x11e411b820f0c5d 0x1dc34481590176 0xfc37440778ac2 0x1fec3ec873f0f42)) (q (w 0x57c0a6830500ee 0x6cc0e3827302b6 0x140410181ff00ce 0x5fc0c080450326) (w 0x48c3bb407788a2 0x48e3c287890e0a 0x5660c9850111d1 0x1dd439283050245))) (q (q (w 0x9cc0ac80010f0e 0x114403b816102ae 0x3ac0bf81810006 0x3e203bc0eb147e) (w 0xafa075c4d30a8a 0x1f9a07cc19d0a0a 0x214c34783e303d6 0x158442689c1060e)) (q (w 0x1e3c1d087928247 0x1e4c42a871082b3 0x1ff43e587f90fba 0xc14091416f830e) (w 0xe9437c412388a2 0x2d412741798faa 0xe9437a40b581f6 0x2f43f440fb8fa2))))) (q (q (q (q (w 0x3aa05cc0b90a8a 0x1e7c3ce8799074a 0x1e6c372878f0f46 0x3ae07689b8817b) (w 0x134c17e87410dfe 0x5ee01f83cd0d46 0x1a8c0bd81b51045 0xfc093821f079a)) (q (w 0x134c06e87da82f7 0x5ec07480fb079a 0x18744dc873a81bb 0x235c06e87d50df2) (w 0x21c4337868f0d3e 0x2f605e803f109a 0x1e4206ec03f07a1 0x1a3c468801d060a))) (q (q (w 0x11e41d28545108e 0x1e8c3cf879d0f32 0x11443d086e50f1e 0x235c18280b882f7) (w 0x2e622886a310e2 0x1cdc3e883050121 0x24622880b9102e 0x23e446a83050125)) (q (w 0x1c644dc85df114e 0x1f5437c861d0e76 0x114404888251052 0x225437f4091807e) (w 0xe941b940938df6 0xc9422083df0126 0x2134337869f0a2e 0x5e41cd803f090e)))) (q (q (q (w 0x2460bd809101f6 0x1cfc38e80ed141d 0x61a049c7d90dfa 0x22419b876d011e) (w 0x158412d825d0796 0x1b0c16787068173 0x1e8c3cf879d0f26 0x2743c94179807e)) (q (w 0x1fe43fb86ef0e22 0x63e3d687550ffa 0x158405c8179030e 0x5e6269814a8173) (w 0x209c410871d02a6 0x158405c87fb105e 0x2e60a6815102aa 0xfc41d0808f064d))) (q (q (w 0x1d3c19b876d0a3a 0x96c12e83cb0112 0xe840bc408984be 0x1e8c3ce87930e0e) (w 0x54e01f879b0f1e 0x1e8a082c1050ff1 0x15144a886ff01d6 0x3ae09386a3020a)) (q (w 0x1a24075812f0fed 0x21c446b868f0ac2 0x54c426869f043e 0x1514269894c81d7) (w 0x1ff43fc87f70fea 0x1a7c0758163030e 0x53a075c153109a 0xaec01f80c30a0e)))))) (q (q (q (q (q (w 0x9b42b083cb0cea 0x56c266846704d2 0x2e605c808901d6 0x52c311811b0ab9) (w 0x1a7c354884d113a 0x1fec31f871d0b1e 0x208426980c5105e 0x2e43ec882f104e)) (q (w 0x3ae2a2808e8173 0x1e7c3c987070742 0xfc044878f0f46 0x9740e382008113) (w 0x48c0c741058a02 0x274377411b8ac2 0x279c3d687550ff2 0x1d0404c86fe825f))) (q (q (w 0x1a3c46b8127025e 0x10c2097c84d10e2 0x1cec38c83f1007a 0x1d8c3de88290df2) (w 0x5540bd812f0fee 0x1584344811b0116 0x58c182816e807b 0xf62288089007a)) (q (w 0x5ec1e5803f0245 0x57c0a6826904da 0x28a01ec03d02b6 0x3143ec882b060a) (w 0x114405c8105007a 0x1dc001804510f2 0x20f44238496807b 0x134c1d2858b0d4a)))) (q (q (q (w 0xcdc3b6851d0576 0x96c12e80170e9e 0x100c2a2810c8113 0x1e7c3ce879909a6) (w 0x28e3cd878f0f46 0x181412280990b0d 0x22fc115820b0bd2 0x116409381a705fa)) (q (w 0x213434780b50d46 0x121c0b5887111ae 0x2d601f88af1316 0x274c22283911465) (w 0xe9436d86dd0df6 0xbf420a87da8173 0x1a7c05a80e90172 0x235c457898b109a))) (q (q (w 0x1c6205cc03f10e2 0x31637c873b0132 0x235c10f80b90faa 0xfc42688710d3e) (w 0x22604480bd0146 0x30c06380dd0f41 0x1f6438e86fd0e7e 0x4144d140898112)) (q (w 0x1bd2051c25b04ba 0x1ed440d8817013a 0x1a3c09380b50eb6 0x20a04ec03f109a) (w 0xe9437d86ff060a 0xea41d885be8107 0x162c2b9820d0482 0xbf43ed86c50dd6))))) (q (q (q (q (w 0x121c041816b1066 0x1a7c4c5809d01f6 0x114442688af0d1e 0x1cea041c17b007e) (w 0x1f5437c861d141e 0x5ec01f80910106 0x28c0bd803f0126 0xc6a041c4510112)) (q (w 0x6741c540898372 0x55c0b380830112 0x1dc01e816102ca 0x3ac382403d8006) (w 0x1e1400087890ef2 0x7fc0a0832080ef 0x26bc1cf8193125a 0x1dc3c3408389f6))) (q (q (w 0x94c2e9823680ef 0x24b40ff80670086 0x26bc028839f0326 0x158403b84fb0106) (w 0x1de12f803d0006 0x8dc48580cd01fd 0x64c0ff81fb04a6 0x62c27d89af073e)) (q (w 0xc03b825f02a2 0x10342164077807a 0x226217831a8107 0x1de01e800300ee) (w 0x55c028842f0001 0xf601e80770006 0x88203bc07f054d 0x246022816502ae)))) (q (q (q (w 0x11d4049c25b0ad5 0x2462d2821d0122 0x2763ea80c50f39 0xc04888ef0635) (w 0xe843ed4091807a 0x29435840a38ffa 0x28ac2d2821d09f6 0xf404880030112)) (q (w 0x1aa01ec091068a 0x1cec39f8737090e 0x874224809280d7 0x1514222812a8113) (w 0x24e0c0867c8123 0x37a052c0ed0495 0x1ce4380872f07ce 0xf205ac73b0e4e))) (q (q (w 0xc18d403d84c2 0x1e82001c8ef007a 0x274c38a403d82b2 0x43c1ec40b98e6e) (w 0x86c12c40bd85c2 0x14c4a140c5838e 0x37620882dc819b 0x264206fc471022d)) (q (w 0x8fc0ae83d3023a 0x112400584110a82 0x119406e80551112 0x37444484490a7a) (w 0x37e25680de81d3 0x94016811d0385 0x26ec074815d07a6 0x11243e7800b043a))))))) (q (q (q (q (q (q (w 0x37c08880551446 0x105c17940e981ba 0x3ae3e780550822 0x96c23d82550471) (w 0x3a41fb899301d6 0x4443e785a509f2 0x154005841101be 0x1f4a06ec57501ba)) (q (w 0x264a06fc739083a 0x14541a340e985ae 0x1f5207dc0550822 0x10742ff878f06ba) (w 0x89c177812881ff 0x13c425b821505a6 0x171433186010c52 0x1a7c2dd85b70bb6))) (q (q (w 0x228c07880f50d56 0x1cec1ae81b709a6 0x1ca439087010e4e 0xfe41fd88c301fe) (w 0x26ac08e80fb07be 0x6400584110a4e 0x3c63e783c500aa 0x110204fc09f00a9)) (q (w 0x27a07ac347061e 0x3c41fb899301d6 0x169422484f901be 0x1f3c06e800b1112) (w 0x104402a88ef120a 0x3c620882dd095a 0x3d204fc7cf013d 0x11ca07ac0550822)))) (q (q (q (w 0xfd42c082a1094a 0xfdc4c980eb01ea 0x23bc08c84f9091a 0x169425687cf05ba) (w 0x2c002841101e2 0x3762ba80dd00aa 0x166c03583170cf5 0x22035c0b1036e)) (q (w 0xde2075c19504de 0xb24075826f0362 0x218407a82a1058e 0x59c035841714a6) (w 0x169406e87cf0016 0x37c482841d0812 0x104416e84491356 0x45c25680551112))) (q (q (w 0x3ae256841d0e4e 0x37c0368209080d 0x3c639680ed0faa 0x1c3407881670d89) (w 0x102423880eb0f1e 0x12b402a8889120a 0x3d413183d681d7 0x3c620884170b4a)) (q (w 0x45c07881bf1185 0x1cf444480df000e 0x246439d873702c2 0x3d6256805501ba) (w 0x166c08b80f10275 0x6dc0b08889000e 0x102407a841d0f1e 0x37c48280dd1232))))) (q (q (q (q (w 0x3ac25680551112 0x22240758453016e 0x113a003c41111de 0x15c405bc389071e) (w 0x254426981e70d2e 0x1cf448e82611186 0x121c48280df0b36 0x246420882dd0e6e)) (q (w 0x222075c41d0e76 0x104416e80dd04c2 0x6fc3ea4089800e 0x3ac46187d10fae) (w 0xb74482808904c2 0x37448c841111de 0x12b4003840901be 0x2de4a880b68113))) (q (q (w 0x13fc16f8257099d 0xac401383b681bb 0x21741b080dd08a2 0xcec2f8811d0602) (w 0x22416f84ff0052 0x104425687cf000e 0x1e2ba800b00aa 0x1c06b816500a9)) (q (w 0xa625684490b6a 0x4740e185830881 0x243c1a383610092 0x1f3c48880550822) (w 0x2594124404985c2 0x1c9c26981b70b1e 0xfec46180ff0e76 0x5d402483df07f2)))) (q (q (q (w 0x219c2da823b041e 0x1c02a859b120a 0x37c02a80e11222 0x199425680290892) (w 0x1260de800e8053 0x1c9a014c0290ae9 0x1ae46180ff00d6 0x1cdc39e870b0e75)) (q (w 0x225c20e86128113 0x59c3b3806a81bb 0xfe41fd83df0962 0x37405480ad07ae) (w 0x37c45084110b4a 0x3844828911000e 0x107439b406b80aa 0x107439d40eb8fa2))) (q (q (w 0x1d9c04f40f18faa 0x244425883f700d6 0x2b41eb83f90052 0x104400380dd0152) (w 0x15407088a100aa 0x22424380b680d7 0x2464396873d123a 0xb34461809f01fe)) (q (w 0xf741ef83f907f6 0x1d1449a80af07ae 0x244420889050476 0x228402a802907ee) (w 0x38406f80f101d6 0x1c06e806b00aa 0xc1420b837680d7 0x104406e806b05be)))))) (q (q (q (q (q (w 0x22840148451000e 0x3408a867e80d7 0x38433c83228113 0x224006800700aa) (w 0xa4450806b05c2 0xb7420484ad0822 0xa1c07440078822 0x15617080888053)) (q (w 0x1e12035c1b70971 0x169c41440898b22 0x16a4413409f8b5a 0xc7400140b78b4e) (w 0xe003800281bb 0x1c01f86b7009d 0x37600380dc81bf 0x1cea06fc0f701bd))) (q (q (w 0x27c41740e991fa 0x23604687f6813f 0x2072075c8a904a1 0x1cea078c8210b5a) (w 0x1fd207ac73f0b5a 0xc6c0db86f30b5e 0x92a07dc007048e 0x190c47540ff8872)) (q (w 0x27e05b809e820b 0x1d9a046c08d0ff9 0xe1c3fe40b7801a 0x1c1a5410d8ef6) (w 0x4460038134821f 0x10c208ac0070271 0x1c09b411b800e 0x49e00381328247)))) (q (q (q (w 0x24c2094c0070729 0x1c492412b800e 0x4ce00389c0825f 0x213209ac00713a5) (w 0x1c2d04137800e 0x4ee00388ae8273 0xf0a0a5c00710e1 0x1c4fa414f800e)) (q (w 0x6003800082a7 0x2a220acc00706a9 0x1c1b6415d800e 0x5be003831e82d7) (w 0x138a0bcc0070635 0x1c0d4417b800e 0x13e003804e830f 0x12a0c5c0070c61))) (q (q (w 0x1c154404b800e 0x646003868a831f 0x1a20cfc00707c1 0x1c1744069800e) (w 0x1d60038074834f 0xc201cc0070071 0x1c0114031800e 0x66600381988047)) (q (w 0x172205fc007017d 0x1c15941a9800e 0x276003809c8357 0x2620d8c007079d) (w 0x1c5344099800e 0x6e600389e6836b 0x27420dec00705e9 0x1c05c41bf800e))))) (q (q (q (q (w 0x2094085882c800f 0x101205cc5b10b56 0xa2c04d41cd87da 0x61e07b81868137) (w 0x23720ecc4050571 0x8c423641dd836e 0x79e53e857f0d62 0x4a0f4c3410881)) (q (w 0x8e407e80d704b6 0xfb449983490476 0x167c362401384ba 0x1f541a9810481fb) (w 0x16a43f387190e76 0x47c2bf41058b3a 0x7b6076812283d7 0x45603684810229))) (q (q (w 0x13208fc11f00b1 0x219409c404d800a 0x81e2c0800283e3 0x1a201bc2c9006d) (w 0x20e2105c5b109fa 0x83609684fd0412 0xbc3eb80690df5 0x4b43c284fd0ff2)) (q (w 0x16bc05c882a80d3 0x43e1a9810e8423 0x1961a6835300c9 0x84e06185d71371) (w 0x856007800904e9 0x1b243fa84930e61 0x1403f8318843f 0xa120e7c1cf03a6)))) (q (q (q (w 0x54a110c49509ee 0xffa073c3d701ce 0x26140bd42258326 0x37e1f380de82f7) (w 0x9ca101c5a30405 0x8cc522422782c2 0x8de01783c08457 0x282a11fc2b51429)) (q (w 0x4de26985a9026e 0x1dd40b3815701f9 0x90e0b089028483 0x7cc0fa80470b99) (w 0xdbc02085b283e7 0x67c0ac855f0142 0x235c091801b0c82 0xadc07681530296))) (q (q (w 0x1e0a00dc16b0266 0x1cec369806d0a0e 0x3ca020c15702ce 0x8f40c9880904ba) (w 0x96c12e851c8143 0x27a079c2390326 0x168c0acc00304c2 0x284079823503fe)) (q (w 0x69422489ba81e7 0x7140e38a79033a 0x96c496821482d7 0x3cc0dd88090f7e) (w 0x7dc1ff8158833f 0x67e07987bf033e 0x3cc0cf81f9069d 0x204119851c81e7)))))))) (q (q (q (q (q (w 0x1efc25882390326 0x67e079825d0142 0x8e40d2c25303f9 0x2840cf802b004a) (w 0x3bc38b40a19172 0x6ee137831c833f 0x1e4c0cb825b001d 0x292007c7f1007e)) (q (w 0x16a40a540a59152 0x27540e281ce838f 0x21c213808500ee 0xb0c04b4077830a) (w 0x2092019c2a10066 0x1d20e7c5a909c2 0x1b409741f780da 0x2ec0f8813483f3))) (q (q (w 0x5ec38f87a3007e 0x1d0438f87a301da 0x5ee136825d02a2 0x4aa0f8c3bd01ad) (w 0x7f6021804504f2 0x7f210ac0250cf1 0x19c05d8215021a 0x111c14984b11172)) (q (w 0xfb452184a504c2 0x1604012821b043a 0x85612e85ea83fb 0x1ec499821703fa) (w 0x1d0a012c0250436 0x72c2538297058e 0x9203dc217043a 0x42c3df41fd8282)))) (q (q (q (w 0x93e01780d6848b 0x16ac2d882450f8d 0x246c33c87570072 0x8d40d2821b02ea) (w 0x55c3d741fd83fa 0x86c0ba8039048b 0x912128c1fd145e 0x5d40fe82510b62)) (q (w 0x8840e642458436 0x86c0ba82450f7e 0x2140fe4175843a 0x8d4101417582ea) (w 0x1cba0e6c175004e 0xe415141fd803a 0x4ec46584210176 0x8740ba80d509fa))) (q (q (w 0x88648f87f28407 0x15fc2a1852f0072 0x4ec4a382030736 0x35427e8421041e) (w 0x432101c42302ea 0x34406a801304c2 0x91610e842102ea 0x80c39e80690fd1)) (q (w 0x73410e8423048a 0x1a60ba80d50842 0x232c03781030251 0x6e409d812b02a6) (w 0x9843f6406f8b56 0x82c00988288207 0x1ff43a087db0dfe 0x874068810304c2))))) (q (q (q (q (w 0x10840ba80d50846 0x12840e080088207 0x1f741d1806e8013 0x13f4376872f0f92) (w 0x5fc129820080df 0x16140e5800900f6 0x168c10b80690206 0x8740ba84511266)) (q (w 0x1a613080448013 0x73410e80090026 0x5d406a80d10842 0x1ee13280448013) (w 0x1f72081c2670705 0x1ce3fc87cb00e6 0x1ea43a8806f0fd9 0xe4039406f8fd2))) (q (q (w 0x4a610e810d041e 0x1fe43e5835302b9 0xe6c2bf85430072 0x874123806f0252) (w 0x1ec27e80190176 0x108c08680d501a2 0x110c0bb849504ca 0x24241847f093a)) (q (w 0x8742d181cd0842 0x5d40168235042e 0x132c51a836a8013 0xb608680388033) (w 0x354068821d0026 0x39a037c26102ea 0x9840818019021a 0x13f403787310026)))) (q (q (q (w 0x2ec10b821b043a 0x240ba80d101aa 0x1694283806880df 0x34406a821d0026) (w 0x1be037800902ea 0x1f2c3ee822f021d 0x10c01c88770ff2 0x874130810d04be)) (q (w 0x874009806f0002 0x9c0d280d501a2 0x1a2037c23502ea 0x4c0d2806f09fa) (w 0x9c06a8235043a 0x252034c17501a2 0x15fc35787050736 0x130426e825504be))) (q (q (w 0x1e143ba836b04c2 0x167427e801f151a 0x2406a80bb043a 0x9c0348933034a) (w 0x86c11a81750016 0x30400e86c680df 0x2194465806d0482 0x409c813b0256)) (w 0x16a4020810480f7 0x95839e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(1,16644817024),(3,86446682316374402262327318),(4,9187482954240611246218),(7,69823730998800811175968831),(9,9187568552320882163864),(11,1053941280395296874),(12,9298280542511897673874),(13,174241189181089344768597283392941799497757),(14,12618090910408166268950),(15,10603716638),(16,309521584070648513799190470694),(17,86870009323567),(18,9187320820254570111119),(19,1171591),(20,9187505493132153921739),(22,1135039062525878319),(23,123160269013145),(24,138547055829039),(25,4624926719690226296647945443983500),(26,1049431081818857606),(27,977373488317800582),(28,8590729263),(29,120410147537030),(30,1117015865373171770),(31,516155),(32,1080995317308850191),(33,12550651934),(34,1135039062526509102),(35,594281947880267333963476230187),(36,71939498793112198920126603),(37,1032515441575166157706788298778),(38,86871620378763),(39,601692661014597148005957615642),(40,16174530623),(42,1089993170312716427),(43,1135039059170943022),(44,136905574195431),(45,133053390684326),(46,12550750355),(47,1139547611231781084),(50,73752739939530917873901651),(52,9187487457840238616714),(53,13355924648406880313391),(55,9187320820254100242495),(56,284758551601751309691830812694),(57,599230686903244293968270606358),(58,18740121303150102636085262),(59,1071983167299510431),(61,2698696459377426660389137709803589317240807446),(64,1121530463741403303),(65,623996742093050394455605346472),(66,11745353866),(68,9298248979925070422062),(70,9298240005718076661856),(71,4612208489316382924829),(72,316950433453550346711553859634),(73,133053390643369),(74,4908937407544180963806039533166717),(76,10551929455767118389273),(77,16376553667),(78,86447051377357769156001904),(79,138555110064257),(80,131953946124400),(81,1135030259722166361),(82,1292565532004048925),(83,116560246309013),(88,8855148803289835233310),(89,134704335896755),(90,4868357726708106529163214493966366),(91,8633918497494601515155),(92,1121529356780191841),(94,999920078253449355),(95,623996742129880823407181561918),(96,708174850526816272957429399599),(98,1058448728514576531),(99,136351992578168),(100,11678228543),(101,16308985991),(102,1071978771064905867),(109,133053457694834),(110,138555109933278),(111,8965694149300729634845),(112,1843375),(116,8855491084563197567006),(117,1292565532004139034),(120,1117024664687747178),(121,1117024661534007408),(122,1117024659587473438),(124,9150666051479267565736),(125,74962034901235487602073643),(126,711647911733485583),(127,11585266932798737309746),(131,284753715345052500267926495246),(132,549711876443407409131537268882),(133,16980582641),(134,138554573062273),(135,38689869393186286123597850),(136,1288063580369010710),(137,9298280532064926507167),(138,18740121303150102636052497),(139,837756402579759239),(140,1925342),(141,1585337444088905816),(142,1026944424327389378),(143,1121528813870031014),(144,74055635675429094902907022),(145,1288063580369010702),(146,1085497263172845720),(147,1288046537603203086),(149,576494839244439566),(151,1771099121151404851214),(152,9298140900131283918875),(153,576514084792107070),(154,1288061931101593622),(155,563013732679901246),(157,28186771518),(159,127005338452110),(165,28723642430),(167,28455206974),(169,576494839244472342),(172,136355549790395),(181,1094477525533679767),(182,15503737007),(183,10552519480646496935950),(184,589318098501976340886476439686),(185,136354408104026),(186,9187320820254100242566),(187,124806650757288),(188,12483674158),(189,1135002224121872508),(190,1035927432044331142),(195,3394610777814538207261),(197,576519580135342127),(199,4722645732437975711782),(200,316941969902793790093227679775),(204,38690238436166247341850686),(205,14966710407),(207,8633778846318163386395),(208,623989487837070846992120512666),(209,130853629149353),(210,842271548354379918),(211,708172432675303145588157923375),(212,18740084387141758056841230),(213,10552519480646496935958),(216,708167595791243862386629926934),(218,12987084357369814777885),(221,136354475647105),(222,4722929496601251250264),(223,4722776344524556066838),(225,114362766901390),(227,235303877877822),(228,16308936854),(229,1135044011537268916),(232,9298280542513910939817),(233,1053944578930204810),(234,123160268374106),(235,40213812381365274687422437673395175558),(236,1121529363558678696),(238,32341975673898374504095769),(241,130302598029450),(243,75264561580628611484205224),(244,9187568543527138427088),(245,136903694655654),(246,10551816865776434126862),(248,75264635295515424098238598),(249,6125881982250684735367682497757198),(251,18740121303150102636085265),(252,1771099121151404851217),(253,130853629116555),(254,846816879158058194954738712598),(256,76171182144862937689718954),(259,127558248759424),(262,11142342353119804121105),(264,133049564938337),(265,284753715345052500267926503449),(266,1026923531458732200),(271,4746638492149973699033488326787119),(272,8634112177563386011744),(273,1089973376486105234),(274,122608567050409),(275,1135030813639213228),(276,14966735007),(277,16309174453),(279,8265123215508995563547),(283,8265145767050023076014),(287,136905506963669),(289,136355549257857),(292,172627285393450),(293,172627285393434),(294,172627285327898),(295,67708073929989314959261830),(317,1058448728716075162),(327,2353044267738901815593413902573582),(334,1139536614840287388),(337,103372086810108639601950742),(352,1040456870798917782),(354,16711819465),(360,16712007861),(364,76171514204268464015048871),(366,1892574),(370,1053962173263995018),(371,981883686357368922),(379,16241868966),(390,72543814295618803889012880),(395,1950091077466054698),(398,138555109933185),(404,316941969865886777400950497302),(410,319417849944453044246726025241),(411,76171477310752275358351477),(412,1026937277300359313),(414,287236849716500806075570077743),(420,1026923531391565992),(429,1085482419765870744),(431,136901278662824),(434,106662426919046),(436,1094498968896159890),(437,133055135768722),(440,936844939492425864),(442,130857387286694),(445,1013430877135978650),(446,125356406571176),(447,9187564047072457228457),(449,1121530462668038296),(450,3984978645767281827866),(457,75263934283211826116313222),(469,119861331779735),(470,9335174031210079535255),(471,1414180314733232157),(473,8633778846316015902747),(474,810746350761476216),(476,8412526040113757872262),(477,1085498364630786218),(479,1139547610426065065),(483,1139547611231805608),(485,1008905284121591904),(501,1292591920887226394),(511,122608567050406),(524,10589552617220433780828),(534,9150670558927857172648),(540,711654509138894875),(548,15705358563),(550,9187573052621572128936),(553,16242262243),(554,594267439737468380210417491995),(555,136905372426419),(557,9187451394953929654320),(566,8929260061856380600488),(572,837756402310529047),(573,76171514204273412018700455),(580,15503605935),(581,1482902),(584,76171514204273412018692263),(587,1035926881885814886),(588,549711573695407633816995610763),(596,86867861291024),(599,1089970077414260850),(607,70727990267133884027461647),(611,15503581334),(612,8707921672963121168558),(627,37783396497493886738079769),(628,123155503849561),(629,37783396492987540211163186),(632,1414189110826254383),(633,1135039063399170220),(634,1139547609419432105),(638,10603716655),(654,1080962878159519856),(671,138555110088899),(682,9335174031211019157671),(683,32341053336696339367772174),(705,126458401448070),(732,1121530463741853863),(738,3547451),(742,8855274904080005603375),(750,3383583),(753,76473745663672971955609752),(757,1026919683100868776),(758,1876088),(759,16443654365),(764,3481903),(767,837755298369495067),(773,1418697662014439474),(781,343040850240165136944065881115011414482969),(782,8855274911783164182555),(785,12987016787981905682449),(793,5132066196407620016681475903127746),(795,139104933011688),(797,3383643),(807,102261024309272),(810,1414189110826229786),(812,139104396075216),(826,837768498281513018),(828,1013396787711590534),(838,133056142196905),(842,1080992019110232231),(844,138553431392346),(851,9298212957725321977899),(855,9187577552375861838018),(856,126455783997608),(889,9150639005139001606187),(897,1094498968896159897),(930,1728659),(932,14966013982),(935,98967590600790),(939,1008886590141939808),(942,1288079525166702606),(947,8633918497494601515146),(949,1094481374092542086),(950,1135006073687965820),(957,138554572284001),(988,8855491099955487432747),(1048,8264925050529462878257),(1050,1026942225639678146),(1051,1071978770662498446),(1072,139102919434394),(1074,3547423),(1077,11745304711),(1079,8855419025868775497821),(1083,1135030266030686301),(1086,130857723322563),(1090,1080956830509564006),(1094,139104396075240),(1102,3514721),(1107,3416379),(1108,2580767),(1112,999920078253826202),(1115,8264857497636577525856),(1125,3449175),(1131,3514655),(1132,1121529912374952103),(1134,3209999204295301636121),(1136,139104933011672),(1141,12765709898993713274909),(1143,1818799),(1145,1094504467595583658),(1146,1949921),(1148,3416411),(1151,37783212016548400826384464),(1152,1117015863494451230),(1153,136355549806721),(1156,1482918),(1158,102266259619903),(1165,783706608773414958),(1166,8929278060856559296542),(1174,130853629141134),(1177,2040037),(1180,132507124834505),(1182,130857655943341),(1184,1080987070167130256),(1199,138550948733084),(1209,130853629173902),(1210,3416427),(1219,1288079525166702614),(1222,8412728729038447247554),(1225,9187505493132019597506),(1232,133603213525146),(1243,806231205188165770),(1244,10551929457416385806361),(1245,133605831098555),(1249,1458311),(1250,26296424238618794373890073),(1251,38689205310399632647012378),(1264,134156727894203),(1286,3514711),(1295,1974494),(1297,1925345),(1298,1121527164602957993),(1308,139099899150399),(1349,138554908754132),(1350,1013427025824710702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1247297 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20b43ed861b0dfd 0x1ee000807b012a 0x1d0400e8a0d038d 0x1cf4396872f0e76) (w 0x760b3839b00f6 0x1c041f380e911fd 0x1ee397873b0e82 0x16a409b819f02a5)) (q (w 0x1c64020828e812b 0x25604a88250faa 0x2543f381370fc9 0x1c7c036828e812b) (w 0x20b43ed87ed0db2 0xc94511807b012a 0x742bf81e90a86 0x16940b3825f0002))) (q (q (w 0x744c683d6803b 0x6412a8485094a 0x97413083b50396 0x4c05d820f0ade) (w 0x69403780d101aa 0x85c00580271266 0x5d400480690436 0x1dda004c21d046a)) (q (w 0x1dd43c0877f00e2 0x88403940138f0a 0x1c440a40198ff2 0x16c43ea881d0fce) (w 0x55c00c80390422 0x87422b80bb041e 0x714102401d8736 0x2a2a034c07d0a0e)))) (q (q (q (w 0x55c0aa82611282 0x64130802c80df 0x115c213806f03d2 0x1a4009801d0afe) (w 0x83c10e80bb046a 0x20c422d40138012 0xe43fb87fd011a 0x55c0aa8261021a)) (q (w 0x115c11a800900d2 0xb621381e8803b 0x76009839b0039 0x1de4546811d0059) (w 0x1b8c3ba859d0746 0xe6c00e80010efa 0x33c008821d0026 0x4611a800900d2))) (q (q (w 0x11f451284610429 0x8d410b80110a06 0x44a008c21d08a6 0xa6c319401384c2) (w 0x762bc82370706 0x9741da80130231 0x4610b856f0022 0x4410e842500a9)) (q (w 0x16c401c40118012 0xec24c81a08027 0x13f40a9822f049e 0x10c08680450046) (w 0x94c12a825f0cf2 0x69422b80050176 0x8d40048011004a 0x1cc2002c2610436))))) (q (q (q (q (w 0x1411e400982a6 0x8f416084908023 0x85c10e85eb03a2 0x43c3e54025800a) (w 0x2016c7f90fba 0x13aa01dc04500a2 0x10943e587dd10ee 0x30c3e540558ffa)) (q (w 0x13f421180be80d3 0xc43fd87f900aa 0xc7410e820f00ab 0x139a037c25f04c2) (w 0x1b8c38287870112 0x1bc00087890ef2 0x97c130821d005e 0x1be12985a30776))) (q (q (w 0x200400b84d30121 0x5dc1da80f90402 0x168c2f5876d095e 0x168c07981a3041e) (w 0x112038c217043a 0x97c037807100aa 0x97410e820f04a6 0x9202ac261063a)) (q (w 0x98402a856f0bda 0x64c1be405584ba 0x96c1be406f84b6 0x6a2038c56f0bda) (w 0x18c0d9803300ce 0x5a4148829500ba 0x10c1e080d7009a 0x16042be855b04be)))) (q (q (q (w 0x1c40c081ad0396 0x270c0a1803b09fa 0xbc11d80bb031a 0x15bc2f6825d00de) (w 0x17613080550472 0x21dc05f822f009d 0xc43fe84230fba 0x50c01d804309fa)) (q (w 0x1bc130825f063a 0x8ec11c825d00ba 0x840cc403180aa 0x31404180171012) (w 0xcdc0c685a30152 0x117c4f084af1022 0x203c0c1818908ca 0x1c4c1f881711002))) (q (q (w 0x8ec11c85a304be 0x204412e87b31386 0xe43be848904c2 0xc43f8880f0b5e) (w 0x74a018c05d00aa 0x7ec0ff83ff10fa 0xa7201dc5a30326 0x9ac01d837d0846)) (q (w 0x10e018826f04e2 0x64c049809b07fd 0x9bc2c9826b06fa 0x10c018804f88c6) (w 0xfc0c887d88087 0xc74417817307c6 0x15601887a10086 0x15602a84270e7d)))))) (q (q (q (q (q (w 0xf8c09983a10e9d 0x17633a876d007e 0x64c049853f07fd 0x1c3202ec05d00e3) (w 0xfc39687cd0036 0x1c6a00dc7a50e9a 0x1ce1078219075e 0x2ec088804b0e79)) (q (w 0x21942e280730476 0x271c329864906a6 0xfc00d83a10236 0x724416401b8872) (w 0x271c19483530176 0x28c3a0871f0fb6 0x56c0a884390036 0xfc0218055063a))) (q (q (w 0x13a401f81328037 0x6c0218055063a 0x10c18e805500ba 0x21da00dc03102f2) (w 0x1741e2801b04d2 0x5e4021831d00aa 0x9a402e401b8062 0x5e40218055063a)) (q (w 0xd4c3c740738062 0x23ac1a6822b0f3e 0x18ec02e80730e0e 0x1e8c1f1811b0c8e) (w 0x10c02a831d0036 0x1c9a02ec03102f2 0xc400d805d084e 0x6e018801b007a)))) (q (q (q (w 0x25ca01ec0310079 0x168c23c812700ce 0x1daa02ec0ef025a 0x21ac4b9804b00fe) (w 0x23ac1a9879f00ba 0x168c136870701de 0x194c43286490f1a 0x46c323863b0f1e)) (q (w 0x6c3d183e3007a 0xc40bc8043063a 0x168c0a28972807b 0x6c01e87270097) (w 0x25ca01ec03102f2 0x1d74396405d8b46 0x4cc0a583a111ae 0x15418e8067007e))) (q (q (w 0x17602e804b0086 0x10c02e826d10ed 0x5e400d803d078a 0x1eac0b6401b8062) (w 0x1f9c46b81c6807b 0x1cbc216806702de 0x9b402581e112e6 0x1fb43c8803f007a)) (q (w 0x10c21180710b46 0xc740a5403d8062 0x5ea039c04300bb 0x5a429084190ef6) (w 0x108c03c831110ee 0x25cc0f0804b04da 0x235c03985a304de 0x1c7c0f6874080e7))))) (q (q (q (q (w 0xd42c0407b8f46 0x29c11a839b01ca 0x150c2ad8703037a 0x24f4040847b0892) (w 0xc5443b81690a42 0x16ac21180790622 0x7fc033819d00f6 0x12c0ed81e112e6)) (q (w 0x168c137826d0336 0x1cc0bf81850062 0xf600d803c806b 0xf201ac1e5006a) (w 0xdc4361403d83ca 0x1a5431182c50596 0xe6c3548581113a 0x1e742a1808f0b1a))) (q (q (w 0x1c1c02883f10102 0x5b41ff81df0f46 0xf4137826d0096 0xd401f859d0f1a) (w 0x71c3fb40358062 0x7b446b83110a42 0x1ff4388873100ce 0x9b402581e112e6)) (q (w 0x1e4c01f85a304de 0xd6a01ac031006a 0x15fc29080e30286 0x6fa01ec5a30b72) (w 0x50c39881d5007e 0x261c0ea404b8176 0x1c4403288ea80e7 0x9ac13482330ffa)))) (q (q (q (w 0xf2c3ee87cb045a 0x23e401a87af044a 0x1cc405d80730bbe 0x108c01887930286) (w 0x1ebc11283cb0916 0x108c0d54065806a 0x6d4211870e80e7 0x1d2403985dd0c8e)) (q (w 0x17fc0a940738742 0x1cc34c40798e5a 0x1e42039c03f00f2 0x6c18e80730846) (w 0x1940f2803100aa 0x2ec0a1826b04d2 0x146c1b840558916 0xa6c03185b9007a))) (q (q (w 0xdc1e08169009a 0x16e42bf849f01c6 0x60401a805505a2 0x9a40cd848b0286) (w 0xdd201bc2331212 0xde01b819d0b46 0xf601b803506bd 0x6c038842305cd)) (q (w 0xd40f280310086 0x35a00dc03700ca 0x8f40a3801502b6 0x89402782730336) (w 0xf40c9892d0076 0x168c01a80370036 0x8dc2c0401b8062 0x13cc0d682950536))))))) (q (q (q (q (q (q (w 0x54055837f0472 0x6c01785a301ae 0xa5449c84f2806b 0x15f40e5855b0782) (w 0xd411e81ad0b02 0xdf400d802f0b46 0x155a01ac56f0bda 0x1e4c364873100da)) (q (w 0x43426480230fea 0x15f428f81cb0a6a 0x8f4107818d035a 0x6c0bc85a30476) (w 0x12c3c940378062 0xdfc011c10d0046 0xd401b80d7002a 0x57c01781790b46))) (q (q (w 0x5342b785ed06fa 0x6c01882730192 0xdfc011823c806b 0x53401a800b032a) (w 0xc40bc85a304e6 0x15bc2f6837d0036 0x8e0c587f48017 0x1f7404c88a901fd)) (q (w 0x1bbc3e587110e62 0xcd437c40358f26 0x1cec3ea87e70e32 0xc9401a80390b62) (w 0x78c25e809707b6 0x26dc013853900be 0x26c25281af003a 0x35c0b485e30706)))) (q (q (q (w 0x50c2ac8637009a 0x8f402d820f0156 0x6c01781790472 0xdf4085827109ea) (w 0x2c018856f0bda 0x1f9c08386f8803b 0x16c405c873b0faa 0x41c3fc40358072)) (q (w 0x1bbc3e587310fba 0xcc0338423006a 0x28e4026816900c6 0x15bc2f681790286) (w 0xa44138839b0216 0xc427a83c1052a 0x1a1a019c01b005e 0x6dc0c5850d062e))) (q (q (w 0x1fd419e82210a5e 0x1e4c3fb87f30ff2 0xde018801b02f2 0x207412484450c15) (w 0x2e43ce88150f72 0x83c01b80390b62 0x6c0bc80330476 0x132401883bf0216)) (q (w 0x150c2b285930d1a 0xefc00e85b90aaa 0x6c1be800b0216 0x2e2b785ed0062) (w 0x235c00ec069130d 0x1bbc080824b0c1e 0xcc21387308067 0x1e4c01784230fba))))) (q (q (q (q (w 0x7e2019c0310036 0xb6201bc6c91062 0x19543fa84c911e6 0x3b409a85df114e) (w 0x1c4413781db03c2 0x1e4c0bc803702be 0x5fc35887f70062 0x2ec11c818d0036)) (q (w 0x2c019820f0476 0xdc0a18730806f 0xce019820f0476 0x9b40f084270249) (w 0x2c00d802f0066 0x9b40f081248067 0xde005801b005e 0x4b401b826f0219))) (q (q (w 0x6c0bc80330072 0x1cea005c00b0062 0x6c0bc8013084e 0x109c01b40138062) (w 0x2e019800b0026 0xfc07b80df0059 0x1e4c3fe87dd0e22 0x5e418e88770072)) (q (w 0xe2009c0310036 0x1e4a016c7311202 0x6fa011c0390046 0x1f74019c7cb0186) (w 0x1e4c4868423006f 0x109c016802f0dde 0x5e400589030072 0x52a01dc0310036)))) (q (q (q (w 0x6b4446403d8376 0x83c0db82390fea 0x57c4af824b049a 0xec486803d0796) (w 0x177c45388d70202 0xb421187dd003a 0xbc377800b084e 0xc400d81790f26)) (q (w 0x5a4138805c807b 0x1f7400e88d7121a 0x1e4c01786ef0846 0x2c213802d007a) (w 0x76018801b02f2 0x9c40b483430cb1 0x7401c802f063a 0x2c00d803102f2))) (q (q (w 0x1f6201dc4270076 0x1c7401d80fb11ba 0xc743d086fd04e2 0xb400e80390b5e) (w 0xc40bc800b084e 0x1f72005c01b005e 0xc74019401d843e 0x83c10c8018805b)) (q (w 0x1642bf86b10736 0x1f743e580c3005a 0x1e4c37787310466 0x9ac4868181005e) (w 0xc400d800b084e 0x177c453824c8033 0x4c435389c4805b 0x1d043d186ff0fb6)))))) (q (q (q (q (q (w 0x9ac00c80390b56 0xbc0bc8427121a 0x66018800b0036 0x113201dc26b0015) (w 0x84c3ed403d8302 0xf40f3882d0736 0x1bfc3f687410262 0x5e401c85ab063a)) (q (w 0xec0058181005e 0xc400d890d0032 0xf402c81d88087 0xcc3c9403d8302) (w 0x6c01786ef0062 0xc743ee8731121a 0x2c0218233007a 0x6401d80310036))) (q (q (w 0xf411882288067 0xec019814d0026 0x108c005801b0032 0x2c135810c8027) (w 0x1d141b440138026 0x1dba00cc21d1376 0x15a019c03f04c2 0x7c0198427143e)) (q (w 0x55c12a87928067 0xee09e803f0476 0x70a01ec1570f25 0x160c02980bd106a) (w 0x72c2c089a10032 0x3c1e58449035a 0x17b4130825d04b6 0x4640ab87af0ade)))) (q (q (q (w 0x55c3ab859d0006 0xf400282390282 0xc01f80d501a6 0x22da007c03b0b3a) (w 0x8ec01387930436 0xec007814902ae 0x167401c8427007e 0x7a007c01f0066)) (q (w 0x131c03b401982ae 0x141c03b40278a0e 0x47c41b830c8067 0x67402980cd03d6) (w 0x9c0678033027e 0xc49980850092 0x109c2ce8019125a 0x3c283801f010e))) (q (q (w 0x132007c01f02aa 0x9e4022891b02ca 0xac007812d00a2 0x38400d85a48033) (w 0x2a400c801f8a0e 0x9e11a825904c2 0x11400c8a23016d 0x98411a805104f2)) (q (w 0x3c096802704ae 0x5c01080c68033 0x11ec3b6849701b6 0x6740c9827b02d6) (w 0x97412d80190142 0x4b4028826104ae 0x9c11a818d001e 0xc210800a802f))))) (q (q (q (q (w 0x2e2ce8005042e 0x2e00580170471 0x4b400588ef1219 0x108400d4017801e) (w 0x4b4005890d002e 0x64c1a4400b801e 0x5e11e823b04ba 0xc00cc4210061)) (q (w 0x98401240218b3a 0x1df4010823b04ba 0x3c0058279003e 0x2c00f890c8017) (w 0x4da005c00f025a 0x20c400e400f8a86 0x1c440768008803b 0x5540b384a90f26))) (q (q (w 0x63a004c08b02be 0x1fdc41887f5036e 0x3f2010c0010f26 0x7cc0d880c103fa) (w 0x52c46585f911ae 0x2b41bd813b029e 0x9cc1c985550152 0x840b08157087a)) (q (w 0x6b4103839b0012 0x140c0be86b102fe 0x401c800309fe 0x8d4015818d0176) (w 0xe400440218b4a 0x10f422d40098176 0x1cec05a80e90212 0xce0528134804f)))) (q (q (q (w 0x1af438b81b70229 0x4aa013c0270066 0x9c361872700da 0x1b6408a8740804f) (w 0x45c45840338d4e 0x7c4357843d0756 0x9c14480b30afe 0x83c05d80031266)) (q (w 0xcc0ab81610156 0x11c0758110804f 0x9c05885cd08aa 0x55c0b0820f0176) (w 0xa408b83d8804f 0x23841d681f1087a 0xb7422480270ab2 0xc499816102ae))) (q (q (w 0x46401181190156 0x2411c820f05ee 0x3f2001c0010042 0x1b435e86bb0132) (w 0x183c2fc88d703ea 0x173402382490c1a 0x12fc0f940098162 0xecc39c402183de)) (q (w 0x17d445384f10496 0x11e409740278042 0xa6361872700da 0x55c004c009004e) (w 0x83c0c6816702c2 0x59411d823d0002 0x173401440278006 0x9e51180268053)))))))) (q (q (q (q (q (q (w 0x8ec10781190045 0x7c00080270006 0x7743e540038016 0x1fd438884a90dde) (w 0x70c03380350f26 0x160c1eb829505ca 0x2a405683390782 0xe6c06b8015001a)) (q (w 0x15542c085ef0aca 0x65c0d680010b72 0x9ac13783b90326 0x4640af816302aa) (w 0x8ec0158167021a 0xc00589330472 0x59c481400d8116 0x183c46b809c8047))) (q (q (w 0x83c3ce861d0496 0x340aa815f02c6 0x1f2a013c0030046 0x92c30788d71372) (w 0x1c4425486ef01da 0x55401385b10f26 0x83c0b1816702be 0x2c0458023001a)) (q (w 0x74327400d8006 0x400480d902ca 0x1fd403385568013 0x240ab81210f26) (w 0x411d820f031a 0x2bc1eb84ff047a 0x2cc2ca82230b4a 0x65c2dc855504e2)))) (q (q (q (w 0x2c11e823b0326 0xc2d88181001a 0x69c48e806a8013 0x25d446b81b1000e) (w 0x1b42003c5f50bf6 0x1154104850d070a 0xc2c16680070042 0x2b4030899307ae)) (q (w 0x13401480150152 0x5fc0ab843f0726 0x1e07180bb0306 0xf5c18b86390545) (w 0x34c09e81b706d6 0x20c43c981690fea 0xe6c0718119000e 0x9c42ca85930aca))) (q (q (w 0x42dc85550b02 0x64c0ca8197035a 0x16c4006800b031a 0x1e00480bb0006) (w 0x55c1c9811710c1 0xeb411f83c10542 0x26c0c181190892 0x38c163849d0ab2)) (q (w 0x2ac31b827111c2 0x1c00ac23900b6 0x8f2003c1810012 0xe4a004c181002a) (w 0xb340c3401582ae 0xaf43f3886f0386 0x75c0a080bd058a 0xd9400a81690fee))))) (q (q (q (q (w 0x38c38c87bf0f3a 0x1f5446e873a803b 0x38c37c801d01a6 0x13c200ec7190f3a) (w 0x7411d820f0c16 0x16542b28825088a 0x16043dc82710a86 0x221400085b90aaa)) (q (w 0x64c0ca8197035a 0x1e7408c881d0012 0x1e006800b000e 0x4340bf8181044d) (w 0x832003c0070006 0x7da004c0010de6 0x23bc00086f30412 0x1c7439f80ed0232))) (q (q (w 0x1e8436b816102ae 0x7b200ec9030b5a 0x58438c861d005a 0x6dc0ab80f500da) (w 0x46447780f10002 0x240c00e879d0da6 0x34001800b000e 0x9ac137851c800f)) (q (w 0x1c72010c09f003b 0x17ec46b81ed0486 0x1e8436b800900da 0x46400080210b5a) (w 0x55c07a4009803e 0xc00589030012 0x48a004c007001a 0x10439d861d07d6)))) (q (q (q (w 0x1e74086816102ae 0x13fc000881d003a 0xc00585a50a0e 0xf1c236401d800e) (w 0x1c13585a50a06 0x432003c8ef0012 0x464353400981c2 0x1d04076806d00ea)) (q (w 0x8240b081570e3e 0x1e8c36c80090002 0x742d48007021a 0x287c0058003001a) (w 0x108c01b87308007 0xe43c986ef084e 0x6c0098001005e 0xe00580030842))) (q (q (w 0x3c2dc400784c2 0xb7412e80250472 0x1fd43fb80dd1266 0xe43fe80310232) (w 0x1c005810d0002 0x1bc11c40018006 0x412e80250013 0xc400380dd1266)) (q (w 0x1400440018006 0x564499825d002e 0x1600084210006 0x421081590005) (w 0x2647a8000800f 0x11ea005c0110471 0x24281825b04c2 0x2600180070016)))))) (q (w 0x13405481190ecd 0x97411d88d9002a 0x2c004821d0196 0x14003816502ae) (w 0x287c00180010842 0x30032 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h55 h59 h61 h80 h91 h92 h94 h96 h103 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u94 (R u80 Z1635 80) 94) 96)
  have u88 := (R u96 (R u94 (R u80 Z1646 80) 94) 96)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1247297 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4142,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1179 u88 88) u95 95),Z2367,Z3560⟩,⟨Z343,(R u34 (R u1 Z1668 1) 34),(R Z2645 u123 123),Z3837⟩,⟨Z634,(R u98 Z1942 98),(R u127 Z2847 127),Z3940⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1280,(R u127 (R u103 Z2416 103) 127),Z3642⟩,⟨(R u1 Z421 1),(R u98 (R Z1745 u66 66) 98),Z2691,Z3874⟩,⟨Z671,(R u103 Z2009 103),(R (R Z2909 u88 88) u128 128),Z3961⟩,⟨Z966,Z2229,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4063⟩⟩,⟨⟨(R u1 Z207 1),Z1410,(R Z2482 u128 128),Z3739⟩,⟨Z517,(R u98 Z1829 98),Z2736,Z3900⟩,⟨(R u80 Z755 80),(R u103 Z2045 103),(R (R Z2964 u123 123) u125 125),Z3980⟩,⟨Z1058,(R Z2271 u107 107),Z3335,Z4098⟩⟩,⟨⟨(R Z294 u66 66),(R u96 (R u94 Z1530 94) 96),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨(R Z587 u16 16),(R u103 Z1893 103),Z2782,Z3921⟩,⟨(R u96 (R u80 Z819 80) 96),Z2096,Z2998,Z4008⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2331,Z3463,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1192,Z2371,Z3591⟩,⟨Z347,(R u98 (R u65 Z1694 65) 98),Z2653,Z3848⟩,⟨Z653,(R u98 Z1950 98),Z2859,Z3947⟩,⟨(R u82 Z914 82),Z2171,(R Z3198 u61 61),Z4033⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1297 18),Z2435,Z3665⟩,⟨(R u65 Z443 65),(R Z1768 u39 39),Z2697,Z3878⟩,⟨(R (R Z697 u16 16) u30 30),Z2026,Z2922,Z3967⟩,⟨(R u18 Z983 18),Z2239,(R u63 Z3266 63),Z4083⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1469 u30 30) u61 61),Z2512,Z3759⟩,⟨Z530,(R u98 Z1840 98),(R Z2748 u125 125),Z3909⟩,⟨(R Z776 u95 95),Z2056,Z2969,Z3986⟩,⟨Z1065,Z2283,Z3375,(R Z4114 u107 107)⟩⟩,⟨⟨Z302,(R u96 (R u94 Z1538 94) 96),(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z619,(R u34 Z1906 34),Z2789,Z3927⟩,⟨(R u80 Z825 80),(R Z2112 u107 107),Z3015,Z4013⟩,⟨Z1132,Z2341,Z3488,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4152,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1242,Z2382,Z3596⟩,⟨(R Z374 u16 16),(R u98 Z1730 98),Z2665,Z3859⟩,⟨Z660,(R u103 Z1993 103),(R Z2880 u55 55),Z3952⟩,⟨Z936,Z2179,(R (R Z3202 u30 30) u61 61),Z4055⟩⟩,⟨⟨Z173,(R u82 Z1323 82),(R Z2458 u16 16),Z3716⟩,⟨(R u65 Z450 65),(R u103 Z1791 103),Z2710,Z3882⟩,⟨Z736,Z2030,(R (R Z2935 u59 59) u61 61),Z3972⟩,⟨(R (R Z1021 u88 88) u92 92),Z2243,(R u63 Z3272 63),Z4088⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u61 61),Z2538,Z3763⟩,⟨(R u91 Z546 91),Z1872,Z2753,Z3913⟩,⟨(R u96 (R u80 Z809 80) 96),Z2067,Z2978,Z3997⟩,⟨Z1072,(R Z2300 u61 61),Z3399,(R Z4118 u107 107)⟩⟩,⟨⟨Z317,(R u96 (R u94 Z1542 94) 96),Z2624,Z3827⟩,⟨Z624,(R u34 Z1916 34),Z2804,Z3932⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2122 34),(R Z3092 u59 59),Z4020⟩,⟨(R Z1153 u55 55),Z2345,Z3496,Z4134⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R u91 Z1265 91),(R u63 Z2394 63),Z3632⟩,⟨(R u1 Z408 1),(R u98 Z1737 98),Z2680,Z3863⟩,⟨Z666,(R u103 Z2005 103),Z2888,Z3957⟩,⟨Z953,(R Z2196 u59 59),(R (R Z3224 u125 125) u128 128),Z4059⟩⟩,⟨⟨Z194,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u80 Z2468 80),Z3724⟩,⟨(R Z510 u66 66),(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R Z749 u16 16),(R u103 Z2041 103),Z2958,Z3976⟩,⟨Z1043,Z2266,Z3323,Z4093⟩⟩,⟨⟨Z261,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨Z565,(R u103 Z1881 103),Z2762,Z3917⟩,⟨(R u80 Z814 80),Z2083,Z2992,Z4002⟩,⟨(R u18 Z1095 18),(R Z2326 u125 125),Z3456,(R Z4122 u107 107)⟩⟩,⟨⟨(R u103 Z336 103),(R u63 Z1573 63),Z2636,Z3831⟩,⟨Z630,(R u98 Z1932 98),(R u127 (R u103 Z2840 103) 127),Z3936⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2134 34),Z3111,Z4025⟩,⟨Z1168,Z2358,Z3540,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4143,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1180 u88 88) u95 95),Z2368,Z3561⟩,⟨(R u103 Z344 103),(R u34 (R u1 Z1669 1) 34),(R Z2646 u123 123),Z3839⟩,⟨Z643,(R u98 Z1943 98),(R u127 (R u103 Z2849 103) 127),Z3942⟩,⟨(R u82 Z909 82),(R u98 Z2154 98),(R (R Z3123 u92 92) u128 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1286,(R u127 (R u103 Z2422 103) 127),Z3644⟩,⟨(R u1 Z423 1),Z1746,Z2692,Z3875⟩,⟨(R (R Z692 u16 16) u30 30),(R u103 Z2010 103),(R (R Z2910 u88 88) u128 128),Z3962⟩,⟨Z970,Z2230,(R u127 Z3260 127),Z4064⟩⟩,⟨⟨(R u1 Z212 1),Z1414,Z2488,Z3741⟩,⟨Z519,(R u98 Z1836 98),Z2739,Z3902⟩,⟨(R u80 Z757 80),(R u103 Z2047 103),Z2965,Z3981⟩,⟨Z1059,(R Z2273 u107 107),Z3337,Z4099⟩⟩,⟨⟨(R Z298 u66 66),(R u94 Z1534 94),(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R u80 Z598 80),(R u103 Z1894 103),Z2783,Z3922⟩,⟨(R u96 (R u80 Z820 80) 96),Z2097,Z3001,Z4009⟩,⟨(R u82 Z1121 82),Z2332,Z3464,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1198,Z2377,Z3593⟩,⟨Z353,(R u98 (R u65 Z1695 65) 98),Z2655,Z3849⟩,⟨Z654,Z1955,Z2871,Z3948⟩,⟨(R u82 (R Z916 u66 66) 82),Z2172,(R (R Z3199 u30 30) u61 61),Z4051⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1303 18),Z2446,Z3670⟩,⟨(R u65 Z446 65),(R Z1769 u39 39),Z2699,Z3879⟩,⟨(R u94 (R u80 Z700 80) 94),Z2027,Z2932,Z3968⟩,⟨(R u82 Z999 82),Z2240,(R u63 Z3267 63),Z4084⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1470 u30 30) u61 61),Z2513,Z3760⟩,⟨(R Z533 u27 27),(R u98 Z1841 98),Z2749,Z3910⟩,⟨(R u80 Z805 80),Z2063,Z2971,Z3992⟩,⟨Z1069,Z2287,Z3380,(R Z4115 u107 107)⟩⟩,⟨⟨Z303,(R u96 (R u94 Z1539 94) 96),(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨Z620,(R u34 Z1910 34),Z2793,(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2114 u107 107),Z3016,Z4014⟩,⟨Z1134,Z2342,Z3489,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4153,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1256 u27 27),(R u63 Z2385 63),Z3606⟩,⟨(R Z378 u16 16),(R u98 Z1732 98),Z2671,Z3860⟩,⟨Z663,(R u103 Z1995 103),(R Z2881 u55 55),Z3954⟩,⟨(R u91 Z948 91),(R Z2191 u59 59),(R u94 Z3221 94),Z4056⟩⟩,⟨⟨Z186,(R u94 (R u82 Z1332 82) 94),(R Z2459 u16 16),Z3718⟩,⟨(R u65 Z452 65),(R Z1796 u107 107),(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨(R Z746 u16 16),Z2031,(R (R Z2938 u59 59) u61 61),Z3973⟩,⟨Z1023,Z2261,Z3317,Z4090⟩⟩,⟨⟨(R u65 Z239 65),(R u94 Z1478 94),Z2539,Z3764⟩,⟨(R u91 Z550 91),(R Z1874 u39 39),Z2755,Z3914⟩,⟨(R u80 Z810 80),Z2076,Z2989,Z3998⟩,⟨Z1074,Z2320,Z3424,(R Z4119 u107 107)⟩⟩,⟨⟨(R Z323 u39 39),(R u94 Z1551 94),Z2627,Z3828⟩,⟨Z625,(R u34 Z1918 34),Z2805,Z3933⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2125 34),(R Z3093 u59 59),Z4021⟩,⟨(R Z1154 u55 55),Z2348,Z3536,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1273 91),(R u63 Z2398 63),Z3633⟩,⟨(R u1 Z414 1),(R u98 Z1739 98),Z2681,Z3866⟩,⟨Z667,(R u103 Z2006 103),Z2897,Z3958⟩,⟨(R u91 Z960 91),Z2223,(R u63 Z3235 63),Z4060⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u80 Z2470 80),Z3733⟩,⟨Z512,(R u98 Z1826 98),Z2727,Z3895⟩,⟨Z750,(R u103 Z2042 103),(R (R Z2959 u123 123) u125 125),Z3977⟩,⟨Z1051,Z2267,Z3325,Z4094⟩⟩,⟨⟨Z262,(R u96 (R u94 Z1527 94) 96),(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨Z569,Z1886,Z2767,Z3918⟩,⟨(R u96 (R u80 Z815 80) 96),Z2086,Z2994,Z4005⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2327 u125 125),Z3458,(R Z4123 u107 107)⟩⟩,⟨⟨Z340,(R (R Z1574 u27 27) u32 32),(R Z2641 u123 123),Z3832⟩,⟨Z631,(R u98 Z1936 98),(R u127 Z2841 127),Z3937⟩,⟨(R u82 Z901 82),(R u34 Z2137 34),(R (R Z3118 u123 123) u128 128),Z4026⟩,⟨Z1174,Z2359,Z3542,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4144,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1181 u95 95),Z2369,Z3582⟩,⟨(R u103 Z345 103),(R u98 (R u65 Z1689 65) 98),Z2647,Z3840⟩,⟨Z648,(R u98 Z1948 98),(R u127 Z2850 127),Z3943⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3177,Z4031⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1290 18),(R u127 Z2424 127),Z3651⟩,⟨(R u1 Z426 1),Z1754,Z2693,Z3876⟩,⟨(R (R Z694 u16 16) u30 30),Z2011,(R (R Z2911 u88 88) u128 128),Z3963⟩,⟨(R u18 Z972 18),Z2233,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1415 u27 27) u32 32),Z2499,Z3756⟩,⟨Z521,(R u98 Z1837 98),Z2745,(R Z3907 u107 107)⟩,⟨(R u80 Z759 80),Z2051,Z2966,Z3982⟩,⟨Z1063,Z2276,Z3339,Z4100⟩⟩,⟨⟨(R Z299 u66 66),(R u94 Z1535 94),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨(R Z615 u92 92),Z1903,Z2787,Z3924⟩,⟨(R u96 (R u80 Z822 80) 96),Z2100,Z3003,Z4010⟩,⟨Z1129,Z2333,Z3465,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1201,Z2380,Z3594⟩,⟨Z365,(R u34 Z1719 34),Z2656,Z3854⟩,⟨Z657,(R u103 Z1985 103),Z2874,(R Z3950 u107 107)⟩,⟨Z917,Z2174,(R (R Z3200 u30 30) u61 61),Z4052⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2456,Z3697⟩,⟨(R u65 Z447 65),(R u103 Z1778 103),Z2700,Z3880⟩,⟨Z724,Z2028,(R (R Z2933 u59 59) u61 61),(R Z3970 u107 107)⟩,⟨(R u82 Z1000 82),Z2241,(R u63 Z3269 63),Z4085⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1471 u30 30) u61 61),Z2525,Z3761⟩,⟨(R u91 Z541 91),Z1852,(R Z2750 u125 125),Z3911⟩,⟨(R u96 (R u80 Z806 80) 96),Z2064,Z2972,(R Z3995 u107 107)⟩,⟨Z1070,(R Z2297 u61 61),Z3390,(R Z4116 u107 107)⟩⟩,⟨⟨Z308,(R u96 (R u94 Z1540 94) 96),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z621,(R u34 Z1911 34),Z2794,Z3930⟩,⟨(R u18 (R u1 Z838 1) 18),Z2117,Z3017,Z4016⟩,⟨Z1140,Z2343,Z3491,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1259 u27 27),(R u63 Z2388 63),Z3613⟩,⟨(R u80 Z388 80),(R u98 Z1735 98),Z2678,Z3861⟩,⟨Z664,(R u103 Z1999 103),(R Z2883 u55 55),Z3955⟩,⟨(R u91 Z951 91),(R Z2193 u59 59),(R u94 Z3222 94),Z4057⟩⟩,⟨⟨(R Z190 u66 66),(R u91 Z1381 91),(R Z2460 u16 16),Z3719⟩,⟨Z460,Z1799,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R Z747 u16 16),(R u103 Z2039 103),Z2947,Z3974⟩,⟨Z1025,Z2262,Z3319,Z4091⟩⟩,⟨⟨Z244,(R u94 Z1479 94),Z2541,Z3765⟩,⟨(R u91 Z555 91),(R Z1875 u39 39),Z2757,Z3915⟩,⟨(R u96 (R u80 Z811 80) 96),Z2077,Z2990,Z3999⟩,⟨(R u18 Z1077 18),(R Z2323 u125 125),Z3439,(R Z4120 u107 107)⟩⟩,⟨⟨(R u103 Z330 103),(R u63 Z1568 63),Z2630,Z3829⟩,⟨Z626,(R u34 Z1922 34),(R u127 Z2834 127),Z3934⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2126 34),(R Z3094 u59 59),(R Z4023 u107 107)⟩,⟨(R Z1155 u55 55),Z2356,Z3538,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4158,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1274 91),(R u63 Z2401 63),Z3639⟩,⟨(R u1 Z417 1),(R u98 Z1740 98),Z2682,Z3868⟩,⟨Z668,(R u103 Z2007 103),(R Z2906 u128 128),Z3959⟩,⟨(R u91 Z961 91),Z2224,(R u63 Z3236 63),Z4061⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u80 Z2474 80),Z3735⟩,⟨Z513,(R u98 Z1827 98),Z2732,Z3896⟩,⟨(R u80 Z751 80),(R u103 Z2043 103),(R (R Z2960 u123 123) u125 125),Z3978⟩,⟨Z1052,Z2268,Z3327,Z4095⟩⟩,⟨⟨(R Z270 u2 2),(R u96 (R u94 Z1528 94) 96),(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨Z573,Z1887,Z2768,Z3919⟩,⟨(R u80 Z816 80),Z2088,Z2995,Z4006⟩,⟨(R u82 Z1109 82),(R Z2328 u125 125),Z3460,Z4124⟩⟩,⟨⟨(R u103 Z341 103),(R u34 (R u1 Z1663 1) 34),(R Z2642 u123 123),Z3833⟩,⟨Z632,(R u98 Z1937 98),(R u127 Z2843 127),Z3938⟩,⟨(R u82 Z903 82),(R u98 Z2145 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4027⟩,⟨(R (R Z1176 u88 88) u95 95),Z2361,Z3543,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1186,Z2370,Z3589⟩,⟨(R u103 Z346 103),(R u98 (R u65 Z1692 65) 98),Z2652,Z3841⟩,⟨Z651,(R u98 Z1949 98),(R u127 (R u103 Z2852 103) 127),Z3945⟩,⟨(R u82 Z912 82),(R u98 Z2160 98),Z3194,Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1296 18),(R u127 (R u103 Z2428 103) 127),Z3661⟩,⟨(R u65 Z440 65),Z1766,Z2696,Z3877⟩,⟨(R (R Z695 u16 16) u30 30),Z2025,Z2912,Z3965⟩,⟨(R u18 Z981 18),Z2236,(R u63 Z3265 63),(R Z4082 u107 107)⟩⟩,⟨⟨(R u65 Z226 65),Z1447,Z2511,Z3758⟩,⟨Z525,(R u98 Z1839 98),(R Z2747 u125 125),Z3908⟩,⟨Z768,Z2054,Z2968,Z3985⟩,⟨Z1064,Z2281,Z3341,Z4102⟩⟩,⟨⟨Z300,(R u94 Z1536 94),Z2594,Z3805⟩,⟨Z618,Z1905,Z2788,Z3926⟩,⟨(R u96 (R u80 Z823 80) 96),Z2109,Z3004,Z4012⟩,⟨Z1130,Z2339,Z3467,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,Z2381,Z3595⟩,⟨Z369,(R u34 (R Z1729 u2 2) 34),Z2664,Z3858⟩,⟨Z659,(R u103 Z1987 103),Z2875,Z3951⟩,⟨Z924,Z2175,(R (R Z3201 u30 30) u61 61),(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1322 82),(R Z2457 u16 16),Z3703⟩,⟨(R u65 Z449 65),(R u103 Z1779 103),Z2707,Z3881⟩,⟨Z735,Z2029,(R (R Z2934 u59 59) u61 61),Z3971⟩,⟨(R u82 Z1012 82),Z2242,(R u63 Z3270 63),Z4086⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1472 u30 30) u61 61),Z2537,Z3762⟩,⟨(R u91 Z544 91),Z1860,(R Z2752 u125 125),Z3912⟩,⟨(R u80 Z807 80),Z2065,Z2977,(R Z3996 u107 107)⟩,⟨Z1071,(R Z2299 u61 61),Z3392,(R Z4117 u107 107)⟩⟩,⟨⟨Z314,(R u96 (R u94 Z1541 94) 96),Z2621,Z3826⟩,⟨Z622,(R u34 Z1912 34),Z2802,Z3931⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3071,Z4018⟩,⟨(R Z1151 u55 55),Z2344,Z3495,Z4133⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4155,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u91 Z1262 91),(R u63 Z2392 63),Z3620⟩,⟨(R Z402 u88 88),(R u98 Z1736 98),Z2679,Z3862⟩,⟨Z665,(R u103 Z2000 103),(R Z2884 u55 55),Z3956⟩,⟨(R u91 Z952 91),(R Z2195 u59 59),(R u94 Z3223 94),Z4058⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u91 Z1388 91) u92 92) u95 95),(R Z2461 u16 16),Z3722⟩,⟨Z471,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R Z748 u16 16),(R u103 Z2040 103),Z2948,Z3975⟩,⟨Z1038,Z2265,Z3321,Z4092⟩⟩,⟨⟨Z249,(R u94 Z1481 94),(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R Z560 u107 107),(R u103 Z1880 103),Z2761,Z3916⟩,⟨(R u96 (R u80 Z813 80) 96),Z2080,Z2991,Z4000⟩,⟨(R u18 Z1089 18),(R Z2325 u125 125),Z3445,(R Z4121 u107 107)⟩⟩,⟨⟨(R u103 Z333 103),(R u63 Z1569 63),Z2633,Z3830⟩,⟨Z628,(R u34 Z1924 34),(R u127 Z2837 127),Z3935⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2128 34),(R Z3096 u59 59),Z4024⟩,⟨Z1167,Z2357,Z3539,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1277 91),(R u127 Z2411 127),Z3641⟩,⟨(R u1 Z420 1),(R u98 Z1742 98),Z2690,Z3873⟩,⟨Z669,(R u103 Z2008 103),(R (R Z2907 u88 88) u128 128),Z3960⟩,⟨(R u91 Z963 91),Z2228,(R u63 Z3246 63),Z4062⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u80 Z2479 80),Z3737⟩,⟨Z516,(R u98 Z1828 98),Z2733,Z3897⟩,⟨(R u80 Z752 80),(R u103 Z2044 103),(R (R Z2961 u123 123) u125 125),Z3979⟩,⟨Z1057,Z2269,Z3328,Z4096⟩⟩,⟨⟨Z275,(R u96 (R u94 Z1529 94) 96),(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨Z574,(R u103 Z1892 103),Z2781,Z3920⟩,⟨(R u96 (R u80 Z817 80) 96),Z2089,Z2997,Z4007⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2329,Z3462,Z4125⟩⟩,⟨⟨(R u103 Z342 103),(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3835⟩,⟨Z633,(R u98 Z1938 98),(R u127 (R u103 Z2846 103) 127),Z3939⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4028⟩,⟨(R (R Z1177 u88 88) u95 95),Z2363,Z3553,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
