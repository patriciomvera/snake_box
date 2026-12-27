import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1313185 : Store4 := (node (node (node (node (node (lf 155655) (lf 11584834534455803985946) (lf 123709823778976) (lf 3195211)) (node (lf 7674638247921714299016) (lf 15503843527) (lf 8389501005) (lf 3408249)) (node (lf 319523) (lf 14027448463) (lf 9150688575524852891828) (lf 16912449564)) (node (lf 15906218155) (lf 16711950553) (lf 3383707) (lf 13825065027))) (node (node (lf 5033271307) (lf 68723570860077) (lf 1941733) (lf 3473755)) (node (lf 1269787) (lf 15638012041) (lf 1695919) (lf 3383707)) (node (lf 1876141) (lf 114912858284177) (lf 136905641238745) (lf 16912449566)) (node (lf 97318524510375) (lf 120410684874907) (lf 3490079) (lf 16913031292))) (node (node (lf 24740957921293) (lf 12685025441) (lf 15504007335) (lf 3457383)) (node (lf 14631002250) (lf 129207314800843) (lf 13651122103080490647602) (lf 133050571571216)) (node (lf 7046832169) (lf 16309248211) (lf 139104664527037) (lf 15704342563)) (node (lf 11879686289) (lf 68725718556701) (lf 3408175) (lf 138553095848026))) (node (node (lf 43433863667727) (lf 11953940565911115726914) (lf 1925227) (lf 3482023)) (node (lf 10551960982613844549646) (lf 14832771277) (lf 68727329415253) (lf 16241279000)) (node (lf 96218878664843) (lf 14564352199) (lf 8658067553) (lf 126455514972206)) (node (lf 7852171315) (lf 6510338079) (lf 3522875) (lf 128658296356966)))) (node (node (node (lf 13020446858) (lf 103916399648923) (lf 106993846205060452603936802) (lf 3408207)) (node (lf 10109185075051814354963) (lf 5973286983) (lf 139104127639757) (lf 3506553)) (node (lf 1368227) (lf 5436465225) (lf 8121147495) (lf 12482723870)) (node (lf 8707709976289488486540) (lf 1117015867454554312) (lf 3490065) (lf 15033172035))) (node (node (lf 5033517067) (lf 12685107381) (lf 65427989127207) (lf 3375457)) (node (lf 50029859676187) (lf 58829174317131) (lf 7315529777) (lf 3506559)) (node (lf 56628003282983) (lf 941365585509941392) (lf 136905574121688) (lf 1597475)) (node (lf 11745419407) (lf 120960977551514) (lf 3227941) (lf 126457662455886))) (node (node (lf 95117487743115) (lf 12617908384) (lf 7047274569) (lf 3359083)) (node (lf 51131384602653) (lf 1679437) (lf 134706483716275) (lf 245784)) (node (lf 11342766217) (lf 6241820755) (lf 139104597278908) (lf 16643981347)) (node (lf 32439150206995) (lf 139103322218715) (lf 3522863) (lf 128657893703776))) (node (node (lf 95667176464522) (lf 1679561) (lf 1630362445917274154) (lf 3391859)) (node (lf 18144022470673) (lf 14832738445) (lf 112434528969722038816768052) (lf 1335324)) (node (lf 102816082649227) (lf 14497235142) (lf 3162371) (lf 138550143057966)) (node (lf 93091568025198314593337364) (lf 1843297) (lf 3547567) (lf 133056611369066)))) (node (node (node (lf 1122313) (lf 103366643826858) (lf 8929260084949279064226) (lf 3539279)) (node (lf 29139004497941) (lf 99135754527527676485877768) (lf 1135037413930598572) (lf 3375485)) (node (lf 10773348927599370633250) (lf 6510223437) (lf 66528440295513) (lf 14630469662)) (node (lf 34637904994343) (lf 12765570287955625001034) (lf 3473689) (lf 15436636262))) (node (node (lf 10403045515) (lf 139100906021037) (lf 13208400238713586335782) (lf 3490145)) (node (lf 50031738724379) (lf 58829174300683) (lf 1657384043480219696) (lf 9663922192)) (node (lf 11745435815) (lf 63228026200147) (lf 68727329366109) (lf 14630469667)) (node (lf 3288719401) (lf 68725987057755) (lf 3162407) (lf 138552290541646))) (node (node (lf 1171471) (lf 614467) (lf 8121032745) (lf 3178861)) (node (lf 85837127537679366701088780) (lf 5167996941) (lf 134156727894194) (lf 1597464)) (node (lf 1044931881915957384) (lf 102762974726248130400632852) (lf 1056863) (lf 102266258800686)) (node (lf 11289920812058490978322) (lf 139103322218701) (lf 3326257) (lf 15436914790))) (node (node (lf 26939175854089) (lf 1026937276964864194) (lf 15906726059) (lf 3539315)) (node (lf 53328528793617) (lf 44535523139599) (lf 136905641320661) (lf 13825064988)) (node (lf 8633859947400709554314) (lf 66526426865689) (lf 3260675) (lf 119859250413626)) (node (lf 1098981675319574676) (lf 106390194929471084095471648) (lf 3293509) (lf 138554706460786)))) (node (node (node (lf 11275468937) (lf 1548349) (lf 893029) (lf 3391829)) (node (lf 48932092846089) (lf 14564335817) (lf 1925327) (lf 3473789)) (node (lf 1417385) (lf 6510223377) (lf 113643749955258445950943320) (lf 15435874334)) (node (lf 11142112670088899674150) (lf 12765570287405265141786) (lf 3359007) (lf 16241942642))) (node (node (lf 13624369291) (lf 4228341807) (lf 128108608643271) (lf 3342691)) (node (lf 50031738740763) (lf 113813212455051) (lf 65428794531939) (lf 119856431841296)) (node (lf 1384489) (lf 12470512450370236071954) (lf 14020102025498824900668) (lf 1335397)) (node (lf 11215841098488869093392) (lf 68725718605853) (lf 3162411) (lf 126458467762266))) (node (node (lf 25840603766799) (lf 1663171) (lf 136904835670185) (lf 3375473)) (node (lf 10551816850933027127310) (lf 14027432139) (lf 2007157) (lf 827416)) (node (lf 58827831877675) (lf 14832836821) (lf 778303) (lf 119858445107246)) (node (lf 1089973376486105250) (lf 1135028616763703500) (lf 3359035) (lf 16643981413))) (node (node (lf 82209907429036952849055752) (lf 12027628456416746422278) (lf 1941613) (lf 3162487)) (node (lf 53328528744465) (lf 12322848423588720590862) (lf 139104933028053) (lf 15435874332)) (node (lf 4094042157) (lf 66526426767385) (lf 3449251) (lf 128655343566906)) (node (lf 66524279021593) (lf 123709890896033) (lf 3342663) (lf 66524279021593))))) (node (node (node (node (lf 9518817198302440800262) (lf 11584825526706189451290) (lf 123709555343520) (lf 3244363)) (node (lf 3422773267) (lf 1035941177416278210) (lf 8389500973) (lf 3424633)) (node (lf 352291) (lf 13893198023) (lf 9298262528114529304756) (lf 286750)) (node (lf 12685025453) (lf 16711885001) (lf 3326221) (lf 13826023502))) (node (node (lf 1812062219) (lf 68723570860061) (lf 2007269) (lf 3490139)) (node (lf 17044376608787) (lf 8560262142083443769480) (lf 128658297176238) (lf 3408255)) (node (lf 1876149) (lf 123709085573265) (lf 136905574121688) (lf 11677319203)) (node (lf 11879702699) (lf 120960977617098) (lf 3522847) (lf 119860592590926))) (node (node (lf 42333143965709) (lf 12617908384) (lf 1044962122311188646) (lf 3506535)) (node (lf 14631256219) (lf 120410416439435) (lf 13651122103080490516530) (lf 136349106503696)) (node (lf 7046897705) (lf 1089990970819895490) (lf 139104664395965) (lf 15704809578)) (node (lf 11879653521) (lf 68725718491165) (lf 3440943) (lf 15033213024))) (node (node (lf 96216999387275) (lf 1646787) (lf 59930565173291) (lf 3506545)) (node (lf 10551960982613777399822) (lf 15906513101) (lf 68727329415221) (lf 16643981336)) (node (lf 102815948431499) (lf 1777875) (lf 1056889) (lf 128654538260526)) (node (lf 4094107701) (lf 6376087631) (lf 3211583) (lf 133056342933606)))) (node (node (node (lf 2617368583) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3440975)) (node (lf 1220629) (lf 7047028807) (lf 139104127639725) (lf 3539321)) (node (lf 1400995) (lf 44535523123217) (lf 7986896999) (lf 548894)) (node (lf 1433647) (lf 1794139) (lf 3522833) (lf 15033983072))) (node (node (lf 9597722763) (lf 12685107373) (lf 57731273252903) (lf 3408225)) (node (lf 32437539397651) (lf 58829979623499) (lf 8657903665) (lf 3539327)) (node (lf 56628003266567) (lf 1008921229322190992) (lf 16712007896) (lf 1335363)) (node (lf 792729753094504590) (lf 990912328639266970) (lf 3260709) (lf 128656685744206))) (node (node (lf 112709673787531) (lf 1441952) (lf 7047274537) (lf 3391851)) (node (lf 33537050976269) (lf 5436448843) (lf 134706483585203) (lf 1335320)) (node (lf 15637749927) (lf 6241853525) (lf 139104060407996) (lf 16644333688)) (node (lf 63225878454323) (lf 139103053766869) (lf 3211569) (lf 133055940280416))) (node (node (lf 113259362508938) (lf 1745097) (lf 1630361895557480490) (lf 3424627)) (node (lf 53328528793629) (lf 8707854109071898132620) (lf 112434676543674628493180980) (lf 11677319196)) (node (lf 129205167055019) (lf 1777753) (lf 3187075) (lf 12482797626)) (node (lf 12685058227) (lf 53332690018385) (lf 3178821) (lf 136355146301546)))) (node (node (node (lf 13745036271623) (lf 103366643826842) (lf 8929278099347788546210) (lf 3162451)) (node (lf 46731190542357) (lf 14027399367) (lf 1067481769849749676) (lf 3391869)) (node (lf 1384611) (lf 5436448785) (lf 66528440295481) (lf 15033171998)) (node (lf 34637770743847) (lf 12765570287955625000986) (lf 3522841) (lf 15704342595))) (node (node (lf 11476787339) (lf 16980091061) (lf 13208400238713586106406) (lf 3514795)) (node (lf 32437673615379) (lf 99739700883462732043010058) (lf 1657395038864932912) (lf 95667175669776)) (node (lf 15503532199) (lf 63227623530515) (lf 68727329235005) (lf 14631067738)) (node (lf 3288719377) (lf 53332555816989) (lf 3211559) (lf 123159932829786))) (node (node (lf 17043571204103) (lf 680003) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 134156727763122) (lf 13825064984)) (node (lf 1400875) (lf 14564368595) (lf 1056831) (lf 11677491246)) (node (lf 12550840499) (lf 1008927827197329612) (lf 3162419) (lf 15704342629))) (node (node (lf 44533509398537) (lf 1630279) (lf 15772442827) (lf 3277173)) (node (lf 18143888220177) (lf 44535523106831) (lf 136905641320629) (lf 14630469660)) (node (lf 1417261) (lf 66526963769417) (lf 3293443) (lf 123157785346106)) (node (lf 1466535) (lf 106390194929471083827036192) (lf 3342661) (lf 138555109113976)))) (node (node (node (lf 13422952585) (lf 33539064504349) (lf 958565) (lf 3359067)) (node (lf 10330573028833030774804) (lf 15638077641) (lf 1925295) (lf 3506557)) (node (lf 1482921) (lf 123709085573325) (lf 113643749955258445950943288) (lf 15704342558)) (node (lf 11142112670088899674126) (lf 121510733439179) (lf 3408159) (lf 16643981379))) (node (node (lf 13624500363) (lf 4228341791) (lf 15638257863) (lf 3359079)) (node (lf 50031738707987) (lf 129207314784459) (lf 64329148555315) (lf 123154966773776)) (node (lf 3288670247) (lf 14698586323) (lf 14020102025498824769596) (lf 1876131)) (node (lf 11879702701) (lf 68725987057749) (lf 3244331) (lf 128657491050586))) (node (node (lf 43432789811215) (lf 1728707) (lf 1117020816129425608) (lf 3408241)) (node (lf 10551960966121102983182) (lf 14832738507) (lf 68727597867123) (lf 1875992)) (node (lf 58827831894059) (lf 16443449557) (lf 1720445434319323198) (lf 123156980039726)) (node (lf 1482805) (lf 1135030266232471756) (lf 3391803) (lf 16644874360))) (node (node (lf 97317584773263) (lf 12027736542807803314182) (lf 8389501035) (lf 3252619)) (node (lf 15100813457) (lf 12322848423038629232654) (lf 139104933028021) (lf 15704342556)) (node (lf 7315267629) (lf 15101272277) (lf 3482023) (lf 133053390143546)) (node (lf 1531963) (lf 123709622460577) (lf 3375433) (lf 1531963))))) (node (node (node (node (lf 1335435) (lf 11584834533905444192282) (lf 1859683) (lf 3490125)) (node (lf 5570256915) (lf 1646665) (lf 7315497005) (lf 3449251)) (node (lf 417827) (lf 936862535504150670) (lf 9298276040562678857908) (lf 1335326)) (node (lf 15906250925) (lf 136904298930389) (lf 3375377) (lf 14630469699))) (node (node (lf 5033287691) (lf 68723570810909) (lf 1892455) (lf 3539291)) (node (lf 17044376608779) (lf 1663051) (lf 7315726417) (lf 3441023)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 16712106216) (lf 11678277678)) (node (lf 11879702695) (lf 990912328639266970) (lf 3178789) (lf 123159127523406))) (node (node (lf 42334217707533) (lf 1540272) (lf 1908841) (lf 3539303)) (node (lf 33537051025421) (lf 129207314768011) (lf 13651122102529593851954) (lf 138548129792016)) (node (lf 7046766601) (lf 1744981) (lf 139104597410012) (lf 16241279011)) (node (lf 797232803100295312) (lf 123709890978005) (lf 3457327) (lf 15369764960))) (node (node (lf 113809185431691) (lf 1679555) (lf 1630362445917470794) (lf 3539313)) (node (lf 1318945) (lf 14027432077) (lf 68727597867093) (lf 16912449560)) (node (lf 129205167038635) (lf 1777863) (lf 8658034785) (lf 133052584837166)) (node (lf 7852204085) (lf 6376087583) (lf 3309887) (lf 136354877866086)))) (node (node (node (lf 4764852231) (lf 102816351084699) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 15944596496403) (lf 4899528713) (lf 130307900154029) (lf 3187075)) (node (lf 1466531) (lf 6510223439) (lf 1684412239321120870) (lf 1597470)) (node (lf 26941189349415) (lf 51133398278219) (lf 3490067) (lf 1597541))) (node (node (lf 10403029131) (lf 16980091067) (lf 65427854647335) (lf 3440993)) (node (lf 50029725442067) (lf 58829979639883) (lf 1657395038865129552) (lf 9663873040)) (node (lf 10846892702916925472774) (lf 1008921229322158224) (lf 136905574121688) (lf 1597603)) (node (lf 1450033) (lf 120410617757850) (lf 3309861) (lf 133054732320846))) (node (node (lf 112161729912970) (lf 1597507) (lf 66527500755017) (lf 3441003)) (node (lf 51131384569877) (lf 6241755211) (lf 133605898215603) (lf 11677319192)) (node (lf 15637815465) (lf 7852466261) (lf 1139544861982818492) (lf 16912449571)) (node (lf 63225878437907) (lf 139103053766861) (lf 3244337) (lf 136354475212896))) (node (node (lf 113261375783055) (lf 1876169) (lf 15906726115) (lf 3473779)) (node (lf 18144022437905) (lf 1695823) (lf 112434676557187076642734132) (lf 12482723868)) (node (lf 129205167022219) (lf 66526963769429) (lf 3195139) (lf 13087752250)) (node (lf 16443154611) (lf 106390194929471084095537232) (lf 3195205) (lf 138554169589866)))) (node (node (node (lf 22541666230281) (lf 103366643761306) (lf 827491) (lf 3277139)) (node (lf 46732801187861) (lf 15638012103) (lf 1135037413527748780) (lf 3416479)) (node (lf 1417379) (lf 6510223433) (lf 66528306077785) (lf 827422)) (node (lf 25841409253391) (lf 12765570287955624935450) (lf 3391773) (lf 15705071722))) (node (node (lf 13624270987) (lf 16980091053) (lf 13208400238163494748198) (lf 3539297)) (node (lf 50029859659795) (lf 99740291233316286277107722) (lf 1657395038596497456) (lf 102264245534736)) (node (lf 15503581351) (lf 63228026183699) (lf 68726792364093) (lf 15033172003)) (node (lf 3288702993) (lf 51133398294557) (lf 3309863) (lf 14630559834))) (node (node (lf 25839664226311) (lf 811075) (lf 136904835915977) (lf 3309933)) (node (lf 85837127663781805736280076) (lf 7315628109) (lf 1099011914909499570) (lf 14630469656)) (node (lf 32438747504683) (lf 14832804051) (lf 974943) (lf 13087653934)) (node (lf 16308936883) (lf 1135030266232520916) (lf 3326259) (lf 15705350250))) (node (node (lf 82209907429036952849072140) (lf 56630151028807) (lf 15772442795) (lf 3309941)) (node (lf 53328528777241) (lf 12322848423588720623686) (lf 139104664576213) (lf 15033171996)) (node (lf 3288703019) (lf 53332287234073) (lf 3326211) (lf 15369453626)) (node (lf 1458342) (lf 106390194929469984315408416) (lf 3211591) (lf 1458342)))) (node (node (node (lf 13423149193) (lf 68723570860085) (lf 1876195) (lf 3391835)) (node (lf 10330573028833030774792) (lf 15638143177) (lf 1892559) (lf 3539325)) (node (lf 1876137) (lf 114912858316945) (lf 113643749955258445950812216) (lf 16241279006)) (node (lf 11142112670088899641358) (lf 121510733439131) (lf 3440927) (lf 16644595832))) (node (node (lf 7453250302387237781643) (lf 4228243487) (lf 15638257831) (lf 3408231)) (node (lf 120409073868939) (lf 120410282221707) (lf 65428660183123) (lf 126453501706256)) (node (lf 3825541159) (lf 16309199059) (lf 14020102025498287898684) (lf 15435874339)) (node (lf 11879702697) (lf 68725987057741) (lf 3309867) (lf 133055537627226))) (node (node (lf 43433863553039) (lf 1859779) (lf 1117020816129425576) (lf 3441009)) (node (lf 10551960982613844549658) (lf 15906480331) (lf 66528306159701) (lf 15435874328)) (node (lf 90067113590792198824411146) (lf 14564368533) (lf 8658067577) (lf 11677769774)) (node (lf 3825639475) (lf 6510338139) (lf 3473723) (lf 16912449637))) (node (node (lf 97317584773261) (lf 13893181639) (lf 7315742797) (lf 3309943)) (node (lf 15033704592) (lf 114912858300615) (lf 136905641074869) (lf 16241279004)) (node (lf 11879686315) (lf 16711885013) (lf 3514795) (lf 136351925076026)) (node (lf 11584834534455804051498) (lf 123709823844560) (lf 3457353) (lf 11584834534455804051498))))) (node (node (node (node (lf 1597579) (lf 103916399648939) (lf 63229100089443) (lf 3359055)) (node (lf 5570453523) (lf 5436416071) (lf 110016824868412175078228012) (lf 3473785)) (node (lf 811043) (lf 1712209) (lf 8121147507) (lf 11677319198)) (node (lf 15906349229) (lf 136904298930377) (lf 3457297) (lf 14631329882))) (node (node (lf 5033385995) (lf 68723570745373) (lf 65427989127239) (lf 3318163)) (node (lf 32437673631771) (lf 50033081294923) (lf 7315726385) (lf 3473791)) (node (lf 1368103) (lf 123709085524113) (lf 16712106200) (lf 12483584058)) (node (lf 11745452199) (lf 120960977617050) (lf 3195173) (lf 15369617486))) (node (node (lf 9887797121270329483274) (lf 1540256) (lf 8121032807) (lf 3211625)) (node (lf 51129237069837) (lf 8634004080183119200394) (lf 134706483716307) (lf 229400)) (node (lf 11879653543) (lf 5973385299) (lf 139104597409980) (lf 16241680498)) (node (lf 1466419) (lf 123709890977997) (lf 3506479) (lf 126458870415456))) (node (node (lf 113811198697611) (lf 1745091) (lf 1630362445917470762) (lf 3359091)) (node (lf 18144022470681) (lf 15906611405) (lf 68727597867061) (lf 245788)) (node (lf 129204227498123) (lf 1728711) (lf 1056865) (lf 136351119769646)) (node (lf 7852236853) (lf 6375989279) (lf 3350935) (lf 138553901154406)))) (node (node (node (lf 4765048839) (lf 846779546229620890) (lf 8634112179769926238370) (lf 3490127)) (node (lf 46731190509587) (lf 5973352521) (lf 139104127393965) (lf 3219847)) (node (lf 1859747) (lf 5436465169) (lf 2039929) (lf 13825064990)) (node (lf 26941189349391) (lf 52232909905995) (lf 3424537) (lf 1876163))) (node (node (lf 11476770955) (lf 139100906021045) (lf 13208400238713586335814) (lf 3473761)) (node (lf 32437539397643) (lf 50033081278475) (lf 1657395038865129520) (lf 9663905808)) (node (lf 10847144904496058220550) (lf 1728595) (lf 2072701) (lf 13825761358)) (node (lf 3288719405) (lf 1810525) (lf 3326245) (lf 136353267253326))) (node (node (lf 112161729937549) (lf 581699) (lf 8121032777) (lf 3457387)) (node (lf 51131384569869) (lf 7315497035) (lf 134156727894226) (lf 12482723864)) (node (lf 15637749897) (lf 7852499029) (lf 1056887) (lf 16912769148)) (node (lf 11289668610479358230546) (lf 139103322218709) (lf 3309873) (lf 138553498501216))) (node (node (lf 1187857) (lf 1745101) (lf 15906726091) (lf 3506547)) (node (lf 53328528793625) (lf 44535523139655) (lf 139104933028083) (lf 1597468)) (node (lf 8633913991695816810658) (lf 53332287332377) (lf 3227907) (lf 113262180548666)) (node (lf 16443220149) (lf 106390194929471084095537184) (lf 3227973) (lf 136355683172466)))) (node (node (node (lf 40133852274697) (lf 102816283967642) (lf 860261) (lf 3342675)) (node (lf 1736853) (lf 13490512009) (lf 1925351) (lf 3441021)) (node (lf 1482915) (lf 5436416017) (lf 66528306077753) (lf 1875998)) (node (lf 34637770711055) (lf 12765561280206010400794) (lf 3522845) (lf 16241279043))) (node (node (lf 11476885643) (lf 1135011022429913260) (lf 15638257891) (lf 3162467)) (node (lf 32437673615371) (lf 120410416455883) (lf 1990771) (lf 113259361976336)) (node (lf 1035923583082487970) (lf 12470404363979179180050) (lf 14020102025498824900700) (lf 15033720928)) (node (lf 3288670225) (lf 51133398229021) (lf 3326247) (lf 15369715802))) (node (node (lf 43431850270727) (lf 1630403) (lf 136904835915945) (lf 3285391)) (node (lf 85837127663781805736230924) (lf 100344827939109294114947084) (lf 133605831098546) (lf 15033171992)) (node (lf 58827026571307) (lf 16443416787) (lf 974911) (lf 113261375242286)) (node (lf 16308986035) (lf 1135030266232520908) (lf 3391797) (lf 16242221170))) (node (node (lf 82209907429036952849072136) (lf 56630151012359) (lf 1062978719843958954) (lf 3342709)) (node (lf 53328528777233) (lf 12322848423588720623630) (lf 139104664576181) (lf 1875996)) (node (lf 4094009387) (lf 66526963769369) (lf 3350935) (lf 126456320278586)) (node (lf 66524279119897) (lf 123709890961569) (lf 3293511) (lf 66524279119897)))) (node (node (node (lf 1138699) (lf 33539064438813) (lf 1908965) (lf 3440987)) (node (lf 84628054252200188107194376) (lf 14564270217) (lf 1892527) (lf 3359103)) (node (lf 1482925) (lf 123709085573321) (lf 113643749955258445145505848) (lf 16643981342)) (node (lf 11142112669538808283150) (lf 121510733373595) (lf 3473695) (lf 16912449603))) (node (node (lf 15944059559947) (lf 1432179320012783646) (lf 15504007367) (lf 3424615)) (node (lf 12483518602) (lf 129206375243915) (lf 13651122103080490647634) (lf 128652524994576)) (node (lf 3825606697) (lf 133605361361107) (lf 139104664527069) (lf 15436374118)) (node (lf 11879702673) (lf 68725987057693) (lf 3359023) (lf 136354072559706))) (node (node (lf 25840603750407) (lf 696393) (lf 1049465172316979368) (lf 3457393)) (node (lf 86441664369572614550798350) (lf 13758980237) (lf 66528306159669) (lf 15704342552)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 1056893) (lf 15369355310)) (node (lf 4094074931) (lf 6510338127) (lf 3506491) (lf 16913309820))) (node (node (lf 114910844690577) (lf 15503794375) (lf 7315742765) (lf 3375481)) (node (lf 1335331) (lf 14027448519) (lf 9298276040563618513076) (lf 16643981340)) (node (lf 12684992683) (lf 15101272265) (lf 3547567) (lf 138550948364346)) (node (lf 11584834534455804051482) (lf 123709823844512) (lf 3162443) (lf 11584834534455804051482))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a3fac34106d1 0x121a3fbc6bb0366 0xf7c17a47f98832 0x95421747fb861a) (w 0x41c21847fd849e 0xa6413847ff8202 0x200e284842e9003 0x18ea402c0590335)) (q (w 0x1a842cc48078d42 0x1f1c22387cc9013 0x20361bb86dc9017 0x1672407c03300d1) (w 0x1f1a408c63f0d0a 0x1a0a406c7e5101a 0x1a1432e48138d0a 0x1a842df48158d06))) (q (q (w 0x1a0c342862c8b7f 0x111c2848518902f 0x206e40486289033 0x1a7c2ad481d81c2) (w 0x1a84314481f8b02 0x208e350869e9043 0xfcc412c55b0c52 0x10bc403867e904f)) (q (w 0x20a628484471032 0x1af22ecc6a10bb1 0x15ec320482b8632 0x156c411867e905b) (w 0xb0616083a29047 0x2002417c3410745 0x1a8432c483185b2 0x168a41ac69f1067)))) (q (q (q (w 0x18cc2c448378afe 0x20e62df86588b13 0x156a41dc1d70421 0x15fc355483d8d52) (w 0x167a41fc5a30ab6 0xfca420c5c50cc2 0x37a07cc31901f2 0xf8438848438172)) (q (w 0xf94389484587ba 0x66a422c8450f66 0x1c1c384884782b6 0x174e34685d29093) (w 0x212e08881d10b4a 0x1574273821d0a71 0x6c422884ae843b 0x213e419863a909b))) (q (q (w 0x111c2198851895a 0x214e284855d08f6 0x67242ac84101bd 0x20c22e1c23d0b86) (w 0xe9c1ff840106a6 0x1a5431548578752 0x160434848598d26 0x2176319863090b7)) (q (w 0x183a306c6610c19 0x217e2e3860f8c66 0x186a430c81b07e1 0x218e314861b8d42) (w 0x176a432c57d0bbd 0x21a62cd88678d2a 0x22432c8650c45 0x1a42399c7870e66))))) (q (q (q (q (w 0x1e8400447878c36 0x1e2c004486b8e9e 0x1c9c004486d8e6e 0x60c11b47278eda) (w 0x21c6123824b10df 0x984439c5770be5 0xc7c13848758b5e 0xffc20183d1079e)) (q (w 0x21e6352855a90ef 0xf3c138487b8af2 0x614124487d87a2 0xea243fc2350a96) (w 0x1712440c3cd056e 0xc6c13848838af6 0x221e00380be910b 0xe8a39dc73b0011))) (q (q (w 0x1512444c25904b6 0x20c4445c4210846 0x22361e484010746 0x12d42ccc8330b31) (w 0x12d42bf8664911f 0x224e33086a69123 0x17222e2c55b0b8a 0x6ec12448958afe)) (q (w 0xf341384897846a 0x226e34a86929133 0x49244ec57d0b41 0x18c41f8489f8296) (w 0x6ec092457d8afa 0x1f7c3a787691143 0x228c0de87689147 0x22962f582609147)))) (q (q (q (w 0x229e21084230a8d 0x1d3e3ef874f0249 0x16ba454c2350491 0x149a2bbc1110aee) (w 0x6f445045af89de 0x9140be82109143 0x13cc44f48ab8456 0x424293852b0846)) (q (w 0x84c01b8210913f 0x22be27784d0915b 0x181a458c85b0c0d 0x22d631488b38d42) (w 0x167a45bc6950c39 0x22ee17c88b98c1a 0x22f62b0855d0f99 0x22fe2b185670f99))) (q (q (w 0x1d6c09288a11151 0x22a639b87c50f9e 0x2306084810d03e9 0x694461c1eb03e9) (w 0xf2462c8c11142 0x8ec3a848c78186 0x8e438448c98e0e 0x2282465c8c9047a)) (q (w 0x228646081351186 0x23063ab83e70e0d 0x1efa466c2c30745 0x10ca467c71f07ca) (w 0x234e38c88d1888e 0x235638f83e70f5d 0x111c469884f0969 0x1d5400448d38e32)))))) (q (q (q (q (q (w 0x183417c48d78e4a 0x1e0c397800891b3 0x1f1c1f087188e5f 0x1c74203871a91b7) (w 0x237e20387c891bb 0x238646e83e10f96 0x238e38b83e10f89 0x1cde39b83e10e09)) (q (w 0x234e38f850911a5 0x239637a80a90f65 0x239e20e8423099d 0x674474c84101c1) (w 0x42409b48eb847a 0x1c6405386f8826f 0x18cc35448ed8eee 0x20fc07045a18b42))) (q (q (w 0x23c60e9821091df 0x108c29248f38452 0x15ec32f48f5883e 0x1f3c1dc87b28af7) (w 0xb8c24a465f8dea 0x1a8432448f78842 0x80247cc67f0c93 0x12ba47dc22302b6)) (q (w 0x1a1433548fd9072 0x2406350866691ff 0x216c33349038cb2 0x147a482c53b10b7) (w 0x15e434b49078cfe 0x1a022bcc6830a76 0x1a342b449099136 0x44400185a51217)))) (q (q (q (w 0x243e26d871e921b 0x19fa488c6950cd1 0x1302489c4c11202 0x18f22c0c5810cce) (w 0x1c82333c6690d2a 0x15a40014669921e 0x226c32d45698ad6 0x243e26c85388ad7)) (q (w 0x170248ac4db0985 0x176e2ed89178d2a 0x91248cc35507b5 0x56c3b3491b846e) (w 0x15fc2f0491d8efa 0x178611186f28aff 0x1046087841d0821 0x14da48fc5d90d21))) (q (q (w 0x85c3b94921877e 0xc640d984b49247 0x20cc30349258aa2 0xf7c1f0870e8c0f) (w 0x1e941f387129067 0x13642a248339066 0x22661e58898924f 0x23f40cd49298746)) (q (w 0x15642a8875b0fee 0x21b41f0870c91fb 0x140239bc7370012 0x7b42a4492b86b6) (w 0x12fc23c8926925b 0x1d6c1f08706925f 0x1f241f0871a9263 0x24d6330864e9267))))) (q (q (q (q (w 0x7bc2a245dd8bba 0x7bc28049378a96 0x11a249cc54b0a8a 0x1774100493b82b6) (w 0x1a54325446988d2 0x8042ee8466927b 0x24fe11685488bbb 0x11ac33586850c99)) (q (w 0x15fc0fe466b897e 0x250e2bd89249283 0x192a41cc8390335 0x1564235819b122e) (w 0x245e11682148c97 0xeb24a2c35f0a95 0x184a4a3c25904b6 0x1a342ff46138d1a))) (q (q (w 0x98415985eb0bff 0xa5c14a81509293 0x253623d853c9297 0xeb24a7c37b04e1) (w 0x11ec25949518682 0x2556342863e92a7 0xff24abc3c704e1 0x9c24acc37b078a)) (q (w 0xadc138495b86b2 0xdec1bf827092bb 0x25861c3827092bf 0x5424abc3c512ad) (w 0x15642ee4963888a 0x25960bf81aa8bbb 0x130a4b3c1c7042d 0xbf41b44905920a)))) (q (q (q (w 0x24be497846492d3 0x25ae22284d90a45 0x14aa4b6c4450a55 0xc7c442496f829a) (w 0x172644885c8910b 0x1b2e36886cb0011 0xda2368c1ad0495 0x714125489185fe)) (q (w 0x12d24b8c11b023e 0x242c2f549738cba 0x4c2f5c2610006 0x274049808d002e) (w 0x103a04ec0f30136 0x1412485c49f0936 0xf624bac54303de 0x44c0044977845a))) (q (q (w 0x25e60ad85dc8227 0x25ee20182e107fd 0x10c44bec12703e9 0x26060eb821692ff) (w 0x8524c1c183048d 0x21d408849858456 0x260e4c1824a930f 0xffa4c4c29b0a55)) (q (w 0x152a4c5c4010532 0xd6c2a2498d8432 0x103e20e840e931f 0x26463ab83df0eb5) (w 0xf561ea826f07ad 0x198a1ebc31907e5 0xd7c26749938c66 0xcfe19f83a7132b))))))) (q (q (q (q (q (q (w 0x15224cbc16d1301 0x206c1f749998792 0x26761d7899b81ba 0x25444cfc3a30142) (w 0xb6c1d349a18682 0x75c26b49a3875a 0x269e34a859a934b 0x26a607d83250801)) (q (w 0x1a8a4d5c82507dd 0x156c4d6c391116e 0xa9c15785ea935f 0x26c60c38544855f) (w 0xe9c1d18039058d 0x7b426585009367 0xbdc45a83ec936b 0x11ec23249b7861a))) (q (q (w 0x2e411d80dc9373 0x269e4d3861c9377 0x26f605c83951376 0xe524b0c38512c1) (w 0x18824dfc2ad0152 0x11ac1c8864f0cc2 0x7bc108464f855a 0x206c1f949c183da)) (q (w 0x3724e2c0df1387 0x1b1a4e3c23b014e 0x37a4e4c6ad01d2 0x1d422d0c55b0b42) (w 0x264c31849cb83ae 0x27360eb84d09327 0x273e22483150959 0x21d6088834d10e9)))) (q (q (q (w 0x22d61f988b505e9 0x274617b88b901c1 0x149a4e1c9c301b9 0x12b24e9c4f106fa) (w 0x3d437549d5861a 0x276641f80dc93af 0x92a4edc37707dd 0x51c09b49dd8386)) (q (w 0x27862b3875a93bf 0x1d9c278852712c2 0x20fc4dd49e38ac6 0x2796351855a907f) (w 0x278e3aa875f13c5 0x1c1c3a888cb107d 0x279e1d986ea907f 0x27a6349869513c9))) (q (q (w 0x20435949eb8a6e 0x1a4c34a86a293db 0x17ce2f9826093df 0x1c1c1f280ef107d) (w 0x156c4498640907f 0x20fa320c4471006 0x1b343b3850903ae 0xd6c1be875b09a6)) (q (w 0x1d543af836912be 0xfb241fc76104de 0x133a410c69f1042 0x213c217489388da) (w 0x27bc29e49f1895a 0xa0c41f49f38ab6 0x20fe3ac84990eaa 0x8144fac57f0d55))))) (q (q (q (q (w 0x247c29e49f78ab6 0x1d44465822303fe 0x2840e38009017a 0x27e639287550dd6) (w 0xf2c1af876909a6 0x20fc1d683a3075e 0x12b21e5c46f08f2 0x1d842238819102a)) (q (w 0x27ee11186ea907f 0x200a4fec46d09ad 0xc1c1fe49ff909e 0x156c4f785389403) (w 0x280e11181fe93df 0xfb241fc30d107d 0x1d42502c4ad1326 0x281e10c82230422))) (q (q (w 0xc343fd86070959 0x278c24b83ca9413 0xdac29543cb84de 0xda2505c44513c7) (w 0xfb41b58a0d8506 0x1d5424c8757061a 0x14dc34986950c56 0x1da42af84cf09b2)) (q (w 0x28461b58368941f 0x232c07780b91385 0xda41b586cd0e0e 0x283a4e1c75107ba) (w 0xec41ee847908da 0xf2c13884890ed2 0x2812507c75f0eaa 0x149c292836b088a)))) (q (q (q (w 0x28561c085269427 0x141450bc38107f9 0x1d6c449875f03da 0x122417382e3141e) (w 0xf2c3af875504e2 0x208e41188189127 0x46c507c13703e9 0x224e44989fc9433)) (q (w 0x10ba4fec1d71195 0xe8c3ac4a1b92aa 0x9c417382dd1126 0x125c3af87550796) (w 0x159c2658a128797 0x18ac1b583ec9127 0x1a4c34a81f5113e 0x224c26884d90a6e))) (q (q (w 0x11b424c8757061a 0x1a4e2b383cb08f2 0x1a4a449c86307e1 0x122424687690762) (w 0xd5c293448d87ba 0x123413883530d27 0x12361e587550ebe 0x2814509c3770d99)) (q (w 0xf7424c8757061a 0x1da41d887670ace 0x1d9c22384790912 0x12363b0875b091a) (w 0x1d7c246833d04e1 0x1d62246c3cb0eaa 0x12361e5848d0682 0x287617382e307f9)))))) (q (q (q (q (q (w 0xcf41c08a1f84e2 0x9c44b086929443 0xf2c510848c8d27 0x21ea510c75f0eaa) (w 0x20644e086831196 0x14243af84d90a0a 0x26a4359487b8ece 0x1a8432c84ad061e)) (q (w 0x75c465855b0d3e 0x1d641f1887b09a2 0x1d9c22385090682 0x1d5c511c36b04de) (w 0x11b424c847107fa 0x1d9c2b183cb08f2 0x289617182e70912 0x123241ac8350ab5))) (q (q (w 0x28863b08a21144a 0xffc512c0fb0651 0xd5424c8a2787fa 0x1d7c510827106a6) (w 0xf2e24683cb0eaa 0x232a246c0e50491 0x111c4014a21845a 0x28ae29387669453)) (q (w 0x982516c4570a55 0x15ac29b45ef8bde 0x3941f94a2f895a 0xf2e24b83ca9463) (w 0x1d540eb82831385 0x12643ab830d09ae 0x270e0eb89c29467 0x136429d8a070dd5)))) (q (q (q (w 0x18cc34d89c309a6 0xf741d883ed0c62 0x13bc4e184d2946b 0x11d41418a350ed2) (w 0x1d54506836b1466 0x270e24c8757061a 0x1c1a519c4ef0a89 0xdac1f489911342)) (q (w 0x3d42ab8755141a 0x26442ad4a358d9a 0x2f40044a3787d2 0x1c9451a8a371196) (w 0x18c431986a90eaa 0x2834186836b07da 0x1bac24c87571322 0x268c15d83a3075e))) (q (q (w 0x9c41f489c30eb2 0x2832354c75f0eaa 0x1d6c1c089c38932 0x812354c7550d52) (w 0x227c0fa4a358172 0x28e607586ea946f 0x1da43ad887d1465 0x1d543af855f0ace)) (q (w 0x28f623a84d69477 0x28fe15d83c70745 0x52c22f4a418eb2 0x14ea522c52b1487) (w 0x1c1a523c52709b2 0x136429b4a4980b6 0x293626c85249497 0x28ec3544a4f8a6e))))) (q (q (q (q (w 0x5b400446a98796 0xe241b44a519196 0x17c62f882608713 0x16b4401862704ea) (w 0x4fc2678111080a 0x12d426c84e509ce 0x190c33188190a3e 0x120c31886330d12)) (q (w 0x14242b18a0507da 0xe8a318c30d088e 0xebc1d887590576 0x2644506836b0c62) (w 0x1d4c3ad84990eae 0xb243b0875d0e46 0x1d9c3af875504e2 0xf942ad46898d52))) (q (q (w 0x136420284ce94a7 0x19fc31f88191006 0x1a7c35286a10d0a 0x134a52ac4470ac6) (w 0x232c47981d70a0a 0x1d543af872514a2 0x7b42824a578a5e 0x156a52cc4cf09ae)) (q (w 0x14242b18a5514ae 0x16da52ac7610ece 0x7e4096826110e6 0x206428f843109ca) (w 0x1a84342867f0c7e 0x295c529869f0d4a 0x1d7439187530e0e 0x1d9c22385090ac6)))) (q (q (q (w 0x1d7c2978a59080a 0xf8c52a827504ee 0xdac3668a410ec2 0x1a2424c8757141a) (w 0x1d7c3aa82710592 0x5ec4b945b78d52 0x194434184870d0a 0x13643468519107e)) (q (w 0x101420684cf0c6e 0x12dc3ae87230ea6 0x111c284856308c2 0x1512243c30d0ec2) (w 0x1a8431483ed075e 0x200c414863b09b2 0xf743b084470ac6 0x9cc1c443dd861a))) (q (q (w 0x28341b5848707ba 0xf2c3ad84990eae 0x1d7c3aa82710592 0x16dc3b486a90ece) (w 0x1a94510855a8713 0xdac28c86830d0a 0x12643ab8a0d07c6 0x21f42a2854b09b2)) (q (w 0x1d7c3aa83cb0712 0x1d9c22385090ac6 0x16dc3b487610d52 0xf7615d89288713) (w 0x1da41ee83890eb1 0x1d7c3aa82710b6e 0xf7640b85188713 0x2832243c6a70ab5)))))))) (q (q (q (q (q (q (q (w 0x20842ad45b78702 0x18fe27985268c77 0x188a344c0a90dd5 0x258429346a58c66) (w 0x1aa605e83ac8d4f 0xe2240bc9f50ab5 0xd64293482193a6 0x1d842848640907f)) (q (w 0x208e28488228c83 0x1d544e148738ec2 0x270e1c4835b12e7 0xffc1fe826f1449) (w 0x18c42408a0493a7 0xc3422387590762 0x1c8c3a984730746 0x1d6c24c87570eba))) (q (q (w 0x1d84410876706f6 0x15143b4836b099e 0xf2c4e1838906b2 0xdec506447392e6) (w 0x11cc24c87551322 0x205c0ff44738712 0x205e51487608c63 0x13d44b9c3cf0a89)) (q (w 0x15742b287690eb6 0x270e41283f09323 0x11ca4fac2190489 0xe2441087671322) (w 0x21f42a243898796 0xa06140836888e7 0x289a1c4c4970711 0x1264137835306aa)))) (q (q (q (w 0x49c21848218712 0x188c31981f50c86 0x232c10b80a10726 0x139405682ae8c47) (w 0x187429d83910726 0x1a8c35086950d22 0x156c13a82770d3e 0x1d7439187530c82)) (q (w 0xf8c3b085090abe 0x1bac1f18a070c46 0xcbc1d783c70eb2 0x133420284990eae) (w 0x131c239876908ea 0x111c28483cb0712 0x1d5441082710ec2 0xd8c1c446438ebe))) (q (q (w 0x188c1dc86ea8d3f 0x1a8602d88ee8c47 0x1acc31189918e0e 0xff41ff832501ca) (w 0xf8c22385090abe 0x1d5c197875906c6 0x11d426684050932 0xe2426384730ed2)) (q (w 0x208413887610796 0xd04321875f0eaa 0x28543b344cd8712 0x13361c484c7099a) (w 0x21cc2ad85311359 0x21ec26881d71196 0xf8c197852f1446 0x1d9c284836b067a))))) (q (q (q (q (w 0x28410b46238ec2 0x187c43988cb0732 0x132c40c86830d0a 0x188c3b4847309b2) (w 0x285c1fe876706d6 0x11dc15282db05b2 0x13343b0832f0796 0x12643ab875907c6)) (q (w 0x1d541c4833d04e2 0x2a438346238ebe 0x1874341c3930c87 0x27f42ad86a30d2a) (w 0x1424351c6eb075e 0xcbc2658a150ece 0x2942410c7590ec2 0x21ee3aa86230e4a))) (q (q (w 0x37c02d80fb0d65 0x187630e86950b36 0x1bac1f180a90726 0x100c43d870701ca) (w 0x9c417083af065e 0x1d643af8755067a 0x21ee1c484990eae 0xe041fb8975048d)) (q (w 0x133441084d110f6 0x12643ab875907c6 0x13363af8389067a 0x2a4410c05b01bd) (w 0x168c38386eb10f7 0x156c35986ab0bd2 0xffc4fe832501ca 0x168e28483e307fa)))) (q (q (q (w 0x132c50a876706c6 0xcf413887590ec2 0x235a4d6c75f0eaa 0x28964658a2382da) (w 0x1d9c0048167146d 0x1d843aa87250a12 0x28de07289908e4b 0x8b42a54a418d66)) (q (w 0x28943928a4094a3 0xf8c1fe83ff064a 0xd8c24c87570eb2 0x9c431184cd135a) (w 0xe243aa875f067a 0x37a266c4990eae 0x1332311c05b1176 0x1d9a266c3890682))) (q (q (w 0x26b651d88bb8ac6 0x1aca1e5c3cb099a 0x97420844cd80b6 0x103e087840e8823) (w 0x14020ecc10d03b1 0x108c28145018846 0x104e08784128a07 0x5ba1a1c25b0685)) (q (w 0x42c0b8416f8216 0xa0e12b828282e3 0x141227fc42309fd 0x108424945058846) (w 0xb1e12c82c68927 0x1172418c2591061 0x107c22d445d883e 0x117e20f845e88b7)))))) (q (q (q (q (q (w 0x124224ac4210929 0x108c49544918842 0x242e087890a9257 0x25d24dac4231369) (w 0x40c0af497586be 0x20662b1881882bf 0x9ea275c41b09d5 0x94415a427b849e)) (q (w 0xace12882b2856b 0x13b2229c41708a5 0x106c27444ed8836 0x74608281d089d3) (w 0x4b20e7c105039d 0x94c19b412d8202 0x94e1298338866f 0x4ba0aec10302b9))) (q (q (w 0x93c13c41018202 0x9e6083840a825f 0x103219cc1070811 0xf944dd4409820e) (w 0x3e62b380f88817 0x20a2206c5631099 0x159c1eb48298ac6 0x212e082884a87af)) (q (w 0x26da335c5550cd5 0x159c504484d8ace 0x21264658848936f 0x22d2157c251055d) (w 0x159c50248b587be 0x188e1f386229377 0x102a469c8d30e31 0x15cc0014a0581da)))) (q (q (q (w 0x15d62ba80028ae7 0xa2b6c56d0005 0x15c4001456f8ade 0x2262c680888007) (w 0x4422b8c5a50221 0x16a4088458d8b4e 0x169e2d581108b4b 0x7a2088c5ad0221)) (q (w 0x178c11f41e98bae 0x8fe2f2823e8b53 0xa42130c5ed04c1 0x17ec14845ab8bfa) (w 0xb5e30282d68523 0x14321a8c61906a1 0x19e428645ad8cfa 0x156e355855a8a1b))) (q (q (w 0x7a22cac6950b29 0x1a541a841e98d2a 0x163e342858e86a3 0x16aa2c3c6610b0d) (w 0x18cc04445ab8cc2 0xb5e31982d68113 0x164a2c5c5e90b15 0x17a42cb45938bd2)) (q (w 0x175e34686368b2f 0x16e22d8c68d0b61 0x1a3428645b98d1a 0x178e34786008a1b) (w 0x16322b6c68f0ad9 0x1a3c130458d8d1e 0x15be33d856e84c3 0x17ba2d2c67b0b49))))) (q (q (q (q (w 0x195c00145e58cf6 0x169e32b85a68007 0x15ca2f4c6270bed 0x189c2f845738c4e) (w 0x160e2f385828bdb 0x17522e8c5e70ba1 0x179c2ba45d58bce 0x42608480088aeb)) (q (w 0x2208bc1170011 0x3fc004410f821e 0x42e085800881ff 0x22086c10d0011) (w 0x1cac0044115822a 0x17be39c80088bcf 0x222f8c7050011 0x1d1c00445f78e7e))) (q (q (w 0x17f637480088bf7 0x22300c74b0011 0x1409240098e86 0x4963968124800b) (w 0xce213cc25504f1 0x954204433984aa 0x9e620a82788813 0x102219cc4150671)) (q (w 0x1e3c39d4409882a 0x186612e840e8c0b 0x242a209c41d0825 0xd5c4da4627883a) (w 0x18de21189748c67 0x3fa087c25d021d 0x9342f340ff8e52 0x179e3c685ee849b)))) (q (q (q (w 0x124a092c78f0249 0x1c342f845ef85c6 0x17de3c885f68be3 0x17f22fdc7990bf5) (w 0x1e7430045fd8dde 0x263ca80088c03 0x213232bc23911f5 0xf944de466187be)) (q (w 0xf2e24b83ca8cf3 0xff41b482ff1419 0x103c267835b06be 0x1da233dc3cb0eaa) (w 0x12b423c847b08e6 0x1d8c3af8755088e 0xcf433d44738796 0x19ee3aa875f04e2))) (q (q (w 0x280a33ec8b70c11 0x103c26746858162 0x14e2346c3cb0eaa 0x27f4268468f923e) (w 0x1a561e58755081e 0x11ca355c0050219 0xf943834473860e 0x1bbe17184008dd3)) (q (w 0xff2382c36312f5 0x121c2bd84730d46 0x11ce19786e90a12 0xa9415683050ead) (w 0x2e406f839900a2 0x1a940eb87510e0e 0x1ba4072883d113a 0x1c14239836107f6))))))) (q (q (q (q (q (q (w 0x1d8c3aa840f09a2 0x1a543ac867b0796 0x1a3419787610a12 0x1a3605886ea88e7) (w 0x1d9a34ac3af0726 0x28aa239ca1508e6 0x1d9c1c084730ac6 0x1d5a239c4730ac6)) (q (w 0xf441fe831b0b46 0x9bc3af84d714b2 0xa3c4c345a38ece 0x1d5420785a28d47) (w 0x168e1e5867b0ec2 0x21ca382c31b0945 0x27f41b587590dd2 0xf2c3aa840f09ae))) (q (q (w 0x11cc2d1876709b2 0x242440c45a38eb2 0x15fc34289ca8e53 0x13bc3b487590d3a) (w 0x103c26b89fd038e 0xf2c23985a30eaa 0x14ec11189ca8d0b 0x13641d786eb0d0a)) (q (w 0x11cc2d184ef0ed2 0xf2c3aa840f09ae 0xff418d8a0c8d0b 0xe0433d87550d0a) (w 0x27ec29d45a38b46 0xdc0b84685875e 0x84c108811f0e57 0x21f431b85050e5b)))) (q (q (q (w 0x190e32186ea8e73 0x281c10980370181 0x186c348853b0432 0x1da4321c6430726) (w 0xff41d7887d0dd6 0x1d643af87551196 0x1564265832f09b2 0x19ec23985a30e0a)) (q (w 0x1cee2d183630796 0x1cfe3aa875f0e71 0x1a1434886e9103d 0x21f43b4873f0ea2) (w 0x1d64137875f0eaa 0x142426584d90796 0xff239fc7610ece 0xf2c39f87058e0a))) (q (q (w 0x19ec39d84730b46 0xcbc32187588e77 0x1ba437583af0ed2 0x1ba434a46438eb2) (w 0x1d4434286910c36 0x1da419787590c86 0x1a5641a84b28c87 0x1cec27786430e09)) (q (w 0x132c26c83cb0cf6 0x168a321c4730b46 0x1da22d1c64306c6 0x22ec27786438abe) (w 0x2fa239c4730b46 0x1d7c52c854b0412 0xb7416c8a1709ae 0x103c4d183a3057a))))) (q (q (q (q (w 0xd041e3826f0eaa 0x11ce33d84730796 0x26522d1c2e31359 0xd5c26b467b86aa) (w 0x22e406f470589a2 0x2a417dc2fb0e77 0x3ec35986eb00b6 0x12743ab473f81ca)) (q (w 0x1d1e06f87068e87 0x1d5a3a5c43f06d1 0x1e3e1f1878d8502 0xd641aa874b0cf5) (w 0x9c41bd874a8f23 0x1d2e23987550ebe 0x1d8c4dc8935090d 0x1e441ad89d28f2b))) (q (q (w 0x9c4239874b099e 0xd6c14087550ebe 0x1d7c138874b099e 0x289a3a5c4730eaa) (w 0x9c43c8874b06a6 0x1d2e23987550ebe 0x15243c8c1870925 0x1d2a47dc973109b)) (q (w 0xe523a5c473093a 0x2c429e890b8f0e 0xbda4b9c2230772 0xee44df44cd899a) (w 0xc3c02d82f692eb 0x3ec31086b30c1a 0xebc3758707137e 0x26fa4cac2ad12f6)))) (q (q (q (w 0x1bac30483b9116e 0x1c1c4dac05b05ee 0xff418383250d66 0x12743ab82ad132a) (w 0x11cc1e589958ec6 0x18744df49bd8e96 0x25ec07287070152 0x26e230ec6eb075e)) (q (w 0x1ce449a84d1080a 0x27f44df83810c42 0xab43af87550e0e 0x1ce61d783cb0ec6) (w 0x1d424e5c219048d 0x9bc37589730e72 0xab423d89bd0e96 0x1d8c239849d0eae))) (q (q (w 0xc3c4da47398796 0xab438389a90d66 0x26f620284d6936b 0x12743ab87391369) (w 0xf2c3b1874b08e6 0x189441b80dc8e73 0xee405489bf01ce 0x1c1c3b186cd0dd6)) (q (w 0x14e239cc3cb0e72 0x274e25989b58ad6 0x1ce623987390e85 0x235a4fdc2ad0e85) (w 0xcbc2694a03800a 0x382504c1c7140f 0x123c3954a3b906e 0xf442a582130422)))))) (q (q (q (q (q (w 0x1cae46589fd045a 0x1cec17b4a418796 0x1c1c344805b0e77 0x1d5c35986eb01e6) (w 0xc6c3ab82ad0d9a 0xf2c3b18307064a 0x1d2c39c87691482 0x16c187873a94a7)) (q (w 0x2a424e87570e77 0x26a438386b30dd6 0xf4420080e513f6 0x71c19789bc93f7) (w 0x290452989fa937b 0x1da423983cb0ec6 0x133239cc74b0e72 0x27ca266c307064a))) (q (q (w 0x1cea4f9c76308f6 0xf1c41749fb81da 0x1192529c2d91483 0x29643048405127a) (w 0x2904152834105ee 0x16c187826f0ebe 0x1acc24e87570e0e 0x1cac3b4847b1352)) (q (w 0x11cc1e583c70ec6 0xf2e1e38a53142e 0x1d5a304c47b0d29 0x28415282b713f6) (w 0x1b341a089a30746 0xf2c4d486b30e0e 0xc403443cb878e 0x1ce41e587588d2b)))) (q (q (q (w 0x51c0fa43cb8e96 0x1d641f187428e57 0xe8c15b88c08e73 0xf2c39c83c70682) (w 0x26b21e5c4730e96 0x11ce1e5874b05ce 0xff42b183810ecd 0xf2c3a585a308e6)) (q (w 0x12fc42d85368797 0x136c283840708f6 0x6b410c824888e7 0x12b22d1c4b50a76) (w 0x226c29d47398ad6 0x26b607486228e97 0xbe2520c8ff0c15 0xaba02bc05704ee))) (q (q (w 0x9cc17a4a53866a 0x295e44d863c94ab 0x101c23d88170a6e 0xda413984990ec6) (w 0xd541ac83af141a 0x1da41e5876509b6 0x1d543af8271079e 0xe4252dc7670ec2)) (q (w 0x11ec15685370f0e 0x125c24e87630eae 0x14dc45882f48f0f 0x1d8a52ec47b055a) (w 0x9cc52e8a5f892e 0xa0614083690eae 0xd641838769075e 0x136c1e2875906aa))))) (q (q (q (q (w 0x1da41e587650ece 0x1d543af8271079e 0xc3c3c64a5d94b6 0x100c07d82810d66) (w 0x1d9c1d7876909b6 0xd6452e83cb0eca 0xf3c1e2875906aa 0x296c3aa875f04e2)) (q (w 0x1e363c787588503 0xa023a5c74b0b35 0xd541ac8a5b0f1a 0x1d543af8271078a) (w 0x9c41af883e8503 0xa0614087550ebe 0x1aca3c6c9a70725 0x8fa3c7c0fb061e))) (q (q (w 0x181c17a423f8bda 0xa04513483f895a 0xda252dc499144f 0xa041ff4a5594aa) (w 0x29860d6824494bb 0x1522239c3b908e5 0x1bac23987691442 0x1d841b4832f06ae)) (q (w 0xff4513849d05fe 0x1d7c13883cb0eca 0x372239c2810eaa 0x1bac513c7070152) (w 0x298e41e889d01ca 0x141c3b18a5d08e6 0xf2c3b28a5b0ece 0x151423c84ac88e7)))) (q (q (q (w 0x136c1dc878694b7 0x15e62bc851c8f0f 0x1d7c138837b08e5 0x136425f44738eaa) (w 0x1d543af894e94cb 0x17b432a494f94ba 0x297602d85a08cab 0x141c37587070152)) (q (w 0x101c3b14a6781ca 0xe8c181836894d3 0x3ec1fe83290676 0x1d543af827107fe) (w 0x125c3b04a6b8502 0x206447c89b894db 0x29aa47cc4db080e 0x1d543af827106f6))) (q (q (w 0x2832239c4730eb2 0xe446b4a6b8676 0xcec537c3a3074e 0x136c24b887294e3) (w 0x1ba6374875894e7 0x1ba253ac47f1219 0x1d7c138847314e2 0x261a239c2810eaa)) (q (w 0x12d253bc4830902 0x145e28b824b035a 0x92c12381830389 0x19fc28b851e94f3) (w 0x145e33f85190cb2 0x12b24e5c9cb0a71 0x11ec2564835906a 0x29f627c852694f7))))))))) (q (q (q (q (q (q (q (q (w 0xd5c2db4a7f8ed2 0x2a0e19483fc9503 0x1d543af8271070a 0x1a4c1b44a8581f6) (w 0xa0454283fd05fe 0x1d543af8271070a 0x372140c94f08e6 0x21342a243858142)) (q (w 0x2841d4447389f2 0xa941d14693854a 0x253e26c8a2e909b 0x2a4542c3b90725) (w 0x2a261a18a0c950f 0x265654484971329 0x1d64140826f0796 0x1d543af887d0ed2))) (q (q (w 0x1c1c43d86b29513 0x24e44ca876890f7 0x1d7c3aa83fd05c6 0x2a24140826f0796) (w 0x7bc28049958eb2 0xe5417880da9513 0x8fa178c0a901ce 0x2a2e3a9875d0662)) (q (w 0x130c05081c70425 0xc241788a8b0726 0x86412481ad096a 0x15ec342853b0ea2) (w 0x20dc30d89011136 0x1a2c33f86810d0e 0x125c3b084471032 0x1bac26d85070592)))) (q (q (q (w 0x1b343b28767075e 0x1464227823e85e3 0x1a5c30d8813137e 0x25cc29b83310d22) (w 0x128c156847b0f0e 0x1d4c3ae82f10ec6 0xdac28387570592 0xebc3b3876509b6)) (q (w 0x23fc30f423f8dd6 0x226c2bd85a285e3 0x111c40c86810d0e 0x16a2184c30709b6) (w 0x113c4598261099a 0x25cc29b8a2f0d22 0x1d8c19882ad08f6 0xc243b084970f0e))) (q (q (w 0xb243a9875d0772 0x1004375830709b6 0xdac3ac8757047e 0xf2c14087670eca) (w 0xb8c49c423f932a 0x8fc3b483d10802 0xa0413783cb0ebe 0x1d8c23d89ca847f)) (q (w 0x279444d830994e6 0x1d9426d836b0a0e 0x152a266c7670796 0x1bba2d1c5451512) (w 0x9bc2d1828107a2 0x1da414083d10796 0x8fe4ca823f099a 0x185c13d825f04a5))))) (q (q (q (q (w 0x8c04285750bf2 0x1fec1c88395001a 0x21744f383ec899b 0xda22d4c30d107a) (w 0x187e1398617865e 0x186c342c7fb0722 0x1d7c50146ef9166 0xe424e5c2330f0f)) (q (w 0x2a261978a03855a 0x9ea4d7c2ad135d 0xbdc3fd8a8b801a 0xe3425f4a8d861a) (w 0x2a3e4f3875a871b 0x17e231dc30d0c75 0xcd4011800d0aea 0xe543fd82f7151a))) (q (q (w 0x1d9a546c30d0722 0x141c41e4a919426 0x168c1ac898e9527 0x12d409f851a931f) (w 0x11ec29b4a9588a2 0x141c509863a952f 0xda254cc9e70ece 0x2a2c17a4a9b8686)) (q (w 0x13343304a8b85ee 0x186c24b8763055a 0x142431487611166 0x1d4c186863b07da) (w 0x2a4454c87670e46 0x94c12f8a8a899b 0xc2b686150bea 0xe44011800d010a)))) (q (q (q (w 0x186c17a82f7072a 0xe1f686291166 0x1332042c2ad14bd 0x794275425393ce) (w 0xcf426741e58a3e 0x79428c44cd89ea 0x75427b84d083cb 0x8cc0e1878689d7)) (q (w 0x21fc123824b0adb 0x1bac07280f70d66 0x12fc04383368c2b 0xefc37540878982) (w 0xbd401282b4866f 0xebc30a402585f2 0x20f442e83f30ed2 0x29ba15ac337061a))) (q (q (w 0x141c3b28a5f8682 0x1d641d78767056a 0xad63b38a1304a6 0xb3616a82cd08c9) (w 0x18ea16ac27f06d1 0x21641f74a6f856a 0x260254ec53b1533 0x268405087510076)) (q (w 0x235c07780dd138e 0x20dc37586cd0e0e 0x1d9418683ed0c6a 0x1d643b38a6f0a0e) (w 0x91a129c2b504a6 0x136c54b42b581ca 0x1fec44c884c9343 0x29be1b4827304fe)))))) (q (q (q (q (q (w 0x94e3b38a1304a5 0x2a7e05e82c50751 0x1412550c1d709a5 0x218406e4aa39432) (w 0x2a9e24084ac954b 0x2aa613582931535 0x1014139827f102d 0x1d7c1a08a5906d2)) (q (w 0xc2240bc26b0ece 0x226c26d83ff06d6 0xbda184c50713ca 0x1c1c02d88210d26) (w 0x94c3ad830901ca 0x141c41e860f113a 0xc3c3b487650ece 0x1d64533823e8613))) (q (q (w 0xbb44d486b30612 0x1d6c14087650ece 0xfdc4ca469384a6 0xa0434983c7047e) (w 0x8fe129875b05da 0x208418480a90eb1 0x3ec37587070d66 0x94c3ad898b01ca)) (q (w 0x1d9c283883d113a 0x29da184c23f0eca 0x29cc1b8830f152a 0x91c07d86cd0d66) (w 0x1d4c3ae86eb044a 0x15ec43c88130e46 0x1d6c11f8285090e 0x26843b1853704a6)))) (q (q (q (w 0xc241d7853b0432 0x136c28389e51136 0x8fe3b487650ece 0x1b32184caa90805) (w 0x2ec157851706e2 0x92205dc7230eba 0x6b405d875112ee 0xe4c1c88057096a)) (q (w 0x207c45b860f0af6 0x111c4f2883d090e 0x2ee3ac83af0a12 0x18843068a4905ed) (w 0x125c3b182ad0722 0xd043ac80bb0ec2 0xa4c3598369065e 0x100c1d78307064e))) (q (q (w 0x9ac134876707fe 0x2ee1e5837f050a 0xabe129875b047e 0xcbc2cd88b7150d) (w 0xa4c05483691042 0xdfc52f83fd0eb2 0x255440b46938796 0x1a4c1ec80e10b3a)) (q (w 0x1bac38386b300b6 0xdfc15780e501f6 0x8fc1e5826904d6 0x8fe129875b0ed2) (w 0xabe171826f0b45 0x1a4e4c584010502 0x21f41e4837f0611 0x8fc3af87550d26))))) (q (q (q (q (w 0x1aca184c2530eb6 0x227407d87071042 0xb741d4883d0142 0x94c3ad823f0b46) (w 0x3943b387650a0e 0x21ea349c26f0612 0x2a4c44e86eb01f6 0x1d6c14086930eb2)) (q (w 0x3943b3876504a6 0x141c4c846938612 0xc2407287670eca 0xdfc1fe83270d66) (w 0x1a4e129875b0d26 0x2a4c44e80e5144d 0x1a4c1e486eb0eb2 0x94c3ad823f0612))) (q (q (w 0x7d2184c7670eca 0x2ec184469383ae 0xc2205dc2530eb6 0x2644359481794be) (w 0xc241e583fd064e 0x2ec07282530eb6 0x25de45c82f690f7 0x1d8c02d82ad13a1)) (q (w 0xc9c24b86b30e0e 0x14243b083fd060e 0xc241e5876710f6 0x2ec07282530eb6) (w 0xf2c1bf88170eb2 0x205e18482530eb6 0x205c1e48a630eb1 0x8fc129875b0176)))) (q (q (q (w 0x2a43c680dc90f7 0x9fc1b4832f0e0e 0x1d9c43d85090ec2 0xebc07283090796) (w 0x1d6437580bb07ee 0x94c3ad88170792 0x16ec0af40bb847e 0x142c536423f8b4a)) (q (w 0xc2618683f084a7 0x216429e478d866e 0xefc11183f1102f 0xcbc152892e90f7) (w 0x1baa497c3a70752 0x16ec158815d10f6 0x12e42d289b908ce 0x14f40a0817909c6))) (q (q (w 0x11ec25684b30a6e 0x18a432487230eba 0x18ac44d862f0af6 0x18ea158c3af07e2) (w 0xc2225cc0bb13c6 0x264641e885d075e 0x26561c1837d04e1 0x274636680ef07e5)) (q (w 0x3943684a2786d6 0xfc4072824a8da3 0x111425a81ad066e 0x121c2bd87690a56) (w 0x1d94285883d10ba 0xc3451380bb061a 0x20f442e87070eb6 0x1d9424b87610a16))))))) (q (q (q (q (q (q (w 0xd6417088009493 0x298e22a852a9003 0x2956152839b14a9 0x149a533c0a70401) (w 0x298c1384a6d8a06 0x20f442e89d094e7 0xb1446b49d1861a 0x28451c80dc9527)) (q (w 0x20f444e8a930752 0x12b2549c7590a16 0x2a4c3b04aa992da 0x1c1c3ad8765092e) (w 0x1d8428589909527 0x2a4c37580eb092e 0x2a4e383875b0eca 0x2aae40f86591551))) (q (q (w 0x2aa23c6c78d0ed1 0x28e43c6862f0af6 0x1da423d80bb061a 0xd8442688b48f1b) (w 0x293a426c36b04e6 0x12b422286eb077e 0x18bc315857b1136 0xdac05d876907e6)) (q (w 0x1e3423d8a39061a 0x1c1c3ad87690ec6 0x25b4217478d9526 0x2aa605089d8916b) (w 0x24f443c88ff125e 0x1d8451c840713ca 0x1bac5338750955b 0x12fc3c384630462)))) (q (q (q (w 0x152c26c84fb0432 0x115c25684790a8a 0x29bc197852b088a 0x183c40f86590ebe) (w 0x219c43c88ff107a 0x1d543c6830d13ca 0x1d643838a930ec6 0x2ab405d875b0eca)) (q (w 0x1d8c383875b0eca 0x299e3ac878d1526 0x152c27d82350f0d 0x2ec25684790a8a) (w 0x271a537c75b061a 0x19943a88aad906e 0xaf41d48a6f017a 0x115c13886eb11ae))) (q (q (w 0x1d7c3aa844508aa 0x2ec3ad8a3914e2 0x299c28587610a56 0x1e3405d87070eca) (w 0xc345134a678eb2 0x11142908a5a944f 0x29be27d852494b7 0x1e1c24782350a95)) (q (w 0x296c221813314de 0x265436680ef109a 0xc34513862f0af6 0x213605d875f0eaa) (w 0x21343b0850b13a1 0x1d943c68a6706d6 0x104c383875b0eb2 0x2aaa3c6ca930eaa))))) (q (q (q (q (w 0xc3451c82b108f6 0x1da43b187650176 0x1b3407782b0909b 0xc341f68629103e) (w 0xdac3b483af0ec6 0x298a158c765109a 0x26442858761132a 0x22641e686eb01d6)) (q (w 0x1d54549878d0562 0x1d643b280bb0ebe 0x152a158c7070eb6 0x15223c6c48b0462) (w 0x1e1a426c4fb045e 0x11142564991945a 0x16c02689ec93a3 0x3840b2816d00a2))) (q (q (w 0x11e425a8477035a 0x1114150829b13a2 0x289e24b841093db 0x262435983250501) (w 0x125c3b0850b0d42 0xffc07287650e0e 0x296e15880bb07fa 0x199441b88210e0d)) (q (w 0xea422280a1095a 0xc9416c852b0d66 0xffc07289890502 0x11ec05d83fd060e) (w 0x1d643b48a5b0ec6 0x271c3a84a5b8562 0x3943c78a5513da 0x1bac4c4852b0806)))) (q (q (q (w 0x227440f86590822 0x1d94285883d0c1e 0xf1c1408a630ec2 0x2ec158875914b6) (w 0x16e40ae49ed8e0e 0x11ec4e845b98ae2 0x262429584030f1e 0x207c32c87690ec6)) (q (w 0x298c3b087650a16 0x1d6452d83c70502 0x1e3e4f680bb0562 0x26424f6c9890501) (w 0x1a842858761046a 0x15142a584fb0e0e 0x1d9419282e30d66 0x2ec1fe83ff01ca))) (q (q (w 0xac43ac878f0792 0x1e3c1e483fd13da 0xe043ac82b10176 0x12b2158c2b10176) (w 0x18bc2bd853712d6 0x140a350c62b1136 0x2a3c158478f83de 0xdbc1ba865492d7)) (q (w 0x5ec36682c90ff2 0x116425a84ad04e2 0x1d743af8755088a 0x2ec32c852f0ea6) (w 0x14ac40f830d0c76 0x2ec27d84f90f0e 0x117c14a8a9a8cab 0x13e432a81190972)))))) (q (q (q (q (q (w 0x142c4b5838b08c2 0x125c3b087650562 0x149c05d875b1492 0x9bc14044b98176) (w 0x46c281465584d6 0x125c50a896b88be 0xe2c2958a9b052a 0x12e432a80bb0562)) (q (w 0x27b627d85269323 0x1acc1298a3712f5 0xa0443e8a17064a 0x1d943af8755052a) (w 0xac41c58a9b1322 0x94e05d84b90caa 0x94c25cc52b0175 0x1a6c183857c84a7))) (q (q (w 0x18ec1448a8c8afb 0x1d4c21287fb13ce 0x183c3ad82ad0e46 0x94c3b1883d0d4a) (w 0x5724c8c7650562 0x26ba0aec7070172 0x10bc13989e70c2e 0x25544c88761080e)) (q (w 0x94c3b1876510f2 0x185e222875b0562 0xa24459861b1519 0x26dc25689bb0cb2) (w 0x1c1a4c8c30d055a 0x18bc1f889af9472 0xd1454d49b78c1a 0xa2454585f504c2)))) (q (q (q (w 0x1a1445b862b07da 0x11f44db87fb04e6 0x142c18689e71322 0x1d4c3ae84450c2e) (w 0xab43b2838b0e46 0x1d6c15882530ec6 0xc1c41f42898972 0x187454d8a1704e6)) (q (w 0x14ac140844508f6 0x1d8c156838b14c6 0x195405d82b104a6 0x2a6a1a2c7690512) (w 0x255445a861784e6 0x1d84285840710f2 0x1d8c3b2838b068a 0x195405d82b104a6))) (q (q (w 0x1cfc38343458512 0x21f41ff8a9b04e6 0xe2c3af875508aa 0xac41298763055a) (w 0x2ec1a282890caa 0x11921a2c0bb0a56 0x24f417a842f094a 0x21e44f2860f12aa)) (q (w 0x142c2038617107a 0xa2432a83450ec2 0xe2c1298763055a 0x294a129c7650562) (w 0x16f40ae42898662 0xcd425e857308d6 0xe541c8800d0046 0x22cc30d864905ea))))) (q (q (q (q (w 0x26ec1f6847f0c52 0xc3439187530cc2 0xbd41458a8c8047 0x8c31488b30c36) (w 0x8e391875307da 0x4cc0aec3650885 0xdac4f38022866b 0x125c3b1830d084a)) (q (w 0x94c3b2875b0562 0x16a2011c2b1010a 0x8c158825306d6 0x275c1f740238eb6) (w 0x207c314875b13ce 0x8c3b0850b0d9a 0x94c3b282b106d6 0x8e05d82530702))) (q (q (w 0x1a7a042c29d0d3d 0x94e01180bb0706 0x18ac25a86d107e1 0xac631088b70af6) (w 0xd161c4829506d1 0x12960eb87251301 0x129425ec68d0ea1 0xcbc15883930142)) (q (w 0xec4129830d068a 0x8c24b84450ed2 0xac612980bb0a56 0x14ac252c3410689) (w 0x2ec12982b10eb2 0x1492129c0230eb6 0x13bc29384ef010a 0xac644c8a32810b)))) (q (q (q (w 0x2ec011808504a5 0x1d4c1868002810b 0x11ec4dd40038e46 0x12dc0014253861a) (w 0x109425140038046 0x279c00145bd85da 0xdac3b182ad0b7a 0x2ea001c75b010a)) (q (w 0x1bbc32c45bd8a4e 0xab4186847b095a 0x12e422287630762 0x11e42a344b98ed2) (w 0x8c2d784b88c3b 0x2143ad80030176 0x13a412f84528007 0x103c3398647084a))) (q (q (w 0x5e426785a70b1a 0x14f40a084d903ce 0x15ec44d84b30a6e 0x94c1f6862f0c56) (w 0x50625b830d08f6 0x97e17382dd0745 0x143c391875d0281 0x1d5405d836b0ec6)) (q (w 0x28ca0a0c0230682 0x5043b48453879a 0x1d541a0899504be 0x1d6c01180bb0ebe) (w 0x5060018759010a 0x1d6c25cc3370ed1 0x97c4ca45a78282 0x169c51986478682)))))))) (q (q (q (q (q (q (q (w 0x1d7c3aa8141075e 0x8c00187590176 0x133c23d894e8283 0xa54506830d0872) (w 0x1d8c1768755088a 0x169e1b483af0ed2 0x198652f83410a56 0x8a339c1d70425)) (q (w 0x5042d780bb0cc2 0x8c04280030eb2 0x18ea001c75b0176 0xdac001875b066e) (w 0x5061868a7a810b 0x1d6a042c0850ed1 0x16a61b580030b52 0x1d644ca864708a5))) (q (q (w 0x1d7c3aa80850b52 0x16f4042c0bb0046 0xfc40d6848c88a7 0x14ec10c830d096a) (w 0x1d6c1d8845309b2 0x207c34886590c52 0x14ac3b484450006 0x169a001c0bb010a)) (q (w 0x14ac1a08a5f094a 0x1d6c04280030eb2 0x2142d780bb0046 0x285a001c0bb0046) (w 0xe2c042c26907b2 0x2ec32a83cb0536 0x1d62229c0230006 0xa541c384530fea)))) (q (q (q (w 0x2ec01180030796 0x1236115824488a7 0x14aa252c1d7141d 0x8c00183cb070e) (w 0xe1c2d784530176 0x2ec01180030796 0x8e2eb85708007 0xc05dc4990ead)) (q (w 0x169e0a6845e88a7 0x16a6285849d0ec1 0x1d5c36689d71356 0x16f63b2836b0006) (w 0x119c27080291291 0x16f43ad45d78a6e 0xc2d487568b7b 0x18ee02887468b53))) (q (q (w 0x172a323c13b130d 0x19446b46618b1a 0x13140f084ec8d0b 0x122c2a344ed897e) (w 0x1b4600187428d1b 0xb061af83570581 0x148a239c47304e1 0x11ec2eb46ef8536)) (q (w 0xc3a9875d0f2a 0x279449e881f0d22 0xb2c4e845d78ec6 0xc6407b83f08e4b) (w 0x1d1e0e381f48e7f 0x49c29384d90982 0x255420384450862 0x1d942d4887911fe))))) (q (q (q (q (w 0x1d8424c87630a56 0x16f436880030eae 0x16f64c984b28b53 0x1fee135827d1535) (w 0x14ea41fc0fd0495 0x17d409748b589b6 0x13742188261001e 0x21cc22383150622)) (q (w 0xc3a9875d0c82 0x141c43c89550ec2 0x207c314840707da 0x284c3b385070ec2) (w 0x119a4a4c7650ece 0x44423f84af02ea 0x147c21885ed027a 0xc5418884dd09be))) (q (q (w 0x1d4c3ae8873088e 0x19fc32c84070e46 0x24f443c8955103e 0x253e283876113ca) (w 0x17d24a4c9490ec5 0x1b444a4499184c2 0x16a62d4875b08a6 0x92c12381c10ad9)) (q (w 0x15b61f683190d66 0xf4a4a4c2351395 0x77442549b784d6 0x11140d684ae83bb) (w 0x11ec4ddc525048a 0x18bc2bd87670432 0x226c29b84d90a7a 0x1da43b1847b0c56)))) (q (q (q (w 0x17b433a84e89397 0x275e4d783ee93a3 0x272e3ad84531396 0x1d641c981d70979) (w 0x133c268832f0682 0x18a430d849d081e 0x13bc00187570eaa 0x16a43b389cb08a6)) (q (w 0x256a229c75b13ae 0x4fc0dc44bd85b6 0x27cc23d84af02f2 0x17cc24c85d10ec6) (w 0x147c18c8311062a 0x18a432c867f07da 0x1d74439881f09ca 0x142400187570ea6))) (q (q (w 0x114c3b48761088e 0x15b22e8c6d10eb6 0x26ac40f80e50c52 0x91a2b6c7610a12) (w 0x1b442b6495b845a 0x114e3ad84530ba2 0x15b634e88370815 0xd360f3834d13a1)) (q (w 0x273c29e85370622 0x12643b1847b0d42 0x1d9c1b587530eba 0x18ac44d862f0af6) (w 0x1da425b80030eae 0x16a422986d10ec2 0x13c426745d18eb6 0x15b429b46a1867a)))))) (q (q (q (q (q (w 0x269426c87510e0e 0xd3429b456d899e 0xd9c182434d8a7a 0x15b41978391054a) (w 0x27e44a8456d8d0a 0x1fd41a0830309ae 0x1a4430d856d0eb2 0xc6418886b3069a)) (q (w 0x26bc1f88307051e 0x12643b1840f08f6 0x12dc3a9875d0eaa 0x1da436885d106d6) (w 0x16a43ad80030eae 0xdac2d485af08a6 0x114a147c76708a6 0xa3e147875b1426))) (q (q (w 0x19d21a6c89b1495 0x264c1f9440f8bda 0x12e41474453895a 0x2a3c14744b98eb6) (w 0xf741f9456d8eb2 0x16a618a844f07bb 0x21a2e8c0a10c75 0x119423c854509b2)) (q (w 0xe8c45282a50c26 0x1d4c3ae832f0692 0xb34285838b075e 0x103c2764087880e) (w 0xc5404384bf069e 0x24441f982cd129e 0x207c4f28629127a 0x1d7424c8763080e)))) (q (q (q (w 0x14bc147875b0ea6 0xc3ab856d0972 0x1d9436887610a16 0xd2646688d6810f) (w 0x136413986411455 0xcbc1d084bf060a 0x142c00187570692 0xb8c3c844ed8ec2)) (q (w 0x12fc26c85490a8a 0x17441a484ed065e 0x227449e8911125e 0x1d8c203883d13ca) (w 0x142c043836b0932 0x1d942b686d10ec2 0xa3c1d780030eae 0x9bc24940878972))) (q (q (w 0xa3c1d78a5e8693 0x12d2043c56d010e 0xc641eb84ed9326 0x21c30a84b88adb) (w 0x21e3ad828f075e 0x802147c4db10e5 0xe6c1b444b990ca 0x138414386468c27)) (q (w 0x10c425781e702ee 0x27cc29b84ad085e 0xff429583af088a 0x15ec15584670702) (w 0x1e544aa893d1136 0x101c43c89e5090e 0x1d4c3ae87650a16 0x21c32a88850e46))))) (q (q (q (q (w 0x12743b087550ebe 0x1d5c24c876308f6 0xff20f3c7690006 0x2141e542ab87b2) (w 0x21c32a888503ce 0xc3ab87550ebe 0xe343ca40858eb2 0x1d6420384db1342)) (q (w 0x279444d887911fe 0x1d8404287670a12 0x1d5c24c8763093a 0xf2a042c7690006) (w 0x2143b281e786fe 0xf2c13482ab010e 0x195444280850eca 0x1d5c3aa875f010e))) (q (q (w 0xa3c3b340858006 0x1d94043836b0702 0xc3ab8769093a 0x14ac39285d6851f) (w 0x26841408767050a 0xa3c1fe83af078e 0x121c3ca889b0af6 0x1d94285840713ca)) (q (w 0x1d7c0438655110a 0x11ec24e87610eaa 0xc3ab84990ec6 0xa3e042838b0ed2) (w 0xda2155c08703ce 0xf2c155834104fa 0x1d5c0438085051e 0xe0404340858006)))) (q (q (q (w 0xaae0288304851f 0x39416e868901be 0x21f420089390e0e 0x1d5c32a88850502) (w 0x2143aa875f0006 0x141c2ad8837010e 0x9cc1bf87650ece 0x1d8c3b084070c82)) (q (w 0xa3c3b38499093a 0x1d9404380030eae 0x1fec43e428f8eb2 0x1954442828f07fa) (w 0xc3ab87550ebe 0x79c147c085010e 0x16bc042438d810e 0x1a0a2ebc38d051e))) (q (q (w 0x1a9413e8369065e 0x175c3b38509107a 0xebc375849d0ec2 0x1954442838d07fa) (w 0x1d543af80030eae 0x21c14783cb0eb2 0x61c2808998851f 0x25842d18493023e)) (q (w 0x20dc2e8438d8792 0xd8428383050ab6 0x22041c083a30ece 0x3941fe838d056e) (w 0xf2424c87650802 0x19544428085051e 0x1d5c04387550ebe 0xf241fe81e70006))))))) (q (q (q (q (q (w 0x19544428085051e 0x1d540018757010e 0x200429140038ebe 0x2a44fd40858a8a) (w 0x1b3438386eb0d66 0xe1c43e408781f6 0x15120f3c4030802 0x258429083f70912)) (q (w 0xcbc1a28616851f 0xff41d783cf0726 0x27840f38759051e 0xa147c7550ebe) (w 0x22ec00143458abe 0x17461bf887c871b 0x27841c6c3810719 0xa3c29145d78006))) (q (q (w 0x166c30b88b709de 0x16c05480df0c46 0x1d8c3598707061e 0x39404382ad01f6) (w 0xff437583cf0806 0x27841a287690bae 0x22ec3ac87570006 0x15fc10040878006)) (q (w 0xf2c27786ee851f 0x188c53e86168c2b 0x1c1c37586b30152 0xc1c1ff80e501f6) (w 0xd143b4838d0c2a 0x278404387590eae 0x262443e46178006 0x1da43af87550c2e)))) (q (q (q (w 0x2784043838d068a 0x21e00188bb0006 0x149a1a2c5670005 0x190c001438d86be) (w 0x21c2eb87fa8c2f 0x1d543af861710fa 0xff42d783450eb6 0x185c1a2875b0bae)) (q (w 0x1d9a31dc0031176 0x18ec442856314fa 0x185c3af85d70006 0xd143ad80870eaa) (w 0x18ee18d8960810f 0x1d6c1fe83c90c85 0x21c00186418ace 0xd143ad46438bae))) (q (q (w 0x128c01b8476868b 0x8b422b80bf0822 0xb642a583a91292 0x3ec14d8329143a) (w 0x14ac30a83c907fe 0x175c04386170c86 0xd1600188bb068a 0x1904442855f14fd)) (q (w 0x1d7c3aa85670eb6 0x21c2eb83451176 0x6142a340038006 0x7ac21e81f4810f) (w 0x5340c1845f0f0e 0xd1614e824b048e 0xbe42d580710371 0x29dc2c682750b96))))) (q (q (w 0x1d4c3ae84e109c6 0x12b425a817b0e46 0x1c600185530af6 0x14ec038869f0ec9) (w 0x18a4459829d0762 0x5043b1862b1136 0x3941f9862f0af6 0x154c186844506d6)) (w 0x5ab8006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95663820357678),(2,1026919682631073931),(4,15704604778),(17,13097638680886774136866),(18,6775141880085588885621298107613254),(43,100949106390483070995275783),(56,318053267070218750497456177046761377424642255205285928),(66,626472924513747514806054297794),(67,1139544858761240749),(68,15827675737901775355923),(78,381132868086438622484051445136945460682762),(93,129204293845038),(124,12986944728738331566097),(127,1130531),(128,1324114368224616454),(132,13020487818),(133,13020520586),(134,13020586122),(135,1859722),(136,14905419600110310195234),(137,13020504202),(138,13020536970),(139,13020602506),(146,107214464712872),(150,1324083581899038726),(151,1468216364308684806),(155,126455515512999),(160,111225898334037537991696463),(174,1044962122311344294),(175,10994736874783114616842),(183,1053944579064430763),(184,1053937981860438154),(231,1378133375302656018),(232,1378164161628233746),(236,133053390684339),(238,34458075464564892649193490),(242,62481261175213735669985597362130321492),(243,76473745596118426715701408),(244,126034796609696959604080660),(270,14020088512500382261301),(287,2150183021712667094620374800023562),(294,1130563),(297,309517352424379428233867362383),(303,130306826453197),(304,14499591248083033849922),(316,194621209362531),(317,1468229558448218118),(320,8301953677456122576942),(321,126457663258823),(324,2332724719933924086383570313297926),(327,15975159623998677270554),(328,124523196739434889154707464),(341,936862535504150543),(343,9335169527060293624013),(344,626472924476854024459007885506),(345,12175256455500821782538),(346,1540129),(352,1103511116020621519),(355,1053955576194228362),(358,1630361895557636173),(362,127008090243273),(363,129661279064764051601571852),(376,3039579),(381,1906742119637174596216205915406350),(388,106390194929471084095463456),(410,1044962122311344297),(411,783695061149524014),(412,194620672491619),(415,1094498968963555482),(417,133055538430163),(418,1049458021867192366),(420,130307833110700),(422,15385688009759605489756),(424,126034796753829742013726740),(450,10552235719785313468447),(452,8966176081197418266670),(454,136904030486741),(485,1094498417932353582),(490,138553499295962),(491,12986944728738331623441),(494,21270102396309607776060447882545332256),(516,194621209395299),(517,1288079525166710815),(518,1657391190573965353),(519,13761721485134651785282),(520,16242229475),(521,133056612294850),(553,316945294891546613540287283232),(557,136355080093896),(558,136355080093864),(559,128108541313192),(564,267427389981714209783853432858),(569,626472924144776597936163848386),(579,1909596618668884030),(582,12550799533),(584,138554371817644),(585,130307833036972),(586,138554371571884),(594,1094501165839007912),(604,12802319643320634392602),(606,8412710712439840768194),(614,139104530219221),(628,13724918087124272185396),(629,139104530219189),(630,1589841044185940016),(639,1135043461982863540),(640,1117027414004367540),(641,1135041812513849524),(642,1135043461982617780),(646,1751966233731678310),(651,1020110954126849414986589732944),(685,1945625415687847998),(692,14351864145614343323654),(693,3121521),(694,316944085707459067779077111825),(695,14647012050793696149510),(696,14315123789751604543522),(697,14942159955973048975366),(698,15089733908562725388294),(699,15089887040847405711394),(700,2596457950851595156746041150636088),(701,3481969),(702,115157895633830324409696288),(703,3547451),(704,15237542093419512086578),(705,3350797),(707,3481873),(708,3514641),(709,3547409),(710,14499591230488700059682),(711,3449113),(713,3547417),(714,3416349),(715,3547421),(716,3023135),(720,316948316837003108563388940302),(721,9335169527061367455956),(722,14647165183078376472610),(723,128108541313201),(724,2596448046424512636449281830101024),(725,21285537461348594944896604428785484452213073231912),(726,1819520228142235750),(727,139104933011672),(728,3186983),(731,75264118786709951224545474),(732,2028384577127457100133599765872650),(734,1589841044454375472),(735,3383599),(737,15495481220539210784782),(738,1364661063757054014),(740,1364661062817415216),(744,9335079445721964552386),(745,3186995),(746,3350835),(748,3383611),(749,2580783),(750,267427390867306544109615136794),(752,981853444283801659),(753,3219787),(754,14647165200672710262850),(755,1130597),(756,3318087),(757,2028448957264014187361744988487686),(758,14942313105852063088706),(759,130307833077932),(760,1130526),(761,15052993570294320398402),(763,15436169318),(765,16241475698),(766,1130524),(767,3187019),(768,16644128888),(770,1876106),(771,3023183),(772,316950433342833845773883916336),(774,3481935),(775,3514703),(777,995415928669298886),(780,15705358563),(781,3383643),(782,139104597016685),(783,14496194631),(785,198094285153421644000561152017),(787,15235301551),(792,316948316837003123958430973978),(793,136355885244595),(795,136355885326525),(797,75264044999737504878420162),(799,136905506881717),(804,3383659),(805,264948790594866604011866636302),(807,264948790558054204299589312554),(810,1013427025824710702),(811,94905289007684416478355482),(815,1135030266030194781),(816,11252964273515818975266),(819,3039591),(820,1135043453391888414),(821,287236849679566781135001829418),(825,133603280773274),(828,3394610777814538125343),(829,133605831188693),(830,2842959),(838,1139544861915447469),(839,11622025295916583190588),(841,16308986022),(842,95667914670223),(848,136905506963669),(849,16617155289764583561958767352223170594),(850,3514715),(851,9187577552375861838018),(852,986403780672577675),(853,8412589094907325808808),(869,1130520),(884,119858445148206),(887,1121530462131069129),(898,133605831123122),(915,12483379258),(916,1715937986267111512),(917,11946827945),(918,8633923006042501169326),(919,13825556558),(921,14630862938),(923,15033516127),(924,1715941834020946000),(925,232756606400986244287413043217),(927,106390194929471084095053841),(929,127005270589486),(931,1359923),(933,10589007627788848169020),(935,1135006073687965820),(963,810743601982406702),(966,1139539913106481325),(967,1135041812513849533),(1018,133605361385670),(1019,1008901983707070513),(1020,13429788191944845393964),(1021,1089990971088298185),(1022,1612353544764842051),(1023,1612353544764842019),(1024,1026942225639678146),(1025,13208413749512468447302),(1026,91276186993368266130579473),(1027,3383655),(1028,3383583),(1029,1117019166458323040),(1030,1117019166458298457),(1031,95668988412047),(1032,2941215),(1033,3449209),(1034,3088753),(1035,13023977845517972111420),(1036,1693419988130259032),(1037,2892063),(1038,13023824688490924466190),(1039,1860057022767808574),(1040,708130115142863265445177409553),(1041,38690090862208159234850878),(1042,1589841045125578814),(1043,316948316947827718983336312864),(1044,4464634540025912688710),(1045,1035907085978312785),(1046,3481959),(1047,133605428519114),(1048,1026940026280878283),(1049,15034073183),(1050,38689980145715469714325566),(1051,3547423),(1052,13613976375965979590670),(1053,133603280773290),(1054,1927611017178366014),(1055,15033827472),(1056,2482463),(1057,708130115585585138057680773134),(1058,15034171487),(1059,91277847263391892245962766),(1060,91280762353385084899541006),(1061,34458075442046894512341010),(1062,1139547609687875765),(1063,3023207),(1064,1616862642218795088),(1065,37783396456964789767815206),(1066,91579599102934788543299598),(1067,68917073743779359821660314),(1068,3121505),(1069,3121523),(1070,3514721),(1071,2744623),(1072,86745150360733360006496288),(1073,2892123),(1075,3416379),(1076,2580767),(1077,16912564348),(1078,15033516128),(1079,1135011022429913265),(1080,138550948823200),(1082,19441987899691059048259352647929495586),(1083,76472970819351584162988192),(1084,1891582220159402046),(1085,2596457946921811380661609713369117),(1086,9335079445721964413122),(1087,139102986281120),(1088,1139531116141191322),(1089,3481903),(1090,8412728724089973891266),(1091,13087752347),(1092,14765744323),(1093,16980418780),(1094,626465670036407043956284080288),(1095,1292603468779487280),(1096,118761350373583),(1097,104879037654952797627088928),(1098,3547439),(1099,139099966382240),(1100,9335079443522806939842),(1101,3416445),(1102,3514655),(1103,1121529912374952103),(1104,1040456870933176495),(1105,1135006074023149614),(1106,14315123807345938333762),(1107,16980418748),(1108,67706487482978475872878638),(1109,12550815917),(1110,103366643826827),(1111,1139547611231699122),(1112,3121487),(1113,3383631),(1114,114852675792889122835365948),(1115,3416411),(1116,2744607),(1118,136354475286653),(1119,16644833409),(1120,113261375381550),(1121,12685058214),(1122,125357010591919),(1123,65893910491366067390218379),(1124,102266258841646),(1125,12483674175),(1126,990912328639307915),(1127,136354072559711),(1128,13208413757209049612326),(1129,614087777442903266853474582558),(1130,136353267253343),(1131,11678072878),(1132,15680155845003858984974),(1133,126458870415455),(1134,1089999759597133854),(1135,8634085096041432768608),(1136,8929278097140443013215),(1137,15369764959),(1138,1008926169741123611),(1139,16309330130),(1140,11179150281119969304590),(1141,28411527860064937077628942),(1142,126456320278555),(1143,38689980082641981025804302),(1144,103366643851434),(1145,12550840490),(1146,2040037),(1147,138554371612844),(1148,37783396492995787353686090),(1149,76473561155699288189870284),(1150,4543690597876959958573564916219918),(1151,3449203),(1152,3383667),(1153,3039601),(1154,2596457949944827000555174401376306),(1155,124524082331790107717861432),(1156,3121529),(1157,14056842373115293548570),(1158,2028404384168011861222355525255174),(1159,14020628948305098670140),(1160,3416435),(1161,13909376520112424370226),(1162,111830250545372059864285234),(1163,139100771664026),(1164,1135030266232463564),(1165,1135009372759785644),(1166,9150422825756194070571),(1167,3121467),(1168,114852675792886373586575389),(1169,8264943079224374984762),(1170,13577272065944166195217),(1171,139104060407925),(1172,76472970792326687528386754),(1173,1117027414004408500),(1174,1139531664621740211),(1175,61484137663793039905343292652800270434),(1176,123156980031534),(1177,128657893703775),(1178,3481963),(1179,139104060407989),(1180,76473708765686722736128212),(1181,13355929156954310008879),(1182,3416427),(1183,139104597278907),(1184,15975159623998677336106),(1185,15680200890347055079441),(1186,1139545411738575036),(1187,14698438810),(1189,905332938320978086),(1190,14020102025498220789820),(1192,133605361270938),(1193,13577380167729191452720),(1194,3449191),(1195,8412728729038447247554),(1196,123709756711120),(1197,16980074656),(1198,68916852346815081822617794),(1199,1026944424662892738),(1200,9187505493132019597506),(1201,792726454290940009),(1202,6973661989615506342030),(1203,102815746965555),(1204,972892982260392139),(1205,76171366630316974051852488),(1206,16711876713),(1207,136903694622889),(1208,99517480566928),(1209,316950432973840415854866948125),(1210,856692290065372727563801321501),(1211,10588854480660022771726),(1212,267427390867306544109615177754),(1213,123709555318944),(1214,1458215),(1215,13208670462387877109858),(1216,133603213525146),(1217,1417376),(1218,102815948423322),(1219,2028448957264014187371642338213922),(1221,123709823721632),(1222,139104060407869),(1223,9335169527061367455961),(1224,12064621030353373036610),(1225,3023201),(1226,1121521666105114818),(1227,1094503914617913483),(1228,1139544861244612796),(1229,2596388618048186536242780974604314),(1230,4482729464376995730934185809141786),(1231,298122249755061988074601093973305689636895),(1232,114852675792889122835488860),(1233,120410617782426),(1234,133605831098555),(1235,2842911),(1236,123709823754385),(1237,316948316947827721182896439328),(1238,198094285153421643450671120401),(1240,1139544860908822701),(1241,70730278001252019864174786),(1242,13614273655877214765116),(1243,1008927827197264073),(1244,1630371791766306890),(1245,13577925168710481346668),(1246,133597307232307),(1247,856686849419560108616812060701),(1248,134702725243050),(1249,316948316947827721182359568416),(1250,21269615559049534883933341935431008270),(1251,10551960980964577107997),(1252,79167052046360),(1254,134156727894203),(1257,38690238436163496750579760),(1258,13577380158383141429327),(1260,38689980082641981025804314),(1261,871548477747684348347361263641),(1262,11342708881),(1263,126455716888743),(1265,16712007769),(1266,1873567821649920062),(1268,1715941834691952702),(1269,316950433342874385868051415102),(1270,139104932790453),(1271,316950433342874385868051169340),(1272,316948317353701132848765468742),(1274,1441853),(1275,316948316837003123408071114778),(1277,232756606400986243737321676817),(1278,133602676686911),(1279,13614242119134078582854),(1280,123709823844433),(1281,104576031423286146071412815),(1282,10551947470165627838481),(1283,134156727500883),(1284,134156726722611),(1285,16710967385),(1286,8486475166888452751554),(1287,126455783997608),(1288,14094483545),(1290,16712106209),(1291,136904298954960),(1292,126455985356974),(1293,15532689992000989839430),(1294,130307229155533),(1295,71637267540893067799756994),(1296,139100905914431),(1297,1058448728447606830),(1298,1058441581419814958),(1299,16242270435),(1300,1612355193965133894),(1301,1098997068012126254),(1302,136904701575337),(1303,38690238436163498361454672),(1304,106391412554193186776088656),(1305,1139547611231781084),(1306,94904034426425421198606367),(1309,15975303740284452724750),(1310,1094503916161613995),(1311,1058469622188753101),(1312,3039567),(1313,1049465172316979367),(1314,9187514501980474638503),(1315,114857140314786375599358012),(1318,16712007797),(1319,114857140386843969637417052),(1320,139104060407995),(1323,3121511),(1324,76171477315282266889027794),(1326,2596440611529356789758327236280337),(1328,1540145),(1330,13651694061332678328402),(1332,8633859916060064243758),(1333,69521315274640093655662786),(1334,9298280542512233480372),(1335,139104932921525),(1337,75264155693712196463329474),(1338,18112901908005026548790976257208696838),(1339,2535571101611267883558907536539682),(1340,95668787216528),(1342,139104932790485),(1344,616568194757086473871081144514),(1345,68010194893606106181468304),(1346,104576695506072249255043098),(1347,104576695506072249255059485),(1348,104579868404601372392775759),(1349,827042477460491789297842208840),(1352,1116988371609788462),(1354,931042135440921995911742750761),(1355,14020102025498824892508),(1356,115154907121677145612156960),(1357,1089990971088339142),(1358,2596457949339663019897467078934560),(1359,1058466873409495179),(1360,134156727763131),(1361,76171477324290564715593902),(1362,2596388618048186500213983955640346),(1363,13577380167728990126157),(1364,46850598408026187402313759),(1366,15975303738635185283101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313185,get4 s1313185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d941c4c3410711 0x1bac1df853b00e2 0x86409c85ab0eb2 0x125c122876108be) (w 0x50425a8763035a 0x18ac459857b1136 0xc341f986290c5e 0xa74222836b0aa6)) (q (w 0xfba038c00301ca 0x1bac2d5c3bf102e 0x53423d82450432 0x127424c845f0ec6) (w 0x172e07280030aa6 0xd142e580710ead 0xa741b5875b0ed2 0xd16114878680e3))) (q (q (w 0x27f43b245cb891a 0xcc404983508baf 0x140c26c81db14ee 0x1d741be86cd0a4a) (w 0xdac3b487230ea6 0xd8c1d140938eca 0x1d7c3aa89950576 0x112c22480930eb2)) (q (w 0x11ec3b184970ec2 0x24e3b483bf0ed2 0x1494198c35b0a05 0x18ac04986ea86a3) (w 0x18bc2bd84b3096a 0xdac12380e507e6 0xc3412281ad0aa6 0x27f445540938006)))) (q (q (q (w 0x27f40fa437d9196 0x185e3c381470c2b 0x24c29284f306fa 0x24e00182450eae) (w 0x12643b1847b149d 0xefc1f7862b1136 0xdac3b485530dd6 0xdf6001824701ca)) (q (w 0x16f618c85bd07ad 0xb6c2088a2508ed 0x19061ac83db092e 0xf541ed82690711) (w 0x11e423d87630c82 0xfcc317857b0966 0x1d5c049830d06b2 0x91c0d680e506fa))) (q (q (w 0x1da40018553048a 0x24e038836b0eb6 0xdf644d8a4d0a75 0x14921c4c1ef0a49) (w 0xdf431546418a06 0x39437583bf07de 0x8643b480030aa6 0x1d842248a7686fb)) (q (w 0x14ec24b84e309c2 0x15ec44d8763096a 0x16f4317862b08f6 0x1bac1df80f707de) (w 0x4e40e186b30632 0x92c0d681830f0e 0x1d4c3ae876506fa 0xdac3b485530e46))))) (q (q (q (q (w 0xdf600183890432 0x1bac321c3bf1539 0x864001855301ca 0xefc07b8a9c8c8f) (w 0x1a0e2a989d28ceb 0x191c12581830c2d 0xe241be852509b2 0x1d6c3b480030126)) (q (w 0xfca038c07106d6 0x1d84186844709da 0x154c24c84970eae 0x24e072836b0006) (w 0x13941bec227130d 0x14f4188831508a2 0x226c25984af0a6e 0xfbc317862b0af6))) (q (q (w 0x1bac3c383bf03b6 0x16f435981c30382 0x154c39187530eba 0xe2607281ad0006) (w 0xe2423d80930ec5 0x1d6c1228247035a 0xfb230bc76706d6 0x12d4331885d066e)) (q (w 0x1d5c3b0830d088e 0xdac2a98499092e 0x1a16001824b035a 0xc34344c7430ec1) (w 0x15ec25784b3088e 0x1bac1df853d0d32 0x6b4342876308f6 0x86400185530496)))) (q (q (q (w 0x18e420488028d0b 0x4fc53b857704ea 0x129c3ab87610a3e 0x1d740498499092e) (w 0x155c2a987230ea6 0x1d8c241836b0006 0x226c409853d08f6 0x18a4315862d100e)) (q (w 0x139c27283bf07de 0x39432386eb09b6 0x154c30b82190d0a 0x1d9c1b5875b0006) (w 0x130419981ce8127 0x18e42e98339097e 0x73e53b85770ae2 0x2064112822308a2))) (q (q (w 0x226c409853b0a32 0x18a4315862d1202 0x16a437583bf07de 0x1c8c3a9875d09b6) (w 0x39400185570aa6 0x712199c48308f6 0x10142184339828e 0x1854204c4d1024e)) (q (w 0x15e2253c55713fa 0x16a62ab855309b6 0x1c63b480710125 0x24e27384e514ed) (w 0x88c228844f039d 0x146440c8227044a 0x136c29d89a10a6e 0x18a448085570aa6)))))) (q (q (q (q (q (w 0x18b4409862b1136 0x136c1998536839f 0x1d92199c0030aa6 0x14b43b384db0c2a) (w 0x8a43c3814d028e 0x91c12581831196 0x12d2296c4d90006 0x174e2a98315089e)) (q (w 0x18ac44d852d0a75 0xc12382190aa6 0x1e1c11488ca8a5b 0xfb418c86b30386) (w 0x92c0c185530a5a 0x28aa296c003048e 0x12d429d851509b2 0x18bc315857b1136))) (q (q (w 0x3ac359831907e2 0x8a43c386eb0386 0x6b42a987071196 0x14b410c824b0306) (w 0x14560018247066e 0xc3405dc0bb0ec5 0x14b625784b508f6 0x18bc2bd852b088a)) (q (w 0x394001855307de 0x288c1084617835a 0x1d9423d89fd0ec6 0x185c3b383330712) (w 0xfbc315889b1196 0xc12280e50aa6 0x1da43ad80710a2a 0x4cc25387608713)))) (q (q (q (w 0x4e40498615089e 0x1d4c3ae88cb0b96 0xe4a253c4d90e46 0x129c3b246178162) (w 0x136429387670666 0x86412086470a7a 0x18ac403889b0712 0xc2a983ef0c52)) (q (w 0x1d6c038851501ca 0x15ec29643338ed2 0x4da1c4c5530c5e 0x1e1c0e981f5093a) (w 0xc643ab86b30382 0x5341c483f1061a 0x154c465852b088a 0x2a440d680e50006))) (q (q (w 0x154c5234389848a 0x126453484c0894f 0x18540fa8765038e 0x14ac26c87610296) (w 0x232c2e58527145a 0x21741f8830d0eae 0x129c348869b1202 0x39400185570aa6)) (q (w 0x2a441c482410432 0x1d6c03885150666 0x1d6c3b483370ed2 0xcce264847680e3) (w 0x42a19bc16b042d 0x88c29e4389806e 0x2cc05b8574894f 0x14b6285881e8a2b))))) (q (q (q (q (w 0x172e1ad8353099d 0x10020f2c40f03c9 0x155c2bc440f8646 0x185631483ee8af3) (w 0x37a316c0b10cad 0x1cda323c0a907ca 0x249c39046858062 0x19943388953097e)) (q (w 0x1b9a34fc5550aa2 0x86410046d181ee 0x156434f854b0afe 0xe8c1ac88908d3f) (w 0x211438682710676 0x1cda392c8e31066 0x20cc39287438586 0x20cc18e8321108a))) (q (q (w 0x20a41f589f08e4b 0x15542a884070cd2 0x24ca1f5c71f088e 0xe8c42247518932) (w 0x1e5611189788f23 0x88c32b891f1299 0x1cdc05e8709102f 0x20a605088450aa2)) (q (w 0xebc37383ad0ea2 0x1c8425089310f22 0x1c3442288e31252 0x19439b47519066) (w 0x9f4432c3050f23 0x1d4639288330ea2 0x19342a488ff14c9 0x177423387210432)))) (q (q (q (w 0x1b9c23c815b0f2a 0xe7405e82eb0e12 0x177619785550142 0x14ac32684451435) (w 0x1c8423d83eb08ce 0x177401e888102a6 0x24c449988e10096 0xd84250849904e2)) (q (w 0x194182827304fa 0x1c4c38688e30aaa 0x1c94419849d11b6 0x1d441a0871d0676) (w 0xe9a025c737108a 0x49c0ce43eb9132 0x21143a1804a8e4b 0x2444497404b9066))) (q (q (w 0x21ce2aa8751927a 0x111c15189950e3d 0x211245dc70d088a 0xf6a48fc8330e86) (w 0xb0c1d1892786b2 0xda442288330e6e 0x200434a83049253 0xda425083a3075a)) (q (w 0x238c49482b70d2b 0x12c38688451066 0xebc41486e6856f 0x12841d183ad1262) (w 0x20cc4998721108a 0xade41982b70606 0x20a6295896b0a4d 0x12fc494c9030959))))))) (q (q (q (q (q (q (w 0x154438f8669088e 0x199c25f492f8aaa 0x9a41b188288ccf 0x211419d8341084a) (w 0x4a40ab85769293 0x4bc2fc84a11262 0x119c25f800f09c6 0x201c32489010862)) (q (w 0x15444f884ad0cb2 0x1c0c41982ed0aaa 0x12c35883190e2a 0xa144b6847b0e26) (w 0x238c4a48271132a 0xc64497833b0e1a 0x11ec389804b0d62 0x1c7447089330e42))) (q (q (w 0xadc19788450682 0xade24c883282af 0x55e419849902ad 0x11fc0f0814510e9) (w 0x1dc1fa892508fa 0x196423384bf098a 0x24f4488858910ba 0x21242e085c70b7e)) (q (w 0x1c2c38185550aa2 0x56c0d983190e2a 0x73404441458e12 0x15bc2f2808f0156) (w 0x19ac33782b30c06 0x1c7c04284d9097e 0x2494259844708fa 0x1c0c38685550aa2)))) (q (q (q (w 0x6cc18c87150e16 0x1694301408582b6 0x11f423f82b303c2 0x11ac25f84c50252) (w 0x1924480819908ce 0x15643328659112a 0xa6c04240898aaa 0x14402a83050112)) (q (w 0xbb4384815b028a 0xa140d987150e06 0x2654295405581ee 0x1114223871f010b) (w 0x259c262408f8e1a 0x2244808153028b 0x155404789250cb2 0x6cc38e87150e06))) (q (q (w 0x11e404484b2811f 0x1c2402a815b0113 0x22641e686e7011e 0xbb42a883af073a) (w 0x1c54381870d0716 0xc641a0871d065e 0x22434f40558366 0x28405e870902b6)) (q (w 0x154400f80550752 0x1c54381838b05da 0xc641a0871d065e 0x128449887370366) (w 0x1ac4389883311c6 0xd0447089330096 0x1560ab82b7108a 0xc1c17181b30d3d))))) (q (q (q (q (w 0xb4050832f0bba 0xea405e870902b6 0x1c74499804b0d62 0x1cdc15b834111c2) (w 0x9f413881571132 0x211419d883300aa 0x24c202ac70d11c6 0x20cc02a80898942)) (q (w 0x23e250883280ab 0x19ac0ad822d0e11 0x11e42a2854b09b2 0x154418c81b30966) (w 0x23c49888730cb6 0x15415283a10736 0xcbc1a0871d11c2 0x211402586b10e26))) (q (q (w 0x1560ab82b71266 0x154422891f0745 0x22ec4a1862e811f 0xdac400829f07ea) (w 0x9f4373836901ee 0x23c1d78899079a 0x20cc47185510632 0x1ac4389870d108a)) (q (w 0x22402a81570096 0x127438c404b9066 0x12e419804b00ab 0x2114044c0bd0e6d) (w 0x21143a183ac811f 0x219434a41579066 0x20cc47183651002 0xe7c02583e10f16)))) (q (q (q (w 0x1f3a1d0c157108a 0x9f444c86f5102e 0x23c3b983a106d2 0x21144718551075e) (w 0x24c402583e10f16 0x20cc24c89330942 0x1cda047c1570142 0x2114419808f119a)) (q (w 0x10c40c68466811f 0x15ec4168935095e 0x6720abc5550aa2 0x56c41c418d8b92) (w 0x151c3e743a192a6 0x254c10c847909b2 0x19641008467097e 0x16fc433893d1222))) (q (q (w 0x15440ad819b0b82 0x1f2c19785550ab2 0xf84422808f0682 0x2243b943f58096) (w 0x1aec3fb805907ea 0x211418383210113 0x284498804b07c2 0x1a1418243f59066)) (q (w 0x20cc13e83f50b93 0x20cc1b385c887eb 0x172642283a9011e 0x1724183831d0111) (w 0x28447083f504e2 0xea446d89311266 0x238c24e84a10932 0x12c1f0878b1066)))))) (q (q (q (q (q (w 0x2114047833b0682 0x22642288330e86 0x220422280851015 0x238c422808f073a) (w 0xf8441980890f16 0x71c49140858096 0xc76262815302b6 0x18f444a8911033e)) (q (w 0x15542ac84310c8a 0x2241ce87cb065e 0xf8415b88e11266 0x211404783410096) (w 0x211c3b943f591b6 0xcc03282170fee 0x244426281c70e6e 0x1564322863d112a))) (q (q (w 0xe743e5832f0aaa 0xadc47089330112 0x236c422808f0682 0x24c402583e100a2) (w 0x1dca2e4c8330942 0xe740a9815b122e 0x211404782b71266 0x177602583e10112)) (q (w 0x3422f2c7911065 0x16540138021012a 0x170415982610aee 0x66c32582cf08fe) (w 0x1aec3fb88fd01d2 0x17e42f185dd0bca 0x1724217812f0bea 0x2141fa81290256)))) (q (q (q (w 0xc1425080511262 0x2264142827d0dea 0xbb447185550ab2 0x1cd43e187890716) (w 0xadc4708933075e 0xd0402583e10f16 0xe6c419849d11b6 0x86422808f0112)) (q (w 0x56c33681450ee5 0x155447e815702a6 0x2241ce87cb065e 0xf8415b88e11266) (w 0x211404783410096 0x1794028893111b6 0x202c1b1852a804f 0x1f3c23d8027088a))) (q (q (w 0x127415b89330042 0x12c1f0808f1066 0x26840ab8698804f 0x20a43e6880b08f6) (w 0x9c182827d06c2 0x1f2c19d85511262 0xadc4708933075e 0x20cc24e88db0682)) (q (w 0x211404780890736 0x12c1f080210f9e 0x202a010c8330942 0xc1c2a884b50a56) (w 0xc843fb829b1002 0x841708271093a 0x2114047833b0112 0x12c1f0878b11c6))))) (q (q (q (q (w 0xc740cd40279066 0x199432c88951202 0x236c49988e1004e 0x1fdc02c849d0932) (w 0xcbc2aa85591262 0x1aec1ce83410f96 0x22417082710642 0x238c422808f0676)) (q (w 0xf8441980210f16 0x8641984a10096 0x9e1d482e90079 0x135a025c34109ad) (w 0x2161a084cf03da 0x1f22044c5db0401 0x9fc138408f8932 0x151c17383d2812b))) (q (q (w 0x101c25f40d18a92 0x55e0d986b4828b 0x111426c89b5095d 0x1f6a159c52b0a4e) (w 0x264409742b791ea 0x22540cc42e1849e 0x95420a890c85d3 0xc8602e819c863b)) (q (w 0x11da1b0c5430f1d 0xaec1d483f585ce 0x176e0c384948b93 0xea22eec4ef0a49) (w 0x61424945e3875e 0x1d1a2f2c2450a8e 0x6640fe85f5824e 0x14e20ccc8950afe)))) (q (q (q (w 0x51c48d46039212 0x4dc325c11b0232 0x19be247854a8cd7 0x841ff863b0801) (w 0x5162aa81448c77 0x2432342c47b0a71 0x34a01fc03f0082 0x1302046c0ad011a)) (q (w 0x1a562aa80ad880e 0x1a7e02e80610d61 0x1a7c38780590d6d 0x1d0e46080028e6f) (w 0x12d23c8c3810041 0xc342294833861e 0x18447744538ace 0xaec1e383a89073))) (q (q (w 0x1c3c05386f08577 0xc3417b48458ede 0x21ce2b389d490cb 0x1bba2edc5db0429) (w 0x25042ad46ef8532 0xecc449839490eb 0x175a449c5590aa6 0x6fc36045d7847a)) (q (w 0x1f5c00285fa9177 0x23860de81bb11b7 0x238e0de81bb0d55 0x23f63ba80050e4d) (w 0x15641ca867d05ed 0x1de4156830f0cfb 0xd541a149098936 0x142f8490d873a)))))))) (q (q (q (q (q (q (q (w 0x181c17b491f8e2e 0x248e18782ad12a6 0x24962a3835f0a01 0x242c4a6492f8a96) (w 0x242e2ac8553055a 0x146a498c9130a35 0x155c2a986038c06 0x15642a989229267)) (q (w 0x11ec22389329247 0x130417883949287 0x2526112898685e3 0x8c424589250f19) (w 0x25164a28500924b 0x15242a382e70925 0x259e0c08492929f 0x1c024a2c94509fd))) (q (q (w 0x16f24b5c3b10766 0x25b62ac85530366 0x1b1a4bcc62709a1 0x1b524c4c6ff06ee) (w 0x9e24d7c7bf06ee 0xbd231cc5770c72 0xefc3e049cb855a 0x1fa24e7c96b0de6)) (q (w 0x136c36049d189b6 0x136c3de49d38d8a 0x1d941dc85a893ab 0x275e37587690ece) (w 0x27861ff897b07b1 0xa424f3c4ef0a8d 0x5c22682f91166 0x12d2148c5590616)))) (q (q (q (w 0x22cc33182f90516 0x5c03b85850b12 0xa2e18785590aa6 0x492185c229048d) (w 0x22c417b444d837a 0x22c61b584028b0b 0xf624f9c4d9140d 0x197a4fcc26904d6)) (q (w 0x27e44c5465f939e 0x27f623d871a939f 0xebc1dc88570e21 0x9c2503c7170e1a) (w 0x290a509c325064e 0x286e2928527053a 0x140c1ad826b1489 0xb4c3514a259436))) (q (q (w 0x12b40bc813f03c6 0x157c25785390a6e 0x7dc1bc8a768d47 0x10c438c4a2b83f2) (w 0xcac134832c946f 0xcb622384ae8657 0x91251cc4c90821 0xe405f4a45845a)) (q (w 0x292e15683949493 0x1c342908a811051 0x1c6c24c852f0536 0xc1c1dc8a2f08f6) (w 0x293e222855f09b2 0x27c4529c27306d1 0xb0438d88dd08f6 0x11141838a4f0e22))))) (q (q (q (q (w 0x1c842af83570a42 0x13c438e850b09f2 0x1c6438b870d110a 0x199c2174a4f8dce) (w 0xd5c1a146678a16 0xe2c38685b714ab 0x20d2527ca4f0536 0x119a41ac55f08f6)) (q (w 0xec43884a5b82b6 0x298e099891e94bf 0x7e4532ca170e3d 0x12bc3328593013e) (w 0x8942bb8015036e 0xdac38180cd044e 0x17cc36480e507fa 0x1c2c37383c1062e))) (q (q (w 0x3ec358871505a6 0x299e1d783070802 0x24404f81f714c9 0x6d40db80730aee) (w 0x1a642c9857b095e 0x17cc53385390d3a 0x1b2435883c1062e 0xdac07280fb0dce)) (q (w 0xc1c16983fd0802 0xebc38a870b0e06 0x164c03c809f0286 0x14d4299855f0b16) (w 0x5406780cd0192 0x50e0a184ae80e7 0x1c3c257844b00a9 0x16442c38079061e)))) (q (q (q (w 0x1cc3328143013e 0x32429a855f002a 0x12ca00ac0cf019a 0x5c03c85890cc6) (w 0x542bb85f3062e 0x33c11382250d92 0x1c0c1e180c90782 0xdac2af87150e16)) (q (w 0x15943f940158a6a 0x7d200bc8bd0f9e 0x127422f40558212 0x1e6096843080e7) (w 0x234c48f81271185 0x92c0d681831142 0xda41398717048e 0x9c41af83550a4e))) (q (q (w 0x8ec2a9870d0e2e 0x100c18383ff12f6 0x2314123409f86d6 0x27c136824b0193) (w 0x7bc0c1891e813f 0x33629382470496 0x1c4c067c3770d91 0xdac04f80cd0e3e)) (q (w 0x6f4125409f8476 0x76204fc09f019b 0x290a0a1c1ed0996 0x117a112c3fd0536) (w 0x9bc194426d8536 0x7b40fa453384d6 0x15de0fd80c28a6b 0x290c13682a10101)))))) (q (q (q (q (q (w 0x6fc0d5849f0262 0xdc016803101fa 0x14ac29384230be2 0x1c4c1b583770e3e) (w 0x11ec51745898d92 0xda414a82708b23 0xff44ac839d078e 0x4c40de81aa873b)) (q (w 0xe7424f826d1143 0x14ac2f880370062 0x16021cec7170e1a 0x23744cc86590cd2) (w 0x2140f684b50e3a 0x247c1878447038e 0x9040dd870f03ea 0x6ac30c84a1035a))) (q (q (w 0x1c7c07d86b10936 0x1606450849f0e32 0x201c45ec8dd0861 0x12b413986590fea) (w 0x111c38d847b10a6 0x10c423c885090a7 0xd0419d88dd1272 0x214c39083c90746)) (q (w 0x126c387830f088e 0x1c642c081270942 0xdc01c8031093e 0x1c7c07d86b10e2e) (w 0x15dc2c4839d017e 0x155c2a981fb06d6 0x1c821cec09f0476 0xa4c42983fd0792)))) (q (q (q (w 0x126c3878283061e 0x49c09a87190942 0x18f41e487508aef 0x111c42984310e42) (w 0x1c3c38d88dd061e 0x4d438c84a10936 0x16261a0871d024e 0xec01a81bb0355)) (q (w 0x24e41d482dd0926 0x14e23a8c49b0792 0x11ec25f885190b6 0x1d4439086690446) (w 0x154c24d871b11ba 0x8ec38e87170aae 0x127c38c4751865e 0xcec2c4875110a7))) (q (q (w 0x1c7c2ab85530682 0xe922c4c23b0be2 0x16023a8c3c7057a 0x15dc1d6803b006a) (w 0x1b9c2f8858906d2 0xddc38980fb0d62 0x155c2a9836b0e3e 0x8ec364839d013e)) (q (w 0xbf424f85b6873b 0x9c41e283fd074a 0x14ac1b48751052a 0xe960d2824485fb) (w 0x7d409a822506c2 0xbf41a0833b0286 0x149c38b870d0be2 0xa5450642258a56))))) (q (q (q (q (w 0x20b421842fd86d2 0x7d425f81270cda 0xd040a1871d11ba 0x127c38c82fd065e) (w 0x136438684a10936 0xe74293852b088a 0x8ec2ab81fb06d6 0x15de52b8430873b)) (q (w 0x8da2c0c63d0861 0x238a2c4c24112ca 0x9140de81bb024a 0x7b40ec84ef0b12) (w 0x8d4122463d83e6 0xec42c847518376 0xc341a188af0e42 0xbf438d814306ae))) (q (q (w 0x126c24f86270e1e 0x14ac26c84450942 0x1c4c1bb871f0a4e 0x1c44364870d06d6) (w 0x1c3c485871a8b23 0x88c462c4a10936 0x1b9c05888d38772 0x7640fa49598476)) (q (w 0x4c43a8891e92cb 0x1c8427784fb12ca 0x1c441b5852712b2 0x256611d81fb073a) (w 0x295e4b28131123d 0x914532c1a503e9 0x295c533c1ef03da 0x29a63a8823b03f6)))) (q (q (q (w 0x50c1b4894b1419 0x127c09881bd03ea 0x29a427b891f0942 0x1d4411d870d03f6) (w 0x54c02881aa89ef 0x15fc306820305ee 0xcbc1cc86250c42 0x1c6c267830f055a)) (q (w 0x189c0e382190e1e 0x7d412284a10936 0x247c52b8131037a 0x8ec386855903f6) (w 0x7544bc42038ea2 0xf3c249854c9297 0x17bc2a64a5784de 0x27fc4194a6987fa))) (q (q (w 0x1c64387844711ba 0x29a443e827f04fa 0x1c3452b8a9b04e6 0x252c24d81ad0e2e) (w 0x13dc1018233048a 0x1c4438685530ea2 0x1c8227bc23b0e3e 0xdac4ac84f711a6)) (q (w 0x1b9c05880fb0d62 0x27c0fd85530b22 0x27e1ce823b0e22 0xbd41ccc61f0731) (w 0x7ec04f88ca85eb 0xe7624b8718813f 0x29dc30145918a12 0x14aa301c55d088e))))))) (q (q (q (q (q (q (w 0x197a30fc369052a 0x7c2469c3af074e 0x14ec04581c709b2 0x219c44d80d303fe) (w 0x104a045c2230b2a 0x974313441384ba 0x17be0c285ee8b2b 0xd82313c25b0211)) (q (w 0x107c521436186be 0x12f612c84bc9297 0x22d24a9c55f12a5 0x157c4a648b58aba) (w 0x25661f189be929b 0x20824dfc3e5150d 0xf8c4ba482187ce 0x210e1f2884292eb))) (q (q (w 0x114a038c02100e1 0x41c18e445387be 0xc262b38308863b 0x187a492c11f1249) (w 0x22244d9461f8706 0x290e4738a5893ff 0x205a0a0c5670281 0x154c2bc48178abe)) (q (w 0x286e47a8a1a8af3 0x193a411c5631045 0x157c517464f87c6 0x1cee1f3873a945f) (w 0x94a52cc5631529 0x106453b425387be 0x16f62b385bc94d3 0x24a33ac5610ce9)))) (q (q (q (w 0x15941ee40938832 0xa4613a829087bb 0xaca28bc5630a2d 0x8e40cc42b38abe) (w 0x1aae09286aa8333 0x1fea421c23b1085 0xf7c4324a718706 0xc261ef830890cb)) (q (w 0x27ea1efc5631341 0x158443d49a187ce 0xa461bc829090f7 0x14121d0c55f0741) (w 0x13424fdc22d0452 0xe9a282c7050a0a 0x101c2184a77875e 0x15642a985aa94f7))) (q (q (w 0x29fe007812c8b57 0x25ca540c2330489 0x10240fa4973855a 0x7d409a894a8813) (w 0x7bc0f585250dde 0x15642a986428ddf 0x18ac44d894c8c87 0x2a3609a8a1a950f)) (q (w 0x1612547c1331435 0x11ec3888539055a 0x13bc0a18721075a 0x7ec2ac855309b2) (w 0xd8c26745858476 0xc3c2c285271523 0x18c01880350d62 0x1c6c38781d90be2))))) (q (q (q (q (w 0x16540d481f503d6 0x8ec0fd849b0942 0x7ec46580510432 0x1409281088353) (w 0x7ac54881d88b0b 0x9142938a8d03ea 0x92c31e81f49527 0x1c4231ec50f056e)) (q (w 0x289423d804b12e6 0x247c37387510e42 0x154c31e813103e6 0x127c28782b70ab2) (w 0x8ec250870f0e36 0x126c2ca8a9303de 0x9140fd81a91196 0x257c2a082ea8353))) (q (q (w 0x13dc10183f707f6 0x3f437385890162 0x6a438b81fb0d62 0x1c4412281f503d6) (w 0x2c444942038476 0x3ec38986e7061a 0x254438882ad0406 0x7d412281eb03b2)) (q (w 0x1c3c24d871b03f6 0xec07284a10476 0x17c40038037005e 0x792101c23b0356) (w 0xedc1da83b91026 0x2c417b867d0c16 0x254438886e7055a 0x9140f581d9096e)))) (q (q (q (w 0x1ac4187829103ea 0x17c4018803500c6 0x15642ab85530d92 0x1c54385809f03f6) (w 0x1284387849b0e36 0x1c640d4871f088e 0x80c028823b093e 0x1c4c07d86b08407)) (q (w 0x1506186830f09ef 0x1fca101c2030495 0x23422c4c7e7088e 0x8cc48f463d8aae) (w 0x224e24d89fc8cfb 0x126c46e48d18e42 0x101426c84d11527 0x201c40984311032))) (q (q (w 0x27c2ab86590cba 0x6a438f8447024e 0x7cc11d81350e32 0xd545414a958406) (w 0x19f2541c26b04de 0x2a5425688d10ea2 0x111c0988553048a 0x4d438c81a90e3e)) (q (w 0x1c3c12585410406 0x7ec46584a10476 0x80e22084d08353 0x22d233ec1fb1195) (w 0xc3c3d247298e52 0x136435348d18d76 0xc3c250870e952b 0x6a411d81bf0d62)))))) (q (q (q (q (q (w 0x128433e4aab8cfa 0x28c65188246955f 0x1494558c1ed14c9 0x127c38c84470e3e) (w 0x18bc2bd84b5088a 0x15642a986c901f2 0x1ac455581ad013e 0x6f40dd891f037e)) (q (w 0x3e611d81a90cfa 0x111422385250e3d 0x2ad624f867c9567 0x2ad438c8ab11565) (w 0x19f40de81bb123e 0x7d2558c23b0352 0x10bc0938a9303aa 0x6ec48f85570866))) (q (q (w 0x8ec0d4867d037a 0x247c0ea8a64956f 0x6a433e81bd0376 0x121416b4a658476) (w 0x9841448045076e 0x16cc37384c50b1a 0x1c440fa812d038e 0x8cc4cc8127027a)) (q (w 0x2a4c26e86690862 0x2adc13a8a650e3a 0x1c7c40c851f09b2 0x1c2c04f82390aae) (w 0x247c0ed87150e06 0x3e438981bd0376 0x204c48088070cc6 0x196445980570cba)))) (q (q (q (w 0x154c0d68ab1096a 0x6a40df86b10ab2 0x8ec557870f0cfa 0x243411240459556) (w 0x13f430f82951536 0x14ac293863f08be 0x10940228a170702 0x6f40dd891f03f6)) (q (w 0x8ec07c87130cfa 0x8ec33e88530352 0x91c1fc8548808b 0x754204412d8466) (w 0x136409686690e3a 0x197440388130a32 0x1c6422384b50cb2 0x27c2ab8553156a))) (q (q (w 0x6ec48f8aab035a 0x1140d4867d037a 0x28c2096c23b0e3e 0x2aac04f85590aa6) (w 0xcaa04fc23b0e26 0x6a40df812d0942 0x1c4a096c67d008a 0x9b429583fb01f2)) (q (w 0x1bbc12381f5026a 0x6ec48f812d008a 0x8ec0d4867d037a 0x12d44c9809e81f3) (w 0x1494293844507f6 0x1bbc12380f903da 0x2aac0d68553025a 0x19f40de81bb123e))))) (q (q (q (q (w 0x116022823b0352 0x27e3f184470fdd 0x6ec07cc0050bed 0x14300412d837a) (w 0xab44bb41a98fb6 0x72112c0db03b7 0xd8c4d242398542 0x986114872c8477)) (q (w 0x190a13ac3770b55 0x1c4c38e8669019e 0x33e390871f0dce 0xa2628281330c31) (w 0x1d82150c1d70d26 0x1da216bc719047a 0xf2195c721047a 0x81c03682930c26))) (q (q (w 0x13c14088d70412 0xffc4f081f5110a 0x232c1b5840312f6 0x154c32a87550ebe) (w 0x215c05e88d68503 0x16a44eb83af0eb2 0x70c34987650502 0x60c1148787028e)) (q (w 0x232c12582470432 0x143c3aa875f0656 0x1d8c54f88d68503 0xebc1dc847b0eb2) (w 0x226c10c85790a72 0x154c2ab851d0d02 0xc4c24084b28813 0x6b446b801f013a)))) (q (q (q (w 0x1d743918409048a 0x1a2c2c986b30ea6 0x155c28e86870af6 0x111c419409d8aa6) (w 0x125c3ab82d70627 0x232a204c5530932 0x111c344409d813a 0x11ec4a984af061e)) (q (w 0x10262a984090ec6 0x4c13d80431321 0x16c03b82f900ea 0x1d8424e8757061e) (w 0x22cc409851b088e 0x199432c865d0b16 0x1c1c2ac85570812 0x4e2a987530eba))) (q (q (w 0x54422182970035 0x104c23d8933088a 0x4cc34984970ec6 0x2f43ac40438432) (w 0x71c29d82170772 0x1a040b681e91136 0x180c28d87630122 0x10c16b84471286)) (q (w 0x864114878711ae 0x6b40db8245091a 0x2741bc83710026 0xa0407d86eb0d66) (w 0xcac46585570aa6 0x4e3a9875d0e46 0x1b3400980e70dd5 0x166406d40138e0e))))))))) (q (q (q (q (q (q (q (q (w 0x2762818a148087 0x154c32a88ab03ae 0x1a4c320427b823e 0xa0608d8147029a) (w 0x71411480fb048d 0x195413d82810f0e 0x195404e44098aa6 0x227a04ec2290aa6)) (q (w 0x27434983cb070e 0x10262048245091a 0x284218881101b5 0x1d5c4cb844700b6) (w 0x101424c862705ae 0xa8426981270266 0x155c0eb86930a0a 0x1d9c38388cb0ab2))) (q (q (w 0x234029803e890b 0x20dc2cb80db01aa 0x1d641dc853b0d3a 0x154c05088d7017a) (w 0x1d4c3ae87230ab2 0x101c2bb853880a7 0x2362ab855308f6 0x4e40298a23042d)) (q (w 0xaec24a847680a7 0x7cc02940d5858a 0x49c223808d0ec6 0x4cc16b82190eca) (w 0x1d9c383832b1196 0x36a029c6b301ca 0x1d6405483b90e96 0x7d40b6820901aa)))) (q (q (q (w 0x8642ac855311ae 0x39424c875700b6 0xc5c1b882e08577 0x206400782cb061e) (w 0x204c2178465095a 0x1a5c40386490af6 0x23429c86910d32 0xaec3b1847b080e)) (q (w 0x154c16b8411088e 0x1c1c19588cb0aae 0x1d9410c87670eba 0x9cc22284428577) (w 0x22cc2bd82f9095a 0xb2e29c86910d32 0x1d5c23d830f00b6 0x125c24e87630826))) (q (q (w 0xaec24ac5590aa6 0x1b340fb848500a6 0x3ec37587870d66 0x86411489fb01ca) (w 0x1954122848d0496 0x10243b380130aa6 0x14e465832b0e0e 0x70c34984950d65)) (q (w 0x60c1148787028e 0xaee38388cb0432 0x12564a9860705f1 0x110c187805b04e6) (w 0x12743b184130eae 0x51c0a68693092e 0x6b438388cb0ab2 0x16c021895289fb))))) (q (q (q (q (w 0x12743b18757061e 0x2843838559092e 0x1acc07288cb130a 0x7140be824701f6) (w 0x91c07d86b309fa 0x29a2021c1ad0576 0x154c25784b5062e 0xde41be85388577)) (q (w 0x226c40988191456 0xf0c15d865b0cba 0x7dc22385530782 0x20641b88a2a8577) (w 0x197444d88130a6e 0x2ea1bcc5530cb6 0xde4257883308f6 0x1bac36681f90576))) (q (q (w 0x1d4c3ae87230aa6 0x10c16b8447035a 0x10243b3801300a6 0x1a4a009c8cb0656) (w 0x91a021c4a5028e 0x2ee0e181c1068a 0x14c00986b301f6 0x2ec12540139196)) (q (w 0x136c3b2405381f6 0x51c14086930ece 0x71205dc24b14f2 0x136c3b3828104f6) (w 0x9ee2a9865500a6 0x84410980370c4d 0x1d942eb869309a6 0x2ec26c824104f6)))) (q (q (q (w 0x9ee2a9865500a6 0x232c3498a8f0909 0x27426d87668503 0x8a43c382810eca) (w 0x1acc26c8245091a 0x195402980bb01ca 0x1c1c009827b0aa6 0x1f7a009c8cb0656)) (q (w 0x14e3ed87d709b6 0x180443584db11b5 0x244a04ec053000a 0x1f9c3f6851b080e) (w 0x154c3f987f10b12 0x1408740bb8aae 0xbbc256427b883a 0x232140c42f1372))) (q (q (w 0xaee09381a513ea 0x15ec41689350501 0x7d40e384c10cda 0x2743eb84070576) (w 0x1e9c223847b139a 0x1f6c3ef87d10faa 0x155c2a981230846 0x1654250849b093e)) (q (w 0xaee0e986aa8503 0x7d40d388f30b09 0x1232140c2810576 0x27042c242d78376) (w 0xaec0fa8a8d034e 0xa0616b828111ea 0xbf4177c3570a05 0xe04195c52b0a4e)))))) (q (q (q (q (q (w 0x101c42d84c4868b 0x1f943f58379929a 0xdf62ab87ef0fe6 0x1026360830f0f59) (w 0x1a4451789010986 0x155c2a9853b08f6 0x12b40518a74883b 0x9dc41b857b01b6)) (q (w 0xc3c33386710cda 0x2ec20384c503ee 0x1c0437286c50f62 0x1d343cf87dd0fe2) (w 0x155c2a9841d0e42 0x130a05dc37d0ab2 0x24143f4442f90b6 0x12162ab85530fda))) (q (q (w 0x121420e80bb0fcd 0x253418787388177 0x1d143f487ad0126 0x10762a984db0f2e) (w 0x15c051847d0bd5 0x15ec30680db095a 0x1314338866d106e 0x1fb426e8407061e)) (q (w 0x1fc438087b10fce 0x1074390874d0f3e 0x154c05d841b13a6 0x2ee1be85590aae) (w 0x1f8426d842f07bd 0x155c2238589013e 0x9c4142837d0176 0x2a6c1d483af078e)))) (q (q (q (w 0xcbc1b183671506 0x1ea44ac86f88177 0xdf620387190f72 0x1bec3dd80a901b5) (w 0xdf4260442f8e36 0xc3c517437d8aae 0xdf404f86c10f5a 0x186c480842f08f6)) (q (w 0x14ec34e8691106e 0x10721bec5590aa6 0x1b043d686e10522 0x27e3f7809f0fc6) (w 0x1bfc3df80a91215 0x19a426d87eb0f5e 0x1efa04fc37d013e 0x29fa1bec6ff0772))) (q (q (w 0x17b404689f10b6a 0x111c203830f08f6 0x1ed43d187bb0522 0x1ae436a87b90f0a) (w 0x154c1dc83c10786 0x130220ec4db0aae 0x101c187847b1252 0x1bc435786fb088e)) (q (w 0x154c26d841d0df2 0xee43de441d8aae 0x27c1be841d0dfa 0x2a41878224813f) (w 0x1b143d887ed0f82 0xeb404f87210e02 0x7c01a83450176 0x2284028806b000e))))) (q (q (q (q (w 0x8641048207038e 0x1a4c0fa80e501f6 0x6f4098824b048a 0xa0408d811d0272) (w 0x156424f849b0942 0x68412240138026 0x12ba04fc22911e6 0x101c22384c11206)) (q (w 0x16e205dc5570aa6 0x6f4122417782ee 0x85401c80c08503 0x10761af8828868b) (w 0x15d2217c341099d 0x982052c0a50146 0x70c0e0891f0576 0x1cfa242c717037e))) (q (q (w 0x247a27ec5590aa6 0x92c0e181c10616 0x14760e1891e8617 0xaec28fc1850919) (w 0x15e618586b08aef 0x1564321867501ca 0x15e22c9c0450e12 0x254a07bc0e501ee)) (q (w 0x15e64a6856b8ad6 0xaea2d4ca2708ed 0x1c7a2dcc1c10386 0x86445a853b149a) (w 0xe42d445d78aa6 0x12cc38d8479042a 0xc64317857b12a6 0x75c2dc86b109fa)))) (q (q (q (w 0x1c5c02287090aa6 0x1143848211035a 0x17ae38985f10dce 0x1c74315889b0bad) (w 0x534358869309fa 0x90448f830b028e 0x1b9c2f582290456 0x13f638980450e12)) (q (w 0x125c0c88405146d 0x113c2e981d709a2 0x24c403857b0e3a 0x18a431781cf09b2) (w 0x154c1bb83ef0c86 0x1c0c38585590aae 0x3d410c87070e2a 0x8ac114891f0272))) (q (q (w 0x114384847b0e36 0x11dc15f89948127 0x52c22b86930822 0x73e00385270a4a) (w 0x2442c1804701ad 0x1a7453485f30b2e 0x164c29d837506de 0x24c38f81cf09b2)) (q (w 0x11ec24084830e36 0x1c2c38b855308f2 0x4e400f87150e06 0x1c241158229123e) (w 0x11e07a8219008a 0x1c6434984991179 0x1c3c222814b0322 0xc2429582b3145a))))))) (q (q (q (q (q (q (w 0xddc403885d0e3e 0x16ac348869b06d6 0x20fc03780470a7a 0x864114822b123e) (w 0x11438485570aa6 0x3d427e85f10e0e 0x91436487130dce 0x2a641ef404789fa)) (q (w 0x24e2ac855306ee 0x20206bc0f50dcd 0x86441f894d0afa 0x524019802f048a) (w 0x22ac48f8171028e 0x15642a981f504c2 0x11c06b80450e12 0xbe38d87130d92))) (q (q (w 0x1ac40a689e312d9 0x5f4242871f0576 0x81c38e82450126 0x1c5c022870903ae) (w 0x1c1c017871b08f6 0x1c4c364804701ae 0x24e0b685f0805f 0x11c0228709005e)) (q (w 0x17c43548710805f 0x11941b182a5055a 0x11e02287090c92 0x64638b82bb03e9) (w 0x247a0e7c9230e21 0xe04389444f9156 0x156423d85bd0907 0x125c38d448586d6)))) (q (q (q (w 0x1c82242c0e5090a 0xa7422f84850a8e 0x1b9a242c4d90a4e 0x14dc29c81ad002a) (w 0x16f432d87131136 0x125c38d847b095e 0x11142ac855308be 0x5340d6829d06d6)) (q (w 0x16e412386b101ca 0x60c0c285470e42 0x1c2438b814d0322 0x1ac200ac527008a) (w 0x540c285b9090a 0x9140fa8247035a 0x11438487170456 0xa7429340158232))) (q (q (w 0xd1c351419188be 0x1a4428c851b097e 0x192440988ff0cb2 0x237422384670c9a) (w 0x154c38a87030e16 0x1c7438d847b0aae 0x155c2a98930868f 0x18cc4868548890b)) (q (w 0x59441d892489fb 0x2a1438841658456 0x1a4430d85f1017a 0x28419785390dce) (w 0x20ec4c089a50432 0x11438485590aa6 0x126c38d847b0b2a 0x160e118891e8afb))))) (q (q (q (q (w 0x253c49783490a01 0xe7e1cf83448693 0x3f22cac0070be1 0x91c12285bd8b72) (w 0x1c24108871707d2 0xab417845d3808a 0x16a4387871b11ba 0x136429f8719060a)) (q (w 0x149c14d8455052a 0x3041c380310a56 0xf2443e8711068a 0x1c5c1d785d30e26) (w 0x20ec38e85590aae 0x8540508211038e 0xbc602287090b2a 0x29121a2c4590aed))) (q (q (w 0x123c15d8577829a 0x11438487170baf 0x17ac1a282708bd7 0x165410887170a56) (w 0xbc42a5854909f2 0x120a178c0450e12 0x14aa178c2f10ba6 0xbc21a2c29b0532)) (q (w 0xbc60228709045a 0xbc241c3bf0dcd 0x17ae1c085d38e26 0x140a301c2f10e42) (w 0xcc2303c1d703a6 0xbc426c87210afa 0x1c2430185251382 0x11c32c4613808a)))) (q (q (q (w 0x1ac423d830f095a 0x126c031871b11ba 0x1c6422f814d0356 0x1a4c14e84450aa6) (w 0x247a023c0450e12 0x1c3c00a804708ae 0x148417887210942 0x7d40e985f10c26)) (q (w 0x1c842f580450e12 0x1484546401585e2 0x5600a86130c06 0x140a023ca4f0e21) (w 0x13644e0826b0afa 0x127c295852708be 0xbc439080450e12 0x1284195457d802a))) (q (q (w 0x46c0988693093e 0xbc402287090afa 0xff2195c0150b2a 0x1c441dc802f149e) (w 0x1b9c2958527074e 0x140c104836106ae 0x53434981f5048a 0x1c2408d8a2d0296)) (q (w 0x149c1788721008a 0x15f600a832b0a56 0x1cdc4ff81cf0e35 0x117c03984970e1e) (w 0x9ac137835f06ae 0x7040d686070d62 0x23cc48f848d1156 0x1c1c293852b0afa)))))) (q (q (q (q (q (w 0x11438480150656 0x289200ac2f10e42 0x1c5c115822914c6 0x160a0e7c0450e12) (w 0x12ba178c721045e 0x1c6c2bd847708f2 0x22d404684110d32 0x1c842a984b70cd2)) (q (w 0x5438f8719088e 0x10c442788328657 0x141424c84050e1e 0x6cc195871d0542) (w 0x1c6407d84470d62 0x174c0a381330496 0x8a4390891f0772 0x154c3838a210456))) (q (q (w 0x86400a871f0aae 0x1c4401c86e7024e 0x85c0fa85f1017a 0x2312195c0450e12) (w 0x1b9c05082190772 0x85c2f880bd0e22 0xbc419580450e12 0x1c240fa832b0262)) (q (w 0x245c38442f1808a 0x1c241788209008a 0x394067432b808a 0x1c5c47180130496) (w 0x75c10c8595002a 0x62c022870903a6 0x2ea009c2f10656 0x111c218432b88f6)))) (q (q (q (w 0xc1c2a084028afb 0x294c31e819705f2 0x130c28c832f06d6 0x22cc40389011026) (w 0x155c2a986910d2e 0x130a0cbc4470ab2 0xa9419782f71482 0x15042d483a70e6e)) (q (w 0x281c23c871101f6 0x22d429c83af0772 0x15642ab8553032e 0x1c1c38e80150e3e) (w 0x3dc06741978e1e 0x1c6424c81970e26 0x19a439080450e12 0x125c37380150e3a))) (q (q (w 0x1ac41878578819f 0x92c1858a07035a 0x1a0a0cbc0450e12 0x3ec2a086b10366) (w 0x65e23d8707032e 0x1c3c0cb88d3005d 0x23741978719093a 0x1a4448084c10986)) (q (w 0x33c38d847b0a72 0x288439086690dce 0x75c104871d0026 0x155c2a982f1038e) (w 0x86400a80450e12 0xbe223808c8027 0x8a448f81330e32 0x86402287090456))))) (q (q (q (q (w 0xba046c4db024e 0x111c38f402f89b6 0x4c47840cf802a 0x8420cbc0450e12) (w 0xbc602287090026 0x11ec1ef834b0d45 0xd240c2892e8697 0x1c842e9ca450b07)) (q (w 0x19fc34888190696 0x121433689010af6 0x1c2c38d88dd0982 0x1c7c2ab87150e06) (w 0x4c41d871d002a 0x71c0cb80450e12 0xbe21a5c0cf05e2 0x1c3c39b82730a82))) (q (q (w 0x91c2ac849906d2 0x1c5c2dc88e30e0e 0x4c2ca80450e12 0x2064197824506d6) (w 0x22cc48088130986 0x1c7c2ab86590cba 0x4c41d871d002a 0x71c0cb80450e12)) (q (w 0x1ac20cbc34b05e2 0x4c12244858366 0x1264187870e8bd7 0x6b42dc84b50d62) (w 0x1c5c1a581970bd6 0xbc402287090aa6 0x127438740cf819e 0x186c1ca82ad032f)))) (q (q (q (w 0x1c841dc83df0d22 0x1b9c38885eb0b06 0x74c05085f1017a 0x1c7c2ac8211042a) (w 0x33c38c871d002a 0x1c24009883b0e36 0x33c38c8497008a 0xb441468986819f)) (q (w 0x1dc17c82f70082 0x19642c588b300ea 0x2acc2a084af0cca 0x126438c870f0e6e) (w 0xaec3738139092e 0x1ac449280e508f2 0x160c12385470e0e 0x29140d688e30b72))) (q (q (w 0x1c54381870b0e2e 0x13642ca85590aa6 0x74c38f84dd09be 0x1c7406786690422) (w 0x1c2400980151076 0xdc2f84013808a 0x23438f40158026 0x106390871d039e)) (q (w 0xdac1c085930e25 0xa84268889f09b2 0x5b438d86190082 0x288439082190be2) (w 0x8a448f81330dce 0x1c24109817f034e 0x7d40098015008a 0x5f42dc8338802b)))))))) (q (q (q (q (q (w 0x10610381a7048a 0x11438480930025 0x9cc2a08494811b 0x1274221870f0e6e) (w 0x1c8433483470e32 0x10438e81530ab2 0x53438381ad048e 0x16540e988e3038a)) (q (w 0x91438b85b902fa 0x104c38d8013040e 0x540eb871f011a 0x2341a480450e12) (w 0x9140be81d303ae 0x1143848015040e 0xe0407e40418026 0x534020808d8a56))) (q (q (w 0x5f447185b9038a 0x81c0e98245048e 0x1c2400980150b2a 0x29da009c717008a) (w 0x81c1224015865e 0x189c51e81708083 0x5b430c823a8127 0x14ac29283310126)) (q (w 0x4cc0a58131045a 0x24e1158229123e 0x207c235838f097d 0x22d434886491202) (w 0x22d2067c55d0772 0xebc25f81cf90b6 0x1c4435483a9065e 0x1c7446e8669019e)))) (q (q (q (w 0x5b401d871b0542 0x14240a987210026 0x17c409987190e3e 0x27a445a40cf923e) (w 0x24c067428d8aba 0x8a411686e70432 0x14ea049c20b0456 0x1a44067c39313e6)) (q (w 0xb4641e881f0d4a 0xb441f184990e1d 0x247c10c80130542 0x1b9c1dc822b0452) (w 0x15f2178c22d0e42 0x1c3c24c833991ba 0xa3434883e3100e 0x1424178871d116a))) (q (q (w 0x864009850f0aba 0x2840998719024e 0x17c405e87110772 0x85c1158229123e) (w 0x8b439086e70126 0x1c4c2af8a9c85e3 0xdac1c084d90042 0x92c295852501ca)) (q (w 0x1c441dc82f10e3e 0x24c10b85f1017a 0x8b439086e70432 0x8a448f814b028e) (w 0x19a2049c1f50456 0xbc638e84d9142a 0x28b41b08a4f142d 0x1c7c1c0852b0a4e))))) (q (q (w 0x86400983b9051a 0xd4429543478e3a 0xd2e2af87208693 0x23fc29d80150985) (w 0x207c43c87110d22 0x1c7410c8013068e 0x1c641c08a2c802b 0xd1e283850b0e3e)) (q (w 0xd1c39082f10029 0xe9c02340158e3a 0x181c1b0835707fa 0x8b4293852b145a) (w 0x75c1158229123e 0x11e1c080930412 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,95663820357678),(2,1026919682631073931),(4,15704604778),(9,516126),(10,343044839567188618115510715992057124732957),(11,138555109933185),(16,1835103),(17,13097638680886774136866),(18,6775141880085588885621298107613254),(19,66196252698791761784455307),(23,309521584070621489999718613030),(31,16616688715103144019930474951534026758),(32,102816351125675),(33,1094501165839032494),(34,516155),(35,1121520014958485534),(37,133605831172274),(41,1135043461781430389),(42,13020577930),(43,100949106390483070995275783),(56,138553498910766),(57,128106997809320),(60,7261830582517546880698289662263302),(66,133605831172277),(67,1139544858761240749),(68,11179006164834193850394),(69,567622228553459391273257831869271528153114),(70,136904768233616),(71,123159194714208),(73,103916399640606),(74,8523422699330777702594),(78,76171477310752275358351477),(79,102816485335207),(82,123615100178952994481725446),(86,111829992268435379989569586),(93,2454458798891568622103693244121136),(100,125356205269152),(102,11745435808),(103,517286691759710441107412338424200550645786),(104,9335151502766045298876),(106,5111749120251295905006515385483403),(107,53328528785433),(123,842226458847068189),(124,8486529193589024817254),(127,1130531),(128,1324114368224616454),(132,13020487818),(133,13020520586),(134,13020586122),(135,1859722),(136,14905419600110310195234),(137,13020504202),(138,13020536970),(139,13020602506),(146,107214464712872),(150,8486529193589360418918),(151,1468216364308684806),(155,126455515512999),(160,13577366647034503503951),(161,134704335896755),(162,111829918476951087208980562),(171,837748699420827695),(174,1044962122311344294),(175,10994736874783114616842),(178,1139547060938694829),(183,1053944579064430763),(184,1053937981860438154),(187,2028392006581302911773276692037642),(198,316944085080125632094576885774),(200,1121530463272091816),(203,15502786590),(204,15975150616248928559146),(212,1116991675178483832),(231,13688047119174080364604),(232,1378164161628233746),(236,133053390684339),(237,86744375583969815250460686),(238,34458075464564892649193490),(242,34346715893769085497495991580828807711499473190978),(243,76473745596118426715701408),(244,126034796609696959604080660),(257,1099011915244781735),(270,14020088512500382261301),(274,2170450587824128617940609004683278),(284,15637741705),(285,133605831155899),(287,2150183021712667094620374800023562),(294,1130563),(297,37782879934616629288829007),(303,130306826453197),(304,1053945129290055854),(310,128108541386920),(314,2535600814590541946724983389790233),(316,194621209362531),(317,124806650757288),(320,12617900201),(321,126457663258823),(324,623996742166819326661630435495),(325,195616591427803994079881207822),(326,309521584181337978293138735164),(327,15975159623998677270554),(328,299612622261831464282038083598),(336,76171477315285562806403241),(341,936862535504150543),(343,9335169527060293624013),(344,626472924476854024459007885506),(345,9187451394953593716784),(346,1540129),(347,1876088),(349,1026923531391565992),(352,1103511116020621519),(355,1053955576194228362),(357,2576043713274060871704690782738261064236367886),(358,1630361895557636173),(360,330784038566516350808587468363358592794650),(362,127008090243273),(363,12550791341),(368,30226244894692669781499910),(372,15975159617400802197542),(375,1135041812513841332),(378,7018540732095183257656766247813146),(381,1906742119637174596216205915406350),(382,8597218685024296616130),(388,1585320401323024416),(389,102815075803166),(393,111225898316020938780835857),(398,29922832695026112912244742),(400,91276814245717717129936913),(405,2535600817009057866922920467906608),(406,13577380165530235494448),(408,1135041812513890484),(409,74055672631994578025996458),(410,1044962122311344297),(411,1058448728716075162),(412,886438216774040188821923217438),(415,1094498968963555482),(417,133055538430163),(418,16711819465),(419,1013402832877805598),(420,1135044011537268916),(421,16912490526),(422,15385688009759605489756),(424,9298280542513307263156),(432,134706416558269),(444,2535593389066295533811989878374450),(446,1117012562744901725),(450,10552235719785313468447),(452,13020520603),(454,136904030486741),(460,104580052813493663856910362),(462,15771418654),(463,8154375214670621786267),(464,309517351538778067464444305422),(466,12617900199),(485,1094498417932353582),(490,138553499295962),(491,12986944728738331623441),(494,2454463750953809599534918059819040),(495,14020088512500852416604),(501,76472970792326687394119834),(506,8670987649669068832938),(516,1089984369185931345),(517,1288079525166710815),(518,1657391190573965353),(519,1013430876330262673),(520,16242229475),(521,16242262243),(526,623997044472097262901458043080),(535,134156727894235),(550,878300895263449260),(551,842272098311536670),(553,3984965147614729855008),(557,136355080093896),(558,136355080093864),(559,128108541313192),(564,267427389981714209783853432858),(569,626472924144776597936163848386),(577,68725987057694),(578,79168125919262),(579,1909596618668884030),(582,12550799533),(584,138554371817644),(585,130307833036972),(594,1094501165839007912),(595,114852675792881974466011165),(604,12802319643320634392602),(606,1026942225639629000),(614,139104530219221),(628,13724918087124272185396),(629,139104530219189),(630,1589841044185940016),(635,88517128732688),(638,76473708765672976156090523),(639,1135043461982863540),(640,1117027414004367540),(641,1135041812513849524),(642,9298276039463032750258),(646,1751966233731678310),(650,123615100291544634567647238),(651,124525262923410825129164880),(654,810745251249659934),(655,15906332845),(662,15237587128865224638526),(665,117112015798416),(666,16443154598),(672,88516122501150),(685,1945625415687847998),(692,14351864145614343323654),(693,1715940184686198832),(694,316944085707459067779077111825),(695,14647012050793696149510),(696,14315123789751604543522),(697,14942159955973048975366),(698,15089733908562725388294),(699,139103858811049),(700,4612167954170420625456),(701,3481969),(703,3547451),(704,15348222551263894323238),(705,76473708765685620539818161),(706,1026919682631073959),(707,3481873),(708,1135043460975263849),(709,3547409),(710,14499591230488700059682),(711,3449113),(712,129200737411102),(714,1597470),(715,3547421),(716,3023135),(720,316948316837003108563388940302),(721,9335169527061367455956),(722,14647165183078376472610),(723,128108541313201),(724,1090000867967975594),(725,309517654397539365418002808861),(726,1819520228142235750),(727,139104933011672),(728,3186983),(731,75264118786709951224545474),(732,1026923531391606929),(734,8412724206744437661857),(735,3383599),(737,15495481220539210784782),(738,1364661063757054014),(740,8670987648569556943002),(741,133605831155925),(744,9335079445721964552386),(745,76473708765685620539875508),(746,3350835),(747,76473302896780304889372851),(748,3383611),(749,9298226478424037605530),(750,139104933011688),(752,981853444283801659),(753,120410080493661),(754,1139544861848469692),(755,1130597),(756,3318087),(758,14942313105852063088706),(759,130307833077937),(760,1130526),(761,15052993570294320398402),(762,417831),(763,15436169318),(765,16241475698),(766,1130524),(767,3187019),(768,16644128888),(770,1876106),(771,1135041810500378803),(772,316950433342833845773883916336),(774,3481935),(775,3514703),(778,124524082223690521716129824),(779,104575551798932480008347677),(780,15705358563),(781,3383643),(782,139104597016685),(783,16711827657),(785,198094285153421644000561152017),(787,14161338506),(790,94905289007702009469853725),(792,316948316837003123958430973978),(793,136355885244595),(795,136355885326525),(796,282281160255261575416230772770),(797,75264044977214008176410719),(799,136905506881717),(803,86441553689108172293513230),(804,3383659),(805,138550948733095),(807,32342381650910976496230442),(810,1013427025824710702),(811,94905289007684416478355482),(815,138553499271261),(816,11252964273515818975266),(820,1135043453391888414),(821,1135033562418233511),(823,1139531665762648237),(825,133603280773274),(828,3394610777814538125343),(829,133605831188693),(833,37783211994015006775017520),(834,14020102025498824892476),(838,1139544861915447469),(839,11622025295916583190588),(841,16308986022),(842,111829918476951087208980530),(847,79170139185167),(848,136905506963669),(849,4237642504136466479389822913818292476390613026),(850,3514715),(851,9187577552375861838018),(852,986403780672577675),(853,1026919683100868776),(869,1130520),(872,53328528785425),(884,119858445148206),(898,133605831123122),(914,11142585555746422120462),(915,12483379258),(916,309521584107551006946103066684),(917,11946827945),(919,13825556558),(921,14630862938),(923,113259361722383),(925,23879015334752606377689105),(929,113261375111214),(931,1359923),(933,10589007627788848169020),(935,1135006073687965820),(936,16979976365),(963,810743601982406702),(966,1139539913106481325),(967,1135041812513849533),(968,16711884895),(970,2535568627847326109536965464662042),(1018,133605361385670),(1019,1008901983707070513),(1020,13429788191944845393964),(1021,1089990971088298185),(1022,1612353544764842051),(1023,1612353544764842019),(1024,1026942225639678146),(1025,13208413749512468447302),(1026,91276186993368266130579473),(1027,3383655),(1028,3383583),(1029,1117019166458323040),(1030,1117019166458298457),(1031,95668988412047),(1033,3449209),(1034,3088753),(1035,37782879880552540019073050),(1036,1693419988130259032),(1037,2892063),(1038,13023824688490924466190),(1039,1860057022767808574),(1040,86441110967250403264249873),(1041,4464634540025644253246),(1042,1589841045125578814),(1043,316948316947827718983336312864),(1044,76171514204267913521299656),(1045,1035907085978312785),(1046,3481959),(1047,133605428519114),(1048,1026940026280878283),(1049,13577380156182440050705),(1050,37783285776500898205925438),(1051,3547423),(1052,316948316837079686250802446367),(1053,133603280773290),(1054,1927611017178366014),(1055,15033827472),(1056,2482463),(1057,10551947470165694996494),(1058,113262180548635),(1059,91277847263391892245962766),(1060,91280762353385084899541006),(1061,34458075442046894512341010),(1062,1139547609687875765),(1064,13688060632172052971580),(1066,91579599102934788543299598),(1068,3121505),(1069,3121523),(1070,3514721),(1071,2744623),(1072,86745150360733360006496288),(1073,2892123),(1074,1504255607157899278),(1075,3416379),(1076,2580767),(1077,16912564348),(1078,15033516128),(1079,1135011022429913265),(1080,138550948823200),(1081,1657384043480358991),(1082,316948316837003123958430973994),(1083,76472970819351584162988192),(1084,1891582220159402046),(1085,309517654397566396361548759069),(1086,9335079445721964413122),(1087,139102986281120),(1088,1139531116141191322),(1089,3481903),(1090,8412728724089973891266),(1091,13087752347),(1092,14765744323),(1093,16980418780),(1094,626465670036407043956284080288),(1095,1292603468779487280),(1096,118761350373583),(1097,96215656931358),(1098,3547439),(1099,139099966382240),(1100,9335079443522806939842),(1101,3416445),(1102,3514655),(1103,1121529912374952103),(1105,1135006074023149614),(1106,14315123807345938333762),(1107,16980418748),(1108,67706487482978475872878638),(1109,12550815917),(1110,103366643826827),(1111,1139547611231699122),(1112,123709018079321),(1113,3383631),(1114,14020088512500852293692),(1115,3416411),(1116,2744607),(1117,1089968428347703312),(1119,16644833409),(1120,113261375381550),(1121,12685058214),(1123,65893910491366067390218379),(1124,102266258841646),(1125,12483674175),(1126,990912328639307915),(1127,136354072559711),(1128,1008919575893114961),(1129,1135030265493799005),(1130,136353267253343),(1131,11678072878),(1132,15680155845003858984974),(1133,1089970077414260850),(1134,1089999759597133854),(1135,8634085096041432768608),(1136,1089970077749862514),(1137,8412589094907325849775),(1138,1008926169741123611),(1139,16309330130),(1140,11179150281119969304590),(1141,28411527860064937077628942),(1142,126456320278555),(1143,38689980082641981025804302),(1145,12550840490),(1146,2040037),(1147,138554371612844),(1148,37783396492995787353686090),(1149,76473561155699288189870284),(1150,837768498281513018),(1151,3449203),(1152,3383667),(1155,124524082331790107717861432),(1156,30908100551488406293113230625872158734),(1158,133055739748507),(1159,14020628948305098670140),(1160,3416435),(1162,111830250545372059864285234),(1163,139100771664026),(1164,1135030266232463564),(1165,1135009372759785644),(1166,9150422825756194070571),(1167,98967590600734),(1168,114852675792886373586575389),(1171,1135030266232512716),(1173,1117027414004408500),(1174,1139531664621740211),(1175,9335169527061367193780),(1177,309521584107519482296520900664),(1178,3481963),(1179,139104060407989),(1180,76473708765686722736128212),(1181,13355929156954310008879),(1182,3416427),(1183,139104597278907),(1184,15975159623998677336106),(1186,9150688575525389566132),(1187,14698438810),(1188,170157800514327138535910292742315400511517),(1189,128108541313191),(1190,1711436585058926652),(1191,1139544861848338604),(1192,133605361270938),(1193,1657393389530382384),(1194,3449191),(1195,8412728729038447247554),(1197,16980074656),(1198,68916852346815081822617794),(1199,1026944424662892738),(1200,9187505493132019597506),(1201,792726454290940009),(1202,133053390684326),(1203,130307833036971),(1204,972892982260392139),(1205,138544975421531),(1207,136903694622889),(1208,99517480566928),(1209,2596457946922180315549132560752669),(1210,104576695564619044209549341),(1212,1099011912761753775),(1213,123709555318944),(1214,1458215),(1215,13208670462387877109858),(1216,133603213525146),(1217,1417376),(1218,102815948423322),(1219,2028448957264014187371642338213922),(1220,136345952133148),(1221,123709823721632),(1222,139104060407869),(1223,9335169527061367455961),(1226,1121521666105114818),(1227,1094503914617913483),(1228,1139544861244612796),(1229,2596388618048186536242780974604314),(1230,4482729464376995730934185809141786),(1231,298122249755061988074601093973305689636895),(1232,23879015334752056286322705),(1233,120410617782426),(1234,133605831098555),(1235,2842911),(1236,123709823754385),(1237,316948316947827721182896439328),(1238,198094285153421643450671120401),(1239,1117012560865607769),(1240,1139544860908822701),(1241,70730278001252019864174786),(1242,13614273655877214765116),(1243,1008927827197264073),(1244,1630371791766306890),(1245,13577925168710481346668),(1246,133597307232307),(1247,12765709898993713274909),(1249,316948316947827721182359568416),(1250,21269615559049534883933341935431008270),(1251,10551960980964577107997),(1252,79167052046360),(1253,100949253964441708053258310),(1254,134156727894203),(1255,1135030815786868896),(1256,8929278042715825545322),(1257,9298248963432396005392),(1258,8929205985121787617370),(1260,38689980082641981025804314),(1261,871548477747684348347361263641),(1262,11342708881),(1263,126455716888743),(1264,9298172442927037055136),(1266,1873567821649920062),(1267,1139547611231781052),(1269,316950433342874385868051415102),(1270,139104932790453),(1271,316950433342874385868051169340),(1274,1441853),(1275,316948316837003123408071114778),(1276,138553297944777),(1278,128651249950750),(1279,8634067138824709456076),(1280,123709823844433),(1281,104576031423286146071412815),(1282,10551947470165627838481),(1284,134156726722611),(1285,16710967385),(1286,8486475166888452751554),(1287,126455783997608),(1288,14094483545),(1289,8412728724089973784721),(1290,16712106209),(1291,136904298954960),(1292,126455985356974),(1293,136905574105255),(1294,130307229155533),(1295,71637267540893067799756994),(1298,76171514204267914326343847),(1300,1612355193965133894),(1302,136904701575337),(1303,4612208495364770857040),(1305,1139547611231781084),(1306,94904034426425421198606367),(1308,134705611301043),(1309,15975303740284452724750),(1311,1058469622188753101),(1313,9298276039463033012434),(1314,16980074672),(1315,114857140314786375599358012),(1316,13624623259),(1317,104576031423286146071388186),(1320,139104060407995),(1322,134706416533715),(1323,76473561155699287719903404),(1324,113652604392413826535522345),(1325,13355929156955920621615),(1326,2596440611529356789758327236280337),(1327,981853444753825822),(1328,1540145),(1331,16443154607),(1332,309517956149306867213540851746),(1333,69521315274640093655662786),(1334,9298280542512233480372),(1335,139104932921525),(1336,1121529362753642697),(1337,75264155693712196463329474),(1340,95668787216528),(1341,108203214805083494590242854),(1342,139104932790485),(1344,16980025520),(1345,8302007727800960270480),(1347,1589839395119923260),(1348,104579868404601372392775759),(1349,827042477460491789297842208840),(1350,136905573654695),(1352,134156727894233),(1354,9187505493131147100277),(1355,14020102025498824892508),(1357,1089990971088339142),(1359,1058466873409495179),(1360,134156727763131),(1361,76171477324290564715593902),(1362,2596388618048186500213983955640346),(1363,13577380167728990126157),(1364,46850598408026187402313759),(1366,15975303738635185283101),(1369,134147465863198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313185 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c38b89a312bd 0x1a5438d42f18b2a 0x127424c89010e32 0xf8c45a870f0d22) (w 0x1a44342438f8772 0x17c224ac6951202 0x104424a871b01aa 0x356390871d0e32)) (q (w 0xe9c1b483c50129 0x2404261832f1346 0x1c6c23d85390d22 0x1c4417880d5092e) (w 0x16543908717071e 0x1c7c334871d068e 0x8641a58015008e 0x8ac114891f0dce))) (q (q (w 0x824103822d038e 0x5604981d70e3a 0x291a023c5070519 0x207c4d5869106d6) (w 0xd4451640958ac2 0x142c38c80d588ae 0x4c023871f012a 0x86407b871d0e42)) (q (w 0x75c1158229123e 0x1b9c1168721077e 0x24c00a80210e26 0x24e24c871a802b) (w 0x5c204ac8510981 0x3de0c0849f08e2 0x2542117c22f0425 0x1b2a01dc0370076)))) (q (q (q (w 0x1522146c6db000a 0x1400442f19362 0x109c41943478faa 0x2274311857b107a) (w 0xc3c42180b90b3e 0x14397434b80b6 0x232400143518f4e 0x125605386f2871f)) (q (w 0x15225fc0df1086 0x1aac092855d800a 0x1435580548afb 0x164e092850f056e) (w 0x7fc0ad80a70df5 0x12fc2cd886703fa 0x1140ad84688b2b 0x1e9415687b288d3))) (q (q (w 0x125605c84948bd7 0x842301c2ad0cf1 0xecc3994613845a 0x21b231ec5fd10da) (w 0x15944134641800a 0x2c405c86e68acb 0xf8c1f2870e8c87 0x3b407786ba8cc7)) (q (w 0x66c42088428ccf 0x1f143204669808a 0x3e63e880f88c83 0xbda33ac233048d) (w 0x19a233cc19b10be 0xba42ad466980b2 0xa5414e87f485d3 0xa4c14c87f4852b))))) (q (q (q (q (w 0x43416182fc8527 0x19ec3fa84d30872 0xa5413884bd06be 0xe9c4d1894712a2) (w 0x18440e42998682 0xf9c17d44398612 0x1142af848685f7 0x18c60228630897b)) (q (w 0x4a33ec06111d5 0x175433b4687847a 0x7460f081d109d2 0x786211841f0a45) (w 0x290a274c47b14b5 0x175612e825b04ce 0x19de11581631075 0x1822344c1c10491))) (q (q (w 0xe52304c55f061e 0x16406f44b98972 0xeec2f646958172 0x1b6e1888aa68777) (w 0x9c21ddc3bd0775 0x3d42d543bd867e 0x2de05b85688b57 0x100a147c28f0ab5)) (q (w 0x22dc06746ef8646 0x21a407140cf9136 0x12f2396c0450402 0x227406e47398af6) (w 0x88c05381ff0bbe 0x2a9239fc3e1008a 0xf8402280b90762 0x22141fe43e18ac2)))) (q (q (q (w 0x1e5e27785488e8b 0x270a3e2c8371041 0x2da408c0450766 0xf1c4b040b38166) (w 0x2de07d86ef0c76 0x18ee022815b10e9 0x103a427c8990a91 0x1964419440f81f6)) (q (w 0x125c209844290a3 0x215e420819a90a7 0x283a42fc15b03f9 0x20c0ee487583aa) (w 0x776022820103fa 0x16bc2ee829d0b4d 0x29bc27d819083fb 0x169e03088428323))) (q (q (w 0x259244cc2ad1275 0x13ec4b248a18262 0xc944b083fe916b 0xc9c43e43258802) (w 0x211a0f3c1e7064a 0x18d2044c15b0112 0x136c3804325955a 0x20741f948bd8dfa)) (q (w 0x384420819e903b 0x2316067859a9083 0x1ada30ac36b0c29 0x266a464c319061a) (w 0xd7c30348f18152 0x24161b085269207 0x42a485c06101c1 0x23c2489c125000a)))))) (q (q (q (q (q (w 0x22b40b848f18766 0x13b418449238422 0xec435c44ed861a 0x297c39049258d8a) (w 0x1e8c05886f09253 0x24ee09989649263 0x250e20d84170a31 0x8ba4a3c57b095d)) (q (w 0xeaa117c0050576 0x99c12c826507b6 0x43402a43db84b6 0x247648e87ea80ab) (w 0xbea4acc5070f59 0x42a127c24f04a2 0x672128c211115a 0x149a17dc1ff0bea))) (q (q (w 0x11ec3d545f58c0e 0x258600285fc915b 0x25b638f85090e31 0xec63f683b10f75) (w 0x9c246cc27311b1 0x13cc292497788b2 0x264e26485249323 0x244a4cdc15b1469)) (q (w 0x1843d549b182fa 0x3ac05380de9383 0xab4054873a93af 0x1c6c34a86be93c7) (w 0x1844eb46958ef2 0x1de43d5871b0df6 0x18407584be93af 0x1dc43d187110de6)))) (q (q (q (w 0x8d4119827a93d3 0xecc430864693e3 0x3ac07886ae90c3 0x8d411981a881e3) (w 0x47c119894e93e7 0x67406f848493f7 0x1efa503c895106e 0x1fac3f986ff0c5a)) (q (w 0x29c32b462d8efa 0x1fcc37f871f1443 0x191c4f44a238efa 0x18d40ad8940944f) (w 0x46c08f81c49283 0x3c436886b09457 0x1dbc030870881e3 0x1c241d087208da3))) (q (q (w 0x28d61df84389463 0x1ada51bc50b0fc1 0x29c4104a3d8366 0x218618688609483) (w 0x1bb2523c0eb138d 0x49c4b14a27944e 0xefc18449638022 0x1ad405386ae949b)) (q (w 0xb140894a4f8366 0x1a543dd4a5384b2 0x1b3c2d386c88d2b 0x23ba52fc6d30daa) (w 0x143994a6380b2 0x115c2ee896494cb 0x23c437f4a758266 0x3ac3634a778f7e))))) (q (q (q (q (w 0x35c3644a7f81de 0x21144ec40d794fe 0xc3405389c4950b 0x1b1c36986cf00c2) (w 0x1b4c1bb87ae938b 0x21860308860951f 0x1df2532c7b714c9 0x297c2d38a9386ee)) (q (w 0x184a52fc9af151e 0x8b445382bb1226 0x1b941bb87f29533 0x1c7c2c889d6953b) (w 0x20dc32185a71496 0x275e314861b0c6a 0x289e38486d1144d 0xe2c31a89d7106e))) (q (q (w 0x2a4e54986ce93af 0x1ec2553c3bf0dfd 0x1bc2555c6f1077e 0x18d441b85a7064a) (w 0x1b9c045891e864b 0x289c32183250e42 0x20dc315838b12d6 0x2a9c3f943258c6a)) (q (w 0x25ae52686c68717 0xd221edc88707b5 0x46c0a3814d0d26 0xfc41868a8e949b) (w 0x17435c4aa787de 0x6cc0ce4aad8f46 0x1bc2556c6b9155a 0x2592557c6d301ea)))) (q (q (q (w 0x166c06e4ab19186 0x1aaa045c0a70116 0x232440e4ab5856e 0x22ba40ec6870e6e) (w 0xbc411989f10d56 0x1ca178c4ef0f2e 0x1e5e2ee85af053a 0x27c634388391509)) (q (w 0x91c12281c101f9 0x2ade1a781e4950b 0x3f255cc5b9141d 0x91c1228abb8386) (w 0x7430f8aa6957b 0xc1c40480810c52 0x1240188aa501ba 0xebc07e80bf0382))) (q (q (w 0xfa41d683a30142 0x9641628114954b 0x239c3558983154a 0x125c50781d50682) (w 0x2a960c580ef0d0e 0xebc06e881b154d 0x135a40dc3a30142 0x264a55fc1f50882)) (q (w 0x10ec3fa4993886e 0x7cc0ae4ac18a56 0x264c2178ac10a42 0xeb2560c341157e) (w 0xfa4493481b9036 0x9fc21f83bc924f 0xe44ff89270fea 0x2afc086881b057a))))))) (q (q (q (q (q (q (w 0xd044738ac10baa 0xef6343818b0946 0x38406e80611089 0x3bc55283bc887f) (w 0x249e1868826877b 0xa0c40486150fe9 0x2841d7861f01ba 0x294c4a883a31036)) (q (w 0x10fa30ac341092e 0xebc5538635106e 0x17540868039074e 0x128c55f8ac11036) (w 0x1a1c30a83410316 0x2021dec0ef077a 0xb4018801d0382 0xf6c05f80fd1002))) (q (q (w 0xf6e1a089510746 0x14ac1ed825912b9 0x260c30f86a100e6 0xd04473804b0d56) (w 0xc0c1d143db810a 0xd042e5867b0fea 0xc0c1ed8a428607 0x12641a0849d0c32)) (q (w 0x8dc55e430387d2 0x4321edc1190236 0xf6c18145cb919a 0x117a181c3e9077a) (w 0x149c1dec5250706 0x289c20589e88d43 0xfbc4aec635106e 0x117c295836b0cbe)))) (q (q (q (w 0x283c35081430c3e 0x125c34383e90316 0x61c0c28244944f 0x2a9a0b3c16708ee) (w 0x1a1c1f4865f12ba 0x3bc1818a2712bb 0x2a9621e852a944f 0x149a560c1f506c6)) (q (w 0x2b04561c14306c6 0x10ec1b44ac58946 0x14840ae443b8a56 0x7cc4c984cf0876) (w 0x57656284a3157e 0x219c31489db0c59 0xfa432f859b1012 0x289c0ae895c8c5b))) (q (q (w 0x5760c5830301de 0xf6a4aec0fd14f1 0x5760ae899387d2 0xfcc1f783191249) (w 0x1ad44cd86be924b 0x15fc07080590d72 0x24964928635106e 0x14ec3bf80b90f81)) (q (w 0x18ac41b889b01ba 0x197c10c83ef0c6a 0xdac49281c1048a 0x136430f80730a56) (w 0x71c0ea86ab1586 0x62c24e8a0f0d42 0x1a1c47a849907d2 0x2a4c523898880e7))))) (q (q (q (q (w 0x29dc28489aa924b 0x18b406e88ed124a 0xfa424e862d8cbe 0x126418180ef0d0e) (w 0x574077807302ba 0xfa431640738606 0x1a520aec0ef0d0e 0x14243be43038d0e)) (q (w 0x264c039462d8eee 0x46c14481f480e7 0x20dc1c289808513 0xfbc4d2863508ea) (w 0xe1234ac36b06c6 0x42431a8997106e 0x1a5429585d5154e 0x129430a814b0cbe))) (q (q (w 0x1a4c1f48499092e 0x283c5608abe870b 0x19dc08744a583ae 0x984252850504f6) (w 0x14aa13dc1d7070a 0x52c15086190476 0x98413d81f50266 0x62c03981d7070a)) (q (w 0x283a039c0ef0d0e 0x1bc213dc18b092e 0x1dbc3d88aab0116 0x7bc12281ad0cfa) (w 0x127421e83490a4a 0x49c0c58a0f0d0e 0x205c378408b83ea 0x1eac51a86fa8543)))) (q (q (q (w 0x29c40b44a58fda 0x242fe8695877e 0x22a4c0c72710d6 0x1a82045c07301de) (w 0xaf44cf4a27892e 0x20dc4f4499f9346 0x197c1f78635064a 0x26040038995133e)) (q (w 0x23d434383e9093a 0x1a84293836b023e 0x7b42938a2706c6 0x3bc04581d903d6) (w 0x142c41c408b80e6 0xddc547880d0fde 0x1f8a192c0ef07d2 0x10fa4f4c5070a12))) (q (q (w 0x288c3f5443f8d0e 0xfcc1868aaa946b 0x20243148aa7148f 0x141c41c4ac1887e) (w 0x2b0e15b87a70fae 0x166c1bb88671445 0x1a1c252843f1582 0x127404584a581de)) (q (w 0x9ee13d818b141e 0x291a511c50b0fdd 0x18a424b8aa7064a 0x3bc343843f1012) (w 0x2b06039808b0932 0x2b1636085070d85 0x219c31489db1469 0x3741d7859b1012)))))) (q (q (q (q (q (w 0xf41b380a10746 0x12740ae82c3060a 0x1fc03d8981094a 0x2b040b7895d00fa) (w 0x230c08f8245048e 0x22c13d81f303b2 0x3bc34383e90316 0x291c1f7407b80e6)) (q (w 0x1dfc0ad87ec80fb 0x22e08d893a80ff 0x1f9203dc99300f5 0x9820aec9e91446) (w 0x16e4246426183a6 0x22ac2c2427b8576 0x9841b3c27b03ea 0x1a1c40e818b1586))) (q (q (w 0x1cc03d849701de 0x9ec0fa44a5893a 0xa74536493b91ea 0x74c1a4845f04d6) (w 0x20643e8495d941e 0x74c0d482bb013a 0x20ac4e988189303 0x48413d482b8d86)) (q (w 0x19fc4ae8a0f1302 0x4864ae815d103e 0x19fc09083d71055 0x209c41e881f10ba) (w 0x12940c5895d02ba 0x1ec03980ef0d0e 0x9ee4ac87ae8243 0x18d413d88371215)))) (q (q (q (w 0x2aac4d543d780fa 0xf5e34383d71072 0x129608d80d5093a 0x242c3d4850b0f59) (w 0x20ae03e8635106e 0x1f6415882500f9 0x20961df8a8707dd 0x20ae3f887e90dfa)) (q (w 0x1f9c3f088250df1 0x132412c82b0a16 0x2041d482df0586 0x14418383af0cbe) (w 0x209447788271356 0x82407e807d0932 0x92c0a781f50432 0x29341a48a25048a))) (q (q (w 0x46408d868707d2 0xf5c026c4a5023a 0x1cc077807b0242 0xea4161811280fb) (w 0x2764050865f1112 0x5744d583af07d2 0x1a1c252804d00fa 0x3bc039807b0242)) (q (w 0x140c1ab843a809b 0x125c293818b04c2 0xe2c21c407d86d6 0x1a1c03e8a8f0243) (w 0xddc03d807301de 0xb8203ec49d009a 0x63c21a84b30622 0x101c23d8467032a))))) (q (q (q (q (w 0x65424c87ea832b 0x19643ec88ef00be 0x25544f2893d103e 0x57419282ed10f2) (w 0x65654e880d0fde 0xfa40c5807d12ba 0x1ec03980ef0d0e 0x1341bb837506de)) (q (w 0xb7e24e87ae80fb 0x4861b58a2d0242 0x1fa2192c36b05f9 0x2d437943d7946e) (w 0x10542f980a50aea 0x63c233810704aa 0x1b6c02f847b095e 0x19242bd80dd01c2))) (q (q (w 0x1a743488699106e 0x142c3f340b58a76 0x2d61eb80b50fe2 0x1fc43f380ad0fd9) (w 0x279434889110a76 0x44c00f80b5103e 0x234c1d383250932 0x8241338357038e)) (q (w 0x140c0fa821906c2 0x2894122844509b2 0xfa4526852b0a4e 0x65408e811b06d6) (w 0xdd41bb807d0242 0x1cc03d804d06de 0x136077868707d2 0x24b2039c81f120d)))) (q (q (q (w 0x2a4203dc1d90466 0x13bc2ee85af086e 0xe9c01c810c80fb 0xd0455f80ad9036) (w 0x23c437840b59112 0x2d4083c30d0f46 0x18a41f783f3075e 0x1274343843f1012)) (q (w 0x2e43d140b580fa 0x38406e80610da2 0x3bc05a41218d0e 0x2b4507418f809a) (w 0x185417883411112 0x41c056c88b0946 0x18a41f783f3075e 0x1a1c0c5843f1012))) (q (q (w 0x95611a8a84832b 0x2af431b88890b95 0x239c27782550d56 0xbc61a0804b085e) (w 0x16ba043c087129d 0x1ee2192c4ef1522 0x7921ebc6f911e2 0x111c4a1834f0ffa)) (q (w 0x255418883151046 0x207c43c88270cfe 0x29dc1eb85091356 0x186427582f1064a) (w 0x1a1c1f481950932 0x3bc0cac4b70a5e 0x1a320c7c18f009a 0x218437f4435846a)))))))) (q (q (q (q (q (q (q (w 0x286a21dc7af0f7e 0x111c03944a589de 0x18341548a8a8aeb 0x16b42cf88a50bd2) (w 0xc3447780e10a1a 0x1f643f58a8f00c2 0x109425b807d0f36 0xdbc077849d092e)) (q (w 0x10ea154c37706ea 0x2a3c21c83af015a 0x2b61b5818b0b5e 0x7d450781470489) (w 0x8040e382190877 0x102c2cd88671336 0x1fac17889af0172 0x62c2d78a93123a))) (q (q (w 0x13ac1b5868707d2 0x1a1c05684990c32 0x1a1c0c783770552 0x22d2056c04d01de) (w 0x63e2958527087a 0x26541f5899f017d 0x22240c7838306c6 0xc3413d42a991ea)) (q (w 0xebc08382a913e2 0x202431483ef07e6 0x1340778687087e 0xfca154c49d015a) (w 0x4844048629020e 0xdac0c741078d0e 0x6b4474884685e3 0x27cc3f58061048a)))) (q (q (q (w 0x22c1788a93151e 0xddc24b80ef0d0e 0x26bc0ed8a5e87d7 0x27fa0edca8f00c2) (w 0x152c280848f06ae 0x12741f5450d8a92 0xaa6056804d0552 0x283c51381ed03b1)) (q (w 0xc4016808087d7 0x51c0848a530752 0x1ec0fa8a0f0292 0xfcc1d783071112) (w 0x10fc404862907de 0x128c0c5881d020e 0x251421a41078316 0x4da0a4c2350916))) (q (q (w 0x149c27d89650296 0x57441c45ad8a56 0xdac2d685cb951e 0x3bc343818b020e) (w 0x41e15480ad009a 0x283c35084fb03b1 0x233444481088bd3 0x1ef447886fc8c2b)) (q (w 0xc1415c89948d1b 0xc1c31e8051000e 0x142c41389ab11de 0xd8430a83d70d1a) (w 0x259450d8147048a 0xd941b185e90236 0x3bc2d688f507d2 0xb0c08445e98316))))) (q (q (q (q (w 0x1ec05081f50752 0x1bb203dc88913b2 0xd3c2f98515014a 0x111c41187ff0ffa) (w 0x29dc1eb8943062a 0x19fc4ec88ef00be 0xb4c43c8955103e 0xebc03d88271356)) (q (w 0x3bc2f4815d1356 0x23bc02f851480f7 0x11ac16785f313b2 0x2794203893d14b6) (w 0x1d243ec891d0fd6 0x20340ae87ef0f36 0xddc2d684991526 0x1ec1b5836f06ea))) (q (q (w 0x17e0c580ef07d2 0x152416e82350925 0xd944958305131e 0xaa402f810680f7) (w 0x17e0268687015a 0x28407b899d14a1 0x20ec0eb8213006e 0x96c08540ad845a)) (q (w 0x128c23a8107934a 0x20ec0eb8213006e 0xddc30042a9845a 0xaa407b80ad13ce) (w 0x84c01b80ef0316 0x2b6116883b03ae 0x126424e8619020d 0x20ec1098037015a)))) (q (q (q (w 0x17c116868703ae 0x70c1b340ad809a 0x62c24b8261103a 0x3de11688a7048a) (w 0x14ac21e893b01f9 0x41e1168247145a 0x98407b836b0ba6 0x8b41f4818b092e)) (q (w 0xb3e0e18ab881ef 0x229c0c58a45103a 0x283a16ec0f7045a 0x91c295814d0b7a) (w 0xdbe11688a7048a 0x3dc16e836b0b96 0x3bc34383e90316 0x2b6056804d00be))) (q (q (w 0x91c453836701f9 0x14447740ef845a 0xfa455d80ee81ef 0x914123849904c2) (w 0x2b402f818b045a 0x120c4d5404d809a 0x11ec43d86e680bf 0x9c415f8166815b)) (q (w 0x28e448f861f021a 0x283c27984f10286 0x62c24b83db0d42 0xe72077c70d0e2e) (w 0x1c6c077871d0a16 0x1c8438483e9015a 0x2b6026870f061a 0x103413c81af0045)))))) (q (q (q (q (q (w 0x11ec2748953043a 0x142428385910e36 0x15ec44d80ad0e3e 0x18a4317862b0c92) (w 0x1a1c18683f3104e 0x1c2439087150e06 0x8e06b804d0e1e 0xc3434380ad1385)) (q (w 0x1c3c01183770e3e 0x1343908483009a 0x2b624e802381ae 0xefc111894107dd) (w 0xf6c50786e7038e 0x1c8434383e90316 0x24c056804d0e12 0x187a056c023009a))) (q (q (w 0xf6c507845f0286 0xdac2958527093a 0xfa40c580d7015a 0x6bc08840ad8046) (w 0x19640fc832d0776 0x1cc2738531062a 0x208c2b289ab103e 0x127438c8509088e)) (q (w 0x1c54381870b0d0e 0x3be38f83770e42 0x9e650781d5123d 0x8c05680d701dd) (w 0x1cdc4244023809a 0x213a056c18b090a 0x247c1c1823309f6 0x1c3438b8255031e)))) (q (q (q (w 0xe52077c07d0116 0x1c4415683b30c86 0x18a430d86e701de 0x1c24387830d07e6) (w 0x8c24b871b01ae 0xbc424e804d07d2 0x7fa077c02300fa 0xac42bf87110c86)) (q (w 0x114c1f984790c6a 0x1c243868717061a 0xafe30c8324831f 0x63c38782dd8932) (w 0x9140fa8219038e 0x1294559836b053a 0x13bc2ee85af03fa 0x6620c7c71901ae))) (q (q (w 0x296c23c84a9131a 0x126438d88dd02b6 0xc341d7893d0e1e 0x209c4d5855b13ca) (w 0x1c742d6850b06d6 0x35c0778719031e 0x13438486870316 0x86455e40ef8046)) (q (w 0x71c0ea885f123e 0x1a1c12a8341157e 0x63e24b871b0e12 0x63c38883b313ad) (w 0x159431a857f0dce 0xddc34383e907e6 0x1c3c18680ef0e3e 0x35c0268023093a))))) (q (q (q (q (w 0x9561868196831f 0x20f442e837707e6 0x3bc38f871d0a0e 0x35c0c7804d0d0e) (w 0xc4418a8ab6831f 0x15944d588230cfe 0xbc62238509103e 0x14bc38a870b0d0e)) (q (w 0x1c6401184b706ee 0x134077871f031e 0x87c0cc402381ae 0x4443738155035e) (w 0x137426f81f90bda 0x111c411831500e6 0x1c2c2b289ab05a6 0x156c1bb87150e06))) (q (q (w 0x1a1c38480230e3a 0x1c7c0c787190a12 0x8e06b804d01de 0x1c340eb801504a1) (w 0x136410c89ba80e7 0x15ec44d8537129a 0xefc1f7862f0c56 0x1592077c47b0dce)) (q (w 0x3bc38f850704aa 0x1cc390871d0d0e 0x13401184970e36 0x1c8449086e681df) (w 0x5040cb418f89b2 0x11ec0c786990af6 0x1c7c2958527088a 0x1c6c077836b06ee)))) (q (q (q (w 0x35c0268721092e 0x53400a824481df 0xddc38f852b12ba 0x35c02f418f86d6) (w 0x3bc38c850b031e 0x1a1c0c580730e3a 0x17e02687210046 0x110c0f98133089d)) (q (w 0x160c083852106ca 0x125c13080870826 0x17c039822d148a 0x1340c583e90046) (w 0x1ac40c2851c81df 0xebc18c8a51109a 0x39452289ab104e 0x1c64285822d048e))) (q (q (w 0x1ac2039c0730e3a 0x1c7c223856d059e 0x6b438b868700e6 0x8b412380e5148a) (w 0x1c640c5802300be 0x1c7a039c04d01de 0x1cc1b5837706de 0x1341f4818b01de)) (q (w 0x20ea011c05f0046 0x13611686770216 0x125c36f86950d8d 0x17e01186cf0dca) (w 0x712039c837087d 0x141c17440ef830a 0x141c2d0410782b6 0x11ec28389ee831f))))))) (q (q (q (q (q (q (w 0x28ac0f78244832f 0x87e0d6824283f3 0x207c0ce842d05f1 0x199432c88951166) (w 0x1b4a121c1b31066 0x53448d42558932 0x28944b243118232 0x1cfc363436791ea)) (q (w 0x35c1ed8a0f038e 0x35e1f486cf0dca 0x35a1b7c1eb141d 0x17e02f80230316) (w 0x260c0e18875046d 0x283a06bc2470496 0x11ec196437583b2 0xcb21cac6c50d7e))) (q (q (w 0x18ec32c8219043e 0x1f4423d8509103e 0x1aac1a388fd0e9e 0x283c0e381d5156a) (w 0x11ec4e8421f8316 0xeee26d8684873b 0xf5e3f387e30fc2 0x17e011805f0d91)) (q (w 0x16bc03e836b0329 0x8c3648a7f00be 0x167c46c87f480fb 0x18418680df03b6) (w 0x127436f836b0da6 0x142436e8497016a 0x1b1c0538a7f0d0e 0x1b8c02f86cf0d92)))) (q (q (q (w 0x1a1c4ec802300fa 0x1b2436380a714fe 0x271203ec0230d9e 0x13ec293836b093a) (w 0x91407e81c1051a 0x17c34383e9048e 0x1b7404586c914fe 0x1f401186e10a16)) (q (w 0x8d4119828c816b 0x142c36e808b016a 0x8c03e86e100be 0x29c53f868713b2) (w 0x8c36786c90d8e 0x1b8c28389d880bf 0x1a1c03e86e100be 0x1b2436380a714fe))) (q (q (w 0x258202fc0230d9e 0x102c379407d8386 0x10e436940b5938e 0x1b9436383bf0d0e) (w 0x227a0cac49d0046 0xe1445586190476 0x1b7a0edc1d70d26 0x1b4c1df8499129a)) (q (w 0x1a4410c896b0d8e 0x293440f82450c52 0x76c370895d0a16 0x1b9437181950dba) (w 0x17c01186870316 0x2afc0028626832b 0x125c15b88ab04c2 0x76e349813303ae))))) (q (q (q (q (w 0x25821edc47b13d5 0x92c114822b149a 0x3ac37f88f5048e 0x3ae02f819501ca) (w 0x98445582890519 0x141c1ed419583ae 0xefc0ca86e109b6 0x62c24b86df0d8e)) (q (w 0x3ac287805f0d0e 0x652144c0230dca 0xf6c36f4195870a 0x207c3148aa70932) (w 0xefc0ca86e109b6 0x17c343818b0d8e 0x1b7428486e50a1e 0x29fc07580230512))) (q (q (w 0x984220850481d7 0x65624b81d70d26 0x17f400483bf07bd 0x66a144c86b0bf6) (w 0x1bdc4b0438590aa 0x8a4115807c87b7 0x1f637b82470496 0x102e11680fd048d)) (q (w 0x10e602f80eb07d2 0x2841c2806104a9 0x184c109826102a6 0x7040e185b9051a) (w 0x91c0d680e50872 0x8c343818b148a 0x3ac02f822d114e 0x3ae0d9838480bf)))) (q (q (q (w 0x8e011805f0d91 0x15202fc1990ab5 0x1bc212ac2590586 0x96637986fb1132) (w 0xa620a7c14f0471 0x1140ff4239883e 0x806022820083ff 0x211a102c0450409)) (q (w 0x1f440964299808a 0x107e1f189ca825b 0x14b20a4c11f0291 0x46c06a4439808a) (w 0x11061f3867c81ab 0xcb2227c5611241 0x114044432d8ac6 0x11d61e788fa8113))) (q (q (w 0x5da1a9c3531505 0x1141d041778206 0x120e02284be8743 0x278a254c0450971) (w 0x293c24244b981d2 0x13ce02289f6897f 0x8228ac5670ad9 0xf9c41c40b7816e)) (q (w 0xa3e022828e8a3b 0x28921cfc39f0429 0x114484452d91ea 0x15961f38a5c8a63) (w 0x281a2b6c0131461 0x250c0f245a18d0e 0x1656022859483cb 0x217a2d6c3e31495)))))) (q (q (q (q (q (w 0x13d423a45bd808a 0x13b62b384ec88eb 0x266a2e5c11b14e9 0x8f428e45e9808a) (w 0xd2e1f1834a8a3b 0x2741ed847b089d 0x244a1f1c3470e9e 0x111c28a41818302)) (q (w 0x8cc5158244889f 0x18560d982988a2b 0x18ec31880b10df5 0x19de23d87c88c7b) (w 0x19f635d805901c1 0x84c01b88ab02e1 0x174a346c1d71076 0xb0429945d384c2))) (q (q (w 0x2664495850107fa 0x125c3e342c18792 0x29241d146958f92 0x64c21846a1874e) (w 0x19f20c9c40708ce 0x1a1c389883d113a 0x1c3c23d80928cfb 0x1ac42428833095e)) (q (w 0xebc50040938e42 0x1a9c0fc83668d8f 0x12140ad805e8d4f 0x17e343871b0e12) (w 0x22236dc25b099d 0x6cc35f47038446 0x804386c15b0e17 0x1c5610c859b10ce)))) (q (q (q (w 0x1cfe02c81b30111 0x201c3248193103d 0x64e23d832d0cb2 0x1c022b5c56b07bd) (w 0x15ec196481b8162 0x1dc41dc86ec903b 0x20ae07686ae904b 0x211e02c80e90c8d)) (q (w 0x1c8436287c10e02 0x211c37e48498d0e 0x1a1c38e86c10f7a 0x21364e486c8908f) (w 0x215639080e70e01 0x217e11582290351 0x2186115822911b5 0x1aec33e80e90de9))) (q (q (w 0x271a33ec0230e26 0x39c415487581ce 0x2ad42ae482b909a 0x143c1148a4d024a) (w 0xd222aec18311ea 0x120a452c11b029a 0xcb245ac83d113a 0x105431c48cd88f6)) (q (w 0x11ec274840d043a 0x1b7418986d28c73 0xc3c1d043138d5a 0x1b4e0ca80428d5b) (w 0x7540f782031185 0x20c20a884a8407 0x56c10084e9043a 0xe12041c47b0c76))))) (q (q (q (q (w 0x2c440b421d814e 0x18ec31e87ba91b3 0x18f61e484008c77 0x49c3a3c7470129) (w 0xbc26d847b080e 0x1d8c3b4876111d3 0x23c63b280030ece 0x205619688151031)) (q (w 0x23ee10881a103e9 0x1f7c3eb832b0fa1 0x1f540e382bb00a6 0x113c3b9432b8576) (w 0x113e02287770d6a 0x241e3f3822307ad 0x254a484c49b071d 0x1a8c28d49138b32))) (q (q (w 0x8a411587868d47 0x16ac367491b871e 0x1143bf87730dda 0x14e41dc88bc9243) (w 0x22f629c89d50a7a 0xd1c23d89b50659 0x8640d6812d0936 0x24b60c18229037a)) (q (w 0x1b1e41a86c71299 0x92a49dc4a10edd 0x12843d74941837e 0x1f34413830d128b) (w 0x1f24405819292b3 0x1f2c3e387cd0f9e 0x16435f496182ba 0x24c23d896b91de)))) (q (q (q (w 0x1a1c40f8659095e 0x1b0c531871e9303 0x298c38c498d8d0e 0x266e34389938d7a) (w 0x1c7439081930e35 0x266c223839514c6 0x1a1c40f8659131a 0x574011896101f6)) (q (w 0x201c4bf419381ca 0x2ec4cec659038e 0x136c203847b095e 0x1d843b28763088e) (w 0x64c00187670ed2 0xd1a4cfc1ad02ba 0xcb44c0847b13ba 0x1a1c40f8659088e))) (q (q (w 0x27745318394935f 0x6b44d7874f0e42 0xe56343881f0cb2 0xe7418388b11045) (w 0xe76223832d096a 0x1a1c1ce88550dc9 0x8640d683d7072a 0x1964123822b0452)) (q (w 0xe56343881f0d22 0x1c7c4ee80e71319 0xe54371885f0dfe 0x25844cf815d048e) (w 0x5da1cac1ad0046 0x146c09e802903c6 0x10c423284670a72 0x201c324889b1026))))))))) (q (q (q (q (q (q (q (q (w 0x12bc32c865b0cba 0x111c23d840709b6 0x1da43b087650ec6 0xe540ae875d0ece) (w 0x1f2209ec1fb035a 0x5de3e587cf0776 0x1b144e986850d7d 0x8c0bb80fb0366)) (q (w 0x1a1c40f86910326 0x6cc361439582ba 0x8641ca87cd01f6 0x64e0118193048a) (w 0x28a4218800f05c1 0x92c09e8192872b 0x27d4478439d827a 0x4f41ce83bb82ba))) (q (q (w 0x1e9441c8712827b 0x24a232c687073b 0x23bc22384af8cb2 0x1a1c4cd898d103e) (w 0x23c651d86649163 0x1cdc45849619066 0x574072846501f6 0x26be011813d0932)) (q (w 0x11944dac0e70de9 0x271601186d7002a 0x100423b837b1061 0x14e41d7847907fe) (w 0x1c72023c4db008e 0x54c02386fd01ce 0x474458819b10aa 0x104453c87370626)))) (q (q (q (w 0x19641238219035a 0x121c441881f0d22 0x20e2023c15d0d0e 0xc2c146835101ce) (w 0x8a434389dd00fa 0x39c37f407d848e 0x11c45886e30e3e 0x27144c1807d0e6e)) (q (w 0x4f424c89af048e 0x2acc257404782ba 0x1a1c4cd881f11de 0x5744e280fb0e6e) (w 0x91411484ff01ca 0x4f424c80470496 0x1c642238092808f 0x26428c407d8e3e))) (q (q (w 0x162c40980770a36 0xc3c41986650cba 0xf041b887288133 0xf0c517430b89b6) (w 0xc4e0888a690bda 0x22cc02b80a501b5 0x1a2c33f85f3106e 0x7dc499851b0902)) (q (w 0x91410c830b0626 0x2640d681b5036e 0x1acc187805b0522 0x1d7407280fb0dd6) (w 0x111c00187530e46 0x16c04c448189b6 0x1bac4ee80e70d66 0x92c12381ad1236))))) (q (q (q (q (w 0x111c03887070902 0x1d5c3b4876509b6 0x11c3b386cd0ec2 0x11e0ae813d0932) (w 0x75c30c82610a09 0x1ecc28482d0827b 0x1f1c3e687cf0cbe 0x12060d986bc85a3)) (q (w 0x14243f9837d019d 0x220c556883d0902 0x3642cd859f113a 0x1684332807d11d6) (w 0x1a1c16880fb0e6e 0x1602168c0e50046 0x155c1dc8447019e 0x1d643b387690ec2))) (q (q (w 0x2f416887430dd6 0x265c10c84050142 0x49c12582450a0a 0x1a4c3698a190212) (w 0x75c2ea813d0932 0xcac0d44047808e 0x6b40d188f30422 0x4f616b8241037a)) (q (w 0x1b2c13ac47b04e9 0x18c2fe800910d6 0xcac10381310356 0x9d41ed42d18432) (w 0x4c41a3874f051a 0x9d610c82d103ea 0x5dc23d881d0d31 0x9d43e387cf0f92)))) (q (q (q (w 0xddc2d542758432 0x2436582d188f6 0x4c40d580630bfa 0xa3416883da895f) (w 0x81c25742d1868e 0x864168813103ea 0x6e426f866085a3 0xc3409c817b07ba)) (q (w 0x16243d8874f08a6 0x1fc43a687dd153a 0x8a40ae818b05a2 0x4c43a342d180de) (w 0x190426d840708f6 0x1f2c3e387cf0f92 0x8640ae827505a2 0x216455342758452))) (q (q (w 0x1fcc3f5838b129a 0x86407e82750f9a 0xb5c250813d048a 0x11a13ac0e5008e) (w 0x178c45e413d827a 0x1af2168c47b129a 0x12cc19687a9061e 0x11ec16886990af6)) (q (w 0x12be22380988717 0x1b7c3d586bf09b6 0xd41c587e90fc2 0x4c40d5805100d6) (w 0x574104832b040e 0x1f44002432b8432 0xd1c46d8055005e 0x7d40938131024a)))))) (q (q (q (q (q (w 0x136c2038094824b 0x11ec22384ad0812 0x1ee419786a8812b 0x1be426d89750986) (w 0x15ec04a87e30f52 0x1a4434c861b1202 0x7a434042d185a2 0xc4c0fb80910a36)) (q (w 0xc2c18781b5036e 0x1afc26d84470522 0x1f8436f87ab0df6 0x1fa43a087930fa6) (w 0x144035803505a2 0x1f42035c0130356 0xd1c46d82bb005e 0xcac03581270262))) (q (q (w 0x4940e38209040e 0x1ae10c815d0942 0x1d402b80a3007d 0x20dc2c588b301b6) (w 0x264332865909be 0xfe02d830f096a 0x1e2092c0a90449 0x15c05185730b6a)) (q (w 0x20dc306882d01b6 0xcbc26286710cda 0xd409287c10d52 0x6ac00f830f00b6) (w 0x71c103810d0f62 0x4e409881f50942 0x1c04362874f080e 0x1e843f687e70b12)))) (q (q (q (w 0x1ac3f8874d0f3e 0x1ae009815d0316 0xebc262885b1299 0x1efc35483a9065e) (w 0xc3c02d8035024a 0x81c08687af0356 0x7d425081c70412 0x1b0c37f84070262)) (q (w 0x1fcc3f2885f0fd6 0x8a403587ef0f3a 0x3ec09e82450432 0x4c0ae80e504ea) (w 0x24b2035c04705ae 0x6f4451885f013a 0x1ac123824b0452 0x1ae023818b05ae))) (q (q (w 0x6b409688cd068d 0xce438c40a3837a 0x28407289d8827b 0x4f4114820f048e) (w 0x74c0fa81270342 0x255440f86590146 0x6aa0f4c2d710f2 0xa240b481f780c6)) (q (w 0x3f40bb83e30262 0x8a410c824b05ae 0x3dc38d4177848a 0x71c10380950356) (w 0xf5c32c81f50942 0x57440f86910432 0xd1c04e8684812b 0x5dc07d80950262))))) (q (q (q (q (w 0x91407282190452 0x207c34881e90496 0x6aa04ac2d702ba 0x92c0b480e501ee) (w 0x7d40e988e3021a 0x1c842038431024e 0x1e843f687e70b12 0x21e44aa87f10fbe)) (q (w 0x3b455440f782ba 0xaec42f86c3041e 0x5de3ed81bd037e 0xdf40fa82090751) (w 0x217c4a68131075e 0x54c0bb82450432 0x11ec4dc8467054a 0x1b8c3f5871f080e))) (q (q (w 0x3dc04a87ef0fca 0x207c348804705ae 0x57403589e5127a 0x2560dd80a280d7) (w 0x1a4c0d388f30a09 0x126c30c806b03ae 0x64c1dd4047808e 0x51c1ba406b8496)) (q (w 0x46c1b740a392ca 0x1ac4cf82470146 0x228c39c809480d7 0x6ec0de818b11fa) (w 0x2ec4ce832c812b 0x136c203844708f6 0x1dfc3bd87790eee 0x241c37c40bb808a)))) (q (q (q (w 0x271c38d40f78eee 0xcb423d87790df6 0x19642ad883701ee 0x3940ae881f0d22) (w 0x2c26e82e081ef 0x28a4218847d062e 0x20cc25a88ef0982 0x1c843628407065a)) (q (w 0x1f743f687e70b12 0x207c32c80f70fe2 0x2444072887912aa 0x29ea005c15d13ca) (w 0x1fc43f687e70b12 0x6b40e3800a82ef 0x4ba005c047037e 0x3dc0bb412f8bf2))) (q (q (w 0x1ac00581f5024e 0x6b405d887912aa 0x48c064815d008e 0x11c035815d012a) (w 0x11430489448017 0x1fcc3be87eb0d86 0x5740d681bf0016 0x1dda005c04700d6)) (q (w 0x1143bd877911d2 0x2ee0f581d880d7 0x3263bc89c70df5 0xbcc14384e505c1) (w 0x253441a853905a6 0x1054064800d08f6 0x4f4218843311de 0x111c05d81f5024e))))))) (q (q (q (q (q (q (w 0x207c348855b106e 0x864035887912aa 0x1ac40f869107ae 0x25fa006c21902ba) (w 0x11443c89550176 0x1f9c2c4877f080e 0x1ae0ae87f10fda 0x10c42258449130d)) (q (w 0xb340ac8ab1024e 0x14f423384e309c2 0x1a4441689350a72 0x10e425e847b080e) (w 0x1f643f2877d0fd6 0x343f787490f36 0x914072821900d6 0x2c023815d0496))) (q (q (w 0x3608c82368017 0x1b3c49083770ee5 0x10bc412406b808a 0x32629c853d09b2) (w 0x15ec256830f1275 0x3ec35a80c90d32 0x92c122821900d6 0x111c0058619012a)) (q (w 0x1143bf877908f6 0x26fa035c0471196 0x1354348832f0c36 0x8640f786ed0192) (w 0x1dc400981a5048a 0x1ac0ea808503ea 0x1de423d800b0c32 0x11c46580450efe)))) (q (q (q (w 0x86404180c880d7 0x10340d681af048a 0x20e25b847b065a 0x1b9439088750e01) (w 0x260204ac77f106e 0x8c3e480e501f6 0x32443782468193 0x1c2c06440f7835a)) (q (w 0x32601187c901f6 0x60c07b811b043d 0x20c06482470496 0x15fc2238619012a) (w 0x207c34886590ab6 0x6e2041c9e5127a 0x4442e685ed062e 0xdac2ba813f0b4a))) (q (q (w 0x8dc32f81730d8e 0xd3c223883505a6 0x14e4273841b129a 0x1b1a04ac47b0432) (w 0x75426a865f06c6 0x14e426c842f012a 0x6b41228219129a 0x256223847b065a)) (q (w 0x20dc37288750e41 0x1dfc064c7010ab6 0x20dc43a871a81ef 0x1de437d86df0ab6) (w 0x1ffc04180f7012a 0x196434889550ffa 0x111c035881f10f2 0x1ae00580470c32))))) (q (q (q (q (w 0x56c31c82210331 0x1b7450287188107 0x6fc04286bd0f72 0x6b40418003025a) (w 0x20dc022873d096e 0x1ee41dc86f88107 0x253429c84d9085e 0x1a4404182450432)) (q (w 0x156c40f857b126a 0x1f8402284bd08f6 0x186403587e70eee 0x10ba035c00b008e) (w 0x14e43dc808389b2 0x21611184a70772 0x1be204ac15b0331 0x1c62042c47b010a))) (q (q (w 0x1be43bb86dd10ea 0x1f84042869d106e 0x1ac28487e70eee 0x1ae00580470c32) (w 0xdf2042c9890de9 0x88c25385390106 0x21d438f40838dfe 0x20dc3be86ff0dc6)) (q (w 0x1fac23d80830d3a 0x1c7a041c7f30efa 0x1ac04140f780b2 0x2e02386190016) (w 0x298a035c0231211 0x1ad4384838f1196 0x7ac24d8a0e8107 0x2ac40c18147046e)))) (q (q (q (w 0x1c4a09ec2470496 0x126409fc7a50a3a 0x574005838f0046 0x2c24d80e5008e) (w 0x5ce51580a282b3 0x2ec507811b0019 0x126c006c173048a 0x11c005815901f6)) (q (w 0x56619484028177 0x2ec023813d0015 0x39407d80828177 0x4f61c780230ee6) (w 0x35c4c18971046d 0x4f206bc49b048e 0x1f209ec7770a12 0xe7203ec73711de))) (q (q (w 0x15ec03e817781f6 0x1f60728023097a 0x167c433888305f5 0x3ec06f84810b36) (w 0x1ea43e3822300c2 0x14242c886f911da 0x35c09e807d01ca 0x12641c788cb0046)) (q (w 0x2c02380bb0936 0x1f9c28480c880fb 0x11c03e877f008a 0x7fc504861680fb) (w 0x100a064c5d90c36 0x4f61bf89cf0526 0x23c20c9c11b1141 0x70c35a883301da)))))) (q (q (q (q (q (w 0x1dbc38486d1088e 0x6b43bb86cf11fa 0x19040e188d083b3 0x1c7c52086c283d3) (w 0x83e02280e501f6 0x20f4311842d0339 0x29c0d9830f1106 0x1cdc361859f113a)) (q (w 0x39407d820f0e3e 0x35c107c7af008a 0x12643be87e50dfe 0x126c1c780230f9a) (w 0x1f4023800b0176 0x141c24e84648017 0x11e01180e50f96 0x121435886090e1d))) (q (q (w 0x1f639b88ef0e36 0x6cc187891301c1 0x2b1413d87e90e3a 0x3ec39b807d0a0e) (w 0x12740728687008e 0x2522023c00b092e 0x1a0c1e083c3044e 0x136c23d828b0ad6)) (q (w 0x864165407d861e 0x4cc03e81ad048a 0xc3c26d847b0272 0x264228807c8177) (w 0x2ec48d8245035a 0x1b3438386b300b6 0x1d5c2ab80fb09b6 0x1d943ae87230ea6)))) (q (q (q (w 0x1d8c00180710dd6 0x104c24e80e5008e 0x23ba023c00b092e 0x3ec39086870d3e) (w 0x1da428380230f9e 0x39402387f10f62 0x2c24f800b093a 0x1f6242819c808f)) (q (w 0x2662ad88ef112a 0x159205dc1b30d59 0x7fa06bc0a70a0e 0x127c0ca421f90d2) (w 0x197c152882e832b 0x11ec40b8469075e 0x1c4c3e48223014e 0x15b2110c6f50ee6))) (q (q (w 0x1214358870f061e 0x1992112c7370e36 0x1dbc187895300e6 0x1ce3bc81570d6a) (w 0x71c3dd83b9019d 0x88c05385950cae 0x89e241859b10ce 0x89c37d847b04b1)) (q (w 0x89e241859b127a 0x96611180a703fd 0x96437d86150d5d 0x166c2cf88671106) (w 0xd0455f81c7087e 0x1cdc1128073044e 0x2362039c497093a 0x1c6c37387110772))))) (q (q (q (q (w 0x3ec03942278e12 0xe3c01180e50442 0x2c0238497032a 0x88602c838480e7) (w 0x29c07d86c50366 0x1c0403f87cf0e42 0x39446580730efe 0x6541c78023092e)) (q (w 0x2c24f800b008e 0x141c0e1867c808f 0x1ce01187cb0c82 0x9fc1b2897b02b1) (w 0x29e4099814d0886 0x2740cb41598496 0x5644ee88db068e 0x60c10c868700e6))) (q (q (w 0x11c12382290496 0x2c24b8413093a 0x65e0e18158813b 0x92c12380711236) (w 0x1cc0cb874e84eb 0x104c24e8275013a 0x60c00584970452 0x1ce02382470496)) (q (w 0x1c2438d81070e39 0x141c07388ee813b 0x1dec37686cf0da2 0x27c4220827a820f) (w 0x2544e0819c832f 0x39c37e4275912a 0x156c283827b8dc2 0x274083819704ea)))) (q (q (q (w 0x49c24b838f093a 0x6b403988cb1562 0x2c123824b0432 0x80c11b4073808e) (w 0x276123824b0306 0x12fc12487150905 0x492083c1ad02ae 0x1b3c3b7877101ce)) (q (w 0x2720cbc6ed0ef2 0x11c0058073032a 0x9c2023c00b093e 0x3142bc407385aa) (w 0x162c4108075018e 0xc3c4a98665106e 0x1a1c39b86c30366 0x39407d86ff0e3e))) (q (q (w 0x1fac0ac80c78f5e 0x217a0acc767092e 0x31c0ac824713ba 0x125c20987eb093a) (w 0x125c48e40c78ece 0x29c0d980f7070a 0x3ec37f871f0d86 0x31c3be804501ca)) (q (w 0x1fcc3b380230f9a 0x1cb20acc0470016 0x91c10c86ff014e 0x127438f87af00c2) (w 0x31c3be8767123a 0x2c0ac84970fe6 0x11c3b380230f9a 0x3dc05d82de818f)))))))) (q (q (q (q (q (q (w 0x1b0c07d809c82b3 0x125c3f5877d02b2 0x1d9c01187cd0fe6 0x2c0638195008e) (w 0x1fa2005c00b093e 0x11e37e877b1442 0x1bb435a80590c8d 0x19ec521409d8ee2)) (q (w 0x402063c3410d42 0x163442585b30002 0x106452d4001820a 0x77c09d8001082a) (w 0x17a4100819f02f2 0x24f4441815b0532 0x2e42cd859f10ce 0x4ee11685d2820b))) (q (q (w 0x1c3c2a08ab30485 0x1cdc34387190d62 0x574343873711de 0x111c01f415981ca) (w 0x1d5c38386eb0d66 0x1d4c3b087650d9a 0x5643b3875d0e46 0x257c506826b0a02)) (q (w 0x4e427e80c1000e 0x7141608613122e 0x24bc238848901fa 0x229c0d682cf0a2a) (w 0x524072815d045a 0x2914005813b0932 0x2c11682470016 0x269412d804c807f)))) (q (q (q (w 0xdc24c861902e2 0x75c41d82a90426 0xfe005822d007e 0x8b42c181a311e5) (w 0x3061e4850c809b 0xfc24d804d1489 0x69c0fa404d8016 0xfc02681d71076)) (q (w 0x13ca01fc00b045a 0x1c4c0e380a702b6 0x283c37a87730f92 0x28c0b9811b01f6) (w 0x28a026c38f0046 0x574005804d0cea 0xbfc1fe404d807e 0xd5c1e7836902b3))) (q (q (w 0x21f20b8c92b0a02 0xf3c3fd8a9b04ae 0x5c44cc854907ee 0x13412241798946) (w 0x1f244058a7a832b 0x77e0ae87cb0f8e 0x2540ad84bf051d 0x20c02f896b0407)) (q (w 0x49c4aa81df01f6 0x232c558855b10f2 0x8c07281950432 0x92c01f815d071e) (w 0x5dc0b9404d809a 0x3941c780231196 0x13424c815d048a 0x1c4a02fc247007e))))) (q (q (q (q (w 0x1cdc04c417393e2 0x2ac4093817301f6 0x57401180e51196 0xfc1c7804d0932) (w 0x28c125404d80be 0x2c02f8233009a 0x2cc279404d807e 0x11fc0e385710e26)) (q (w 0x146c19681f503c6 0x15ec09381290256 0x121c04a82e91026 0x14240ad855b10f2) (w 0x1e2439a87c91016 0x1dcc3e387cd0f86 0x9f443e854a80bf 0xcb41b4847904ae))) (q (q (w 0x266c411857b06d6 0x108c2518487131a 0x6b404384d900be 0x2c01188cb048a) (w 0x1a8204cc03f071e 0x1cac50740b38792 0x29c07b83848253 0xe3c48e86ff0d86)) (q (w 0x1af40ad822081ef 0x3dc28487e111da 0x132c04c896d0c5a 0x136402f80fb0252) (w 0x232c12281ad010e 0x13401f838f0046 0x2ca02fc0e50016 0x6cc07b40998682)))) (q (q (q (w 0x20e2059c38f0d86 0x1f343d287130a12 0x4ae01180f78f8e 0x133c01e825b00a9) (w 0x11c4236846f009e 0x15242a380c307a2 0x1c3a027c4351332 0x1c6436486b1095e)) (q (w 0x1cdc47781738e3e 0x142410786fe82ef 0x144c065809a832b 0xc3c41980750a22) (w 0x1b743d486f90d7a 0x161c0ff81950fca 0x167c433858f0af6 0x48424a859b0b3a))) (q (q (w 0x2640bb896d0c5a 0x1b439b804f09b2 0x4a40e3812b01f6 0x2c4658245035a) (w 0xe3c02f849901ca 0x5ca027c04d007e 0xa3a02fc737090a 0x1bd4284815b014e)) (q (w 0x1f1c3e687c90e26 0x80c181409b8ee6 0x20c41e855b113a 0x1640444083871e) (w 0x14243f086bd0902 0x25b431680b3092a 0x26c07d80990106 0xe3c46580e50046)))))) (q (q (q (w 0x32e07280f68107 0x1ad43b7844712c1 0x1df43bb870902ae 0xc3c12140f78e6e) (w 0x1c7c358870f088e 0x26439b88b50e6e 0x3de24c899301ee 0x1dc41989630339)) (q (w 0xc3c2bd85871106 0x1af424080f90b3e 0x18b40ca84830f52 0x1cdc04c80f712da) (w 0x20c24c80cb01f6 0x8cc11a82411196 0x8c072804f0432 0x2c026803f071e))) (q (q (w 0x39c0e1809c809f 0x1bb438488fd113a 0x20e31d883d0d9e 0x103c37785431521) (w 0x177c44e80b51056 0x25b4316849503fe 0x26c0e380990106 0x232c4c182190252)) (q (w 0xe3c01182470496 0x18640058675007e 0x20e027804d0946 0x12d435d85991041) (w 0x202c0e180a70cce 0x190437a86d703d2 0x6b43b987a50e26 0x137)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281160255049905683988545575),(1,95663820357678),(2,1026919682631073931),(4,15704604778),(5,138555109146718),(6,9298249010715758542992),(9,516126),(10,12685107230),(11,138555109933185),(16,1835103),(17,70375254507567),(18,6775141880085588885621298107613254),(19,66196252698791761784455307),(23,309521584070621489999718613030),(29,133605361016971),(31,1117019163975483486),(32,102816351125675),(33,1094501165839032494),(34,516155),(35,777499493317219462455608336415),(37,133605831172274),(38,9150675058125276446814),(39,9150620984142550007902),(41,1135043461781430389),(42,1589386),(43,100949106390483070995275783),(47,41210733333616054182196298045718790174),(53,1058448175604179038),(56,138553498910766),(57,69823878770936528233922754),(60,7261830582517546880698289662263302),(61,42041866003513379386964333972025671822),(62,91279212322446749011787790),(63,9298212957725321977899),(65,9150639029328257482846),(66,136354474958876),(67,1139544861848338609),(68,32340979549718945017839630),(69,133056410632361),(70,136904768233616),(71,123159194714208),(73,111230473212147755752218654),(74,15975362285981908992047),(76,1139544311488798906),(77,337598327834219610822865583841232550625342),(79,102816485335207),(81,8929260061856380625070),(82,123615100178952994481725446),(86,91281500277211573734727710),(89,337598991677406697483589206195475275055135),(90,10552519446561636483103),(91,75264044972710408548917343),(93,37782879822005744863158286),(96,42041866003513379571440780807589232813),(99,9298276039463033069754),(100,68626344792006845190309010120823250970),(102,11745435808),(103,69290938346567771454956415572857290778),(104,9335151502766045298876),(106,1135044011537260713),(107,21270102388870783426819057847156056081),(117,1906700021514556458111445768478734),(119,1067450430144184464),(120,9664471073),(123,189339732078534914673909950992262520274106664182210592),(124,1035926881885814886),(127,1130531),(128,1324114368224616454),(130,47688366808428672603910637177354313742),(131,318540520673807911375834996555414241533966),(132,13020487818),(133,13020520586),(134,13020586122),(135,1859722),(136,14905419600110310195234),(137,13020504202),(138,13020536970),(139,13020602506),(146,2170450587824128617940609004707854),(148,126455784022190),(150,1035926882221416550),(151,1837511533753065478),(155,126455515512999),(157,9335169527061232967854),(158,1135040711861280928),(159,67707446533503232051109920),(160,13577366647034503503951),(161,134704335896755),(162,111829918476951087208980562),(164,1139547061408850093),(167,1908873),(171,837748699420827695),(172,1013430876934627527),(174,136355684073591),(175,10994736874783114616842),(178,1139547060938694829),(179,1058470170803413131),(183,1053944579064430763),(184,76473708779200819951689908),(188,344406966300781606960732277855777155563681),(192,1067478468093370536),(198,316944085080125632094576885774),(199,2596448045517006457338991084781582),(200,1139547610358915240),(201,133053390643369),(203,4746623651378161627334684600164366),(204,15975150616248928559146),(212,1116991675178483832),(231,13688047119174080364604),(232,4427745561524495081490),(236,2564866121409566688581215207900426481510596655),(237,1094501715594821752),(238,6368958896100940945220405467365416),(240,16711983320),(242,4192714342501109069518553659715096171256545346),(243,76473745596118425775898769),(251,6494042137350181625995),(252,134702322532496),(254,1139547611231731889),(255,1414163272303001626),(256,1414163272302936090),(258,1414162721943142426),(270,15619686605959621389879377383380983822),(271,1292566082363998234),(274,76170960639791921560412190),(275,8634058113477807300638),(279,76472970648190606449524875),(284,133606300934298),(285,133605831155899),(287,2150183021712667094620374800023562),(289,21269757558201494541569154145549688846),(294,1130563),(295,23878757080335574443966478),(296,106665245892786),(297,37782879934616629288829007),(298,14698537163),(300,11585118260681968443421),(303,130306826453197),(304,128655411290286),(310,128108541386920),(316,8966153543406193016862),(317,133048557641759),(320,12617900201),(321,126457663258823),(326,98967590600728),(328,299612622261831464282038083598),(329,133605361328329),(330,133606300934345),(332,11142315338119512449038),(336,510069079065457236244624171034),(341,936862535504150543),(343,9335169527060293624013),(344,626472924476854024459007885506),(345,9187451394953593716784),(346,1540129),(347,1876088),(349,1026923531391565992),(351,1139547611231764710),(352,5132063721132041235705038399504528),(355,1053955576194228362),(363,12550791341),(366,1139547611231731919),(375,1135041812513841332),(376,1427416492866838552523707488723632472956846112),(378,7018540732095183257656766247813146),(382,8597218685024296616130),(385,5801348568476083305586903398866976),(388,1585320401323024416),(392,1135035211685724329),(398,29922832695026112912244742),(400,91276814245717717129936913),(402,139104933011682),(406,1657391190574424112),(408,1135041812513890484),(409,74055672631994578025996458),(410,1044962122311344297),(411,1058448728716075162),(415,1094498968963555482),(417,133055538430163),(418,16711819465),(419,1053941280395296874),(420,1135044011537268916),(421,21269737246076795811053182397635092497),(422,15385688009759605489756),(424,927840490828922958),(425,1013427028308377744),(432,134706416558269),(435,9298280542513172791476),(442,8929260061856380600488),(444,2535593389066295533811989878374450),(450,1906700021816972425492386522808334),(452,13020520603),(454,136904030486741),(455,102266259095598),(458,487304456397801982424728222337424853401672),(460,104580052813493663856910362),(463,995407130697097386),(464,37782879826509344557883406),(466,12617900199),(472,9298212975316300472413),(478,1121530463070658728),(485,1094498417932353582),(490,138553499295962),(493,98967590600732),(494,2454463750953809599534918059819040),(495,14020088512500852416604),(496,37782510941179011878092831),(501,75264561553614710301376680),(506,8670987649669068832938),(517,139103254831248),(519,123709823770769),(520,16242229475),(521,16242262243),(526,623997044472097262901458043080),(527,12322906976431257542726),(535,134156727894235),(538,139104597401773),(541,126456455119022),(544,2914801762269296590879),(550,878300895263449260),(551,38219848599124769728362458665535799328),(553,3984965147614729855008),(557,136355080093896),(558,136355080093864),(559,128108541313192),(569,626472924144776597936163848386),(570,9335147004664445837516),(577,86446239306232926069579790),(578,79168125919262),(579,1909596618668884030),(582,12550799533),(584,138554371817644),(585,130307833036972),(586,119850727104539),(594,1139547611231731879),(596,232760536037143348928926007322),(604,32342123337931203065126929),(607,837748698816831515),(614,139104530219221),(628,13356005718149585920047),(629,139104530219189),(630,3837359667078278545440),(635,88517128732688),(640,1117027414004367540),(641,1135041812513849524),(646,42041866003513379386973340070493716653),(650,139100369043600),(651,124525262923410825129164880),(655,15906332845),(662,9298280542513172742311),(664,3772961493101612096327296512827406),(665,117112015798416),(666,16443154598),(672,88516122501150),(685,1945625415687847998),(686,1135044007980130481),(690,316948316283600786352102391825),(692,14351864145614343323654),(693,37783396492995786615423024),(695,14647012050793696149510),(697,14942159955973048975366),(699,139103858811049),(700,4612167954170420625456),(701,3481969),(702,125356406571176),(703,3547451),(705,76473708765685620539818161),(706,1026919682631073959),(707,3481873),(709,3547409),(713,136901278662824),(714,38884340674753248796475494652402982926),(715,3547421),(721,9335169527061367455956),(722,14647165183078376472610),(723,86441553765684210439553055),(724,1090000867967975594),(726,12765628834750780792858),(727,139104933011672),(728,3186983),(731,75264118786709951224545474),(732,1026923531391606929),(734,11585037196439035723823),(735,3383599),(737,15495481220539210784782),(738,1364661063757054014),(740,8670987648569556943002),(741,1139547610426065065),(744,9335079445721964552386),(747,76473302896780304889372851),(748,3383611),(749,9298226478424037605530),(750,139104933011688),(752,981853444283801659),(754,1139544861848469692),(755,1130597),(757,8265123242997524987979),(758,14942313105852063088706),(759,130307833077937),(760,1130526),(762,9298280528218313679027),(763,15436169318),(765,16241475698),(766,1130524),(767,3187019),(768,16644128888),(769,32342160285471893740584991),(770,1876106),(771,1135041810500378803),(774,3481935),(775,3514703),(777,139100771729578),(779,104575551798932480008347677),(780,15705358563),(781,3383643),(782,139104597016685),(783,16711827657),(785,198094285153421644000561152017),(787,14161338506),(790,1117019163908300858),(792,38689980082640883326271514),(793,136355885244595),(795,136355885326525),(798,1139534415481405600),(799,136905506881717),(800,1008905284121591904),(801,6107389979),(803,86441553689108172293513230),(804,3383659),(805,138550948733095),(807,32342381650910976496230442),(810,1013427025824710702),(811,94905289007684416478355482),(815,138553499271261),(817,13825204315),(819,1008885483583037465),(820,225322920576877649162462814225),(821,1135033562418233511),(823,1139531665762648237),(825,133603280773274),(826,16980025504),(827,1053965466496508000),(828,1906744597028558015456429025345550),(829,133605831188693),(835,516143),(836,103365704155281),(838,1094503364929478830),(839,11622025295916583190588),(841,16308986022),(842,123152416686176),(847,79170139185167),(848,120960977617082),(849,2329674612335321987952040215125841823731917234266660421666),(850,3514715),(851,343046002986587422096474924515683342860432),(852,986403780672577675),(853,1026919683100868776),(869,1130520),(877,134156727894211),(884,119858445148206),(897,309517350763951759375514943502),(898,133605831123122),(902,8633724777281293246507),(914,11142585555746422120462),(915,12483379258),(919,13825556558),(921,14630862938),(923,113259361722383),(925,23879015334752606377689105),(927,32340979549718394188283921),(929,113261375111214),(930,68917073743777711762563266),(933,10589007627788848169020),(935,1135006073687965820),(936,16979976365),(963,810743601982406702),(966,1139539913106481325),(967,1135041812513849533),(968,16711884895),(970,2535568627847326109536965464662042),(971,1139547611231543464),(994,130869134838088025434701841),(1018,133605361385670),(1019,1008901983707070513),(1020,13429788191944845393964),(1021,1089990971088298185),(1022,1612353544764842051),(1024,1026942225639678146),(1025,13208413749512468447302),(1026,91276186993368266130579473),(1027,3383655),(1028,3383583),(1030,1117019166458298457),(1031,95668988412047),(1032,2596440612436604687422289755766813),(1033,3449209),(1034,4464634542775027302448),(1036,1693419988130259032),(1037,1134975281925677083),(1039,1860057022767808574),(1040,86441110967250403264249873),(1041,4464634540025644253246),(1043,316948316947827718983336312864),(1044,76171514204267913521299656),(1045,9663946783),(1046,3481959),(1047,133605428519114),(1048,1026940026280878283),(1049,13577380156182440050705),(1050,37783285776500898205925438),(1051,3547423),(1052,316948316837079686250802446367),(1053,133603280773290),(1054,1927611017178366014),(1055,15033827472),(1056,232751467470038633439159377934),(1057,10551947470165694996494),(1058,113262180548635),(1059,10552627601128119222319),(1060,10552672637124393009199),(1062,9663946776),(1063,76473561128674390548431036),(1064,15200693634668880592913),(1065,1089998668676251814),(1067,10588710347877613125646),(1069,3121523),(1070,3514721),(1071,1116996623987441784),(1072,1089975026223218802),(1073,2892123),(1074,1504255607157899278),(1075,3416379),(1076,2580767),(1077,16912564348),(1078,15033516128),(1080,138550948823200),(1081,1657384043480358991),(1082,10551960980964509982745),(1083,76472970819351584162988192),(1084,1891582220159402046),(1085,309517654397566396361548759069),(1086,9335079445721964413122),(1087,139102986281120),(1088,1139531116141191322),(1089,3481903),(1090,8412728724089973891266),(1091,13087752347),(1092,14765744323),(1093,16980418780),(1094,626465670036407043956284080288),(1095,1292603468779487280),(1096,118761350373583),(1097,96215656931358),(1098,3547439),(1099,139099966382240),(1100,109411771653779054783848495),(1101,3416445),(1102,3514655),(1103,1121529912374952103),(1106,1135044011536818345),(1108,67706487482978475872878638),(1109,12550815917),(1110,1053955570891857998),(1111,1139547611231699122),(1113,3383631),(1115,3416411),(1116,2744607),(1117,1089968428347703312),(1119,16644833409),(1120,113261375381550),(1121,12685058214),(1122,47690983415062888520269550843301691418),(1123,65893910491366067390218379),(1124,113259362132049),(1125,12483674175),(1127,136354072559711),(1128,1008919575893114961),(1129,1135030265493799005),(1130,136353267253343),(1131,11678072878),(1133,1089970077414260850),(1134,1089999759597133854),(1135,8634085096041432768608),(1136,1089970077749862514),(1137,8412589094907325849775),(1138,1008926169741123611),(1139,16309330130),(1141,28411527860064937077628942),(1142,126456320278555),(1143,38689980082641981025804302),(1145,12550840490),(1146,2040037),(1147,138554371612844),(1148,37783396492995787353686090),(1149,846779546229678255),(1150,837768498281513018),(1151,3449203),(1152,3383667),(1153,1135041811104358579),(1154,1121529362955043005),(1156,129205099282478),(1157,86441664446150301964304415),(1158,133055739748507),(1159,14020628948305098670140),(1162,111830250545372059864285234),(1163,139100771664026),(1164,1135030266232463564),(1166,9150639005139001606187),(1167,98967590600734),(1169,8633923006042299809964),(1170,86447346525229409242914847),(1171,316948316947827718983269204000),(1172,1135026959375114270),(1173,1117027414004408500),(1176,981897973699403803),(1178,3481963),(1179,139104060407989),(1180,76473708765686722736128212),(1181,102266326073402),(1182,3416427),(1183,139104597278907),(1184,11745362065),(1185,13872528070710259392600),(1186,136351186878542),(1187,1914100217625247792),(1189,128108541313191),(1190,1711436585058926652),(1191,1139544861848338604),(1192,133605361270938),(1194,3449191),(1195,8412728729038447247554),(1196,41210611562401313838053801530537525280),(1197,16980074656),(1198,76171514204267911574831272),(1199,1026944424662892738),(1202,133053390684326),(1203,130307833036971),(1204,972892982260392139),(1206,136354877857822),(1207,136903694622889),(1209,2596457946922180315549132560752669),(1211,75264229480686291741327529),(1212,1099011912761753775),(1214,1458215),(1217,1417376),(1218,102815948423322),(1221,123709823721632),(1223,9335169527061367455961),(1224,136905507012789),(1226,1121521666105114818),(1227,1094503914617913483),(1228,1139544861244612796),(1232,23879015334752056286322705),(1233,120410617782426),(1234,133605831098555),(1235,2842911),(1236,123709823754385),(1237,316948316947827721182896439328),(1238,198094285153421643450671120401),(1240,1026919682966642856),(1241,70730278001252019864174786),(1242,1008859095303970841),(1243,1008927827197264073),(1244,1630371791766306890),(1245,13577925168710481346668),(1246,133597307232307),(1249,316948316947827721182359568416),(1251,10551960980964577107997),(1254,134156727894203),(1260,38689980082641981025804314),(1262,11342708881),(1263,126455716888743),(1264,9298172442927037055136),(1267,1139547611231781052),(1270,139104932790453),(1273,1139547057851531384),(1276,138553297944777),(1277,139104597393589),(1278,128651249950750),(1279,8634067138824709456076),(1281,104576031423286146071412815),(1284,134156726722611),(1285,16710967385),(1286,8486475166888452751554),(1287,126455783997608),(1288,14094483545),(1289,8412728724089973784721),(1290,16712106209),(1291,136904298954960),(1292,126455985356974),(1293,136905574105255),(1294,130307229155533),(1295,71637267540893067799756994),(1300,1612355193965133894),(1301,99517682008208),(1302,136904701575337),(1303,4612208495364770857040),(1305,1139547611231781084),(1308,134705611301043),(1310,927820693310414895),(1311,1058469622188753101),(1313,9298276039463033012434),(1314,16980074672),(1320,139104060407995),(1322,134706416533715),(1323,76473561155699287719903404),(1324,113652604392413826535522345),(1328,1540145),(1330,981883686357368922),(1331,16443154607),(1333,69521315274640093655662786),(1335,139104932921525),(1336,1121529362753642697),(1337,75264155693712196463329474),(1340,95668787216528),(1341,108203214805083494590242854),(1342,139104932790485),(1344,16980025520),(1348,104579868404601372392775759),(1350,136905573654695),(1351,1117005963795832910),(1354,9187505493131147100277),(1355,14020102025498824892508),(1356,1139513522142937256),(1357,1089990971088339142),(1359,1058466873409495179),(1360,134156727763131),(1361,76171477324290564715593902),(1362,136904701575335),(1363,871584748658358892991076859936),(1367,113256207859745),(1368,133053592060070),(1370,810746350761476216),(1378,1117025758159495184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1313185 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e204ec1d90ef9 0x3dc0e183511072 0x232c4c180230136 0x13404184990496) (w 0xe3c005804f0cea 0x3cc35840cb807e 0x3ce415884d0dce 0x9e414680e707b5)) (q (w 0x2d207bc0f30386 0x12540ff85df113a 0x27407b80cb12da 0x4a40e3809b0132) (w 0x92c46589830432 0x13c33a8023048e 0xe3c04184990016 0x253a026c04d007e))) (q (q (w 0x8cc12281a50a6a 0x1d440c988fd009f 0xd4418685168107 0x113a04dc4a1103e) (w 0x23f204ec1ad037e 0x1df404e8a810ea2 0xfc0c9800b008a 0x1d44320409d809a)) (q (w 0x101c26e83948197 0x236c1a384471032 0xc3418a875101f2 0x32c4d5882705a6) (w 0x21e44aa88131286 0x3944ac40f782ba 0x3dc08f804e8243 0x64c04e815d0242)))) (q (q (q (w 0x2c02680e5007e 0x2a22027c04d0936 0x15142678771075e 0x18a426c861b085e) (w 0x114c1f983dd08f2 0x1dcc3b78447061a 0x155c3be87770ef2 0x7fa04ec619008a)) (q (w 0x1c4a07bc76f108a 0x4ae36b86f510ea 0x86407b89270ee6 0x4c40fa8245038e) (w 0x15fc41e889d037a 0xbc43d440f78ab6 0x3dc06589270f02 0x21e409088131286))) (q (q (w 0x186427584b70a5e 0x39402784a1013a 0x2c01f804d0936 0x86447681fe813b) (w 0x4c40fa8245038e 0x32c3a880f88197 0xc341f986350afe 0x186427587a9025a)) (q (w 0x126c072804f0942 0x274316800b009a 0x3944e3404f807e 0x18d441b871f0dfe) (w 0x14243d7830d07e6 0x13407284a1009e 0x13e01f809d0c5a 0x13c3e385090f99))))) (q (q (q (q (w 0x111c04d404f813a 0x3e40d480450a12 0x225c06688fd1152 0xfc297804f0cea) (w 0x13e005804d0316 0x39404289c70d91 0x11441e889d06ee 0x57402783770d9e)) (q (w 0x22740954085807e 0x2143b98045107a 0x1c7a042c03f02ba 0x11441e889d124a) (w 0x574042877d0f9a 0x1e2042c04f007e 0x7740dc846300ae 0x16d42e7851b14b2))) (q (q (w 0x152c2f684d90432 0x11e423e847f0a8a 0xc3443983af096a 0x1b7c36c8a8f154e) (w 0x204c4aa857b0ffa 0x121c307885d0afe 0x11441e855b10f2 0xddc1b683730d9e)) (q (w 0x12dc072849b0316 0x15e223800b0942 0x227438989c70de9 0x15c3b98045107a) (w 0x544355405781ca 0x1d4414a829711c6 0x239c0f9828304ae 0x13ac1a0804b0fea)))) (q (q (q (w 0xc3440886fe80f3 0x1df43e687af0f7e 0x15e25080e500ae 0xecc18488630b59) (w 0x1efc37f809b8162 0x14243f587cd0f5e 0x203403c80570c5a 0x186401f80850942)) (q (w 0xdac005804d0936 0xa3202bc0e5009e 0x33445481a906ee 0x13c02b8675112e) (w 0x2c026818b0a5e 0x2c24d8082809f 0x236c0938a7a80af 0x2372041c965068e))) (q (q (w 0x2162238803016a 0x153413983f71535 0x6b41968479010a 0x8cc540899914ae) (w 0x15ec26c87510106 0x121c411889d12aa 0x15c022883d10f2 0x126c0c980e5088e)) (q (w 0x12843d440578016 0x23b435e80450aca 0x15c042c7770e32 0x57402780fb01ca) (w 0x251202bc03f009a 0x1b0c02280a70aca 0x15c3be871f0dfe 0x394026803f02ba)))))) (q (q (q (q (q (w 0x79202bc04f01f6 0xedc1da860b1026 0xab4148853105ee 0x2a4187805b0972) (w 0x1bb435a87710ede 0x1dac3bc86cf0e12 0x27628484470942 0x18c432184950e21)) (q (w 0x13444a781c70432 0x11441184d90ea2 0x12dc2978509013a 0x32e02284b8813b) (w 0x1be435e87b90f52 0x3de3f087770e32 0x1b0c3df80cb0f5d 0x1fac3be871f0dfe))) (q (q (w 0x128407b809d0197 0x186401f80570132 0x3ec005804d0936 0x16c0cb4057809e) (w 0x143204ec7090ede 0x28745408493046a 0xff429989390bde 0x1dd424d809d0792)) (q (w 0x12843b7830f0d6a 0x2c026805706d6 0xfc02780fb0d6a 0xab41cc8a28813b) (w 0x1c4446e870f0c86 0x168a090c0b50e36 0xc1c29984ad08f2 0x128409083c907fa)))) (q (q (q (w 0x227435289550af6 0x11441e8879090e 0x3ec0728447013a 0x57402b836b009e) (w 0x276005804d0936 0x1bfc02280a713b1 0x21404e877d0e3e 0x394026803f02ba)) (q (w 0x65a042c04f01f6 0x1ad43b7805b061e 0xbd204ec4a10e12 0x1c3c32182ad061e) (w 0x2d438d86b10e22 0x20f444e860f0d4a 0x394284809d008a 0x32c24d84a106d6))) (q (q (w 0x21404c84a101ee 0x126c01f80fb00ae 0x15e027800b009a 0x21e44aa84470105) (w 0x20e28488fd008a 0x8640e384950c61 0x91c268842f123e 0x11433a882309b2)) (q (w 0x2c42d640858a12 0x1e41d78a6507b6 0xd44042836b07fe 0x20f435280830942) (w 0x23f40d480450a12 0x225c06680f9068e 0x186401f80570cea 0x13c005804d0936))))) (q (q (q (q (w 0x2c24b813a807f 0x125c116868d007e 0x4fa026c00b007e 0x3943e5849d0a0e) (w 0x13e1c780230f9a 0x18402281050b4d 0x81410d800080af 0x6bc37a80a70402)) (q (w 0x219c441819b0362 0x384420859b0b3e 0x12743d2871300c2 0x56c022804f096e) (w 0x8c34a87730f86 0x1094072804d071e 0x8d43204001807e 0x6b43fb824913ba))) (q (q (w 0x114070404f8cea 0x26d424e87a500c2 0x13c14c85c7113a 0x127436b87a500c2) (w 0x8c34a87730e26 0x1094000895b071e 0x1dc2000c00b007e 0x1dbc25c82350182)) (q (w 0x1c2437686b511fa 0x141c2e2404f8ef2 0x1e638f871d015a 0x1cdc4228a3d0709) (w 0x37c25f819a8107 0x20f42ad889d112a 0x1bf40d9821c810b 0x2cc0428507158a)))) (q (q (q (w 0x1cdc465815b00f2 0x35c35f4079871e 0x1fa43d5871b0df6 0x13c03cc0790fd6) (w 0xfc24b808b093a 0x2c07d851501ca 0x21602680011196 0xe8c05082a51341)) (q (w 0x1dc41a083c9074e 0x1b3c35a876f0972 0x2763bc87090dda 0x1c441a083c90745) (w 0x121433c82a5055a 0x3ec39b870f0a82 0x125407586b8815b 0x56c056808300ae))) (q (q (w 0x3ec39b84b701ca 0x4042d8865080af 0x67400787f908a2 0x55415388330966) (w 0x26842bd88830c46 0x6cc18786690107 0x1b7c35f80b90b3e 0xc0c3f587ab0e36)) (q (w 0x27404c80570f76 0x232c042849d0e6e 0x39407d804d071e 0xfc24b84250a5e) (w 0x13a026c0010016 0x23f411a82490382 0x15e11a8688809f 0x18405380e7031d))))))) (q (q (q (q (q (q (w 0xf6c146891f11b6 0x1e2042c1a906a2 0x13c042805701e6 0x4045849d1196) (w 0x1344ad838f0cea 0x13e005803f092e 0x2744ee805711f9 0x1e624e8675092e)) (q (w 0x1c4418782ad0cf1 0x1cdc38786b1090a 0x41c24a8384810b 0x21639b815b010a) (w 0xc3c33480830b3d 0x1eec1818107092a 0x1eac38d86df0d7e 0x26407980850fd6))) (q (q (w 0x232c03c84250a5e 0x1344ad838f0e6e 0x401f849d092e 0x120a041c00b009e) (w 0x299403080e7020a 0xd441ed828d123e 0x20c4ee8057068e 0x127446580790132)) (q (w 0x256c1c7804f096e 0x1094000804d0cea 0x127c005803f092e 0xaec47d4001807e) (w 0xb1416184a2807f 0x16a42e485da809b 0x104405e804d02da 0x854118822e809b)))) (q (q (q (w 0x13c0b1822e809f 0x8405b86a6809f 0x1c441f387a280f3 0xf9c3d340838cc6) (w 0xf9c3d440858e2e 0xf9438c409d8e32 0xf9439040ad8f72 0xf943db40b38f82)) (q (w 0x2a5c00440b78e2e 0x9c2060c55110d6 0x290c44380cb8c3e 0xe8c1e483c7078a) (w 0x239c010825512a2 0x1cba06bc341134a 0x290a075c5f107ce 0xcfc4af83c90a56))) (q (q (w 0x8411c89a3074e 0x31a07bc34111ce 0x2641e383c50196 0x1c07b80390746) (w 0x844d280d701d6 0x1ec204cc34111ce 0x2a8a063c72107ce 0xa54269852b0936)) (q (w 0xe8c1e483c504e2 0x28fc4af810f058a 0x8404c825d0c32 0x24a065c34111ce) (w 0x15642a8873701b2 0x8409e80e501f6 0xf244a8827d0142 0x111c01083410746))))) (q (q (q (q (w 0x1d0a049c27d013a 0x20dc32c80930936 0x23545148645100e 0x156406584c90a52) (w 0x27414a8273080a 0xe8c1e2827104fa 0x257c3fa810f058a 0x26412e8619147e)) (q (w 0x24e1a088e70042 0x2662f883e50e65 0x22bc1fe86370875 0x27e44a540cb8042) (w 0x285c06bc52b03ea 0xd8c44280cb1546 0x134426b87050846 0x26400380830042))) (q (q (w 0x542065c6190126 0x123c40a8005035a 0x194175801b08f2 0x133c18284d90056) (w 0x257c1b1845b0572 0xff41b5837f06ca 0x84003888b110a 0x239a00dc325099a)) (q (w 0xe5a07bc95f06c6 0x121432180950c4a 0x1c4438d87090e0e 0x1ae424a873e812b) (w 0xf943dd87590ee2 0xa9415580888203 0x1c1c24280950c86 0x404388871b0e12)))) (q (q (q (w 0x126407d85e50432 0x21dc01080830942 0x132c0418021110a 0x3dc13e8369065e) (w 0x6c1d783d110fa 0x75c0f98325119e 0x186406584cd09d6 0x20c05684990942)) (q (w 0x24c05b8099000e 0xd8c521401b8042 0x1d1204ac38106f6 0x3de0038021067a) (w 0x3dc1b481590041 0x2640418021012a 0x3de00d8093016e 0x41630c84990105))) (q (q (w 0x1dc207bc09301ee 0x89c1f281010bc2 0x41e374802101f6 0x128420180cb03ae) (w 0x126400d80950166 0x8407b867b110a 0x26404180b7000e 0x6e04981050126)) (q (w 0x222049c4f11429 0x1c6c38484850c86 0x86437481010e22 0x2dc010887d0a92) (w 0x8443e83fc8113 0x196434886a2812b 0xdc432686491026 0x15542a888f91372)))))) (q (q (q (q (q (w 0x32e203847b088e 0x151424980bf1101 0x43408b861302e2 0xf24444810b022a) (w 0x3de00d80eb0042 0xe0453e8885142d 0x222c44480eb01ee 0x3de04c80210792)) (q (w 0xe8c19d83630e89 0x2842080c0211112 0x51428c8273065e 0x201c48088131452) (w 0x15542a886910d2e 0x32a082c447080e 0x181408086cb054a 0x136c12685e701fe))) (q (q (w 0x136c08280c1075e 0xe8a060c00910d6 0x285c442833b12d2 0x32e01083811112) (w 0xf14414826300a9 0x30430083810196 0x17ec2fb860501d6 0x30607b801b0042)) (q (w 0x32e3dd83e50e35 0x3aa04cc0c10131 0x40204cc0990932 0x841e4888b0586) (w 0x257c12f898e8183 0x841e4888b06c6 0x47c0c3850c81ef 0x26cc19d85a30926)))) (q (q (q (w 0xabc07fc0210792 0x841e480f707fa 0xea405e896481ef 0x28544a582bd09f6) (w 0x285c295829b08e6 0x222c00380f70f22 0x26406080210792 0x1e543af40c18036)) (q (w 0x1bdc250840708f6 0x1f5c3ea87df0eea 0xea405081010fa2 0x30400d83a9017a) (w 0xa8a07bc0990586 0x91200cc45d0032 0x4ba051c2370146 0x364514800f014a))) (q (q (w 0x23fc41b882d0b86 0x13140d986710cda 0x1fc43b486c5080e 0x1d343cf87210e02) (w 0x3e2aa85590fce 0x1d9436081b30659 0x24042bd89150fc6 0x11ec4a686910d32)) (q (w 0x1fba007c555001e 0x3c3f287f306f2 0x73c48a400f8aaa 0x15543f487eb0fda) (w 0x85c10c81c7001e 0x46c08c80a3042a 0x19c01980650032 0xc14197890d00a2))))) (q (q (q (q (w 0xa1413e80e506d2 0x2214138895f0806 0x264003801b0042 0xf7a007c3af05da) (w 0x14c3ed8019820a 0x1f443eb87d50fbe 0x3e1d7801b001e 0xc14033895d00f1)) (q (w 0x9c4295827d08b2 0x3c1c081e1110a 0xb0c06080070036 0x3dc1e283c70132) (w 0xaf41d1400f8042 0x841b1895f00a7 0xf9c3d64067800e 0x26e446e840700f3))) (q (q (w 0x11ec25686590c92 0xf9c3d540a38aa2 0x1e438e40a58e36 0x3de197814480f3) (w 0xa9432c83a31202 0x111c26d80a3095a 0x1e4052847b0aa2 0xd1453588288147)) (q (w 0xff418380a311aa 0x19c063809d0042 0x3040428099000e 0x62051c00f0036) (w 0x216c0a2401989b6 0xcbc54a85510a6e 0x257c23d852b05fa 0x8404c8007078e)))) (q (q (q (w 0xebc00c88d5010a 0x29400d80790146 0x3c04e80c1018e 0x49c06c807c801f) (w 0x19945588895106e 0x145422382c1095a 0x394295873711aa 0xffc1838a130536)) (q (w 0x23044af827107fa 0x16a424d84790912 0xea419d80a1006e 0x15441e48a9f0746) (w 0x1c00d80210ab2 0x126404e8085058a 0x23da03ec099001e 0x16a403383fd02ce))) (q (q (w 0x104401083a9006e 0x1f400d8085058a 0x19e04c800f0932 0x6c01080fb0019) (w 0x1c1e3895f0806 0x126c02680850042 0x126403e801b00ce 0x362006c099001e)) (q (w 0xf9c4228a3d111e 0x284c079873700be 0x111c26d800d060e 0x15542ac855111aa) (w 0x1e404e8085000e 0x230401083c5018e 0x19c24d804d0932 0x3c00d807d0132)))))))) (q (q (q (q (q (q (q (w 0x14ac22c83ea801b 0x9c424d804d001a 0x19c1e383c512be 0x3c24c808500fa) (w 0x264003801b0042 0x14544958088801b 0x5bc03d8051122e 0x103c09d85150186)) (q (w 0x257c4c78885091e 0x1c00d837b06fe 0x20c25080b70132 0x1512007c00d0042) (w 0x5e40b882350926 0x84250801b0a2a 0x21dc1fe83230636 0x2dc04c8007001e))) (q (q (w 0x3e00680210106 0x3a026c37f0ff5 0x2dc04c800710fa 0x6c0068083009a) (w 0x1244175400f8042 0xc4019802b130a 0xac1b283048057 0xae42508401020e)) (q (w 0x841bd895f110a 0x2dc0418099000e 0xae006800f0166 0xbfc26d80f706d1) (w 0xc8c25086e9108e 0x20dc48080830042 0xc1c25686650cb2 0x111c010855107fa)))) (q (q (q (w 0x233c00d802b08f6 0x32c00780b3015a 0xf9438e402b801a 0xebc00c40338f7a) (w 0x233c007802b0166 0x32c00d8033015a 0x221404a400f801a 0x285a00cc02114fa)) (q (w 0x20a41af83571122 0x3c1c08a150032 0x13405b8099000e 0x6c00680210106) (w 0x3600680830932 0x3e12d825706d1 0x47c0c3892b1331 0xca200cc3c9131e))) (q (q (w 0x2f41d4401b868a 0x1274006402b857a 0xe8c01c80ea8067 0xcc026c341074e) (w 0x22c00280ea80bf 0x127c00c85150276 0x2141fe800d092e 0x100402f80fb0066)) (q (w 0x1c0c3b740198042 0xf9c42286f1147a 0x31c39b80a5044a 0x19e01580ea80bf) (w 0x125c07d801900bd 0x1004006849f1182 0x22241fe895f00ce 0x6601980850042))))) (q (q (q (q (w 0x85c0a9897d033d 0x156407d873700be 0x240448a81c70042 0xf7c34e8691112a) (w 0xda403c832f121a 0x3c138827f0fea 0x214006855507ee 0xf141e383af014a)) (q (w 0xcc01083c9018e 0x19e00380ea80bf 0x1ee3b783e70e11 0x2302029c05313fd) (w 0x127c24b840300be 0x19c1e3895f001a 0x6401980850042 0x29ca00cc03311aa))) (q (q (w 0x285c00783c7078a 0x8400c838103c2 0x660198083001a 0x1c3c37882590edd) (w 0x1adc1f386b080bf 0x9fc14d844280fb 0xac0ce8329024e 0xe84332807b112a)) (q (w 0x1f439b81b30966 0x14c23d833b1426 0x125c46080a50826 0x15642a8849f01d6) (w 0x64183800d0042 0x31c0338083010a 0x11e429589388113 0x154425a84b3088a)))) (q (q (q (w 0x284c03e81b3060e 0xfec07580530676 0x19c00c8085092e 0x224010849f1182) (w 0x13a04ac00d0106 0xac05e80ff145a 0x199444a829900f6 0x1f439b81b3012a)) (q (w 0x3ac029833b1426 0x19c042801907f6 0x127c4608497014a 0x3404180890042) (w 0x257c171898e8057 0x22401583ff0702 0x19c04280190042 0x292015c083009a))) (q (q (w 0x23040d9856b092e 0xd1424f807911aa 0x284c138807d0526 0xf241e383c5018e) (w 0x20c033802b075e 0xc1c0068021010a 0x3a006c0330032 0xe6c18240198702)) (q (w 0xae20e85268043 0x15a2019c05d0175 0xda2026c0ab015e 0x16b43e040218042) (w 0x1f02029c7ed0f62 0x157c4b940679036 0x1c3c38d86e708f6 0x203cc00d0e22)))))) (q (q (q (q (q (w 0x2e41c9407b8abe 0x16c362407d801a 0x5e00b80008107 0x3c436b86670e25) (w 0x2262b18000810b 0x231204ac00d0001 0x26f41c84099838e 0xab40ad85bd08d6)) (q (w 0x34324861b0bb2 0x5e0068016813b 0x1ca051c9a70b59 0x3403d407391ce) (w 0x29649a889880f7 0x148a056c2a10f55 0x2be1af867b086e 0x1652059c38d13c1))) (q (q (w 0x39403084830132 0x2bc1c789e1015a 0x190c0fd83af093e 0x188203cc00d00f2) (w 0x1bec2d6847b014a 0x190c03c80ad0446 0x127c1c783af092e 0xf5400681fb00f6)) (q (w 0x28340a180d680f3 0x1e450a81fb13f2 0x8c3d2407980f6 0x25bc1254099801a) (w 0x157c03c83d4814b 0x1a7424a87c480f3 0x3ec29d87110d72 0x1bcc059822301ca)))) (q (q (q (w 0x13643d18045075e 0x1ec03c855f142a 0x3ec424407987aa 0x11ac202867b13c2) (w 0x18943108837126a 0x1fb4029807f055a 0x1ec41d7849700ce 0x7ec24f838f0f82)) (q (w 0x158c04a4053801a 0xf5403c8052815b 0x1c8441086c480a7 0x189407280fb106e) (w 0xcbc1aa861713c2 0x27e43808067141a 0x1f043d88045075e 0x158c3f94067801a))) (q (q (w 0x14c03c8066815f 0xe0403d405387aa 0x280c38d406780a6 0x19e03383d480f3) (w 0x1c4a035c00d00d5 0x1fca03dc7b30b4e 0x14c1c0800d0112 0x100a029c3d500ce)) (q (w 0x1f403c4067864e 0x9a44db4079801a 0x2de43482048167 0x3443e80890fb5) (w 0x30645f80008177 0x31e00680530176 0x1eba065c15b0c9d 0x158c3f540d98ac6))))) (q (q (q (q (w 0x3c62b187be81d7 0x9a426780730c31 0x8642f2407384d6 0x1e4312857f03fe) (w 0x1e613483af0c86 0x25e420280cb071d 0x32e00681fb09a2 0x3c406581c700f1)) (q (w 0x3640758073065e 0x14c1d780c70002 0x21f40604073801a 0x3402980730846) (w 0x3062b1871e80f3 0x3ca063c5630d85 0x180c07284031426 0x36407580f10182))) (q (q (w 0xebc03c80b30002 0x14c03984f50846 0x3ec0334073801a 0x1e62b187e480cf) (w 0x2ce2b1830f0d85 0x38c2cf860d05f2 0x9cc06086430e6e 0x3406c804506d2)) (q (w 0x20dc07988428197 0x30439b807d0c4a 0x2ec03380cb065e 0xe3c00088bf01e2) (w 0x7ec1d780730936 0x7fa000c00d00a6 0x16bc00040738c86 0xdfc05d400180a6)))) (q (q (q (w 0x32e45f80948177 0x2ee02980010176 0x71c457849f0c31 0x56c2bf838f03fe) (w 0x2c42d684a90c4a 0x1e943e486f50bd6 0x3ce00681fb0702 0x15fc04e89310401)) (q (w 0x2760ad86350c52 0x343d58aaf07de 0x1bec05880c881ef 0x2760068629013a) (w 0x3407b830d07d9 0xafa04ec09d0ace 0x3cc04e838f093e 0x8641b581fb075e))) (q (q (w 0x14c277835901a2 0x3400080bb0702 0x177422b82be813b 0x2744fd823514ca) (w 0x41c0835901a2 0x27602980bb09de 0x22dc0398a0900f9 0x39c03d859b10ce)) (q (w 0x1e940fd838f0e26 0x1b5c24d800d0dea 0x159c011407d89de 0x1f448480b1801a) (w 0x3410c838103f6 0x9dc02680d280fb 0x17fc2d280250122 0x5ec3fc86510ca6))))))) (q (q (q (q (q (q (w 0x15ec222887309da 0x18bc2ee85971166 0xc2409c86350c52 0x10d41198a65061a) (w 0x1b5437987b901ea 0x1ed439887a30f66 0xb2410c807d0f0a 0xebc24b83d301a2)) (q (w 0x13bc1c083590a5e 0x118400080bb00a6 0x91a000c00d013a 0xf4c2a1800f07ee) (w 0x133c132826707b2 0x6000825d04b6 0x2c012c55f015d 0x12e435a400b801a))) (q (q (w 0x1dbc3bc86ed0e12 0x136343850f03b6 0x162c06f80c500e9 0x12cc2bc8665106e) (w 0x11ec2af830f0366 0x1bcc3dd87110d72 0x1cdc02687a30f82 0x39424f83cb0d0e)) (q (w 0x35a026c00d01f6 0x14e29385b70996 0xebc04989e1009a 0x2c1c089f90002) (w 0x125c029404d87aa 0xf540058381009a 0x28c06f404d93f2 0x19dc3e74053801a)))) (q (q (q (w 0xd541ac8a0c80eb 0x159c2af87ce80fb 0x24e0de86aa8123 0x1f2435d84b90e25) (w 0x20ea04ec7b30dea 0x273431b86730712 0x19cc01b883a8147 0x34044877c815f)) (q (w 0x43c05140898002 0x224026822d015e 0x2a841b185ae8113 0x126c30c40a389de) (w 0xe3c057c49f064a 0x17443b985670046 0x13bc05187750a4e 0x34000804d0112))) (q (q (w 0x96c4d2876c809b 0x6000804d04ba 0x4506807d0685 0x1f600680dc809b) (w 0xfca044c00d01c1 0x341f740a3801a 0x31600680de8177 0x38a064c00d01b5)) (q (w 0x341f840d3801a 0x36e00682f681af 0x23ba06ec00d05f1 0x3447540df801a) (w 0x38e00689c681c3 0x21e2073c00d0ab5 0x3441e40f3801a 0x3fe006848681ef))))) (q (q (q (q (w 0x21ea080c00d13b1 0x340014105801a 0x41e00688268007 0x270a087c00d1069) (w 0x3433c4115801a 0x486006838e822f 0xe12067c00d019d 0x34011412b801a)) (q (w 0x4b600682428047 0x2102092c00d0249 0x3405a412f801a 0x4ee0068874816b) (w 0x242a09ec00d124d 0x255c026400d801a 0x4fe12e86da809b 0x1dda0a2c1d51569))) (q (q (w 0xff20a8c6f90446 0x16c0444153920a 0x57625c87ec82b3 0x5620b3c12701c1) (w 0x56c08b4171906e 0x1942fd4117855a 0x914180815282e7 0x5de295845f029a)) (q (w 0x29c428183c9142d 0x7e40bb826b063e 0x5cc25083810a4e 0xd5c4484173893a) (w 0x1e643eb8885142a 0x21f401541778702 0x29c20bcc7990fae 0x285c0bc827d0042)))) (q (q (q (w 0x5cc24e81770702 0x5ce24f80028043 0x1c943b241778366 0x91424f88611562) (w 0x14d429341798aae 0x16fc222885082f7 0x28ac0fc81790a4a 0x155c2a7806f02ee)) (q (w 0x9ec22041798236 0x92c46181ad024e 0x5e436080fb048e 0x1eb424f876500c2) (w 0x236a0bcc71d0042 0x2774123824b0306 0x5c4332418f81f6 0xe0429541959066))) (q (q (w 0x66e0ca8445032f 0x63c360817701da 0x155c2a786e102f2 0x5e601087ad0e3a) (w 0xd14116819308bd 0x149c29581530f1e 0x23840d2817a835f 0x149c1ab81af048a)) (q (w 0x65436041af8702 0x91407280fb035a 0x1c742ab854f048e 0x8429584450f5a) (w 0x4b436041b18702 0x7bc0a9818f060e 0x6bc3b280610362 0x14ac293844505fa)))))) (q (q (q (q (q (w 0x1c742ab854f0f32 0xe043f180210f5a 0x862a7809502f2 0x5ca0bcc75111b5) (w 0x843e5854f0046 0x299c00141738aae 0x1f2c2ab854f0046 0x5e4198418f8042)) (q (w 0xe0c22f8525031e 0x153c011800302e6 0x5ce2ab80210f96 0x1d44522819311b5) (w 0x1f2c2a780230006 0xbf20bcc5570042 0x23840bc82ef0942 0x153c01180030f32))) (q (q (w 0x149c2ab80210f96 0x8c001849f0a56 0x155c01087cb0a9e 0x63e0f783a482f3) (w 0x8c001817902f6 0x155c01087cb0a9e 0x7dc07e41798a4e 0xa040fa810d040e)) (q (w 0x4c40de824b0326 0xc3cc817902e6 0x843e5854f0046 0x153c04a40218aae) (w 0x29c06240218042 0x16442b8088818b 0x1b8407a86fc82e7 0x2b605687ee81eb)))) (q (q (q (w 0x1fc20bcc52b0129 0x158c2af87ef03ce 0x1f2c07287990fae 0x12643d640f581ea) (w 0x15fc069804700c2 0x39c3f880a7113a 0x8f4119877b01ee 0x70c3b288db10c2)) (q (w 0x3a436088bb01ea 0x60c38e80210dfa 0x11e072824b048e 0x201200ec29f0039) (w 0x245a073c6870366 0xe7c2d440f5817a 0x18bc2bd8140835f 0x14941b584450176))) (q (q (w 0xc3c4d640bb8a4e 0x5c430841b18aa6 0x16c15280db02e3 0x36c45c88208373) (w 0x130447f80f281b7 0x73e2af87b081e7 0x19ba067c3b9019d 0xfc12241d98462)) (q (w 0x48c11482d70502 0x1c4404d871a807f 0x1b9c38787090e26 0x48e18c80d68137) (w 0x2212051c30d0145 0x76e1fe854909f2 0x77608f84fb129d 0x6740cf870d02ad))))) (q (q (q (q (w 0x36e02d80da83bf 0x7862b083bf0229 0xfe443e83f70545 0x7962ae824a83c7) (w 0x24fc1d386330425 0x10d20f3c3c9045a 0x5260a4848b0666 0x13650b83810099)) (q (w 0x7a601888e30355 0x4d431386191349 0x5a60b4816b0d26 0x9620b5c1e5048d) (w 0x21a406941e590d2 0x82069c259014e 0xcb43f741f78a16 0x1d943f1852b0366))) (q (q (w 0xff424d84970536 0x15ec1a9827106fe 0x16a42cf84790912 0x1dec37e803701c6) (w 0xb1454f83a90746 0x1b043cc87d70bf6 0x7ee38e83c9008e 0x1fba101c55302f1)) (q (w 0x227407b85630a56 0x1c7402380211042 0x19c36083fd0536 0x1e6419d895f04e2) (w 0x2843d687d70792 0x840dc83a88043 0xc1c14d86c10406 0x257c13883fd00ce)))) (q (q (q (w 0x11c3d687990fae 0x8619d871d0792 0x28b4251814b0355 0xc401b81fb0a56) (w 0x2fc120823511b6 0x152c49b85a30752 0xffc50e82d914a2 0xf244d4826f07fa)) (q (w 0xdc1c080ac806f 0xf2401083a2806f 0x7ec1634047806e 0x257c1ff80fb0072) (w 0xf243cc87d7006e 0x841d34047808e 0x861e48037008e 0x26c4516814d0669))) (q (q (w 0x11e02c812a806f 0xeb2033c05901c1 0x202056c3a91232 0xaa05fc14f04da) (w 0x1f041d483ad06c6 0x1c0422c80e5024a 0x1b141878349019a 0x4343908063006a)) (q (w 0x8240eb87a100a2 0x12843d8849b0fda 0x75c1a4814d0356 0x23d43558131046e) (w 0x24129886c829f 0xd8c03188d30e5e 0xdac066838101fa 0x6e61a4849b088a))))))))) (q (q (q (q (q (q (q (q (w 0x32447288c901ad 0x1a7434d883710ba 0xff400a88d30a76 0x18c250855f0a66) (w 0xd41d5821900a2 0x37c0fb87c6806b 0x54038823d0046 0x1b41808a168193)) (q (w 0x244064406d81f6 0x394028806d03f7 0x1b401a814e80db 0x81c1048267021a) (w 0x914015882905de 0x53422c80e5148a 0x75c08c8a2d014a 0x149c26c852b03a6))) (q (q (w 0x1a401882148057 0xb5c115817d0b72 0xac01ac6ab091a 0xd2015c8f503a6) (w 0x214a01ac8f503a6 0x245a036c45706ca 0x16e440780690062 0xe040fd4031948a)) (q (w 0x5ac45280e5048a 0x1b447a80510062 0x75c0f9802b006a 0x53c25081b88063) (w 0xa0452282070412 0x4640368031037a 0x74c0eb802b006a 0x7dc06f402b83e6)))) (q (q (q (w 0x9ac14e85f48063 0x74c0eb834908be 0x64058886c806b 0x1a608688d70033) (w 0x1b610381a30489 0x1b40d582d70125 0x18140f981d300d2 0x237c3e340698056)) (q (w 0x24e0a680ee80db 0x1c6c38781410e41 0x53e0488022821b 0x10647180410355) (w 0x1b9436289a10f61 0x68e1e881d882fb 0x1020a7c917029d 0x23d400381f303a6))) (q (q (w 0x1c20dcc02b00d2 0xc2a986070caa 0xc3c09286ea83b3 0x16e407286b300b6) (w 0x23d41168a45048e 0x4963b187070eae 0x76603881d91429 0x49401b80f50eb1)) (q (w 0x23d40e981d70826 0x6e403481d9148a 0x24c2954037892e 0x3f401c83810b52) (w 0x128c522816d122e 0x291412385b9006e 0x75c0dc81d9045a 0x16a201bc8f500d2))))) (q (q (q (q (w 0x148442984a302da 0xf3416d82e701a2 0x214c251403984de 0x15242a585210912) (w 0x1c4ca83650072 0x14ac47a85d68073 0x24c28f84928127 0x23d401b818b0072)) (q (w 0x24e0eb81f300d2 0x1e3424489770d55 0x14ac003854b0126 0x74c01c852709f2) (w 0x1a447a80370316 0x6ba049c1d703e6 0x15dc29540d182da 0x1f2402987b281eb))) (q (q (w 0x1c4a029c4ed0e26 0x1a1c029806109da 0x14c05887a480a7 0x3d43558189035a) (w 0x85405080bd005a 0xebc2958445056a 0xe4293853f01a2 0x62c04981f311ea)) (q (w 0x75c03481d3006e 0x8342bb804e805b 0x75c01c852b005a 0x62c47a806903e6) (w 0xd8c354402d806e 0x534122403987aa 0xb40e983490127 0x298402940b183ae)))) (q (q (q (w 0x14c048809880a7 0x85405080bd0cbe 0x1aac1a48163088a 0x1a40e981d70162) (w 0xb415a803711ea 0x2660fb810080a7 0x14c24b80930069 0x74c0eb802d0692)) (q (w 0x6e00d8a16805b 0x240c47a82450b72 0xe04293860704de 0xb8c50b4053805a) (w 0x14c2a5816d12ce 0x287a049c069005a 0x2f452a83810c3e 0x152c27c8093042a))) (q (q (w 0x1a400381d70a92 0x24e029802d11ea 0x14fc22a80d10945 0x21f41c385270a56) (w 0x75c01680530126 0x62c47a8069000e 0x13c01c402d806e 0xb9c2d484a308ae)) (q (w 0x14944ca838105b6 0x23d400383610a4e 0x18422b80c88073 0x543d280e50d56) (w 0x2440a7816b130a 0x82410388f50692 0x74c01b818b005a 0x13e016822d03ae)))))) (q (q (q (q (q (w 0x9bc0b580fb0035 0xe41c085270c0e 0x62c01682070412 0x13c0eb8069006e) (w 0x5aa00dc02d045a 0xad41038209122e 0xbbc448402d81ca 0xde50a838102a6)) (q (w 0x239412a80270159 0x1a1c3e381f70202 0x5404880710046 0x8ac55a80d5006e) (w 0x6c28782070412 0x23d40158041005a 0x75c0f98069000e 0x127401a401583a6))) (q (q (w 0xd2400a8245029a 0x560e9801b03ae 0x76c43e83c914e1 0x29142dc840b0702) (w 0x1c0eb8015045a 0x5647a801b00d2 0x6e38980990f8d 0xd9401e82e50609)) (q (w 0x9e00389950572 0xae01f81310af9 0x1dfc38080c50e41 0x51c0fe8964805b) (w 0x1fdc0428066806f 0x71c03940398d76 0xf62cd81f510ce 0x250201fc73701c1)))) (q (q (q (w 0x8b40b5404181f6 0x27c1a8404f848e 0x8f43ab813105ae 0xe040bc40538026) (w 0x1c43c3814b012a 0x19e009823d0aa6 0x23cc108822b0942 0x14e0f980530c26)) (q (w 0x8a4115822d00cd 0xd1c017885e80cf 0x14b43a780f910c2 0x4d4098833702d2) (w 0x82c115822900ce 0x7cc0938219045a 0x1d54128402f80a6 0x14c01782450342))) (q (q (w 0x4e009823d03e6 0xbe2a980150129 0x4e017801303e9 0x4c46580451275) (w 0x144069870e8027 0x4c0e381f30356 0x12c05a870e805f 0x136429c869d106e)) (q (w 0x186401781f5151a 0x8640bf849b115a 0xd9c3d886f101ca 0x1d44125849f048a) (w 0x1dbc04a811f0376 0x2a340c78350805f 0x14601780950262 0x149414e849f08bd))))) (q (q (q (q (w 0x6f4471817b03da 0x2540fa878311ea 0x1864192823680a7 0x9144618ab10936) (w 0xbc0288053093e 0x6a017c4a1012a 0x1dcc37a80a7094a 0x1bc07d84f7046e)) (q (w 0x14612580e50232 0xe0400180390e25 0x283c0a5817900a2 0x127450c843b13be) (w 0x49c0018023012a 0x384389403983e6 0x60c2c240518fee 0x512029c9dd0496))) (q (q (w 0x91c1258ab10306 0x19e0fa850f13ba 0x1dcc10c85bd011d 0x12740a2801a80d3) (w 0x1a412281c30382 0x29c071859b10ce 0x3ec27b87730dea 0x143c037806701ca)) (q (w 0x2540fa81c70046 0x23e27780868037 0x199434e890f1375 0x1f3c03a82230332) (w 0x1dcc3e4815b0dea 0x24e12281ad0046 0x1a8411183f70565 0x26611389fd0dce)))) (q (q (q (w 0x5ca056c1e501c5 0x2b435786fb02b6 0x251a04cc0e50132 0x37c070859f0852) (w 0x1c2423d80590112 0x2643bb87790d6a 0x5cc390409981ca 0x2852058c07f0d8a)) (q (w 0x25424e80990286 0x24c04cc0b1038e 0x28ac4b28499011e 0x2540fa8245035a) (w 0x39400180390036 0x1c3405b807c811f 0x2642428157097e 0x186419280e5038e))) (q (q (w 0x1f624c8095093a 0x1f240ad81730e25 0x1f43b986bb0fee 0x3940478ab10932) (w 0xe400d81f50046 0x1d4347407d8006 0x71c01180690f9e 0xe0424c821903ea)) (q (w 0x53429285dd09b2 0x92c53c80a51562 0xe400d807d048e 0x2ad200dc003012a) (w 0x51c53c40398306 0x7ac01c40698496 0x143c123824b13ba 0x7f402f87b08073))))))) (q (q (q (q (q (q (w 0x6740938965092e 0x56c43388830f56 0x314095859b0b3e 0x1bc438788450e6e) (w 0x28f43b7809501ca 0x4c01780030036 0x1d61c080a480bf 0x6c3d2805f14f2)) (q (w 0x4c01780030046 0x31202fc1c7012a 0x1c3c4228737043e 0x91407282190de2) (w 0x1f63b780130496 0x71c03e8a2b00bd 0x4c01780030036 0xfe01f870e80bf))) (q (q (w 0x7d4093806901ca 0xc00d8a3d00be 0x285202fc013005e 0x60c1a8807d83de) (w 0x3ec123824b13ba 0x8c00d87a500be 0x4c04a802f0006 0x19d402982468037)) (q (w 0x157c3d287b101f6 0x4a2017c8f50ace 0x10407d824b093a 0x7c41ae80968083) (w 0x14e27d823313da 0x17e0e181c10b09 0x152013c065004d 0x1a8406180270032)))) (q (q (q (w 0x14ac1b088f506c6 0xc0b78a1b094a 0x161409881330296 0x14c02f8245046a) (w 0xbc02080910932 0x6c00988f503ea 0x9e2b181a88033 0x3ec4ee867500ae)) (q (w 0x772017c8bf004a 0x27b414e845f092e 0x3ec04881eb14de 0x6c01780190072) (w 0x8d40e082448083 0x23d402086aa80a7 0xe407d809100a6 0x10600d802f0032))) (q (q (w 0x7fc2ef889d0275 0x1bd427b86d7014e 0x91410c85670ee6 0xe407d80410386) (w 0x1bc0178019038e 0x28f401f40198036 0x234034403981ca 0xfe00c81310296)) (q (w 0x1062ee845705b9 0x1c3c422821f01c5 0x864020876f0de2 0x534125824501ca) (w 0x7d44b281c70bba 0x2c201fc11b007e 0x1c3a020c0e50abe 0x1dbc37887b1015a))))) (q (q (q (q (w 0x6b400180410932 0x39411b82450502 0x71c08d81190026 0xfc00d864b03ea) (w 0x46c01f88710032 0x22142e88400807f 0x11d44b2404190ee 0x51c020826f0932)) (q (w 0x22fc3ce811b0496 0x39a020c11d004a 0x11a02bc003123a 0x1284001891d0366) (w 0x1bfc38f80a70932 0x1df4361804101ca 0x4c01f80d90ac6 0x1bfa01fc0190036))) (q (q (w 0x1b8c44e80ed018a 0x1b0c02b80590b8e 0x126400185630efa 0x4c06c80c10942) (w 0x2b2020c0190036 0xdd2023c1f5038e 0x17e28a849d0f2e 0x279c3d5849706e9)) (q (w 0x91409580ef02b6 0x8d438788450e6e 0x17c3b78351147a 0xc53c851501ca) (w 0x10401f80190026 0xd4427d89fa80bf 0x126c25080658ea2 0x106020803f00be)))) (q (q (q (w 0x26440fa829d1295 0x1fa02fc1d50c7e 0x29c02c812b0932 0x6cc07287010e42) (w 0x1b14250800314f2 0x157c02081cf0efe 0x4c00d8019007e 0x6e24b81288033)) (q (w 0xfe54081d304c2 0x159c04a828100c9 0x8b424d84a10f4a 0x1b407940418032) (w 0x7dc3e581c709b2 0x10c09487c7010e 0x9143d2849d0932 0xc00c822d0046))) (q (q (w 0x4a202cc0130082 0x9143d2849d002a 0x22fc2b38019045a 0xd2020c04100b2) (w 0x91421d8043114a 0x14b411d8178806b 0x190400a81f50296 0x98430c80350456)) (q (w 0x8c24c8017093a 0x8c3d280910006 0x10404880130006 0xac0fa40598032) (w 0x164015c2d7002a 0x64020801711ea 0xae47a802a802f 0xac04a84a101b1)))))) (q (q (q (q (q (w 0x12642c140418032 0x145424e8a450086 0x364012802f045a 0x10e0208019012a) (w 0x10a02cc01503e9 0x14b2032c019002a 0x12741308923045a 0x19445580390932)) (q (w 0x3ec00980410006 0x1640938017009e 0x227a009c0190086 0x4c0eb88ab0702) (w 0x6400b804300b2 0x5e21081808027 0x48a006c23d0019 0x11406240198ace))) (q (q (w 0x1062b380a28073 0x19a007c00f0211 0x8f40974043809e 0x19e022811680cb) (w 0x34a036c103047d 0x1141a5407f808a 0x236187812c810f 0x232047c5670279)) (q (w 0x184001408d80ba 0x25e20b84308127 0x32c04a83c90049 0xb6072802c8133) (w 0x68c309863313fd 0xbb4013801702ca 0x24fc06580950026 0x5e005809914a2)))) (q (q (q (w 0x28e444810b11e5 0x2f40518113002d 0x32c005888903ce 0x25c08840178132) (w 0x73413b8573063a 0x18340ff80dd0396 0x40c0aa886712aa 0x1942cd859d0b3e)) (q (w 0x340ab84bf049e 0xc1c00f844100c2 0xff408981270006 0xd8c10c8ab10326) (w 0x140403c85490042 0x2542a9854f0116 0x4e408d80e51112 0x26400b86a106a6))) (q (q (w 0x3ec00982ed0016 0x26435083410196 0x29c3be4021802e 0x2872032c5630dfe) (w 0x15c3a8849306c6 0x32c04a85530ac6 0x27cc2a540578016 0x1a84010856300ae)) (q (w 0x31c410859f1106 0x194009855301ca 0x5c0058099012a 0x140202bc0cb01f6) (w 0x26641a0849b0a2a 0xbb41a9800b13e6 0x15c2b180cb0026 0x26404a80210d42))))) (q (q (q (q (w 0x5e06580fb002e 0x1514034863303e9 0x9c171888d019a 0x262c01783290a66) (w 0x18f443f83ff0cea 0x222404a801305da 0x8604c80cb0016 0x25401080170181)) (q (w 0x860608094802f 0x38202bc16703e9 0x4c4032c0030366 0x1cc0e381f5024e) (w 0x86411689f30efa 0x219c07d86c30016 0x32c37f86470b36 0x842a980170f7e))) (q (q (w 0x12c2039c56301ca 0x152c03c842b08f2 0xc0f18497033a 0x9cc2a981bd029a) (w 0x52400d4079835a 0x3ec28a81c51362 0x1e424d800b0196 0x9140d680770022)) (q (w 0x161c2bd879d0fb6 0x2cc323859f1106 0x39439d82a50362 0x154c25c80eb0152) (w 0x1b0c00b87bf0026 0x158c37f802101f6 0x254039800b0196 0x16c06380948023)))) (q (q (q (w 0x4c07d80210022 0x225c01340118196 0x17433a8003019a 0x154c01780c7004a) (w 0x6e04a80110026 0x44123822d0015 0x862b186fe8017 0x191a02ec5630ef9)) (q (w 0x154c06080e9007a 0x8640348021018e 0x6c017805d048e 0x3c40058011019a) (w 0x9a005c095002e 0x9433a800b1306 0x162005c011012a 0x7f40ce8375024e))) (q (q (w 0x1d441228003035a 0x47c2a9800b046a 0xdc00540118232 0x6940e240178236) (w 0x2c02c8a45028e 0x860c886408037 0x674012c1310005 0x9e2a981270b0a)) (q (w 0x2a017c5cb0015 0xbc00b40378b26 0x17633a8037007b 0xac03240698496) (w 0x2c02c81270aa6 0x58c309872080cb 0x3c002806503e6 0x149c29581f90296)))))))) (q (q (q (q (q (w 0x1bc07e83810056 0x3942af850f056e 0x22aa002c00b00b2 0x3ec362801b002a) (w 0xfc320400f8016 0x291402981c3037e 0x1400780910d76 0xc72002c55f0ace)) (q (w 0x7c219843104ee 0x12ac0ba81cb039a 0x49c01387cb00aa 0xbc0fa87c7094a) (w 0x80432081c70272 0x2a0410c823503fe 0x143c15b8013048a 0x1e2c048854f0016))) (q (q (w 0x82007c5670ee6 0x3f200bc00b002e 0x1f2414c875b037e 0x6b43b98017092e) (w 0x125c14c87c8802f 0x5c3a880110006 0x2554441800f035a 0x166c2ce859f10ce)) (q (w 0x1dcc3898039014e 0x3942b385530122 0x10f41ba400f800a 0x5344b280370ea2) (w 0xe0429589ed0b5e 0x5e00280118016 0x13bc50a401b801e 0x7e0058a8112ca)))) (q (q (q (w 0x7c010c14b032d 0x2a04013c235006e 0x2c002801b048a 0x11dc0ae401b801e) (w 0x1e3c3fa84c70f82 0x7bc11b817f030e 0x6740d2800280cb 0x49c0328245035a)) (q (w 0xda41a9814303ea 0x188c44182a504e6 0xc3c2cf852702fa 0x1dfc0168381014e) (w 0x3ec00d87210d8a 0xbb40728005001e 0x157c2a9800b0026 0x1f3c03e8870800b))) (q (q (w 0x1740058247009e 0x13c007c24b1306 0x157c2b3800b000a 0x157c2b3800e800b) (w 0x14c34f8002801f 0x9200dc0130ea2 0xbb407d801f0e6e 0x64a012c03d0026)) (q (w 0x1c4c030875b015e 0x154c0058013004a 0x26c0df8092804b 0x1e2c24b884f013a) (w 0x143c15b801305da 0x8cc54084fb01ca 0x27b4537829d0322 0x154c00d8025006e))))) (q (w 0xdc54080110016 0x962a9801b004a 0x1f3c07d80830e41 0x4c0078025005b) (w 0x7c55f0ace 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,133605495619790),(1,11677450286),(2,8657281038),(4,15704604778),(5,248),(6,1288072927291637791),(7,12483305487),(8,139103321931953),(9,78),(10,16711639219),(11,9335065908530776121358),(12,1585320401322639377),(13,139099831255055),(14,14563999881),(15,1139534413266550950),(16,136904298537127),(17,8590729263),(19,76473745582587835147780272),(21,16711639215),(22,9297884160865784684559),(23,139103724585129),(24,73144734917072783342297102),(25,4612167947022185652241),(26,9298280535913284460718),(27,12081004712),(28,10551803340134145040398),(29,133605361016971),(30,139100704612521),(31,139100771754158),(32,1585320401054588960),(33,136900339040401),(34,516155),(35,6124882014862733205533),(37,133605831172274),(38,616563661211475939968058720450),(39,16711639200),(40,554649731186098264157559455758),(41,16979959953),(42,1589386),(43,6567257088863385149454),(44,16711639206),(47,136905506996405),(51,264946674421302480245042307086),(52,139100704571552),(53,129205099561057),(54,262473513392659557448776220682),(56,138553498910766),(58,136904298537120),(61,708169410360348741612343779360),(62,136904298700981),(63,4611951758295274070030),(66,15033565217),(67,2596403472421483850137105659584529),(68,1288063580436160526),(70,38689463614349661666926609),(71,4353868498943122849824),(72,16913268865),(79,102816485335207),(86,4611951758295341195293),(93,5050924144738675596762069938593824),(95,70428415287551958946267276),(103,8458366497383761163933457907425306),(107,12987084341976316379168),(109,198094285300995596590237564945),(119,1067450430144184464),(123,235304079245374),(127,233105055989822),(128,4722897941712683130906),(130,37782916796570231252451357),(131,38689980096167076780556320),(134,111230473617514603169456158),(135,4612217502014269685822),(138,38689980096169275803811872),(144,12483674158),(155,126455515512999),(159,16376553667),(160,13577366647034503503951),(168,1035930177266040893),(172,10551893428619433992209),(175,10994736874783114616842),(184,12359674347842970050577),(187,126997754159121),(188,15571026048),(189,136903694655654),(198,316944085080125632094576885774),(199,134702322540711),(200,1139547610358915240),(201,133053390643369),(202,316944085043232143946151092241),(205,5050877103015485449167917199646737),(232,4427745561524495081490),(239,747786512751654489700100784142),(240,37783285731451705644810269),(244,4624869764776090189466739454206091),(251,16241320039),(252,134702322532496),(254,1139547611231731889),(255,1414163272303001626),(256,1414163272302936090),(284,133606300934298),(295,23878757080335574443966478),(330,133606300934345),(344,626472924476854024459007885506),(347,1876088),(349,1026923531391565992),(363,12550791341),(392,1135035211685724329),(400,91276814245717717129936913),(402,139104933011682),(422,15385688009759605489756),(435,9298280542513172791476),(442,8929260061856380600488),(472,9298212975316300472413),(478,1121530463070658728),(496,37782510941179011878092831),(506,8670987649669068832938),(527,12322906976431257542726),(544,2914801762269296590879),(550,878300895263449260),(559,128108541313192),(582,12550799533),(586,119850727104539),(594,1139547611231731879),(628,13356005718149585920047),(635,88517128732688),(650,139100369043600),(662,9298280542513172742311),(665,117112015798416),(672,88516122501150),(690,316948316283600786352102391825),(695,14647012050793696149510),(701,3481969),(727,139104933011672),(734,11585037196439035723823),(750,139104933011688),(757,8265123242997524987979),(766,1130524),(771,1135041810500378803),(777,139100771729578),(780,15705358563),(782,139104597016685),(785,198094285153421644000561152017),(811,94905289007684416478355482),(821,1135033562418233511),(826,16980025504),(827,1053965466496508000),(915,12483379258),(923,113259361722383),(925,23879015334752606377689105),(933,10589007627788848169020),(936,16979976365),(1018,133605361385670),(1019,1008901983707070513),(1024,1026942225639678146),(1028,3383583),(1040,86441110967250403264249873),(1044,76171514204267913521299656),(1047,133605428519114),(1048,1026940026280878283),(1049,13577380156182440050705),(1051,3547423),(1055,15033827472),(1063,76473561128674390548431036),(1074,1504255607157899278),(1075,3416379),(1077,16912564348),(1078,15033516128),(1080,138550948823200),(1089,3481903),(1097,96215656931358),(1101,3416445),(1102,3514655),(1109,12550815917),(1113,3383631),(1121,12685058214),(1123,65893910491366067390218379),(1124,113259362132049),(1125,12483674175),(1128,1008919575893114961),(1137,8412589094907325849775),(1142,126456320278555),(1149,846779546229678255),(1172,1135026959375114270),(1182,3416427),(1189,128108541313191),(1190,1711436585058926652),(1202,133053390684326),(1217,1417376),(1226,1121521666105114818),(1227,1094503914617913483),(1233,120410617782426),(1240,1026919682966642856),(1245,13577925168710481346668),(1263,126455716888743),(1267,1139547611231781052),(1270,139104932790453),(1276,138553297944777),(1278,128651249950750),(1285,16710967385),(1291,136904298954960),(1293,136905574105255),(1303,4612208495364770857040),(1305,1139547611231781084),(1308,134705611301043),(1314,16980074672),(1335,139104932921525),(1344,16980025520),(1350,136905573654695),(1356,1139513522142937256),(1362,136904701575335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1313185 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xaec54c88fb007d 0x2914116801b028e 0x3c02c804f005a 0x4c2b3855f000a) (w 0x154c005850f056e 0x18641928192800b 0x1d4424d849f006e 0xac4000400f8016)) (q (w 0x128c192846d1466 0x25942d785dd053a 0x143c15b801305da 0x2a012c02f0016) (w 0x157c380402d8702 0x13c4c1806900bb 0x1452032c0050016 0x1ce00584fb151a))) (q (q (w 0x1cc0058021006d 0x3ec2af80050e02 0x5c122407380ca 0x1c0402d8073046a) (w 0x4c07d86e70d5e 0x1bd42af8065000a 0x279a00bc0050ace 0x14c4b2824501de)) (q (w 0x47c08c82350ea2 0x92032c00b00b2 0x259401b84ef027e 0x96005805900ca) (w 0x27b41b5808f0de9 0x154c2a78013004a 0x19403480e5000a 0x2c00b80590122)))) (q (q (q (w 0x46c24f819080cb 0x194034c00f0016 0x2c00b80590122 0x164008801e80cb) (w 0x174032800b002e 0x1f401b4005800a 0x2c123824b0306 0xc4200bc00b00ea)) (q (w 0xa6c414845f00be 0x14ac00982ed0a66 0xebc3a5401f8016 0x1c6450b81511042) (w 0x1763f386bd11da 0x1b42dd81c90add 0x7fc081802902be 0x11ec12282190402))) (q (q (w 0x6b40db81b50832 0x219c2bd8833095a 0x188c2cd859f04ee 0xc3c410873b049e) (w 0xa6009808d00b6 0x28424a82390061 0x450b406581ca 0x188c0fb82730fea)) (q (w 0xc3c02d80650aca 0x14ac072801305da 0xa540fb40018016 0x285c080894b13f2) (w 0x1abc36280a7008e 0x7c02e852b0002 0x3ec016852709b2 0x2c002801701ca))))) (q (q (q (q (w 0x224c51740018026 0x23450b8003075e 0x427b85410e42 0x174295844507d2) (w 0xb429384d9003e 0x1400b80e501f6 0xc2000c0130016 0x285c02689f9052a)) (q (w 0xadc1c08179003e 0x394002800b0a1e 0x4c176801701f6 0x1ad43bb870900b6) (w 0x3ec00980010eda 0x126c3bc4001802e 0x285c1d78a2f08f6 0x14ac00f84d9088a))) (q (q (w 0x1ad418783810a4e 0x402288cb0efe 0x4c00b80fb0016 0x14e424b89fc8003) (w 0x56437387210446 0x199432d88371136 0x5dc26c84451066 0x4c1c085270a56)) (q (w 0x5c07280050016 0x140cd40038002 0x4005817701ca 0xc00980170e12) (w 0x7e24f88ca8007 0x167c441849703bd 0x4d409087370072 0x1b1427b8047024e)))) (q (q (q (w 0x7c00186af0d6a 0xfa400982ed0002 0x600b80fb01ca 0x7e430388ab006d) (w 0x4cc292852b06b6 0xe0058059026a 0x12341228229006d 0x3ec21e8002803f)) (q (w 0x2c0008059002e 0x2c01580348007 0x7a001c0030002 0x16400182410042) (w 0x600580170002 0x9145408a45004d 0xdd2001c00b0002 0xf40c880370ea2))) (q (q (w 0x277a00bc00b03fa 0x51c27d80370ea2 0xc00b80591436 0x2a92001c00b0002) (w 0x3ec077854b07ee 0x13c1168147026a 0xc000800b00b2 0x8400880008043)) (q (w 0x8d401780368023 0x441228a81148a 0xc82000c0010006 0xe2001c6bb0fee) (w 0xc03784f700c2 0x3fc07b8883113a 0x1dcc3e3804503ee 0x8c09384a50dea)))))) (q (q (q (q (q (w 0x3940028121004a 0xdc01780010496 0x29145408245046a 0x291400780130016) (w 0x18744dd40039502 0x213c03d859f0af6 0x19d4119845501ca 0x143c15b84fb14de)) (q (w 0x4c00180170016 0x48401187730f16 0x3e000800500d2 0x14ac2a583cd1329) (w 0x19c0c687b3088a 0x1f2409388d10036 0x9411a8053030a 0x1140078037092e))) (q (q (w 0x484011878b0ee6 0xbb401e801700d2 0x2c28782b70026 0xc0d68001000a) (w 0x26c400a8612801f 0x143c15b81a5007e 0x2c0018059028e 0x8c4364003801e)) (q (w 0x14000800300e2 0x18403f86f4801f 0x1640e387730e26 0x1f3c005801303ea) (w 0x400280710046 0xef40bd40118006 0xc1b3819303da 0x1640fa800f093e)))) (q (q (q (w 0x6ec22640178016 0x39408285fc8037 0xc3423d801b0496 0x21b443587270012) (w 0x5c02f849b00aa 0xc005801300b2 0x5e0078001093e 0xc3400dc47b0209)) (q (w 0x21ac00487270bfa 0xb5c43880e510da 0x2c009805f006e 0x127c00b81310006) (w 0x286a004c00f0002 0x127c004852d031e 0x2c0018017001e 0xfd2004c00f0936))) (q (q (w 0x15c01d89951472 0x149429582c5105e 0x65404384450f66 0xadc24d80710fee) (w 0xc002800b0a1e 0x16c3e38009000e 0x11400980010d76 0x5e0028030801f)) (q (w 0x28405c82390f65 0xc3e784450052 0x860008005008a 0x1ecc2f580b901b5) (w 0x7a2012c04505da 0xec02589a303e6 0x14ac4ca80250682 0x1f24019875b0042))))) (q (q (q (q (w 0x5c02f800f0c32 0x2344389805b008a 0x1f3c35d87730f8e 0x4005850f056e) (w 0xbb400480070006 0x238c41f400f8026 0x143c15b805f0096 0x2400380010016)) (q (w 0x6c37c40218c32 0x232401080170fce 0x3c011807105da 0x1140008003000a) (w 0x5a00dc01300b6 0x1c400d87e10042 0xc002800f0046 0x4c02d80450002))) (q (q (w 0x3c01180710936 0x5e0008003000a 0x1f0200dc1710025 0x14ac15684450282) (w 0x10400c836b0762 0x167c404857b0c52 0x1ac00d88650112 0x14007800b002e)) (q (w 0x4c02d80450006 0x660358020802f 0x2c0878a0b020d 0x6c01081f68037) (w 0x4c17688c90d7e 0x14007802300e2 0x1af400186c50002 0x3c01180710936)))) (q (q (q (w 0x6e0008003000a 0x1b1400d83e10d71 0x4c17688c9002e 0x5e0228003001e) (w 0x43438d8427083d 0x18bc459857b00d6 0x1c4406b81150c52 0x1400982ed1252)) (q (w 0x640fb401b8006 0xc002802300e2 0x1b9a00cc7190002 0x1c8400d801903c2) (w 0xc02280170e32 0x4c176800f1192 0x661df86ec802f 0x35c05d834d0c55))) (q (q (w 0x126c3bc847b0032 0x232403880170efe 0x4c176800f0046 0xc00080050016) (w 0x8c39b8050801f 0x1400982ed00e2 0x16409380030002 0xda00bc00b001e)) (q (w 0x5c16b8131013e 0x3e005800f00b2 0x2f42cd80cf0f65 0x128c4cb800d0142) (w 0x13dc37a852d002a 0x8c08d82190f9e 0xbb40388137006a 0x2400180050026))))))) (q (q (q (q (w 0x13c000805900de 0x7a006c00f0016 0x1640068131037e 0x231a006c00f0016) (w 0x2044008831105e 0x12405f852b003a 0xd9c01b84f1034e 0xadc50d813103de)) (q (w 0x3400380030a1e 0x6fc122800900c6 0x8da003c00f0016 0x1c46181ab02c2) (w 0xc0df8063048a 0x1e006800f0012 0x71c27b80ad0de9 0x1bc00581f50086))) (q (q (w 0x8c3e7866b0ee6 0x3c006800700e2 0x1e0018001000a 0x212004c1a513bd) (w 0x39412580090086 0x1e000800b000e 0x26003849f0021 0x742006c497000d)) (q (w 0x14e405583c10976 0x195c2de84e9129a 0x88c433893d1136 0x67c0308712801f) (w 0x1f240ad800f0b82 0x11437a800d0cee 0x49c005850f0ee6 0x1c401187cf0026)))) (q (q (w 0x140038009026a 0x4a006c0030002 0x13c07281270882 0x4001813500e2) (w 0x24099801f035a 0x1c4c006800b000e 0x2409a80710046 0x140008003000e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h56 h61 h75 h78 h91 h92 h96 h107 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s1313185 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1471 u61 61),(R (R Z2485 u111 111) u128 128),Z3663⟩,⟨Z402,(R u107 Z1789 107),(R u56 Z2767 56),Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),(R u119 Z1994 119),Z3015,(R Z3960 u78 78)⟩,⟨(R u82 Z1109 82),(R u107 Z2255 107),Z3341,Z4079⟩⟩,⟨⟨(R u1 Z201 1),Z1509,(R u98 (R u82 Z2586 82) 98),Z3738⟩,⟨Z618,(R u98 Z1841 98),(R u127 (R u119 Z2852 119) 127),Z3881⟩,⟨(R u82 Z912 82),Z2044,Z3111,(R Z3980 u79 79)⟩,⟨Z1156,Z2320,Z3465,Z4102⟩⟩,⟨⟨Z261,(R u96 Z1646 96),(R u119 Z2633 119),Z3789⟩,⟨(R (R (R Z666 u73 73) u78 78) u79 79),Z1892,(R Z2934 u61 61),Z3915⟩,⟨(R u18 Z983 18),(R u107 Z2102 107),Z3221,Z4007⟩,⟨(R u96 Z1222 96),Z2348,Z3538,Z4132⟩⟩,⟨⟨Z320,(R u34 (R Z1729 u2 2) 34),Z2700,Z3830⟩,⟨(R Z749 u11 11),(R u98 Z1942 98),Z2971,(R Z3937 u76 76)⟩,⟨Z1052,(R u107 Z2198 107),(R u63 Z3267 63),Z4028⟩,⟨(R u18 Z1297 18),(R u63 Z2392 63),Z3596,Z4153⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z1479,Z2511,Z3682⟩,⟨(R Z429 u11 11),(R u34 Z1801 34),Z2787,Z3863⟩,⟨(R u82 (R u65 Z859 65) 82),(R u56 Z2017 56),(R u63 Z3023 63),(R Z3965 u79 79)⟩,⟨Z1126,(R Z2275 u76 76),Z3397,Z4085⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1527 96),Z2603,Z3758⟩,⟨Z622,Z1855,(R u56 Z2875 56),Z3885⟩,⟨Z924,(R Z2060 u120 120),(R (R Z3121 u92 92) u123 123),Z3990⟩,⟨(R u119 Z1174 119),(R (R Z2326 u111 111) u125 125),Z3491,Z4108⟩⟩,⟨⟨Z276,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u56 Z2653 56),Z3801⟩,⟨Z687,Z1905,Z2947,(R (R Z3919 u76 76) u79 79)⟩,⟨(R u82 Z999 82),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128),Z4013⟩,⟨Z1241,Z2358,Z3543,Z4136⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3835⟩,⟨Z779,(R u98 Z1949 98),Z2989,(R Z3942 u78 78)⟩,⟨Z1063,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3317,Z4033⟩,⟨Z1311,Z2435,Z3620,Z4159⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1495 u95 95) u125 125),Z2538,Z3688⟩,⟨Z471,Z1824,(R Z2801 u120 120),Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u56 Z2025 56),Z3079,(R Z3971 u79 79)⟩,⟨Z1134,(R Z2297 u61 61),Z3436,Z4092⟩⟩,⟨⟨(R u65 Z231 65),Z1535,(R Z2616 u55 55),Z3762⟩,⟨Z628,Z1868,(R u56 (R Z2882 u55 55) 56),(R Z3897 u79 79)⟩,⟨(R u91 Z948 91),Z2070,Z3194,Z3997⟩,⟨(R u56 Z1189 56),Z2332,Z3498,Z4113⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1666 1) 34),(R u56 Z2665 56),Z3810⟩,⟨Z693,(R u34 Z1912 34),(R (R Z2960 u123 123) u125 125),(R Z3927 u76 76)⟩,⟨(R Z1021 u92 92),Z2140,(R u63 Z3235 63),Z4018⟩,⟨(R Z1259 u27 27),Z2369,Z3551,Z4142⟩⟩,⟨⟨Z359,(R u98 (R Z1745 u66 66) 98),(R u119 Z2730 119),Z3841⟩,⟨Z786,Z1962,Z2994,(R Z3949 u78 78)⟩,⟨Z1072,Z2239,Z3323,Z4055⟩,⟨(R Z1337 u92 92),Z2459,Z3639,Z4166⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z1500,(R u34 (R u18 Z2560 18) 34),Z3708⟩,⟨Z585,(R u98 Z1836 98),(R u127 (R u119 Z2846 119) 127),Z3877⟩,⟨(R u82 Z906 82),(R u56 Z2031 56),Z3092,(R Z3975 u79 79)⟩,⟨(R Z1151 u55 55),(R Z2302 u61 61),Z3460,Z4098⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1568 63),Z2623,Z3774⟩,⟨Z634,Z1882,Z2914,Z3908⟩,⟨Z970,(R Z2088 u43 43),(R Z3199 u61 61),Z4003⟩,⟨(R Z1203 u32 32),Z2339,Z3517,Z4127⟩⟩,⟨⟨Z308,(R u98 (R u65 Z1692 65) 98),Z2693,Z3826⟩,⟨(R Z745 u11 11),(R u98 Z1932 98),Z2965,(R Z3932 u76 76)⟩,⟨Z1032,(R u98 Z2154 98),(R u63 Z3246 63),Z4024⟩,⟨(R Z1286 u73 73),(R Z2380 u78 78),Z3589,Z4149⟩⟩,⟨⟨Z379,(R Z1768 u43 43),Z2753,Z3850⟩,⟨Z795,(R Z1983 u55 55),Z3003,(R Z3955 u78 78)⟩,⟨(R u18 Z1087 18),Z2243,Z3333,Z4060⟩,⟨Z1414,Z2476,Z3651,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1472 u61 61),(R (R Z2486 u111 111) u128 128),Z3665⟩,⟨(R u1 Z423 1),(R Z1795 u67 67),(R u56 Z2768 56),Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u119 Z1996 119),Z3016,(R Z3961 u79 79)⟩,⟨(R u82 Z1113 82),(R u107 Z2257 107),Z3380,Z4080⟩⟩,⟨⟨(R u1 Z205 1),Z1510,(R u98 (R u82 Z2587 82) 98),Z3739⟩,⟨Z619,Z1850,(R (R u119 Z2855 119) u120 120),Z3882⟩,⟨(R u82 Z914 82),Z2046,(R (R Z3118 u123 123) u128 128),Z3981⟩,⟨(R u119 Z1159 119),(R (R Z2323 u111 111) u125 125),Z3467,Z4104⟩⟩,⟨⟨Z262,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z2644 u123 123),Z3791⟩,⟨(R (R (R Z667 u73 73) u78 78) u79 79),Z1893,(R Z2935 u61 61),Z3916⟩,⟨(R u18 Z985 18),(R Z2115 u73 73),Z3222,Z4008⟩,⟨(R u96 Z1225 96),Z2349,Z3539,Z4133⟩⟩,⟨⟨Z329,(R u98 Z1730 98),Z2707,Z3831⟩,⟨(R Z750 u11 11),(R u98 Z1943 98),Z2972,(R Z3938 u76 76)⟩,⟨Z1057,(R u107 (R u75 Z2200 75) 107),(R u63 (R u56 Z3269 56) 63),Z4029⟩,⟨(R u18 Z1299 18),(R u63 Z2396 63),Z3608,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1481,Z2512,Z3683⟩,⟨Z459,(R u34 Z1802 34),Z2788,Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),Z2018,(R u63 Z3029 63),(R Z3967 u79 79)⟩,⟨Z1129,Z2276,Z3399,Z4086⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1528 96),Z2604,Z3759⟩,⟨Z624,Z1860,(R u56 Z2877 56),Z3886⟩,⟨Z936,(R Z2061 u120 120),(R (R (R Z3122 u92 92) u123 123) u128 128),Z3991⟩,⟨(R Z1176 u95 95),(R Z2327 u125 125),Z3493,Z4109⟩⟩,⟨⟨Z277,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R u56 Z2654 56),Z3803⟩,⟨Z688,(R u34 Z1906 34),Z2948,(R Z3921 u76 76)⟩,⟨(R u82 Z1000 82),(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128),Z4014⟩,⟨Z1242,Z2361,Z3546,Z4138⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3837⟩,⟨Z781,Z1955,Z2990,(R Z3943 u78 78)⟩,⟨Z1064,Z2223,Z3318,Z4051⟩,⟨(R u82 Z1319 82),Z2440,Z3632,Z4160⟩⟩⟩,⟨⟨⟨Z146,(R (R Z1496 u95 95) u125 125),Z2539,Z3697⟩,⟨Z472,(R u98 Z1826 98),(R Z2802 u120 120),Z3874⟩,⟨(R u82 Z901 82),(R u56 Z2027 56),Z3080,(R Z3972 u79 79)⟩,⟨Z1140,(R Z2299 u61 61),Z3439,Z4093⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1539 96),(R Z2619 u55 55),Z3763⟩,⟨Z630,Z1874,(R u56 (R Z2883 u55 55) 56),Z3900⟩,⟨(R u91 Z952 91),Z2074,Z3196,Z3998⟩,⟨(R u56 Z1192 56),Z2333,Z3500,Z4124⟩⟩,⟨⟨Z305,(R u34 (R u1 Z1668 1) 34),Z2671,Z3813⟩,⟨Z694,(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125),(R Z3928 u76 76)⟩,⟨Z1023,(R u98 Z2145 98),(R u63 Z3236 63),Z4020⟩,⟨(R u91 Z1262 91),(R Z2377 u78 78),Z3553,Z4143⟩⟩,⟨⟨Z372,Z1746,(R u119 Z2738 119),Z3847⟩,⟨Z788,Z1965,Z2995,(R Z3951 u78 78)⟩,⟨Z1076,Z2240,Z3325,Z4056⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2460,Z3641,Z4167⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1506,(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨(R Z588 u11 11),(R u98 Z1837 98),(R u127 (R u119 Z2847 119) 127),Z3878⟩,⟨(R u82 Z907 82),Z2039,Z3093,(R Z3976 u79 79)⟩,⟨(R Z1153 u55 55),Z2307,Z3462,Z4099⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1569 63),(R u119 Z2626 119),Z3784⟩,⟨Z637,Z1886,Z2921,Z3909⟩,⟨(R u18 Z971 18),(R u107 Z2091 107),(R Z3200 u61 61),Z4004⟩,⟨(R u96 Z1210 96),Z2341,Z3521,Z4128⟩⟩,⟨⟨Z309,(R u98 (R u65 Z1694 65) 98),(R Z2694 u120 120),Z3827⟩,⟨(R Z746 u11 11),(R u98 Z1936 98),Z2966,(R Z3933 u76 76)⟩,⟨Z1038,(R u98 Z2157 98),(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4025⟩,⟨Z1288,(R Z2381 u78 78),Z3591,Z4150⟩⟩,⟨⟨Z387,(R Z1770 u43 43),(R u56 Z2755 56),Z3854⟩,⟨(R u96 Z823 96),(R Z1984 u55 55),Z3004,(R Z3956 u78 78)⟩,⟨(R u18 Z1089 18),(R u107 Z2250 107),Z3335,Z4062⟩,⟨Z1447,Z2479,Z3652,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z1473 u61 61),Z2488,Z3677⟩,⟨(R u1 Z424 1),Z1799,(R u56 Z2769 56),Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2006 u111 111),Z3017,(R Z3962 u79 79)⟩,⟨(R u82 Z1115 82),Z2261,Z3392,Z4083⟩⟩,⟨⟨(R u1 Z207 1),Z1519,Z2594,Z3741⟩,⟨Z620,Z1852,(R u56 Z2871 56),Z3883⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,(R (R (R Z3119 u92 92) u123 123) u128 128),Z3982⟩,⟨(R u119 Z1162 119),(R Z2324 u111 111),Z3488,Z4105⟩⟩,⟨⟨Z263,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2647,Z3792⟩,⟨Z679,Z1898,(R Z2938 u61 61),Z3917⟩,⟨(R u18 Z986 18),Z2117,(R (R Z3224 u125 125) u128 128),Z4011⟩,⟨(R Z1231 u120 120),Z2356,Z3540,Z4134⟩⟩,⟨⟨Z330,(R u98 Z1731 98),(R (R Z2721 u55 55) u61 61),Z3832⟩,⟨Z777,(R u98 Z1944 98),Z2977,(R Z3939 u76 76)⟩,⟨Z1058,(R u107 (R u75 Z2205 75) 107),(R u63 Z3270 63),Z4031⟩,⟨(R u18 Z1303 18),(R u63 Z2398 63),Z3611,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1490,Z2513,Z3684⟩,⟨Z460,(R u34 Z1803 34),Z2789,Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),(R u56 Z2019 56),(R (R Z3042 u27 27) u43 43),(R Z3968 u79 79)⟩,⟨Z1130,Z2281,Z3408,Z4089⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1530 96),Z2614,Z3760⟩,⟨Z625,Z1866,(R u56 (R Z2880 u55 55) 56),(R Z3895 u76 76)⟩,⟨(R Z938 u27 27),(R Z2062 u120 120),(R (R Z3123 u92 92) u128 128),Z3992⟩,⟨Z1182,(R (R Z2328 u111 111) u125 125),Z3495,Z4111⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1659,Z2655,Z3805⟩,⟨Z690,(R u34 Z1910 34),Z2958,(R Z3922 u76 76)⟩,⟨(R u82 Z1009 82),(R u34 Z2131 34),(R Z3229 u128 128),Z4015⟩,⟨Z1254,Z2363,Z3547,Z4139⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R u98 Z1737 98),(R u119 Z2727 119),Z3839⟩,⟨Z782,Z1958,Z2991,(R Z3945 u78 78)⟩,⟨Z1069,Z2235,Z3319,Z4052⟩,⟨(R u82 Z1323 82),Z2456,Z3633,Z4161⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨Z478,(R u98 Z1828 98),(R Z2805 u120 120),Z3875⟩,⟨(R u82 Z902 82),(R u56 Z2028 56),Z3085,(R Z3973 u79 79)⟩,⟨Z1141,(R Z2300 u61 61),Z3452,Z4094⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1541 96),(R Z2620 u55 55),Z3764⟩,⟨Z631,Z1877,(R u56 (R Z2884 u55 55) 56),Z3902⟩,⟨(R u91 Z961 91),Z2083,Z3197,Z3999⟩,⟨(R u56 Z1198 56),Z2336,Z3505,Z4125⟩⟩,⟨⟨Z306,(R u34 (R u1 Z1669 1) 34),Z2681,Z3816⟩,⟨Z695,(R u34 Z1922 34),(R Z2962 u123 123),(R Z3930 u76 76)⟩,⟨Z1025,(R u98 Z2148 98),(R u63 Z3242 63),Z4021⟩,⟨(R u91 Z1265 91),(R Z2378 u78 78),Z3561,Z4144⟩⟩,⟨⟨Z377,Z1752,(R u119 Z2739 119),Z3848⟩,⟨Z790,(R Z1979 u55 55),Z2997,(R Z3952 u78 78)⟩,⟨(R u18 Z1077 18),Z2241,Z3327,Z4058⟩,⟨(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2461,Z3644,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1507,(R u98 (R u82 Z2577 82) 98),Z3735⟩,⟨(R Z590 u11 11),(R u98 Z1839 98),(R u127 (R u119 Z2849 119) 127),Z3879⟩,⟨(R u82 Z909 82),Z2041,Z3094,(R Z3978 u79 79)⟩,⟨(R Z1154 u55 55),Z2309,Z3463,Z4100⟩⟩,⟨⟨Z244,(R u63 Z1573 63),(R u119 Z2627 119),Z3786⟩,⟨Z664,Z1887,Z2926,Z3912⟩,⟨(R u18 Z972 18),(R u107 Z2093 107),(R Z3201 u61 61),Z4005⟩,⟨(R u96 Z1213 96),Z2343,Z3524,Z4130⟩⟩,⟨⟨Z310,(R u98 (R u65 Z1695 65) 98),(R Z2695 u120 120),Z3828⟩,⟨(R Z747 u11 11),(R u98 Z1937 98),Z2968,(R Z3934 u76 76)⟩,⟨Z1044,(R u98 Z2158 98),(R u63 Z3265 63),Z4026⟩,⟨(R u18 Z1290 18),(R u63 Z2385 63),Z3594,Z4151⟩⟩,⟨⟨Z393,(R u107 Z1777 107),(R u56 Z2756 56),Z3856⟩,⟨(R (R (R Z825 u76 76) u78 78) u79 79),Z1985,Z3007,(R Z3958 u78 78)⟩,⟨(R u82 Z1103 82),(R u107 Z2252 107),Z3337,Z4063⟩,⟨(R Z1469 u61 61),(R (R Z2482 u111 111) u128 128),Z3656,(R Z1469 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1478,Z2499,Z3680⟩,⟨(R u1 Z426 1),(R u34 Z1800 34),Z2778,Z3862⟩,⟨(R u18 (R u1 Z840 1) 18),Z2011,(R u63 Z3019 63),(R Z3963 u79 79)⟩,⟨(R u82 Z1120 82),Z2266,Z3395,Z4084⟩⟩,⟨⟨(R u1 Z212 1),Z1520,Z2602,Z3756⟩,⟨Z621,Z1854,(R u56 Z2872 56),Z3884⟩,⟨Z917,Z2055,(R (R (R Z3120 u92 92) u123 123) u128 128),Z3986⟩,⟨(R u119 Z1168 119),(R (R Z2325 u111 111) u125 125),Z3489,Z4107⟩⟩,⟨⟨(R Z270 u2 2),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R u56 Z2652 56),Z3794⟩,⟨Z680,Z1901,Z2946,(R (R Z3918 u76 76) u78 78)⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128),Z4012⟩,⟨Z1235,Z2357,Z3542,Z4135⟩⟩,⟨⟨Z342,(R u98 Z1732 98),(R (R Z2722 u55 55) u61 61),Z3833⟩,⟨Z778,(R u98 Z1948 98),Z2978,(R (R Z3940 u78 78) u79 79)⟩,⟨Z1059,(R u107 (R u75 Z2211 75) 107),(R u63 (R u56 Z3272 56) 63),Z4032⟩,⟨(R u18 Z1306 18),(R u63 Z2402 63),Z3613,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1494 u95 95),Z2537,Z3686⟩,⟨Z466,(R u34 Z1810 34),Z2799,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),(R u56 Z2021 56),Z3071,(R Z3969 u79 79)⟩,⟨Z1132,Z2287,Z3434,Z4090⟩⟩,⟨⟨(R u65 Z226 65),Z1533,(R Z2615 u55 55),Z3761⟩,⟨Z626,Z1867,(R u56 (R Z2881 u55 55) 56),(R Z3896 u78 78)⟩,⟨(R Z941 u27 27),Z2064,Z3177,Z3994⟩,⟨(R u56 Z1186 56),Z2329,Z3496,Z4112⟩⟩,⟨⟨(R (R Z299 u66 66) u78 78),(R u34 (R u1 Z1663 1) 34),(R u56 Z2664 56),Z3806⟩,⟨Z691,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),(R Z3924 u76 76)⟩,⟨(R u82 Z1012 82),(R u34 Z2134 34),(R u63 Z3233 63),Z4016⟩,⟨(R Z1256 u27 27),Z2367,Z3550,Z4140⟩⟩,⟨⟨Z353,(R u98 Z1739 98),(R u119 Z2729 119),Z3840⟩,⟨Z784,Z1959,Z2992,(R Z3948 u78 78)⟩,⟨Z1071,Z2236,Z3321,Z4053⟩,⟨(R u82 Z1332 82),Z2458,Z3635,Z4165⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3706⟩,⟨(R (R (R (R Z507 u66 66) u73 73) u76 76) u78 78),(R u98 Z1829 98),(R u127 (R u119 Z2843 119) 127),Z3876⟩,⟨(R u82 Z903 82),(R u56 Z2030 56),Z3086,(R Z3974 u79 79)⟩,⟨Z1146,(R Z2301 u61 61),Z3458,Z4097⟩⟩,⟨⟨(R u65 Z237 65),(R Z1551 u78 78),(R u119 Z2621 119),Z3765⟩,⟨Z632,Z1880,Z2912,Z3906⟩,⟨(R Z966 u67 67),(R Z2086 u43 43),(R Z3198 u61 61),Z4000⟩,⟨(R u56 Z1201 56),Z2338,Z3506,Z4126⟩⟩,⟨⟨Z307,(R u98 (R u65 Z1689 65) 98),Z2682,Z3823⟩,⟨Z697,Z1929,(R (R Z2964 u123 123) u125 125),(R Z3931 u76 76)⟩,⟨Z1027,(R u98 Z2151 98),(R u63 Z3243 63),Z4022⟩,⟨(R u91 Z1274 91),(R Z2379 u78 78),Z3564,Z4148⟩⟩,⟨⟨Z378,Z1765,(R Z2751 u125 125),Z3849⟩,⟨Z792,(R Z1982 u55 55),Z2998,(R Z3954 u78 78)⟩,⟨(R u18 Z1081 18),Z2242,Z3328,Z4059⟩,⟨Z1410,Z2474,Z3649,Z1410⟩⟩⟩,⟨⟨⟨Z194,Z1508,(R u98 (R u82 Z2583 82) 98),Z3737⟩,⟨Z591,(R u98 Z1840 98),(R u127 (R u119 Z2850 119) 127),Z3880⟩,⟨(R u82 Z910 82),Z2042,Z3096,(R Z3979 u79 79)⟩,⟨(R Z1155 u55 55),Z2311,Z3464,Z4101⟩⟩,⟨⟨Z249,(R (R Z1574 u27 27) u32 32),(R u119 Z2632 119),Z3787⟩,⟨(R (R (R Z665 u73 73) u78 78) u79 79),Z1888,(R Z2933 u61 61),Z3913⟩,⟨(R u18 Z981 18),Z2096,Z3220,Z4006⟩,⟨(R u96 Z1216 96),Z2345,Z3536,Z4131⟩⟩,⟨⟨Z317,(R u34 Z1720 34),(R Z2696 u120 120),Z3829⟩,⟨Z748,(R u98 Z1938 98),Z2969,(R Z3935 u76 76)⟩,⟨Z1046,(R u98 Z2160 98),(R u63 (R u56 Z3266 56) 63),Z4027⟩,⟨(R u18 Z1293 18),(R u63 Z2390 63),Z3595,Z4152⟩⟩,⟨⟨Z399,(R u107 Z1780 107),(R u56 Z2757 56),Z3858⟩,⟨Z830,(R u119 Z1990 119),Z3013,(R Z3959 u78 78)⟩,⟨(R u82 Z1107 82),(R u107 Z2254 107),Z3339,Z4064⟩,⟨(R Z1470 u61 61),(R (R Z2484 u111 111) u128 128),Z3661,(R Z1470 u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
