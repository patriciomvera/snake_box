import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 532527) (lf 16040943791) (lf 9518817198302440800262)) (node (lf 118209782145159) (lf 1679437) (lf 3252619) (lf 118209782145159)) (node (lf 1482925) (lf 47834259308566) (lf 15436374118) (lf 1482925)) (node (lf 97318524526737) (lf 123709890961569) (lf 15705071722) (lf 97318524526737))) (node (node (lf 13355901063) (lf 1630403) (lf 133605898215603) (lf 13355901063)) (node (lf 1269787) (lf 131405666967751) (lf 85772107743256) (lf 1269787)) (node (lf 8486322021408760414342) (lf 1777753) (lf 126455514972206) (lf 8486322021408760414342)) (node (lf 6863008549520194945170) (lf 893029) (lf 16242221170) (lf 6863008549520194945170))) (node (node (lf 43431850270727) (lf 47834058006599) (lf 16443416757) (lf 43431850270727)) (node (lf 1318945) (lf 123709085573321) (lf 102265050841116) (lf 1318945)) (node (lf 6862972516324592599178) (lf 123709622493337) (lf 133053121708086) (lf 6862972516324592599178)) (node (lf 100617260679318) (lf 1071984270166769830) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12013707411) (lf 15638012103) (lf 16443482301) (lf 12013707411)) (node (lf 123705863905425) (lf 1744981) (lf 15704342558) (lf 123705863905425)) (node (lf 97318524477583) (lf 123709890863261) (lf 13087801408) (lf 97318524477583)) (node (lf 106115557187757) (lf 130307900334283) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1597575) (lf 483359) (lf 1076488969238724782) (lf 1597575)) (node (lf 963870386017198214) (lf 15906480331) (lf 9663922192) (lf 963870386017198214)) (node (lf 1368103) (lf 122610110881991) (lf 16644333688) (lf 1368103)) (node (lf 106114751766673) (lf 1013431976714764448) (lf 15369617486) (lf 106114751766673))) (node (node (lf 900812294115631238) (lf 11953940565911115726914) (lf 133605831098546) (lf 900812294115631238)) (node (lf 102814874558611) (lf 8781650092566125297806) (lf 100065759117336) (lf 102814874558611)) (node (lf 11879653513) (lf 66526426882121) (lf 136351119769646) (lf 11879653513)) (node (lf 12685058227) (lf 2007269) (lf 16241279088) (lf 12685058227))) (node (node (lf 43433863667727) (lf 113812943986823) (lf 66528306077753) (lf 43433863667727)) (node (lf 53328528793625) (lf 1008921229322190992) (lf 1335326) (lf 53328528793625)) (node (lf 7315267629) (lf 136903761928345) (lf 13087752250) (lf 7315267629)) (node (lf 66524816023577) (lf 62129454243913) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 12013756563) (lf 15638143177) (lf 15839494332) (lf 12013756563)) (node (lf 1008911880453062800) (lf 14295916693) (lf 11677319203) (lf 1008911880453062800)) (node (lf 131403384938639) (lf 1008927826794610844) (lf 123158187999296) (lf 131403384938639)) (node (lf 103916399599773) (lf 1071986469458690218) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 1335443) (lf 1581121) (lf 62129386946608) (lf 1335443)) (node (lf 119307817394327) (lf 15906480269) (lf 102264245534736) (lf 119307817394327)) (node (lf 100616656707719) (lf 122609976631447) (lf 11677491246) (lf 100616656707719)) (node (lf 102816619602099) (lf 1859683) (lf 14362214486) (lf 102816619602099))) (node (node (lf 10403045515) (lf 1679561) (lf 136905641320661) (lf 10403045515)) (node (lf 121506572230797) (lf 62128917192783) (lf 117657945423896) (lf 121506572230797)) (node (lf 102816082665643) (lf 66526963769369) (lf 113261912113206) (lf 102816082665643)) (node (lf 16443220149) (lf 56631426072614) (lf 16443220149) (lf 16443220149))) (node (node (lf 113811198697611) (lf 118211393151111) (lf 136905641238745) (lf 113811198697611)) (node (lf 53328528777233) (lf 50033618231379) (lf 12885426206) (lf 53328528777233)) (node (lf 12685025453) (lf 50583642456090) (lf 123157785346106) (lf 12685025453)) (node (lf 103916399583387) (lf 1049465172316979368) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 954862087519248530) (lf 50033081294923) (lf 3162371) (lf 954862087519248530)) (node (lf 1400995) (lf 16443482325) (lf 12483584058) (lf 1400995)) (node (lf 1071953480082833550) (lf 123160269340878) (lf 12885819456) (lf 1071953480082833550)) (node (lf 12953559221) (lf 1941613) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 10134610055) (lf 106115489988768) (lf 63228495937586) (lf 10134610055)) (node (lf 972865490711134356) (lf 43985767317518) (lf 117657408552976) (lf 972865490711134356)) (node (lf 127005338427527) (lf 999917878962176150) (lf 11677679662) (lf 127005338427527)) (node (lf 102816619585683) (lf 8634112179769926238370) (lf 15033303136) (lf 102816619585683))) (node (node (lf 13624369291) (lf 1876173) (lf 134706483601589) (lf 13624369291)) (node (lf 8117414157133615939724) (lf 62128917192777) (lf 136349643374616) (lf 8117414157133615939724)) (node (lf 102816082649227) (lf 136904298930391) (lf 15369420854) (lf 102816082649227)) (node (lf 100617260679318) (lf 127008828350631) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 927837190414786698) (lf 8486430125394151096454) (lf 16712007896) (lf 927837190414786698)) (node (lf 106113677893785) (lf 133604958691475) (lf 737310) (lf 106113677893785)) (node (lf 1433647) (lf 53332555816989) (lf 128655343566906) (lf 1433647)) (node (lf 103366643826842) (lf 58830449360938) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 100615582834823) (lf 113813212455051) (lf 3318163) (lf 100615582834823)) (node (lf 1417379) (lf 1761367) (lf 14362632278) (lf 1417379)) (node (lf 62125695688721) (lf 53332488618016) (lf 14362894422) (lf 62125695688721)) (node (lf 12684992669) (lf 15906480301) (lf 12684992669) (lf 12684992669))))) (node (node (node (node (lf 1138823) (lf 532511) (lf 16040911055) (lf 1138823)) (node (lf 819738705199775878) (lf 7315628109) (lf 3187075) (lf 819738705199775878)) (node (lf 1876141) (lf 122610110882003) (lf 15704809578) (lf 1876141)) (node (lf 106114751783081) (lf 123709890896033) (lf 1597552) (lf 106114751783081))) (node (node (lf 13356032135) (lf 1663171) (lf 134156727894226) (lf 13356032135)) (node (lf 50029859676187) (lf 8781650092566125297862) (lf 10200793112) (lf 50029859676187)) (node (lf 11879653543) (lf 66526426882133) (lf 128654538260526) (lf 11879653543)) (node (lf 8929043885775664726162) (lf 1876195) (lf 16644874360) (lf 8929043885775664726162))) (node (node (lf 25840603766799) (lf 56630687948871) (lf 9150688575524852891828) (lf 25840603766799)) (node (lf 53328528793629) (lf 123709085556881) (lf 105563585773596) (lf 53328528793629)) (node (lf 8633859947400709554314) (lf 136903762026649) (lf 136351656640566) (lf 8633859947400709554314)) (node (lf 35737953558553) (lf 1071983720075411622) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10403111059) (lf 13490512009) (lf 16376496348) (lf 10403111059)) (node (lf 123708011454617) (lf 14564368595) (lf 917534) (lf 123708011454617)) (node (lf 131403519221927) (lf 15101304989) (lf 113262583201856) (lf 131403519221927)) (node (lf 106115557187741) (lf 130307900334251) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1204363) (lf 450607) (lf 62129655578704) (lf 1204363)) (node (lf 963870385950048390) (lf 14832771277) (lf 10939924496) (lf 963870385950048390)) (node (lf 100617059377319) (lf 122610110881943) (lf 100067235512366) (lf 100617059377319)) (node (lf 106114751733905) (lf 1013431976714698912) (lf 13825343566) (lf 106114751733905))) (node (node (lf 9597722763) (lf 1646787) (lf 2007157) (lf 9597722763)) (node (lf 102814874558603) (lf 8781650092566125265038) (lf 102264782405656) (lf 102814874558603)) (node (lf 15637815465) (lf 66526426882073) (lf 102266795671606) (lf 15637815465)) (node (lf 12148170901) (lf 1892455) (lf 16643981424) (lf 12148170901))) (node (node (lf 96216999387275) (lf 127008023060679) (lf 66528238960728) (lf 96216999387275)) (node (lf 53328528793617) (lf 1008921229322158224) (lf 11677319198) (lf 53328528793617)) (node (lf 11879686315) (lf 8265118743802991411352) (lf 113262180548666) (lf 11879686315)) (node (lf 1531963) (lf 136904835915977) (lf 1531963) (lf 1531963))) (node (node (lf 14161240211) (lf 15638012041) (lf 134156258083004) (lf 14161240211)) (node (lf 1008911880453030032) (lf 14832836821) (lf 11678277678) (lf 1008911880453030032)) (node (lf 792729753094504590) (lf 15101321431) (lf 15369502784) (lf 792729753094504590)) (node (lf 12685107373) (lf 1071986469458493610) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1597587) (lf 106115557105825) (lf 1990771) (lf 1597587)) (node (lf 119307817394325) (lf 8707854109071898132620) (lf 105562780467216) (lf 119307817394325)) (node (lf 127005875314855) (lf 118211661586583) (lf 13087653934) (lf 127005875314855)) (node (lf 100617462112403) (lf 63229100089443) (lf 136353804124246) (lf 100617462112403))) (node (node (lf 11476787339) (lf 1745097) (lf 136905641320629) (lf 11476787339)) (node (lf 121506840682645) (lf 53331750412305) (lf 123155503644696) (lf 121506840682645)) (node (lf 129204361732267) (lf 123709622509781) (lf 117659958689846) (lf 129204361732267)) (node (lf 16443154581) (lf 131407277777063) (lf 16443154581) (lf 16443154581))) (node (node (lf 113811198697607) (lf 127007486173319) (lf 136905574121688) (lf 113811198697607)) (node (lf 53330676293661) (lf 63228026216531) (lf 1597470) (lf 53330676293661)) (node (lf 15906250925) (lf 50583642390554) (lf 12483076154) (lf 15906250925)) (node (lf 102816351084699) (lf 1117020815994978472) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1237015) (lf 58829979639883) (lf 3178821) (lf 1237015)) (node (lf 1466531) (lf 14832803989) (lf 12886237248) (lf 1466531)) (node (lf 1071952929991475342) (lf 1843297) (lf 133053792796736) (lf 1071952929991475342)) (node (lf 106115557073053) (lf 13429720636300764741676) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 11208351879) (lf 12953452704) (lf 134706483716307) (lf 11208351879)) (node (lf 972861642219094152) (lf 43985767284750) (lf 123154966773776) (lf 972861642219094152)) (node (lf 127005875298439) (lf 972895731106496662) (lf 123156980039726) (lf 127005875298439)) (node (lf 133603213631667) (lf 8929260084949279064226) (lf 136354475212896) (lf 133603213631667))) (node (node (lf 13624500363) (lf 1876181) (lf 16712114389) (lf 13624500363)) (node (lf 8117414155484147122316) (lf 62128917192721) (lf 10469228572) (lf 8117414155484147122316)) (node (lf 129205167055019) (lf 136903762043081) (lf 126456051843126) (lf 129205167055019)) (node (lf 12282380454) (lf 1071984270166999238) (lf 12282380454) (lf 12282380454))) (node (node (lf 927837190414786694) (lf 8486466154191170060422) (lf 136905574121688) (lf 927837190414786694)) (node (lf 106113677893777) (lf 133605092909203) (lf 15033171998) (lf 106113677893777)) (node (lf 97318524510375) (lf 51133398294557) (lf 12483166266) (lf 97318524510375)) (node (lf 103366643761306) (lf 131407546245347) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 118207768879239) (lf 129206509461643) (lf 3309923) (lf 118207768879239)) (node (lf 1417385) (lf 48384350765126) (lf 1335386) (lf 1417385)) (node (lf 62125695672337) (lf 53332220182560) (lf 1597530) (lf 62125695672337)) (node (lf 7084401006900703232156) (lf 1067481769849749676) (lf 7084401006900703232156) (lf 7084401006900703232156))))) (node (node (node (node (lf 1204359) (lf 483383) (lf 16040911023) (lf 1204359)) (node (lf 963853893275631750) (lf 14027432139) (lf 83572547584016) (lf 963853893275631750)) (node (lf 1876149) (lf 119311441748167) (lf 1335408) (lf 1876149)) (node (lf 97318524493969) (lf 123709622460577) (lf 16241942642) (lf 97318524493969))) (node (node (lf 7305658333200028598407) (lf 1728707) (lf 134156727894194) (lf 7305658333200028598407)) (node (lf 50031738724379) (lf 8191291231262545068174) (lf 10939990040) (lf 50031738724379)) (node (lf 11342766217) (lf 66526963769431) (lf 11677859886) (lf 11342766217)) (node (lf 8929061900174174208146) (lf 1908965) (lf 15435956326) (lf 8929061900174174208146))) (node (node (lf 43432789811215) (lf 47834057990151) (lf 2039929) (lf 43432789811215)) (node (lf 18144022437905) (lf 123709085524113) (lf 117658213859356) (lf 18144022437905)) (node (lf 8633913990596238000266) (lf 136904298930377) (lf 105565599039546) (lf 8633913990596238000266)) (node (lf 66524816023607) (lf 1908841) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 12013723795) (lf 14564335817) (lf 16376496316) (lf 12013723795)) (node (lf 123708011454609) (lf 14832804051) (lf 16241279006) (lf 123708011454609)) (node (lf 96218744414351) (lf 14832803997) (lf 117660629778496) (lf 96218744414351)) (node (lf 12953559227) (lf 131407411962027) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1335435) (lf 450591) (lf 62129655578672) (lf 1335435)) (node (lf 88520954929301) (lf 15906513101) (lf 95667175669776) (lf 88520954929301)) (node (lf 96218610196615) (lf 119311441649815) (lf 102266258800686) (lf 96218610196615)) (node (lf 797232803100295312) (lf 1013431976446263456) (lf 14362034262) (lf 797232803100295312))) (node (node (lf 11476770955) (lf 1679555) (lf 13724904574675183108148) (lf 11476770955)) (node (lf 85772310036618) (lf 8781650092016033906830) (lf 105563317338136) (lf 85772310036618)) (node (lf 1044931881915957384) (lf 66526963769429) (lf 105565330604086) (lf 1044931881915957384)) (node (lf 16443154611) (lf 57181517660230) (lf 16443154611) (lf 16443154611))) (node (node (lf 96216999387271) (lf 118210990497927) (lf 66528238960696) (lf 96216999387271)) (node (lf 53330676293663) (lf 1008921229187940496) (lf 12214255646) (lf 53330676293663)) (node (lf 12684992683) (lf 9150562459341049888920) (lf 117660227125306) (lf 12684992683)) (node (lf 103916399648939) (lf 136904835915945) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 14161436819) (lf 8560262142083443769480) (lf 1958111) (lf 14161436819)) (node (lf 811043) (lf 16443449557) (lf 12215148598) (lf 811043)) (node (lf 1071953480082866342) (lf 15101321423) (lf 126456722931776) (lf 1071953480082866342)) (node (lf 12685107357) (lf 1062978719843958954) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 873787397950750854) (lf 12953551024) (lf 63779392733234) (lf 873787397950750854)) (node (lf 720660063086346376) (lf 1695823) (lf 13087408144) (lf 720660063086346376)) (node (lf 100617059360903) (lf 122609976533143) (lf 113261375242286) (lf 100617059360903)) (node (lf 133602945179827) (lf 106994141370980030466244642) (lf 917594) (lf 133602945179827))) (node (node (lf 13624270987) (lf 1876169) (lf 16443662549) (lf 13624270987)) (node (lf 121508719763613) (lf 62127843434513) (lf 15369175064) (lf 121508719763613)) (node (lf 102815948431499) (lf 136903762043093) (lf 12214550582) (lf 102815948431499)) (node (lf 1098981675319574676) (lf 131407143526599) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 783705509597364358) (lf 127008023044231) (lf 16712106216) (lf 783705509597364358)) (node (lf 53328528744465) (lf 50033618214931) (lf 13825064990) (lf 53328528744465)) (node (lf 15906349229) (lf 50033282596890) (lf 15369453626) (lf 15906349229)) (node (lf 846779546229620890) (lf 1925227) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 47830836387863) (lf 50033081278475) (lf 3227973) (lf 47830836387863)) (node (lf 1859747) (lf 16443416725) (lf 1597603) (lf 1859747)) (node (lf 1450033) (lf 53332488683600) (lf 136352327729216) (lf 1450033)) (node (lf 12953559213) (lf 15906726093) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 13355835527) (lf 680003) (lf 134706483716275) (lf 13355835527)) (node (lf 972865490711134344) (lf 43435675926542) (lf 15369109520) (lf 972865490711134344)) (node (lf 6715398561535624495238) (lf 999917878962077846) (lf 11677769774) (lf 6715398561535624495238)) (node (lf 133602945163411) (lf 8929278099347788546210) (lf 15436914790) (lf 133602945163411))) (node (node (lf 918828891648401546) (lf 1026937276964864194) (lf 16712114357) (lf 918828891648401546)) (node (lf 17044242358287) (lf 123709085573325) (lf 95667980976156) (lf 17044242358287)) (node (lf 129204361715851) (lf 136903762043033) (lf 128655075131446) (lf 129204361715851)) (node (lf 12282380438) (lf 1071984270166999206) (lf 12282380438) (lf 12282380438))) (node (node (lf 1187857) (lf 14027399367) (lf 16443613405) (lf 1187857)) (node (lf 123708011454621) (lf 963886882651390098) (lf 1875998) (lf 123708011454621)) (node (lf 97318524510351) (lf 15101305045) (lf 133053390143546) (lf 97318524510351)) (node (lf 102816283967642) (lf 131407546245323) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 118209782161559) (lf 927853687049044106) (lf 3244397) (lf 118209782161559)) (node (lf 1482921) (lf 48384350765078) (lf 15033720928) (lf 1482921)) (node (lf 62126769446929) (lf 123710025212065) (lf 1876163) (lf 62126769446929)) (node (lf 532539) (lf 16040943847) (lf 532539) (lf 532539))))) (node (node (node (node (lf 1335431) (lf 483375) (lf 16040714415) (lf 1335431)) (node (lf 963870386017198226) (lf 14832738507) (lf 85771570872336) (lf 963870386017198226)) (node (lf 1026919682631073954) (lf 119311441748119) (lf 16241680498) (lf 1026919682631073954)) (node (lf 106114751783057) (lf 1013431976714764496) (lf 16644595832) (lf 106114751783057))) (node (node (lf 110512261243017) (lf 1859779) (lf 134156727763122) (lf 110512261243017)) (node (lf 50031738740763) (lf 8781587041621250719886) (lf 95667712540696) (lf 50031738740763)) (node (lf 15637749927) (lf 53332287348761) (lf 133052584837166) (lf 15637749927)) (node (lf 7852204085) (lf 1941733) (lf 15704391786) (lf 7852204085))) (node (node (lf 43433863553039) (lf 118211393167559) (lf 66528306077785) (lf 43433863553039)) (node (lf 35736342749209) (lf 941365585509941392) (lf 10469900316) (lf 35736342749209)) (node (lf 8633913991695749628042) (lf 136904298930329) (lf 12482797626) (lf 8633913991695749628042)) (node (lf 66524279136281) (lf 66528037642343) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161207443) (lf 15638077641) (lf 16376365244) (lf 14161207443)) (node (lf 1008894837687255184) (lf 16443416787) (lf 16643981342) (lf 1008894837687255184)) (node (lf 131403384971431) (lf 14832738461) (lf 12885639232) (lf 131403384971431)) (node (lf 12685107381) (lf 1071986469458690250) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1597579) (lf 385055) (lf 62129655382064) (lf 1597579)) (node (lf 88520954929289) (lf 15906611405) (lf 100065222246416) (lf 88520954929289)) (node (lf 127005338443943) (lf 122609976631495) (lf 105564793733166) (lf 127005338443943)) (node (lf 1466419) (lf 1013430876934635680) (lf 123159664394326) (lf 1466419))) (node (node (lf 13624254603) (lf 1745091) (lf 16712114419) (lf 13624254603)) (node (lf 121506840682651) (lf 1712209) (lf 13087473688) (lf 121506840682651)) (node (lf 1400875) (lf 66526963769417) (lf 13087719478) (lf 1400875)) (node (lf 12685058197) (lf 57181517430822) (lf 12685058197) (lf 12685058197))) (node (node (lf 113809185431687) (lf 127008023109831) (lf 66527433523256) (lf 113809185431687)) (node (lf 53328528777241) (lf 1728595) (lf 12482723870) (lf 53328528777241)) (node (lf 15906218155) (lf 9150593986187708924056) (lf 12482986042) (lf 15906218155)) (node (lf 103916399648923) (lf 136904835670185) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 954862087250813074) (lf 1663051) (lf 1949918) (lf 954862087250813074)) (node (lf 1368227) (lf 14564368533) (lf 12482723875) (lf 1368227)) (node (lf 1071953480082866318) (lf 14967038159) (lf 128655746220096) (lf 1071953480082866318)) (node (lf 106115557138589) (lf 1071985919098699946) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 10134560903) (lf 12953551008) (lf 63779392602162) (lf 10134560903)) (node (lf 7969714099905612644488) (lf 43985767317574) (lf 113259361976336) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 999917878962176198) (lf 117659421818926) (lf 127005875364007)) (node (lf 133603213615283) (lf 133606435250403) (lf 15369764960) (lf 133603213615283))) (node (node (lf 11476885643) (lf 1745101) (lf 16443662517) (lf 11476885643)) (node (lf 6936696433977169445004) (lf 62128917192781) (lf 10201464856) (lf 6936696433977169445004)) (node (lf 129205167038635) (lf 123709622509769) (lf 123157516910646) (lf 129205167038635)) (node (lf 100617327796375) (lf 131407143526567) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 927820697673220230) (lf 7896134315035445444742) (lf 16712106200) (lf 927820697673220230)) (node (lf 53330676293657) (lf 133605092925651) (lf 14362001438) (lf 53330676293657)) (node (lf 8707709976289488486540) (lf 1810525) (lf 126456320278586) (lf 8707709976289488486540)) (node (lf 103366643826858) (lf 59380809351242) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 100615582834835) (lf 129206509478091) (lf 3293509) (lf 100615582834835)) (node (lf 1384611) (lf 9003002018649834406036) (lf 13825761358) (lf 1384611)) (node (lf 62126769446959) (lf 53332488683552) (lf 13826023502) (lf 62126769446959)) (node (lf 12953559197) (lf 15906726061) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 11208417415) (lf 811075) (lf 134706483585203) (lf 11208417415)) (node (lf 972865490711117960) (lf 114912858300615) (lf 9664593936) (lf 972865490711117960)) (node (lf 8486285992611741450374) (lf 999917328870719638) (lf 15369355310) (lf 8486285992611741450374)) (node (lf 133603213598867) (lf 827491) (lf 1876080) (lf 133603213598867))) (node (node (lf 1171471) (lf 1630279) (lf 136905641074869) (lf 1171471)) (node (lf 2080595991) (lf 114912858316945) (lf 100066027552796) (lf 2080595991)) (node (lf 129205167022219) (lf 136904298930389) (lf 12214730806) (lf 129205167022219)) (node (lf 12282282134) (lf 1044962122311188646) (lf 12282282134) (lf 12282282134))) (node (node (lf 10134659219) (lf 14564270279) (lf 16443613373) (lf 10134659219)) (node (lf 106113677861009) (lf 1089987672217763986) (lf 15435874334) (lf 106113677861009)) (node (lf 131403519221931) (lf 15101305037) (lf 136351925076026) (lf 131403519221931)) (node (lf 106115557187765) (lf 131407546245291) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 118209782145171) (lf 1053954476615417994) (lf 3309941) (lf 118209782145171)) (node (lf 1876137) (lf 48384350666774) (lf 1876131) (lf 1876137)) (node (lf 106114751783085) (lf 123710025179297) (lf 15436636262) (lf 106114751783085)) (node (lf 532535) (lf 16040943823) (lf 532535) (lf 532535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e60bc817d0a1d 0x5e424681770925 0xab412e82a882ef 0x5de0bb841082f3) (w 0x16ac2cc8331096d 0x16ae0198054896f 0xf9a2d6c3c70895 0xf4a2d7c223044e)) (q (w 0x120423e45b1824e 0xfce11483f308ea 0x6fa23ac13b02e5 0x75a23ec079022a) (w 0xd6426344818336 0x3541bd44c78b2a 0x81c28745b38576 0x14b410684d08b6b))) (q (q (w 0x5de1e381768b6f 0x16e610081fd0a19 0x16ee079819f0029 0xfaa1d7c3c7075d) (w 0xef22dec16f006a 0x13e400a45bf822e 0x7dc26844f98af2 0x168c1a3845a8af3)) (q (w 0x133a22dc3a50752 0x13ec00a45c1840a 0x13cc00a44fb8af6 0x13c400a44f38ac2) (w 0xd7411e44f18a92 0x11922e1c35f0af7 0x4141d383a903f6 0x101c23741fb8206)))) (q (q (q (w 0x158c203850e8b8b 0x172615e823c8b8f 0x118a27fc4ff0029 0x13422e5c3a70752) (w 0x522e6c1fd0412 0x8622e7c52f09da 0x174e0fa85d182fe 0x14dc29983250a85)) (q (w 0x77c0c181068bab 0x14ac29c84ed0a16 0x5fc08344ed82a2 0xe9c1d484648baf) (w 0x176e0fa82188bb3 0x177609c805102e5 0x13322efc03102e5 0x10bc22b41ff83fe))) (q (q (w 0x178e1b5846e8bc3 0x75a2ebc1830bad 0x17960f082150296 0x75a2f3c1e503b1) (w 0x5b22f4c1d9006e 0x4ec1f545eb8276 0x17be21784248bdb 0x11ba2f8c39707d1)) (q (w 0x175c2ed45f386da 0x13f42cb851b020e 0x6c4095810689fb 0x165e0a8845708b2) (w 0x176e07780f30375 0x11141a3845b0b2e 0x116e07182170436 0x96a2cbc29b0a29))))) (q (q (q (q (w 0x6a40dd45f58442 0x176c2eb81630bef 0x132c104850c8bf3 0x83c10384ce8bf7) (w 0x17dc2eb42078bf6 0xf022ebc5db022e 0x5ca2edc117080a 0x177400a45fd822e)) (q (w 0x17fe20384d3099e 0x132a300c2d30ae5 0x143a100c4d10402 0x8061008203041e) (w 0x180e11082270785 0x181626f83af09c5 0x11b409c85df03b5 0x13ac28980148bbf))) (q (q (w 0x15dc27b80148c0f 0x13941c984e089ef 0x18260d580708aef 0x108a302c60509cd) (w 0x47a305c3a30752 0x60c0b8411f81de 0x6440eb460d8216 0x1152308c1df0c1f)) (q (w 0x6f2309c3a50752 0x185e03b86158332 0x186628b83250a51 0x186e0a6815507d5) (w 0x50a30ec19903b1 0x187e0ec81dd029a 0x852238c48308e1 0x51c0a181e10296)))) (q (q (q (w 0x120e01082aa828f 0x70e0e181c50971 0x71628581c50a1d 0xe6e07a83a30735) (w 0x188601b803907dd 0x188e019803507dd 0x1896232842b0829 0x1042313c42b08c5)) (q (w 0xfc420746298576 0x5340a8816e8c57 0x18be091816e8c5b 0x11a2318c2cf0831) (w 0x3c430f463385e2 0x794233461f83ba 0x98c130812c8c6b 0x18e60e385748c6f))) (q (q (w 0x15d2226c3c70899 0xcdc11e463b875e 0x94418f463d8666 0x19061a2823c8c7f) (w 0x1032321c4570ae9 0x4ac22c4645878e 0x19260ba84108c8f 0xef2325c13d02e5)) (q (w 0xb042e4464d823a 0x12bc25280148583 0x42388472894b 0x10041cc40018452) (w 0x3dc00a4471880a 0x11ce0cd81c081ef 0xe361c6828b0711 0x772257c3c70821)))))) (q (q (q (q (q (w 0x7840ed45c98336 0x194615a840e8c9f 0x118a329c2b5095d 0xe8c1cc4655885e) (w 0x195e12f82568733 0x6f232cc2bb06f5 0xcec229465b8336 0xff42f8465d879e)) (q (w 0x1fc04080148be3 0x19860cd84288cbf 0xf02331c1930379 0x110a12ec26704ba) (w 0xbda332c1ad083e 0x112a17bc313061a 0x36410b43138856 0xb5416880008ccf))) (q (q (w 0xb4619f86408003 0xb5613980a306a5 0x75a19fc27307b1 0xdea1ecc1ad0362) (w 0xcc422746418566 0x18bc0b94669878e 0x66c212462f880e 0xf2415c840a8cd7)) (q (w 0x19b6158840a8793 0x19be285820d0995 0xa62338c20d0a15 0xa5a339c0450566) (w 0xad42924675855e 0x19e60fb82168cef 0x334061850f097a 0xcd422b450f8182)))) (q (q (q (w 0xf1c336467b8862 0xdda33ec3f10a4a 0x324265467f86b2 0xeb41e385248d03) (w 0x172609f85c88d07 0x14541b5867d0a35 0x19ec294852106de 0x19f621a84228cf7)) (q (w 0x19ee33d8685872e 0x81a343c18b0435 0xf141d645c98b92 0x1a2e12184550d13) (w 0x12f2346c123023d 0x1724337468f8186 0x129c340837a8b93 0x10c422b83210686))) (q (q (w 0xdb41bd851a8d03 0x1a0430c850f055e 0xa9c265851b055e 0x143e018846d06da) (w 0x1a1429084310d15 0xfbc1c886828d03 0x1454121846d006e 0x14a434285210a2e)) (q (w 0xe4428785150d02 0x96c2e4803707de 0x11b4289867b0a2e 0xf8433e450f8d0a) (w 0xbfa287c50f0b93 0x814286467b8486 0x10a41f181dc840b 0x81628982050b76))))) (q (q (q (q (w 0x1a4340c435084d 0x144c2878015040a 0x674340420589d6 0x143c00a82050a16) (w 0x12f2102c4eb0a26 0x4440dd450f83da 0x75c21c861b020e 0x19840cd83e3084e)) (q (w 0x6fa1f1c51f09d6 0xf8c10344398222 0x78c33343e388da 0x19c41f182048d03) (w 0x1a3c1bb42058996 0x199e0fb866687c7 0x1492102c5c90409 0xffc23745c98b5a))) (q (q (w 0x1a0e34185208ce3 0x10d421183db08dd 0x3841634205840a 0x1a0a1edc3870712) (w 0x1142cb46858722 0x384157848d0996 0x165e28a8389070e 0xa5a345c5c90a41)) (q (w 0xabc205468f8486 0x1a4e05184ca8d23 0xc622cbc597094d 0x145234ac3170042) (w 0x1a6634186978486 0x76154801d0545 0x18fc12880190559 0x18fe33a838684a3)))) (q (q (q (w 0x8fc23d83950d05 0x13c23b82ab08f2 0xaec15b848d0452 0x13a428882af0572) (w 0xcac2cb404f8a3a 0x96418b42b98642 0x7412d45978d2a 0x96c153401d8546)) (q (w 0xdda12dc46d06de 0xce422b46758642 0x1a6e19c83868d2b 0x6ec0de801f023d) (w 0x8340cd850a8d3b 0xfd411e469f840e 0x144c28f82050d43 0x1a8e1738456840b))) (q (q (w 0xfd411e86a585c6 0x1a9e10285130a3e 0x14541ff86910039 0xfd411e82d70cda) (w 0x14943538529078e 0x8141f885130a3e 0xbea354c51b0a42 0x1a9410246ab8486)) (q (w 0x102c02785248d4b 0x19b428a827b002a 0x14943528529078e 0xfc41ea841309d6) (w 0x8f416c82e107ba 0x81428f85130512 0x13e28d86a90a42 0x7216cc0c306f1))))))) (q (q (q (q (q (q (w 0xa341c343dd87fe 0xce4352c23d051e 0xbec28b46a985ae 0xc8417d46ad859e) (w 0xb3c147828d070e 0xb4435146af8a2e 0x1a5c35746a3847a 0x145234bc51707fe)) (q (w 0xc8434b801d0d56 0xa24147828d070e 0x1aa428b82cf0d46 0x147c2898205009e) (w 0x10ac2d6401d8a42 0xb8c17283868d2f 0xfd428f8513047a 0xf1c3488205009e))) (q (q (w 0x7429483f10a4a 0xb5c350401d8a42 0x13e10285130a3e 0x81c106865b0a15) (w 0x11e423f46918996 0x69c114842d08ee 0x102c225844f056e 0x81a0d3c3c70792)) (q (w 0x69a15bc20103ca 0xb9c22b85290c32 0xfd411e82e105c6 0x147c28e8511009e) (w 0x8141f884130a26 0x1232027c5250a42 0xabc33b838f01c2 0x129c205836d0a2a)))) (q (q (q (w 0x14a41e382fb0656 0x8f435182e305ca 0xfc4289851f07ea 0x90c2928205059e) (w 0xdac28b836d0a2a 0x148400e804f0a36 0x13e1588374803b 0x11ba070c0670379)) (q (w 0xb8600e81a787fa 0xef21c7c3cd08b1 0x95a1e4c3cd0226 0x10b61dd83bd0046) (w 0x11fe1dd85b10785 0xc3c28b861905f5 0x8fc10282cf05c2 0xe5c1fe86a708fe))) (q (q (w 0x1a922d8c51f003a 0x147c18782d7060a 0x682182c2050a26 0x10941f78467039a) (w 0x8dc17382e504fa 0x8407e81bf05ba 0xf4c0938003000a 0xb841b6842d04ae)) (q (w 0x81428984eb060a 0xe5c1fe86a708fe 0x16c428d851f003a 0x118c1ab8374803b) (w 0x165c190801d085e 0x149428a82b10a26 0x165a0d0c46f07fe 0x68428d83390ce2))))) (q (q (q (q (w 0x30c1bb41a18a26 0x115c1ab84bd0642 0x132c217865506ce 0x740d0836b0a36) (w 0x68628f8513047a 0x1452102c12707a1 0xc841ee851b009e 0xd5c143828b06be)) (q (w 0x8f4217865508ae 0x14940d0851f0a26 0xcc12d41a1803a 0x13c0a085150006) (w 0xc841f5851b039a 0xa1c145835f0c36 0x1194213845706ae 0x684236842f0caa))) (q (q (w 0x144c11e801d09d6 0xd3a027c5250a3e 0x68618b831f00fa 0x8a2170c2bb0919) (w 0xe44211430588ee 0x16c6341852887bb 0x16aa30dc2430759 0x8fc15182ad057e)) (q (w 0xfac1f38391075a 0x741ff827704a2 0x94628f8513047a 0xf1c1c883130845) (w 0x189a151c5250a42 0xafe1ba85ad06ae 0x14542cb82b10642 0x144c00e851b04a2)))) (q (q (q (w 0x14940278529078e 0xc8422542518a42 0x118c21586710b2e 0x144c00e82510b86) (w 0x13c29483c70a3e 0x1a0a128c5210a4a 0xa8e28a82430546 0x14a429086190ce2)) (q (w 0x16b429443758a2e 0xb0c07181768c4f 0xe1c1c484a7055e 0x14a431383210656) (w 0x170c231842b0a2e 0x7412883750a36 0x147c289823d0a42 0x6f20bbc525009e))) (q (q (w 0x5241f9425180fa 0x102c208832f065a 0xf1c28e8511057e 0x148414085250562) (w 0xdbc28d851507aa 0x11920a4c52906d6 0x81c1898427039a 0x11b41e3827707d6)) (q (w 0x149429086190546 0x9de0a485170a52 0x11e423d83950759 0xca4191822908ee) (w 0x170c231842b0b5a 0x146c1b685150486 0x1474274851104ee 0xf1c14083d50826)))))) (q (q (q (q (q (w 0x145c29085250a52 0x8f402781770292 0x13e00e851f0a26 0x165a0a4c0c906ed) (w 0x11414c41778672 0x9de1bf82168453 0x29c051850f0a19 0xa8e022829a814f)) (q (w 0x115a15fc2d108ad 0x7432a831385d6 0x1722196c04f0862 0x144c33885970c32) (w 0x10ac19685290a42 0xf9a197c04f05da 0x8fc14f83ff0d0a 0xe1c28983170b2e))) (q (q (w 0xdd6195844a853f 0xf6c29284a7078e 0xa7c28b846f07fe 0x8dc00e832f0a36) (w 0x10ac290832d0a52 0xa7e02782f105da 0xa7c02782eb08c5 0x38c100432f803a)) (q (w 0x11de34f84ca87b7 0x145c274c3c70c35 0xffc28a85970a4a 0xcb429485210a26) (w 0xcbc14f84230722 0xec13e429f88de 0x14361f483e7065f 0x108a287c35d08c5)))) (q (q (q (w 0x145429082430d0a 0xf8a2e4c5170a52 0x1864231835706ca 0x17241b684cb0a36) (w 0x74027832d053e 0xe4434c852087c7 0x14a4289836d0a1a 0x1864345450d88da)) (q (w 0xf8c215850d0a36 0x14a414f82370a2e 0xcb600e804f065a 0xd941ab82d90979) (w 0x132c29282b108c6 0xdbc28d8515086a 0x13c14f832d06d6 0x170c231404f803a))) (q (q (w 0x3ec1e9864c853f 0x16ec00a8141033a 0x10c423f832f04a6 0xec2148423046e) (w 0x7340a6814084a7 0x147c275825285b3 0xa1c23442538a26 0x144c28f8253047a)) (q (w 0xff41f3803b05b2 0x13c2f883970852 0x802027c4eb003a 0x106c14f425381ca) (w 0x13c28f8513003a 0xb8c172863e85b3 0xffc28a846d009e 0xe1c19086ac865b))))) (q (q (q (q (w 0xcb411e8287050a 0x11b402785130a3e 0xffc28a85170486 0x148400e83ed04de) (w 0xae4227432d85b2 0x5040de81e5038a 0xb741e3800b00ce 0xb9c20f814d0a52)) (q (w 0x170c14f84690caa 0x13ac28b8243065a 0x13c00e85130a3e 0x1454292846d0a42) (w 0x1a5c14f414187fe 0x1a6c1c385290642 0x741f68287050a 0xb64292846d0a42))) (q (q (w 0x13c0a082d7047a 0x1a420e2c51f0a26 0x132c106850b0cbe 0x81c09f851309d6) (w 0x6ea0a0c141038a 0xe6a0e2c1bd003e 0x18430442b9844e 0xb6607a839880c3)) (q (w 0x4720d2c0f30349 0x89416e411d81de 0xcb61d4844285bb 0x95a197c0f50739) (w 0x3cc0d142578442 0xb7e11282de8347 0x50a0a2c0f10289 0x88c13e414381e2)))) (q (q (q (w 0x486077812084fb 0x9fa12cc22104b1 0xe9c1fd427f8446 0xe6e1d283d08733) (w 0x11c21cec3a507a5 0x88432b43d181ea 0xf8e1d4866487a7 0x10e2076c0ed0729)) (q (w 0x3c40a3439580f2 0xfee26485fe828f 0xc12000c21d0001 0x3bc00a421d88f2) (w 0x3d607a801481df 0x52078c0f10029 0x3e400a40f381e6 0xc16264801481f3))) (q (q (w 0x5220dc5010029 0x141400a44318a0e 0x110e28480148873 0x52238c5030029) (w 0x1c08340158916 0x360068106800f 0x41a008c011020d 0x87c076410789ea)) (q (w 0x15f427f40ed873e 0xe7e11382d8843f 0xf42197c3a3065d 0xb9c1f143d18746) (w 0x3d611380f487c7 0xe62083c57d020d 0x134c1824479851a 0x106e2bf841a860b)))))))) (q (q (q (q (q (q (q (w 0x10e2218c5850861 0x161c22144398b06 0x11c62c084708887 0xa7a00ac4950029) (w 0x74027823d05ce 0x16c2245c51f0a26 0xeb419083c508a6 0xb3c212839105f6)) (q (w 0x87217dc521009e 0x11ba10ec3290646 0x2f414e41418282 0x1a6205ec3550602) (w 0x14841b5851706da 0xc8c23d80ec8647 0x147429285ad043a 0x14841b585170a22))) (q (q (w 0xbec215842f0a52 0x1b414083d50826 0x13c245823705ba 0x145c1b685150486) (w 0x3b6290814106d6 0x6f408e4141834e 0x1b412b83c3024e 0x8dc16e800500ce)) (q (w 0xdac1b6842d04fa 0xff41f3803b0282 0x13c07683970be2 0x1a3a00ec513003a) (w 0xb6433e404f84e6 0xa7a076c01d0a26 0x144c1e3840b07e2 0x149435185290a3e)))) (q (q (q (w 0x144c28f823d05ce 0xb8c1c382af0a42 0x147c11e80ed05ca 0x11dc21240ed8a26) (w 0x47600e851305b2 0x506006800701e5 0x144c16c84770851 0xaf4204421d803a)) (q (w 0xaf601b81428503 0x2b217dc6930979 0xca60ec8323806e 0xd5c1b082fb06a1) (w 0xa041678519070e 0x74076821d08de 0x147c28985c285f7 0xd3418381bc86c3))) (q (q (w 0xd841c5866f07b6 0x2c035861e869b 0xce416e820706c3 0x11bc14082fb069a) (w 0x107c0768237003a 0xd52076c11d043a 0xb9c214411d84e6 0xb3c33e421d884a)) (q (w 0x90c13984cb017a 0x10a41b082dc817b 0xb6405e8477040e 0x145c1b685150a26) (w 0x3b428c852106d6 0x143a05ec01d0a46 0x9cc1c883d707e2 0x8f42918519086a))))) (q (q (q (q (w 0x3b600e85130a3e 0x1454140c40308dd 0x8f433e80bd01da 0xe6205ec5130a3e) (w 0xd74287846702aa 0x147c11e80bd05ce 0xf7205ec01d0a26 0xfc41aa83d7059e)) (q (w 0x10d4233850f014e 0x144c28f823d0b86 0xdb428a82730996 0x7429180bd0a32) (w 0x2f603382dc814f 0xaf2076c2b50451 0x11a40ec81d707f2 0x81c23b82b706be))) (q (q (w 0x115a00ec0a7003a 0x79423440a786fe 0x1fc04086068453 0xbee09181ba85b3) (w 0xc021a6c2db063d 0x147c2bd435f80e6 0xbc418943618a26 0xe2e03a82fc8627)) (q (w 0x129c26583978656 0xb1e12982c6875b 0x8041ebc2b7042d 0xe24163838687bb) (w 0x132a163c36106d6 0xf6c1d6438b8716 0xeb600e852705a6 0xb9c216c2b708cd)))) (q (q (q (w 0x145c16382a1062e 0x8f41c3846f075a 0xa861b085130a3e 0x145c26582d3072d) (w 0xf6c25382a106d6 0x14a41ee801d0a4e 0xb1e1c585168543 0xb1a1c5c01b01dd)) (q (w 0xb4c1a084a70642 0x147c11e83330a2e 0xa8400e85270a26 0xa8616986aa803b) (w 0x86a00ec01d0a31 0x632163c4490c92 0xcce10d821702a2 0xb1e22582c7089d))) (q (q (w 0x115a1a0c36d0ce1 0x10ec21643978876 0x144c28f823d06c2 0x1b4070401d803a) (w 0x11a40d8832c81c3 0xd9c11e436188c6 0x19c16f436586ca 0x10521d6c31d062e)) (q (w 0x92c1dd43db8722 0x10d416b842287bb 0x65421b8424885b 0x1126030809a886b) (w 0x112e1e182610779 0x76a227c2b106f5 0x65c212447b83ca 0x2ac0ed448b886e)))))) (q (q (q (q (q (w 0x76a264c13f092b 0xeb2275c1e1026e 0x6ea27ac2330496 0x79410b44ff8336) (w 0x27c02f80708a03 0x9cc14c409d813a 0x141615883788a07 0xa6a126c24d0639)) (q (w 0xcd411e4507807e 0xf2c1ee43358676 0xd241a1823c87bb 0xd2621e84548687) (w 0x14261fb81eb08d1 0x143621e81e708cd 0x75c0ed80690345 0x143e1fe82b88347))) (q (q (w 0x72288c1990381 0xeea00ec233046e 0x10cc22b43098612 0x14760cd81d88867) (w 0xe6a2bdc1e10429 0x10ac22a457d8256 0x16061fb84648aff 0xde2229c26708a5)) (q (w 0x7622c2c2bb01a2 0xfd41b045878362 0x91c1d64361847a 0x8cc1b445ad8466) (w 0x17260f281d68b63 0x17c616d807f0631 0x10622ffc0c1042d 0xdbc2374609831e)))) (q (q (q (w 0x18fe11b83988c4f 0x115a326c2d305f9 0xd641a94655887a 0x195e0a9846486a7) (w 0x63232fc4770a4d 0xaec1bc46658246 0x19f61e284108cef 0x19e00f806701dd)) (q (w 0x150a341c13903b5 0xd641bc41c98392 0x1a2e09d81dc8d0b 0xdea347c03701e1) (w 0x342e74691864e 0xd42349c5390022 0x1c349469786b2 0x1a6609d81da8d27))) (q (q (w 0x119a04ac0e90129 0x43c1de469b8352 0x2f617180bc8d3f 0x75a142c28504fd) (w 0xa2413e42e3832e 0x1a4a350c3ef07d2 0x7bc10b46938a72 0x1a8e087816c83df)) (q (w 0x1a60ed806903ad 0x1812352c0d10975 0x1042353c1730212 0x19407946a982fa) (w 0xa1614282aa8d57 0x9621d8c3930761 0x1ab618f831904be 0x5ca357c117037d))))) (q (q (q (q (w 0x18aa358c0f101de 0x184c2d146b3856a 0x11940a983988d6b 0xe4c20a46b7842a) (w 0x1aa615a86a88d73 0x1222151c2b50545 0x125a024c0470092 0x10e02484d50086)) (q (w 0x125a024c2430535 0xad420846bb8562 0x83c10584cc8d7b 0x114e13284528417) (w 0x197a325c4010c95 0xd5c114465f841e 0x60c0bf80068d7f 0x60c0bf81408d83))) (q (q (w 0x1b1626e80108d87 0x1554006800709e1 0x17062e084cc89e3 0x1c07880ef02d9) (w 0x32363c107001a 0x1a364c30509ba 0x1b1636286c909ba 0xe2a349c693041a)) (q (w 0xe2e0b7816d0062 0x14aa364c2d306a1 0x13c2365c20d0412 0x1b2c2e044f18022) (w 0x1b3613983528d97 0xe2a105c20b0cdd 0x44363466f80d2 0x19be33781da8d8f)))) (q (q (q (w 0x137436386cf8262 0x80c0ff46d189a6 0xb4c20b41ff8b6e 0xb9416f441789b2) (w 0x1194178832c8b6f 0x13ca36ac4690da7 0x4e400386d78022 0x1b5a36cc56b0262)) (q (w 0x1b5e2b58007001a 0x1b3236dc2730acd 0xacc28146cd814a 0x16d62da85448dbb) (w 0x1b7e2b682430ac9 0x7ac1fb86d30a11 0x1b860f581a28da7 0xe62319c6330659))) (q (q (w 0x119c23286e3851e 0x1b9e0a783988dcb 0xace15982bb0b15 0x15c22c5c3590d91) (w 0x1aec1bd46698cd2 0xf4421246bb8cb2 0x16e42da46e988de 0x16e615a829a8b6b)) (q (w 0x16ca375c40508dd 0x58c23746ed8662 0x1bc620286ac8ddf 0x702379c2cf0239) (w 0x100435046f5822a 0x1bde1fe83c08d43 0x119237cc13503b5 0x11c14d46fb885e))))))) (q (q (q (q (q (q (w 0x85a023c243056a 0x4ec37146fd83be 0x75a371c46708ca 0x13b410d46ff83ce) (w 0x86c0ff44ed842e 0x1c0e37e86c48e03 0x82c380818302fe 0x834276470183fe)) (q (w 0x5640e581ff0e02 0x83418244ed8416 0x4ec35045cf8b9e 0x11d620084748d43) (w 0x14da380c13b07dd 0x138a382c4db041a 0x113429fc53f041a 0x1c1e0c18692889b))) (q (q (w 0xb0e16182c50479 0xb1600c801f02e1 0x6fc0dd86ab08da 0x3ec08086d08e13) (w 0x1b460aa81530802 0x1c2e0cd81eb03ad 0x115422b82690409 0xb2411882ca8e1b)) (q (w 0xf6401b81d88593 0x5b2165c1ad0362 0x1c3e236814f02a6 0x135a388c1e50429) (w 0x79c232471385a6 0x15dc20a4715887a 0x6ec26f818f0e2f 0x5de1b581768e33)))) (q (q (q (w 0x134c160c43b0581 0x13c270471b89ba 0x132c20083e6809f 0xb0c11e8043051a) (w 0xa5c14d826f0876 0x99c15784dd09a6 0x10e15c871b09aa 0xb7c1d6800504b1)) (q (w 0x5de0bb836b05ce 0x135c1218043009d 0x99c15784d302ee 0x1c6c26a84df08a2) (w 0x13e0a886c48087 0x454182862302dd 0x6ec02686aa82ef 0xa9a14bc171037e))) (q (q (w 0x139a152c2a508da 0xc84153c32508b2 0xb0e201839a855f 0xa6a30cc6190a35) (w 0x99c1ce4245848a 0x1c760e586ca8e37 0x181436281090bed 0x85c10d81510bae)) (q (w 0x135c18b823f09ba 0xb9422b84e70656 0x1374251823d05e2 0xe3438e820909a6) (w 0x11ba1c4c3210712 0x8d410d82170bf2 0x13a11ac71d0712 0x115c10b821b0362))))) (q (q (q (q (w 0x135c19584e7009f 0xc8411a836b0946 0xcac25942358412 0xc9c2cd4389864a) (w 0x12c21c4c3890972 0x128a1c6c58f0662 0x13c27384db0662 0x13e1048321046a)) (q (w 0x13c11ac1830435 0x1b40d2404f8b9a 0xe6a258c1ad083e 0x100423744b984ce) (w 0xe241c685928b1f 0xc6425881bc8713 0x164e20285fc871b 0x98618b82610b2d))) (q (q (w 0x166e0d6842f0349 0x8522fcc39f0851 0x1c7e0bf85fd83ea 0x6b421781a50022) (w 0x61c31484888e43 0x18a610a84e302ea 0xa5c019c03302d9 0x39c362810b0c1a)) (q (w 0x134c109857903ea 0x60c0bf86c4852f 0xa5e21e8297042a 0x12c417385ef05bd) (w 0xf441c6826100fe 0xa5c2368407080a 0x139c26b845708b2 0xc8426d8331064e)))) (q (q (q (w 0x692130c4a309a6 0xa5e0df81bb00ca 0x42c173c71f0d89 0x10bc21e8297071b) (w 0x72c38e832108ae 0x1b122f7c2090b9a 0x1812391c2970216 0x6ec11f8109022e)) (q (w 0x1c8c22081ad075a 0x1c7c1b582090396 0xc5c31b85968883 0x42c0c181bb0962) (w 0x11bc3628407080a 0x134c0e58441086e 0xc5e38f836b0412 0x135427086f30845))) (q (q (w 0x11bc203840107a2 0x82426981cb0e46 0x65437444418e3e 0xd741cc846a8963) (w 0x11e4235435d846e 0x194c26a446b870e 0x170c125824709be 0x134c1ae83ad08d6)) (q (w 0x5d4271836b09ba 0x7c410a84b10b1e 0x134c38f83170882 0xdac10484e709b2) (w 0x139c19584d70497 0x122425183210bde 0x37425d80a501ca 0x72c0fe871d04c2)))))) (q (q (q (q (q (w 0x82426c85cd009e 0x1b12027c1cb040e 0x60c0bf826183e2 0xc5e07182170436) (w 0xa426b826b054d 0x26404f807900fa 0x5fc0c386c5035e 0x136c10b821b0306)) (q (w 0x5da04cc321062e 0x138436286c30266 0xb7c36681950842 0xdbc03684d509b2) (w 0xc6c0de81bf08da 0x139c19284d7063a 0x9ac013826308b2 0x136c26e84d30466))) (q (q (w 0x36425d8321062e 0x13441038099011e 0x8240e585c103fa 0x4540144027809e) (w 0x23c01381bf0216 0x1344103809901be 0x72c2e0804f03fa 0xdbc12c40278412)) (q (w 0xc9426b831b0632 0xba417a845709ce 0x45c08a80610466 0xc840df81bd0136) (w 0x18a40d882e680db 0x3ec2178722811f 0xf1422b808f01fa 0x135c19282af09ce)))) (q (q (q (w 0x364013806d00fa 0xc8418b84db0132 0x82426885c1009e 0x9e0e5820703fa) (w 0x5c2027c13d0b79 0xa4401e40338066 0x4ac093817080db 0x8c413f8178811f)) (q (w 0x26e10684e08133 0x7640ed81390d55 0x4ce09d83d8813f 0xf420bbc227065d) (w 0x8940334179844e 0x2f618380bc80cf 0x8120d7c06b0b6d 0x10042f64205874a))) (q (q (w 0x96606f86868467 0x1a8a0a0c0110281 0x20437a4263880a 0xa461b785ac84d7) (w 0x1b4a153c46d0de1 0x100402742af8202 0xb7e309870c809f 0x16602c800300b5)) (q (w 0x16e04380050111 0xf9c1f4803b04f9 0x2260838140810f 0xa9a0a0c33b0521) (w 0xe413f4291880e 0xa9e2aa84f084ff 0x852020c0410489 0x1c24237424583e2))))) (q (q (q (q (w 0x21a173c3050026 0x47a043c239074e 0x6fa174c1a5000a 0xcc17383178032) (w 0xdec26d42e782e2 0x6ec08b82048657 0x6c40d4845508a6 0xcbe08b82de840b)) (q (w 0xd76013807305fd 0x1b121d6c1cb040d 0xcbc08581b103ea 0x173410a83ad05ce) (w 0x2121e8c71d0412 0x108c0488307860e 0x6a40d2842f08ae 0x6fc0dd831700ca))) (q (q (w 0x1c740e5817902d2 0x127a0b4c1cb040e 0x10861bd86bb0566 0x69400183070845) (w 0x1940d4814d028a 0xcbc04881bb02d6 0x53610d821508ae 0xe3403f859b0375)) (q (w 0x5e40a681b10412 0x86c0b482070802 0x1c7410a81cb07a2 0x5a633d84d6829b) (w 0x137c0138073029a 0x81c20384d5080a 0x5361e882090396 0x6f4197810b0e41)))) (q (q (q (w 0x1ad4103814d037e 0x53638e84450396 0x17320d2c32f037d 0x112c1ce414d829a) (w 0x6fc38e4307877a 0xe7635581ba871b 0x5c4019838d0032 0xe3638e84050c06)) (q (w 0x6ec00c80650609 0xb9a1e8c171037e 0x5a2173c71d0412 0x1cc10484d5004e) (w 0x112e2bc80e682d3 0xe1431e845f0525 0x29412584410702 0x122422580dd0976))) (q (q (w 0x53426e846d03fa 0x85438e81bb0352 0x82426c82e70b9a 0x12ec0528352829b) (w 0x53407280db09b6 0x13842e684d904e6 0x101c10484d50802 0x3c016803b05ce)) (q (w 0x1f403f8081060a 0x101c38e816b02d2 0x8241c684df05ce 0xad428184d8814b) (w 0x1fc182804b0912 0x135420084e10e3a 0xfc10484e3080e 0x536052801905ce))))))))) (q (q (q (q (q (q (q (q (w 0xad426d80e50911 0x39419541698562 0x5a406080270912 0x108426d41fd8412) (w 0x1740608209004e 0x19400c808480bb 0x6fc0dd80a5029a 0x7f402e80e30e3a)) (q (w 0x101c10484e309aa 0x173410d85cd05ce 0x1c7c130821480bb 0x82438e805d0216) (w 0x16cc251405d8b9a 0x72c02e8206814b 0x5361db842480bb 0x12220e5c1930371))) (q (q (w 0x82415d85cd030e 0xd520fec3ad00ba 0x144182424b85a6 0x14c241426180a6) (w 0x101c2f942e7880e 0x122415a84d50657 0x7f42e684db030e 0x7f61d6805d0412)) (q (w 0xe6c22c803b0d4d 0x91c127830d060a 0x60c38e820900fe 0xeb4203805d0b9a) (w 0xbfc26b403b847e 0xaac154823f0076 0x1cc20380270412 0x6ea01dc3ad05ce)))) (q (q (q (w 0x58413082478326 0x60c0bf86c50076 0x1c74104805d075a 0xb7c302403b8b9a) (w 0x6fc0de8109035a 0x60c0bf86c50d5e 0xeb42e6820900ba 0xaac11f824f8e3a)) (q (w 0xaa61d6803b080e 0xaa40b081cb04c1 0x60c0bf86c50076 0x1c74104805d075a) (w 0x9e435b403b8b9a 0x8fc18282a504f6 0x4540d481ad0326 0x6fc0de824f02c2))) (q (q (w 0xeb40c1817f0d8a 0x8242e6871d00ba 0xf1c1a484e68397 0x7f40ba8411078a) (w 0x17340c1817f0d8a 0x137c104805d075a 0x8241d6871d022e 0x65432684e484f3)) (q (w 0x72c03982790376 0xec1b784d909ae 0x60c0bf86c5004e 0x1c74104805d075a) (w 0x176c26f403b8b9a 0x93a0e5c23f0486 0xeb435784df0486 0x72a127c71d0412))))) (q (q (q (q (w 0x5d4127835d0cfa 0x82402e83ad03fa 0x1f405241cb8e3a 0xeb40c38489004e) (w 0x1c742e6820900ba 0xf1c22a84e6814b 0x6b4208824f878a 0x5d435781bd09be)) (q (w 0x60c0bf86c503fa 0x1734104805d075a 0x72c26b80a50e3a 0x141c32541cb8412) (w 0x6540c9830502ee 0x176c0dd823f0042 0x101408b83bd0d5e 0xeb40c1817f0d8a))) (q (q (w 0x173438e820900ba 0x85c1bf86ee84f3 0x6b40d884590376 0x137c1e3824f09ce) (w 0x5fc36281fd04f2 0x1c7402e83ad0306 0xec26a81cb09b6 0x10441e285cd0412)) (q (w 0xee02e81fd02ea 0x2140bb82f706c1 0x64c0d580e30706 0x85c0108195035a) (w 0xc1c2ed825d0376 0x45c2eb86030d5e 0x5fc36284dd080a 0xec38d871d0412)))) (q (q (q (w 0x173402e83ad0306 0x97625784de8397 0x1740fe81750396 0x9720e5c20909ce) (w 0x1740ba871d022e 0x82427381fd075a 0x9c2ff837a84bb 0x173410484db03fa)) (q (w 0x1b1412e81bb0352 0x72c0c1871d02fe 0x8241d6805d0b9a 0x136c052834a804f) (w 0x11641c282650122 0x45c19784b9087e 0x81410b81bd0376 0x5fc36280270076))) (q (q (w 0x82402e83ad0306 0x115201dc5cd0e3a 0x9c01d81ad0cfa 0x5fc36281fd02ea) (w 0x82402e83ad0306 0x4435840278b9a 0x60c08386c1001a 0x44221403b82fe)) (q (w 0x1762d18007001a 0x9e104802709c5 0x2b2052c1390cdd 0xc40ed41a980c6) (w 0x7840ef86c68397 0x81603181d883fb 0x762104c20f0609 0x404308825d857a)))))) (q (q (q (q (q (w 0x824303427983be 0x1c00680110413 0xaf60a781d68553 0x3d2173c0050159) (w 0xe8c003800d0022 0xbfe0c8808885ef 0x15ea1aac01101dd 0x42c0fe435d82fe)) (q (w 0xe1610a816d06c3 0x18441c6c15b0429 0x7341c243ad83be 0x3fe07f8183042a) (w 0x12fa04dc09b0a79 0x14d21c2c4bb041a 0x8521dec4d9041a 0xe405644118306))) (q (q (w 0x1352210c06903b6 0x123a212c531041a 0x13b40b482b5041a 0x5a60ff853f0d96) (w 0x1b2c34981310345 0x83429d443f8416 0x1004337444189be 0x39438244438276)) (q (w 0x1b2c27682b102d2 0x1c0a0b4c1ff0a7e 0x122410d818b0312 0x34c26880c101a2) (w 0x112e28284e281a3 0x114e17f81e903b5 0x772235c5930571 0x143c1f6445388a6)))) (q (q (q (w 0x62c17f43ed87d6 0x161424444798312 0x13fc00f81bc8907 0xbfc0de44b18336) (w 0xe261c483768973 0x164c00c80350609 0xfa438582b90d5e 0x133c09d86d10466)) (q (w 0x75225fc401004e 0x9840cc851100c6 0x101c0b6817302a2 0xc5c02b41d58262) (w 0x7540b981db0062 0x196426d40578262 0x193426c41d586fe 0x1af424444d389ae))) (q (q (w 0x141e018830489e3 0xe6e1cd826908ad 0x138627083930c49 0x10140eb84df031e) (w 0x120427281530802 0x544098817f03fe 0x1382287c027099e 0x13940c782b50c56)) (q (w 0x12040eb84df09aa 0x57c202840709c6 0x7fc01384cf0802 0x1c62270c1750402) (w 0x119c215832d0792 0x5dc1cc8237051e 0x13fc27280fb01fa 0x194211bc027099e))))) (q (q (q (q (w 0xf261f884e302ea 0x4ec23a806904c1 0x135411b8027099e 0x7fc08584e10792) (w 0x6640dd42378402 0x13861e384e28793 0x6be1f181af08cd 0xcb21f1c1eb0d89)) (q (w 0x14ee37286d50c7e 0x794372842b0899 0x82c01384cf0e3e 0xc1c26f444d83fe) (w 0x139c26681c7089a 0x10dc0bb815f02b6 0x1c7c34981e50dca 0x4ec0ff87110306))) (q (q (w 0x71e1058027099e 0x57c183c15b060d 0x794372843702ee 0x4ec0c1871f0d26) (w 0x82c01384cf0e22 0x12bc220444d83fe 0x38c38282bb089a 0x14fc27681c70946)) (q (w 0x1c440c3848902ea 0x82c0ff8027099e 0x13d438941c789ce 0xe042e1837d077a) (w 0x106415c822709ba 0x10841f78391031e 0x76c23384ed015e 0x13941ec86e50802)))) (q (q (q (w 0x1a4c0f281d7032e 0x133c38881830e3e 0x11360ff820b004e 0x1c1432c84470c51) (w 0xfbc1c88415089a 0x2bc20084e50842 0x119c372818f032e 0x71c1ec81db03ae)) (q (w 0x13b4060853f09ce 0x60c38f869303ca 0x133c38881870912 0x71e10581ff004e) (w 0x4ec22686770e09 0x10f428686e506ae 0x60c3498489038e 0x794388871f030e))) (q (q (w 0x82c276853f0182 0x71e01384cf03fe 0xe46004800f0609 0x138c10a81890905) (w 0x164c1c7820105fe 0x71c01384cf09ba 0x111c38b84de888f 0x63c0e3848109ca)) (q (w 0x19fa223c027099e 0x10ac1f684470642 0xa3c068803108ca 0x12ec21084d9015a) (w 0x75c26e8365047a 0x12041ab80690722 0xc4c01384cf03b6 0x1b2426c40d1838e))))))) (q (q (q (q (q (q (w 0x139419d844789ae 0x76c05081c70902 0x3441ab8027099e 0x4542878056889b) (w 0x85c0ab82010302 0x2ac05780b1060a 0xda40e38027099e 0x115c1e7845d05fe)) (q (w 0x1a426e844d08b2 0x9c26781db03ae 0x8c41b981c70626 0xfb438b405781a2) (w 0xf2c215845d09be 0x10841a2845908ae 0x15c26d85c306c6 0x71c24084e509ba))) (q (q (w 0x1a41c881d7031e 0x80202bc027099e 0x11b40a9857b0cde 0x99c1e7838705fe) (w 0x1c5a058c46903ae 0x55e27280d187ea 0xfdc38b4313831e 0xc4c11e83cf05fe)) (q (w 0x120427284dd08b2 0xe440eb818f038e 0x119c21d842b00d2 0x9c267805708d2) (w 0xfbc1cc431389be 0x135c2c584d886e7 0x71c24084e50676 0x133c25d81db0142)))) (q (q (q (w 0x34411e433b804e 0x63c27284dd0676 0x10ac034839103ae 0x15c23484670876) (w 0x133c0e3848109be 0xa92068c313004e 0xc01884d50bea 0x135c26c80ad0542)) (q (w 0xce41a28289051a 0xc8406884db05a2 0x13940ed84dd0626 0x1a41c881c70902) (w 0x9c267805708d2 0x6c18b40d189be 0x99c13284588627 0x92612482a484cb))) (q (q (w 0x2c4271866d09b5 0x8f41f88459078a 0x11a421584df02ae 0x137424081d7031e) (w 0x119c21d80690722 0x71c01384cf00ae 0xcd415084d68163 0x139426e80b10642)) (q (w 0x136403481570722 0x11a4233842b09be 0x12040eb818f00ae 0x2c60e38027099e) (w 0x92426b826f0495 0x99405884d50282 0xc140ab823d0626 0x137c06880ab09b2))))) (q (q (q (q (w 0x71c24084e509ba 0x76c05081d7031e 0x10ac23480690722 0x133c02b84670876) (w 0x105c26b40b1804e 0x346201846f06de 0x30423c86590911 0x80410b821509c6)) (q (w 0xb4412f84db0bb6 0x8f41e584590642 0x71c01384cf09ba 0x84186825682af) (w 0xe3c08981bf077e 0xfd417f8177079a 0x3440ab823107f2 0x11a4215843b0162))) (q (q (w 0x63c1c8805708ce 0x12040eb806909ca 0x9c26781c709ba 0xf0418583d280af) (w 0xe3c130801908de 0x1942c98405079a 0xadc08581bb037e 0x15c0f381eb0d8a)) (q (w 0x2c60e38027099e 0xa4c26c80430591 0xc1401a802b0096 0x5b40b584070032) (w 0x4ac22f8461047a 0x116422b8397079e 0x1941c884ff09ba 0xadc08581bb037e)))) (q (q (q (w 0x15c0f381eb0d8a 0x2c40e38027099e 0x12c35484888057 0x101c00c84d5060a) (w 0xf14095816d02d6 0x19427181e509a2 0xadc08581bb037e 0x15c0f381eb0d8a)) (q (w 0x10e0e38027099e 0x133c01a82330e2d 0x212068c4e5004e 0x1c5a0abc339068e) (w 0x139418280d108ea 0x63c0df806509fe 0x1b1415b810b0376 0x9c26781e703d6))) (q (q (w 0x117c21580b109be 0x15c0e3804308aa 0x139404084d28087 0x1cc01384cf09fe) (w 0xc8402181c7037e 0xadc362810b0056 0x133c02b81e703d6 0x18b2015c1c7004e)) (q (w 0x5ca021c1dd0062 0x2c61898057822a 0xca021c04303ad 0x18c0ee40d182a2) (w 0x8f60cc81bd02a3 0x71a124c1e707c5 0x92e01384cf047a 0x141a12bc19903ad)))))) (q (q (q (q (q (w 0xfc420642678032 0xadc08582488527 0x71c01384cf0376 0xa8620083ee8493) (w 0x5f40b5804b0911 0x1004311417d82ea 0x12c27842c988ea 0x5ac0c284f085a3)) (q (w 0xc1fd84d505a2 0x42c0be824b004e 0x133c23d84d1038e 0x139c26f83c7004e) (w 0x15dc274417d8056 0x18bc23a84d709aa 0x5f418283130102 0x92c01584e709be))) (q (q (w 0x42c0df8027099e 0x8fc2dc417d838e 0x61426a85db0912 0x98c01f82610256) (w 0x71c125817d0b26 0x13740f582ff09c6 0x9240e781c70336 0xc120bec027099e)) (q (w 0x5f415b42498626 0x9c30784ce82fb 0x139a130c17d038e 0x75a131c02b09c2) (w 0xb4601384cf02fa 0xc5e29d81530da9 0x1c440ba82930da9 0x71c0be84810056)))) (q (q (q (w 0x138c1308027099e 0x852130c4d104c6 0x8dc244426382fa 0xbfc1f4838b030a) (w 0x71c26e84bf0802 0x133c0ed824b0722 0x8de100817d004e 0x63c13082110e2e)) (q (w 0x13941d582b905a2 0x133c0e3817d0902 0x99c3574211804e 0x98612581c70b26) (w 0x9260e380310491 0xefc25183c506e9 0x204010807909ae 0xac273811b037e))) (q (q (w 0x99e0e3821109be 0x98418b82630401 0xac0eb81db0322 0x5f4240821109be) (w 0x98e01384cf038e 0xfbc13380390609 0x98c0ed83fd0496 0x137c0be8027099e)) (q (w 0x75c0c783db0422 0x71c0be848109ca 0x111a108c027099e 0x11bc0df86f7062a) (w 0xd5c05083ef0572 0x10ac23380af0842 0x1204272821103b6 0x9c26781c702fa))))) (q (q (q (q (w 0x137c127840c84c7 0x48c095826307fa 0x119415783f105fe 0x1c440ba8317042e) (w 0x75c0c8842b09ba 0x5f401584810422 0x84601384cf038e 0x6dc356861b09ad)) (q (w 0x6bc26a816b022a 0x11b42038249062e 0x139c1e381910496 0x75c15c82370aee) (w 0x844100826109be 0xac0e3848103b6 0x6be0be8027099e 0x8dc0d783170715))) (q (q (w 0x84410082610572 0x6440ed824b0722 0x5f4015848103ae 0x138c01384cf038e) (w 0x7c03183048057 0xdc0e981bb037a 0xac0e38027099e 0x7640b382b682fb)) (q (w 0x71c01384cf0376 0x19920d7c17d0056 0x80410a814b08f2 0x135a108c1cd02ce) (w 0x137c26a8081008e 0x4fc1fe83ff060a 0x132c2718211037e 0x6641c881910d86)))) (q (q (q (w 0x73410a84790912 0x133c26e81af0056 0x66c29d81c7004e 0x8540a581c70322) (w 0x9c26781af039a 0xd9c05d42378056 0x21419c833501ce 0x9260488003005a)) (q (w 0x135c26f804709a9 0x50c04081a707fe 0x2440378249060a 0x8dc22c845505da) (w 0x63426584890256 0x138c0a586c308f2 0x5f42368215042e 0x6641c881cd0322))) (q (q (w 0xac0d78211037e 0x71c26e8027099e 0x4b41218688846f 0x20400b857709ae) (w 0x27c17f84df09aa 0x4ec0af8405080e 0x6fc11b82010262 0x6640e683910422)) (q (w 0x13740be81af0336 0xac0e38027099e 0x6ec04782fe825b 0xc120d7c1150626) (w 0x71c26e81af0c3a 0x80409c8131025a 0x5f40158027099e 0x133c30e81c6835f)))))))) (q (q (q (q (q (q (q (w 0x1052108c17d004e 0x64418b82378afe 0xc4c0dd8171031e 0x15dc1088305022a) (w 0x71c0d785bf09be 0x5dc2728139025a 0x9c26782010276 0x79c36241af8056)) (q (w 0x4c40e381bb0216 0x133c10081af039a 0x6f20d7c02b004e 0x45c0dd421180fe) (w 0x45c03385f88493 0x6bc0cd84ff037a 0x133c10081390276 0x6be01581c7004e))) (q (q (w 0x9c267817d0bcd 0x13ac0a3417d835e 0x6bc26e82ff0262 0x71c0be802b03a6) (w 0xf420a3c027099e 0x6bc09684dd0d86 0x51c08883910322 0x71c0be8199060a)) (q (w 0x6ba125c027099e 0x133c0be81cd042a 0x136a127c02b004e 0x11c26a83410dda) (w 0x92c0a184cb09c6 0x11e424480fb0056 0xe5425184dd035e 0xf0426f808109ae)))) (q (q (q (w 0x44409681bf0042 0x71c0be8199060a 0x93c0958027099e 0x3040ea4047828e) (w 0x116410b846f0642 0x138c096804709ce 0x51c095802b039a 0x6bc12784790912)) (q (w 0x9c26784dd02fa 0x73410a4047838e 0x66c0c8853a8223 0x4fc0e382b703b2) (w 0x4e42228037026a 0x9c267802b008e 0x5f60918710828f 0x6fc048830b0109))) (q (q (w 0xbfc095812308b2 0x7560ec8215042e 0x51c273846f03ca 0xc0058135006e) (w 0xac09681af008e 0x137401384cf038e 0x11e0f381d88057 0x1292096c5870cd5)) (q (w 0x1c25a800d0022 0x42c0df4147896a 0x71e0988068835f 0x92e008800701e1) (w 0x44006800709ed 0x10bc22a424f8b12 0x98e0f2846484c3 0x12ac26780750a99))))) (q (q (q (q (w 0x314064849a80eb 0x99e0068014818b 0x3400880070835 0x7c410b42938b3a) (w 0xb2c10280ee855f 0x6ec0de801f0362 0x80c01542d1835a 0xcee107802a860b)) (q (w 0x93c17f83ad0375 0x162410a835d0306 0x42c07f81ba86eb 0x11b40ef81e1049e) (w 0x158c21280270a96 0x3fe19d8515060a 0xe2e07281870431 0x158c28a80ff06e9))) (q (q (w 0x152c182833b084a 0x4d424040ff804e 0x66c213437583c2 0xe560c482188723) (w 0x10a1cbc1170e1d 0xa0c1f940438272 0xd1e1a384568507 0x876214821d05b9)) (q (w 0x153216ec1230241 0x10bc23343ab804e 0x52c0a983ea877f 0xcc16286aa8797) (w 0xb1608b86af0376 0x15f21e7c0330e11 0xf462f0826104d2 0xd261a4843d0735)))) (q (q (q (w 0xa5a1cdc43d0dc9 0xd41e543db8216 0x1b603680ba87c7 0xfce0048115079d) (w 0x114a1fcc1390929 0x14431743fb8156 0x100e05186c887fb 0x632206c05302e5)) (q (w 0x105e10a80fd0202 0xacc24b82b1093d 0x15ec0a5864e8567 0xb2e165800c8877) (w 0x7621e0c3cd0781 0xd2a05ac0b5015e 0x115c22a82eb04d2 0x4c40c0816e84d3))) (q (q (w 0x70c0e484a885d7 0x70c31c84ac8393 0x61408581708387 0x41c006824a888f) (w 0x4400680ac8497 0x17a40f5800c889b 0xaf60f582bc88a7 0xb460f382d108c9)) (q (w 0x6ea12ec25d03ad 0x1c006848381de 0x8ec1b485ca892b 0xbd4030423b8472) (w 0x22412581dc85eb 0x92c22681dc892f 0x127e282855a8937 0x12c410e85e901e9)))))) (q (q (q (q (q (w 0x7b40eb421d8336 0x12a633a8456894b 0x11a173c00305cd 0x126a023c00d05fe) (w 0x7a437c449b8112 0x1c0088266895f 0x79c0f5849684cf 0x12560448494892f)) (q (w 0x1bea241c0f30905 0x9420fcc3f703f2 0x71407844b5832a 0x106a25fc1d70bd2) (w 0x10e2266c00f0026 0x134e00680070022 0x92a26bc1eb0dad 0x9cc07644dd8296))) (q (q (w 0x30c065848681db 0x4040f886e4890f 0x41c008849489bf 0x1f422482508023) (w 0x121c35284888893 0x11436e8518890f 0x1454291848d092b 0x37c015833b0a36)) (q (w 0x126a1ebc20107ae 0x21e17b846d010e 0x4de09b84210795 0x6ec0e2807701dd) (w 0x78404343cb837a 0x4dc04344e183be 0x11b41b882510322 0x81c34084e1042a)))) (q (q (q (w 0x21e100820b07ae 0xdc403e817d037d 0x8041058087040e 0x4de15d8684810f) (w 0x5f60fa81f10021 0x146424084030a4d 0xcec2fd84cb097a 0x54c23483570296)) (q (w 0x85c06f8215031a 0x82c333823b02fa 0x4dc24c42bb8402 0x4de262858d0b22) (w 0x85c06080df0576 0x199c11d836f02fa 0x5f604382010416 0x12fc051858b0cbd))) (q (q (w 0x12f428c82b70c2e 0xcec2fd85130996 0x4dc100820b0cce 0xdbc0be8259090e) (w 0x21e1008667010e 0x21e043833b0a35 0x12b209bc26908cd 0x128a0bec0cd0192)) (q (w 0xe3a06bc0cd01ae 0xa5a12cc46d0612 0x98608983cd04c2 0x9a606480c30941) (w 0x9a425180cf0975 0x9a62cf84d2819f 0x11a215bc3310abd 0x92c2e442bb815e))))) (q (q (q (q (w 0x99e24e82668613 0x128a15bc2b70955 0x1212065c0cb01aa 0x32606584890192) (w 0x2dc05c82f300dd 0x32e23c869c816f 0x6fc18f80230d59 0xbce0a9821481ab)) (q (w 0x3d21d9c3b308b1 0x9e21ebc07f0102 0x2bc17342798322 0x41c00383548807) (w 0x2f42114007801a 0xd5632b86e4820f 0x41e21781070bc1 0xd3a242c1f50b01))) (q (q (w 0x97e18c831f04be 0x7d41fb86330909 0x38425880f0863f 0x10241f28661044a) (w 0x12040cd81d9006e 0x100c07840e183ca 0x1c4210cc2290432 0x62c06543e5862e)) (q (w 0x6fc09182fe8197 0x7942ec8711037a 0xfde22584d48317 0x52c0a7806b0431) (w 0xdd4240866103b2 0xf4a035c1e50336 0x6320a7c021061a 0x1dc331421982a6)))) (q (q (q (w 0x8e011811e861b 0x6fc16b81250891 0xa5a08fc07d0632 0x62a16bc69d05d2) (w 0x79410b84590122 0x9fe143827e85d3 0x11da07fc36d01fd 0x2ac25743758676)) (q (w 0x100e20285be87a7 0x1032165c3a90595 0x11b41f9440d880e 0x9661e6825887e7) (w 0x81218fc101063d 0x644096420580ca 0xb1620282c4825b 0xa0a1e6c46d079d))) (q (q (w 0x3f413042838742 0x75621d81d484c3 0xfa40eb83a70111 0x22418443a18c22) (w 0xf3e1c9841a8613 0x105a1f4c027054d 0x9c2a8441783e2 0xdc2f281428893)) (q (w 0x112e0cd848103b2 0x156a23bc2250845 0xad40244485804e 0x42c20085ea8093) (w 0x100409d83a0890f 0x124432c85508743 0x1542244c0270ab6 0x157a24cc54d064a))))))) (q (q (q (q (q (w 0x17142a544a1804e 0x7ce0f985d08947 0x686110822f0341 0xb12117c0fd07b5) (w 0x9e41f243db8306 0x194c24643e583ca 0x149429485210a2a 0x17640ba80cb0676)) (q (w 0x11bc1f283ff03ca 0x89403540cb8e22 0x19c41cf81430cc2 0x120407081d9006e) (w 0x794065846f0336 0xc5c0af861080d7 0x60c24340cb83ca 0x3860f2831f0742))) (q (q (w 0x38423780cb0e21 0x6ea065c06b0572 0x11bc0cd848102ce 0x1ae0f2806b0196) (w 0xbec34e40cb840e 0x37c320849081c3 0x15442a5867b00ea 0x304013854d0aae)) (q (w 0x37e24c855e80eb 0xa8a03ac075004e 0x155c2a584910486 0x12141d580270056) (w 0x11bc203807501ca 0xb1a03ac06b0196 0x11bc203824f0562 0x174c11a83e882bf)))) (q (q (q (w 0x1ac03a824f855e 0x61c24440758196 0x1544227854a8547 0x3042378407004e) (w 0x131a158c06b0196 0xddc1bd82b301b6 0x11bc20382b10b32 0x57a158c0cb0182)) (q (w 0xa4c02e8269078e 0xabc2e9823509fa 0x57e06581590562 0x94418c818f0c61) (w 0x1564255839300fa 0xeba158c55d0aae 0xc740df823f0212 0x9c15842c780fa))) (q (q (w 0x163c0af83210662 0x112403580cb00ea 0xac603584a100d6 0x36408f871f054d) (w 0xc8419880270956 0x1c7c044411f8892 0x10d408f84a085f7 0x163c1cf806b0562)) (q (w 0x47e0af80cb00ea 0xec413484350b51 0x6fc11f81090216 0x12dc03e831d0e3e) (w 0xc841cf85a50b4e 0xcc416381468563 0x8d427e829300ba 0xac408f82af0ba6))))) (q (q (q (w 0x163c0ac815f0642 0x152a02ec0cb00ea 0x133c248854f01da 0x163c01384070ab2) (w 0x32c03580e508de 0x32c035824f00ba 0xf9202ec06b090a 0x794225805d034e)) (q (w 0x1ae103805d034e 0x1aa03ac1f50729 0x84202ec05d0dd6 0x18c04f406b8332) (w 0x75a04fc0850026 0x682065c1bb02b6 0x32a08fc22b044a 0xbb412f40cb85fe))) (w 0x17c40ce807f084e 0x19342b9414785b6 0x2b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(3,1026919682631073959),(6,1026919682631073931),(8,1026921332435419304),(10,657604719695413264),(14,123709353738286),(17,1035937327380496551),(19,59),(21,30),(25,1071953480082833547),(29,71939498851661743459262606),(32,391857153348083719),(33,8781492450084345192587),(35,68915671624570731414896779),(36,4169428079254035374094),(39,1062978716488294539),(43,8781474434036232470663),(44,113261375783055),(45,117659959230615),(46,136354341593271),(48,116560246309013),(51,116009685147786),(52,103366643761299),(53,118210050842771),(54,4807475826508591366795195292188810),(58,106114483224721),(67,123160269013145),(68,1026919683100868776),(71,1071984816164249742),(74,554655171795265149568866713736),(76,71939720343209862184943754),(77,15704965226),(78,65289816489413132611166344),(79,64684468167423723425685638),(82,71938244450550581296488587),(83,1121530462735163553),(88,1071957328373563527),(90,995398333932773533),(91,465519862336850895076083253388),(94,14564352151),(98,1008885483583037465),(100,83572548182049),(101,564557484327561832542917460136),(103,85772108308513),(104,8781501455634198216843),(106,69521425950599287018021014),(107,83569393803297),(111,9150593984536695742522),(112,1035928531555983534),(118,4169446095851568226321),(119,873790146729820294),(120,873792345753075846),(121,873796743799586950),(122,124804368777350),(123,873791246241448070),(124,873793445264703622),(127,15101321294),(131,136905506963607),(136,869297544433631403),(142,481935193411280922),(143,9150593988936689279159),(144,1035927981128999046),(150,8966135536155247419546),(153,1103511113872875695),(155,9187577550176100253848),(160,1121529362552316105),(161,1053937981860438154),(162,1053944578930204810),(163,614091709994231467421266542739),(164,436899747295649817),(166,9003105614086855344295),(167,119310837670039),(168,842270998262898835),(171,9187491977930661314694),(172,73147096046285319978876950),(180,12214476879),(187,16242262243),(188,16040878255),(190,864774697848676383),(197,869297544702034070),(209,8929070911221921120426),(210,1121530459916198038),(211,15772475614),(212,85772310077578),(215,100617059377302),(225,1116998270905163831),(226,12282380423),(227,846779546028318867),(228,1116992773347090489),(229,846779545692528779),(234,41376846310374734253881708647967506566),(247,106115020095645),(249,869290946961080477),(252,1121529913650028701),(253,125906967806108),(254,589328374592853540312551121064),(255,1573046),(256,1573038),(258,103366643605651),(259,1523886),(260,95667310641286),(261,1491118),(268,1067450430144184464),(270,8966081493509743239314),(271,125903880405126),(276,129757137608891),(279,1089973376687399081),(281,1062978718233223343),(282,106114617516192),(283,1121523858282397746),(285,15369765020),(286,102816619511955),(290,12953493680),(291,100617462005907),(292,127005875388591),(293,1026919682631098536),(294,8191327264457543041159),(296,118209782366361),(297,123706736386193),(299,846779546565165203),(300,9187519004481060266153),(301,4665506392969185958954794556178566),(302,8633923006042299809964),(304,1121523313292009641),(305,134156257861819),(306,16711819465),(307,810742502202146832),(308,98967590600816),(309,968374537145409671),(315,1013432526269063356),(316,8633945524040772264110),(318,113263389532298),(319,128657693171867),(320,15503966415),(321,32947139713123221101887532),(322,589330189051575192122328989834),(328,8818512056613516525702),(331,1089973376687440038),(335,9003074082841747325122),(336,1058470170803429546),(337,67706967179398534885212192),(338,936862535504150670),(339,837768498281513018),(340,1026919682765324456),(343,12953493664),(345,113259362132049),(347,9150422813660022513722),(348,16242229475),(349,1062952876958261403),(350,130304678707373),(351,9187577552375861838018),(352,75264672202551207931797698),(353,1076488417939357864),(354,1040438178832842927),(356,8670987630975357599883),(357,1103484724587069579),(360,1062956177238188213),(362,3948017612972643049501),(363,73148498426729119549341864),(364,7932924206094562181166),(366,1035927981732978822),(367,136905574105255),(368,6420115518126182506542),(369,1094478076094881962),(371,10470252679),(372,75264192429558412059443353),(373,8781492448434943303822),(377,130305081442477),(378,134702188167317),(379,124806650757288),(381,8412584591307698462888),(383,8412557571359201657000),(386,65),(387,614090199095229359673983721640),(388,8412584595156056244392),(390,100617461899411),(393,12282093703),(395,9150675060325239652529),(401,94018714427538),(404,6936818042713121456274),(405,15101190319),(406,1117027414004367540),(407,1121530459916198055),(409,869290396869722256),(410,9187505488733838868674),(413,47),(415,481939042305957930),(416,15772426447),(417,9187505488733100589209),(419,136905574064281),(420,136904634179752),(422,8966117537150907105427),(425,436899196600295450),(426,134156123603121),(430,106115422871725),(431,83018967040070),(432,4827778044664656202244267141619879),(434,1026942224498704541),(441,71939831041687053751648426),(442,16308920494),(450,12215091228),(452,74961665921305920362217504),(453,1013416031648342161),(454,869298093920968871),(455,136904701575337),(456,1099011913835569335),(459,8744797145060078903469),(460,130307833036972),(461,1121524962693652652),(462,7158160950600714502278),(463,15705358563),(470,7121285486199667286183),(473,1121527714358689959),(478,1491034),(479,136905506914492),(480,9187550532425552830630),(484,102816619479187),(485,873798944970449034),(486,8228121655819296432294),(487,69518621698681124309262435),(488,136905506996401),(489,102815948316811),(491,1022435325195247754),(492,134702725243050),(493,8523269566496677159081),(494,9187550532427432255689),(497,8781708622316568699019),(502,1090000867967975594),(505,1004403334030155911),(507,927794855726546974),(508,846779546028187787),(509,68915671624569631903293579),(510,932341341543014539),(513,1044962122311065775),(518,932341341542989959),(520,106115489980585),(523,106115020210320),(525,1035908187906162790),(528,914334090999971996),(530,13825917006),(534,133605831139541),(536,1089951383434608754),(537,136905506881717),(540,80273610948720),(541,106115422855322),(543,1089974476131958952),(544,15436529766),(545,8670843516337842946223),(547,8781474434036165386382),(548,15033909344),(550,8412526040113757782171),(553,8412557569709867073675),(557,1121520015226888345),(565,8929246549407895470222),(568,1053922586415644778),(569,1094477526070509718),(570,1058448728514674830),(571,134156727894211),(572,68915893003520062491336849),(573,106115422830746),(574,100617059246215),(575,74962182506742967994745030),(576,1094478076094898346),(577,873798942822842502),(578,1523824),(579,8670811988390934077609),(581,133605830910133),(586,52592221193360740595261457),(587,1026924631440031898),(589,8412557569709464420508),(591,6862625695166645092384),(592,16644522104),(593,999901383602323514),(594,102816283967645),(596,1121530454144155680),(600,133603213631623),(602,1094492919233421465),(604,8412557571358731862166),(607,7158183480145871257746),(612,1058449279075721355),(614,126456924520550),(619,7084401007450459013184),(622,1026919682966642856),(623,134156123644085),(630,12550848672),(633,864771402066083904),(635,927821796849270862),(636,963850593868234838),(637,80273610948698),(639,133603213631654),(640,12953542816),(641,481935193277063182),(642,508960090381475872),(644,129207381745837),(648,842273746773524627),(654,1094478076094898330),(669,9150675060325239652524),(671,1491056),(701,106115422879917),(706,508960090381066257),(711,15772401839),(725,783720353071489158),(727,130857723322563),(728,1008927826257715356),(730,12886425774),(733,8965991420966902775942),(737,1026944424931295426),(738,14899863727),(739,1076465869292830766),(740,106115422896298),(743,100065357152390),(746,9150593984536427307062),(747,69823878667341090608521391),(748,1876156),(749,1044962120432017583),(750,8781582527024694870155),(751,8228094636420488282251),(752,16712098008),(753,15973753047),(754,106115422896301),(756,103366643826827),(762,1035945575462789254),(763,103916131229862),(765,12483674158),(766,12953452717),(768,8929088872837496332352),(769,130857387450534),(772,98414009008210),(773,16309330130),(774,8781519474430888452238),(777,2040037),(778,102816619348115),(779,102816619372691),(780,9150593984535890436142),(783,8633918497494601515146),(784,1071985919098314891),(787,15973671119),(789,130299711848496),(794,134155184119995),(797,74960484874794700739444774),(801,1098997069220085824),(802,544997684567400496),(803,136903694622889),(804,97314363211856),(805,1058442130840731787),(806,517963990832963606),(807,869297544030929050),(810,16711876789),(812,508960090112655377),(813,133603213631638),(814,1121530462063894697),(815,98417968562207),(816,1094498968359362743),(820,58032903917492130325921817),(821,1099011914909311159),(823,71938244450550581296488618),(825,436892599530545169),(828,12953321629),(832,106115422724249),(833,846779546028163211),(835,106114214789265),(837,1058448728716075162),(838,1035925232752582790),(839,873792346357121158),(840,436896997979717657),(842,136905574064343),(843,436899197137166362),(844,1058449279075868826),(845,134155184021683),(847,8781695141208057569449),(848,8670987641421523443850),(853,873796744135131270),(854,69521425950599287017750662),(855,127005875363990),(857,1067415239395770385),(858,1876088),(860,522480785875066930),(862,508963937799503889),(863,129755325620317),(865,564559297937638673671957897362),(868,517964540790104090),(869,1523894),(871,71938244450550581296488621),(875,864790096045736000),(876,58035339234529919429312576),(877,864749957629435968),(879,8486466149785069477952),(880,8929066404873380405418),(881,9002857887516289499307),(882,134156123603116),(883,130307833036971),(885,15503966383),(893,136905507045564),(894,106115422920864),(895,102816485359786),(896,8781708649256550097071),(898,15033876576),(899,7121262966551994556588),(904,12953542832),(906,136905036882101),(911,12953444525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x35e0be80d709a1 0x57e0ed81eb008d 0x7ac226810b09fd 0x4e424081dd03ce) (w 0x4d402341a18336 0x664078404782be 0xab209ac1db03b2 0x1fc288415f880e)) (q (w 0x4ec0cc81dc8423 0x47e08f8482849f 0x15bc2b3811d0ac5 0x25e0748096823b) (w 0x1a6a09ac6830269 0x1b7c2b1425f835a 0x47e08f84f88527 0xa7a156c081037d))) (q (q (w 0x10a214fc23107ea 0x6760ce82b185b6 0xb1e115822108fd 0x5dc07a83d70699) (w 0xa1c14783e68633 0x70e0e1852c863b 0x32425980c509b5 0x3260668504818b)) (q (w 0xe94305830f0775 0x16c218fc46d0746 0x204126434d8462 0x6bc17d81bc849b) (w 0x170a17dc07d096a 0x7ee0fd8337866e 0x6f216ac2d5099d 0xd5c16a40bd817a)))) (q (q (q (w 0x13042ac854b0a9e 0x3b424942d5804e 0x16ec30f43778ae2 0x46c040847286f7) (w 0xdc05480f08237 0x13fa054c4810a3a 0xc442394395876e 0xf02089c3910226)) (q (w 0xf0a1d0c405021e 0x46620282550232 0x3212ac41f08ad 0x10ec0a1400d87a6) (w 0xacc1bc414383b6 0x32606484ce86f3 0xfac09f83d70cb5 0xb9417883908747))) (q (q (w 0x1544064855a85cb 0xd5c24f40c98a8a 0xcc2dd42f18a96 0x79419485c8874b) (w 0x5fc0c1849a8653 0x4ec2e4866f032e 0xeae23681e50bb2 0xc76216831d06d1)) (q (w 0x65c1d7c1830111 0x176409d85c90cde 0x2d410b43b183ca 0x122c38340b583ca) (w 0x82c0bc87110e3e 0x5e636581ff08de 0xeac1a982730135 0x109401587050146))))) (q (q (q (q (w 0xdac1c283bd0416 0x5e636581ff02f2 0x14f424782730ce5 0x1c1423d820d0276) (w 0xef410584250056 0x5e41b180af01b6 0x5e636581ff09da 0x152c16a83630191)) (q (w 0x1a3a064c02706ae 0xcdc28e8481049a 0x19ac1d484610b86 0xe541cf424d833a) (w 0x3240bc846f049a 0x14741918480849b 0xb560ce866b08c2 0xde28e80370901))) (q (q (w 0xdc230814d09fd 0x66c17c811b023e 0x5e4064824d08de 0x118401b811e829b) (w 0xe7c204866b04d6 0x11bc0cd82f9029a 0xde0bc80c9049a 0x67418c83b50d59)) (q (w 0x2c0a382db00ee 0x11bc1268037000a 0xf5c23f403782f2 0x45c0d08473062a) (w 0x1184089411f88da 0x44e0cd85e908a6 0xdec32d807f0159 0x46c08f82d10226)))) (q (q (q (w 0xda4147834d0476 0xb52089c2e506d6 0x32401b8113073e 0x12c4054403782f2) (w 0x32401b80a983da 0x163c2da403782f2 0x3341784113806e 0x44c1b58551099e)) (q (w 0x802066c0270a8a 0xe8a089c0370b1e 0xc741b4828f050e 0xdac236817905ca) (w 0xdc06681130152 0xadc0a4403782f2 0xcec2fd82fb0956 0xdac2a884cf0aaa))) (q (q (w 0x9c0bc803700ba 0xd3c18d40a986ae 0x66c0358328819b 0x2a40cd8037016a) (w 0x7ec2f0403782f2 0x154406984a88153 0x10bc1ab84c10152 0x2a601b80270a8a)) (q (w 0xcd432e8433054d 0x10bc1b381f906ca 0x9c06480a90aaa 0x2f42f040a9806e) (w 0x2d6217819b0722 0x41c1eb804f073d 0xa9c0d283db0306 0xcec0f881f50bf6)))))) (q (q (q (q (q (w 0x115c19a828f0df6 0x10bc05a85550152 0xde0138179006e 0x4c2a486610b9d) (w 0x89c0048225001e 0x3c201bc027006e 0x13e0e0826b00fe 0x115a054c1af0971)) (q (w 0x4ac01940b58596 0x11b405a810b08b2 0x3cc00c8172816b 0x15a05ec199036e) (w 0x3442ef40578032 0x89c23b40c988da 0x6e00d812081a3 0xa82069c2d30601))) (q (q (w 0xf0a089c13b0842 0x944073411b82ee 0xc0058084823f 0x6ac049806e8243) (w 0xb405d80b905de 0x2ac00581db03b2 0x1be21083ec805b 0xc0414a80bf0239)) (q (w 0x90c1ea84d10127 0xb3c1c885728173 0x45403580ee817f 0x15140ff85610402) (w 0x120415c411d804e 0x2a41f78155072e 0x9cc2b7813b0466 0x51e236856b04de)))) (q (q (q (w 0x71c07c81150819 0x52609883d303d2 0x15142b0856b0152 0x5360ff8201004e) (w 0x9c2a281390239 0x1b5c17f86ff0402 0x9c2a2856b0216 0x15c20aac1ff0402)) (q (w 0x15d424983310cb2 0x12b406b80b50096 0x64185807d09e6 0x8042b580a902e6) (w 0x7fc0aa821108da 0x3c203ec0270a8a 0x84403e8139055a 0x9c2a2856102aa))) (q (q (w 0x19ca03ec1ff0402 0x1340408493028e 0x844064817309e6 0x158c23681ff09a2) (w 0x80403e813106de 0xbaa026c0270a8a 0x19cc24980b58096 0x9c2a28147023a)) (q (w 0x11b40ff820109a2 0x13403e836f0ac6 0x6dc02180f881e3 0x13408a80f100fe) (w 0x9c2a2856100fa 0x13623681ff0402 0x52402181a903b9 0x56203ec46d0262))))) (q (q (q (q (w 0x27c19381b10722 0x159403383cb095a 0x1f436b8073022a 0x159c0268371036e) (w 0x158401385450ad2 0x1fe0ff82010216 0x151432680bf0d2d 0xc9432140bf804e)) (q (w 0x130c05080bf0642 0x4e416583fb03ba 0x1cc0db807d00fe 0x9c2a285610ad6) (w 0x159c02683710aca 0x7fc100810b0ad2 0x15c42c2849280fb 0x15ac02880a905d6))) (q (q (w 0x7fc10080270a8a 0x534261835908da 0x1fc30a80ee80ff 0x15142b0811500fa) (w 0xdc40ff8201004e 0x1f62b48567009a 0x1fe206805101e5 0x12b4169832705f9)) (q (w 0x1aac0cd847d0ae6 0x80401385450ac2 0x1cc026856503fe 0x7fc0df85670376) (w 0x1341b8807d0bba 0x80401385450ace 0x542026c56908da 0x176c36f407d8332)))) (q (q (q (w 0x15cc06980a9847e 0xa4c0a3829c817f 0x3240218117036e 0x7fc10080270a8a) (w 0xdac1b680ff08da 0x12fa021c04d0ace 0x10c17f86d703ce 0x15ac30b847d09e6)) (q (w 0x80401385450ac2 0x79c04f40c983fe 0x15140c881bd038a 0xdac0ff8201004e) (w 0x10c36b40d3809a 0x10c05884f28087 0x32406986d9047a 0x7fc10080270a8a))) (q (q (w 0x18ec2b8404388da 0x12fc04281b1068e 0x6f401385450ac2 0x15b40dd8109038a) (w 0x8040ff82490526 0x2c6026836d06d6 0xe7c05c812d0c01 0x1f4031813b0ade)) (q (w 0x9240de856d0162 0x124c17582ff0dae 0x15ac021803f008a 0x80426880270a8a) (w 0x159407f846d03fe 0x10e026856706d6 0x13fc0958073017d 0x10c08583cd037e))))))) (q (q (q (q (q (q (w 0xdac07f85650ace 0x9c2a28561009a 0x124a021c1ff0402 0x121c0c28571056a) (w 0xa7414d82730ade 0x7fc10080270a8a 0x2a409582c4809b 0x24a054c5610dbe)) (q (w 0x2a4026803f08ea 0x15cc2b282d309a2 0x7fc100810b09fe 0x57a026c0270a8a) (w 0xf242794093850a 0x10c09c809300a6 0x1342b1833b0b8e 0x15140ff82010216))) (q (q (w 0x1f40dc40a9804e 0x10341fe84f30332 0x15140ff82010216 0x158c05480b1804e) (w 0x6e2054c23f009a 0x14c279819906be 0x7fc27f857305a6 0x9c2a282010272)) (q (w 0xe4c30481b8817f 0x100c2fa856d0042 0x2fc04780990126 0x4ec2b781770152) (w 0x158c2e380b10272 0x10c19d82d3009a 0x80408584ff0ae6 0x1594013854503fe)))) (q (q (q (w 0x1acc249404d8ace 0xd402581750466 0x158c0858475090e 0x151409c857107fa) (w 0xd60ff8201004e 0xa62047c04308dd 0x114049c2b50db6 0x158c26881850926)) (q (w 0x151409c857107fa 0x124a04cc201004e 0x5ac01f804b0126 0x15c401a856f0132) (w 0x13cc09c83fd0ac6 0x13403581bf0102 0x80401385450216 0x15ac023403583fe))) (q (q (w 0xfe013854503fe 0x1514026c1e709ad 0x6041bb4093804e 0x75c0db82ff02d6) (w 0x15ac01f80310126 0x151409c81ff09a2 0xd42b38201004e 0x151402681d6807f)) (q (w 0xf8c0b9404d804e 0x4e40db82ff02da 0x11ac31040938802 0x100404981dd0062) (w 0x7fc2b5803f0ade 0x9c2a28139006a 0x3542b2403f8402 0xe4c20c82cf05a6))))) (q (q (q (q (w 0xe42b382a10ade 0xae42b682950086 0xfc0de818f0d5e 0x9c2a281390ae6) (w 0x7fc02381ff0402 0x9c2a280350ad6 0xfc0cd804c807f 0x80401385450272)) (q (w 0xe7a01ac03503fe 0x19c0318661049e 0x12c427f84f3022e 0x10e16980b8807f) (w 0x1ac35085650ade 0x45c279856d0572 0x8040138545022a 0x15cc01a829503fe))) (q (q (w 0x1ac04084f2809b 0xf0a035c0270a8a 0x5dc021856d080a 0x6401084750ade) (w 0x15cc10080270a8a 0x1340358565073a 0x9c2a28561007e 0xd601a81ff0402)) (q (w 0xfe01a81bd03fd 0xfc0cd804d037d 0x7fc0138545006a 0x171c04740358ace) (w 0x9fa01ac33b006a 0xfe15582a507fe 0xfe408940438706 0x9f2026c36d0d42)))) (q (q (q (w 0x7240e1406b850e 0xd61828034811f 0x5c2049c10b0799 0x116201dc46d0076) (w 0xbcc234409984ee 0x2a60f5850106fa 0x7bc15340b1806a 0x2e606e81f3046a)) (q (w 0x102c1ad817b0505 0x41e283510d7a 0x90413882750bb6 0x10414c8557047e) (w 0x151c28180490536 0x28c013855309de 0xa9a000c045056a 0x3943438075055e))) (q (q (w 0x2e426080010922 0x1b2c2ad854d0a9e 0xac013836b040e 0xeb4123400181fe) (w 0x176417f849b0652 0x79420880a903ca 0x37428040418002 0x68a020c0010082)) (q (w 0x4ec11383d90762 0x7942368509009a 0x140c29e40498c6a 0xef41be80450092) (w 0x104276848f02d2 0xac10681e50716 0x852020c00101fe 0x1261ae84110196)))))) (q (q (q (q (q (w 0x63410e86470659 0x3941028635082e 0x85c0c5837d06fe 0x74105836b0e22) (w 0x419d804103ca 0x122000c0010152 0x19ba00ec10503be 0x10609881e102fe)) (q (w 0x5b2024c0e3010d 0x119a00dc16f0036 0x852026c3870582 0x1044125407582ba) (w 0x28e09886e5035a 0x1192054c1010735 0x14aa05cc1e707b2 0x1aaa05fc02709da))) (q (q (w 0x32623a868b003e 0xe0c2e1838104d9 0x1644148866e8197 0x10ac16782d306aa) (w 0x169c1c984150832 0xae401c82a10b2a 0x120421c818f0b52 0x45c2d2806903ae)) (q (w 0x34e08a8583026a 0x56c12582450069 0x42c2cf80d30262 0x3560f5826881a7) (w 0x34e08580d303ce 0x6fa071c38d04ad 0x1b0c10a40d381a6 0x3c60f2803481df)))) (q (q (q (w 0x6dc0b980310179 0x3e63618034817b 0x167c2c1803102d6 0x5aa084c1db03ae) (w 0x4243558019062e 0x6440db80bd0802 0x3c40eb848103b6 0x1f6069858300fa)) (q (w 0x167c0dd810b092d 0x2f603e81d1039a 0x45c033839f0cc1 0x19e09c813b09fe) (w 0x10e40278077013d 0x4e40b280190d56 0x3e2027c0d30b06 0x5c40dd81990322))) (q (q (w 0x2f402785830b3e 0x38c01a404f80fa 0x2f402781150872 0x14ea027c07d0272) (w 0x59c0dd8191039a 0x4ec0988067009e 0x9a2027c0d300fa 0x42c19780e30362)) (q (w 0x160c35584390376 0x19e027835d01a6 0x1b0c20881cd02d5 0x640dd819105fe) (w 0xd740338005003e 0xd4069859f0b06 0xb2435c85a6800b 0x16a400285a50572))))) (q (q (q (q (w 0x13fc21581bb031e 0xe3c0a783a080cf 0x48434a80e680ef 0xd40f1821b0122) (w 0x1154095816b0096 0xff403b806708ae 0x13c002813901a6 0x142cf81cf008e)) (q (w 0x2c08440478376 0x64400280470272 0x6c406a400b8376 0x2c085804f065e) (w 0x6dc002813903ae 0x15a2002c00b01a6 0xd84337400b82fa 0x11b400781390066))) (q (q (w 0x11b40fe8214808f 0x11c00a80130126 0x60c3068313093a 0x11b400e835d04ce) (w 0x4f41504013806a 0x834015401584f6 0xce41a38084808f 0x11e40e58054809f)) (q (w 0x15ec1ae81e10296 0x184c00c81910112 0x154018847a80cf 0x184c38884790b56) (w 0x60c38840318032 0x1c02018c0670062 0xc401a40558802 0x1de0cc820880cf)))) (q (q (q (w 0x13741c9812b046d 0x1540b9817108e2 0x11b4301841b00ee 0x3d40db8191031e) (w 0x88c10f819b0862 0x1f6033819901e6 0x163c20283cf08e1 0x4bc19f84fa8127)) (q (w 0xd41ae83ae813f 0x11bc049809f02d6 0x11d40af847109ee 0x10c40db819100ee) (w 0x88c110821f0336 0x1f4033819901e6 0x3fc359846880ef 0x11a203ec34b0b86))) (q (q (w 0x1b9c07580b7069a 0x1f41188345007a 0x116422a800505da 0x4c4223812b0026) (w 0x5d426e81cd03a6 0x11d41f9803b00ae 0x240db81910332 0x1dc04080790626)) (q (w 0x39a002c61308da 0x1c4419982190576 0x262009c1eb0876 0xd40f287110256) (w 0x184c0c880b10112 0x15e23c821a807b 0x12cc26d80c70015 0x304062805701ae)))))))) (q (q (q (q (q (q (q (w 0x15e09582188017 0x149423c82e10d21 0x145c100807d8e22 0x20419d851b094e) (w 0x184c01e800b000a 0x4a002c07700f2 0x5aa009c71108f2 0x145a01ec6c30222)) (q (w 0xcec28d84a700fa 0xd4309800b007a 0x240db81910332 0x1dc04080790626) (w 0x11a409580ca8017 0x11ec0a183df09ba 0x8400b80ad08de 0x79410b80dd000a))) (q (q (w 0xc4c0058613007a 0x6440db80770012 0x1601a87110332 0x2e19a83430109) (w 0x6440cc803d0069 0x14309800f036e 0x3b4246401780ce 0x1494309871108f2)) (q (w 0x148c10084cb0a2a 0x39a010c0170a32 0x8426481a70002 0x1c4423c81e5042e) (w 0x5c1008613000a 0xfb402b84588043 0x11ec07380390672 0x1c440f2813f0992)))) (q (q (q (w 0x75405580e68073 0xe4204846f0bc6 0x1c4410b84790042 0x21400b820103ca) (w 0x1400181990336 0x86435f40178c26 0x24422c812b0a0a 0x1c44061821708f2)) (q (w 0x149428a84cb03ca 0x1a0401e851b097a 0x6440cc803108b6 0x184c002800f036e) (w 0xb200bc035002e 0x4fc037402186ce 0x5e19d8016805b 0x11ba01cc04f08ad))) (q (q (w 0x1241a684590586 0x86407384690122 0x1c4430984dd07f6 0x39a024c1e5042e) (w 0x1164174800b0042 0xc02480fb0256 0x85c3888613001e 0x5042e1400b83ca)) (q (w 0x55c22d804d010a 0x1c4423c800b06da 0x66c018803d03ca 0xc0db81910332) (w 0x184c00b8005001e 0x6fc005c035000b 0x40c07d8012802f 0x1932009c35d010e))))) (q (q (q (q (w 0xb6428c85170c32 0x14ec264833b0a4e 0x11e4039800501ce 0x21c10b82150316) (w 0x7942ec80890822 0x1600981910336 0x4e00e810b0021 0x6f42f482050411)) (q (w 0x4c0f28005038a 0x1600281bb0bca 0x141d483a704c5 0xadc12880de800b) (w 0x6b401380050546 0xa9c15782450182 0x104400280270e3e 0x189c01b401388ca))) (q (q (w 0x16bc0a2401d88da 0x42c019816d079a 0x42010c46d0306 0x7dc0f880210476) (w 0x4e002801303ea 0x42c11780d10799 0x117c0f880110306 0xe22018c3a703ea)) (q (w 0x6fc06080790102 0x6ec12f8357055e 0x192c0288378807b 0x61c060803d0906) (w 0x137c1578247048a 0x6ec12f8357035a 0x13343228582807b 0x11b401e80090c06)))) (q (q (q (w 0x9140ba801307e2 0x88c11683728013 0x1b201ec46d044e 0x18c02f81b508ba) (w 0x64c18681bd01ce 0xacc20740498906 0x8c4146828904b6 0x45c08a818702ea)) (q (w 0x240ad803d02c2 0xfc42088011048a 0x4c0028031074e 0xbc05d811e809b) (w 0xa84310801506e2 0x119c21b81b30572 0x234073402f88da 0xbc22e81b50166))) (q (q (w 0x541bc402f837a 0x65412f82b906ae 0x3040268399005e 0x56c01e8049022e) (w 0x9140c38009022a 0xe9c2088011055e 0x121400980050062 0x82004c71f000a)) (q (w 0x1425040138062 0x1422440098012 0x6b40d28008802b 0x52010c015037a) (w 0x24409b402f8012 0xbc32a843d0616 0x8612280210426 0x6c42eb82df005d)))))) (q (q (q (q (q (w 0x8410d82170bee 0x184c0084021820a 0x440098410805f 0x1400484450d6a) (w 0x2601080150e3e 0x4609183d1052d 0x4e0028009040d 0x11ba00ac1890bf9)) (q (w 0x86203832b0012 0xc60db85c90069 0x56c2898205097d 0x6dc01880f1042a) (w 0xc60158035041e 0x2c02e80ff0025 0xc40dd400b806a 0x9c251400b8016))) (q (q (w 0x22018c00b040e 0x2c103803101fe 0x324051400b806a 0x14c00f840d0652) (w 0x22c06c800305ce 0x794102836f00b6 0x14c405f840708de 0x142c29585390a5e)) (q (w 0x83c10680270016 0x1082005c02b006a 0x172423d825f015e 0x1714285403183ca) (w 0x196201ec20d041e 0x61c054848f0baa 0x14dc29c81710076 0x14fc09d8075071a)))) (q (q (q (w 0xd405f80c103ca 0xdbc013852b080e 0x15041ab86c88093 0x1b0c0cb825f0142) (w 0x172423d80690cde 0xdbc29a85330092 0x794203803d01fe 0x14ac29c852f0a62)) (q (w 0x83c10680270a16 0xbfa01ec02b006a 0x6fc0de835d0216 0xf400580210b12) (w 0x3fc0024049806a 0xd401e805d009b 0xf40268034809f 0xa2c13282cc809b))) (q (q (w 0x8c1148313007e 0x48c23c81530d1a 0x1c440c582810876 0xfe0de81bf0a3e) (w 0x8c11483130085 0x1404140864f0d1a 0x86426e857b01f6 0x94c0c580fb0af6)) (q (w 0x6f40c8804d007e 0x147c0278501037e 0x2c10780490a2a 0x2e0158035007a) (w 0x2c10380210a95 0x2e0138035007a 0x137a010c0dd0cf1 0x69c0704023887a))))) (q (q (q (q (w 0x9140c8800504f2 0x5e00b81ba804f 0x2a01ec1010dc1 0x10bc211403f82d2) (w 0x126202869e8087 0xb2026c239053d 0x8b4026402d8992 0x13e20083b0809b)) (q (w 0x1460f581e705ed 0x119a012c0590049 0x4c02e405180a2 0x168401b846280a7) (w 0x14a02bc3a9074e 0xc22029c05d0002 0x14a02cc1e50bb2 0x14a008c0fd0022))) (q (q (w 0xbc029405b84c2 0x4602d8010805f 0x102202ec2e70d19 0x11bc026814502d6) (w 0x29c15f80030626 0x19421780d10072 0xa540dd81bf052e 0x16c22286b50016)) (q (w 0x8540fa8245005e 0x41c0df400380a6 0x16c1cf822f0216 0x14c38f858f005e) (w 0x53c202811a8073 0x3f432a8349032a 0x6fc0dd800b052a 0x4375404d80a6)))) (q (q (q (w 0x42c103405f840e 0x91410a81f5005e 0xe388821b0006 0xd24017871f05ad) (w 0x18e02983d10022 0x137438f805d08f5 0xb7c091843d005e 0x1ad40018063002e)) (q (w 0xe0298021088a 0xdf41c083b308dd 0x45c072821908d2 0x5c28081e50246) (w 0xa010c00300a6 0xba010c02100be 0x91438881f500b6 0xe0018021042a))) (q (q (w 0x4c01c8711040d 0x4e00182450e22 0x242c7804d005d 0x44001871f022e) (w 0x26103801300c6 0x123429184950995 0x54005833b0a36 0x58c013802f034e)) (q (w 0x48c001800508de 0x240298013002e 0xfb4016806a8023 0x54c11480110812) (w 0x9c26e802f0902 0x14091846f02c6 0x4c004801703ca 0x111435a800b052a))))))) (q (q (q (q (q (q (w 0xd4001c00300a6 0x33c1ac83f6800b 0xdac26d84bb06de 0x18d4365400989b2) (w 0x19ba008c0350006 0x4e423685df05ba 0x4ac30183a48027 0x29200ac10f0092)) (q (w 0xd432f81e50d86 0x11b420985bb0056 0x33200bc19f063e 0x5c11582250442) (w 0x66c041842d06d6 0x114418d4017833e 0xc0c12a40218846 0x20c23683bb0042))) (q (q (w 0x10a010c19f0336 0x5e00b8021061e 0x2d40308029012d 0xc442dd8041001a) (w 0xcf40448043044a 0x10b4236825907ba 0xdac00b8087063e 0x11a40a986ce801b)) (q (w 0x74236800f03d6 0x86044836b010e 0x11b401082c70b75 0x540068017063e) (w 0xdac2368017010e 0x3408c8374801b 0x7ac15e8468801b 0xf0c0938007002b)))) (q (q (q (w 0x34214830f0776 0x1e18f801d08da 0x1c006c0050d95 0xbd41588070800f) (w 0xb6c0cf8428802f 0x10c18184568043 0x740084027885e 0x8419480348053)) (q (w 0x19a4256402d801a 0xbe2b4856d0aea 0x60c09181290049 0xd410b80db042a) (w 0xb40f685e901ee 0x894006802106de 0xa420f830f0622 0x4a4074809c804b))) (q (q (w 0xcc0f681e5030a 0xa6043846d0bbe 0x3433080210b9d 0x27402580e8805b) (w 0x4940f681e502de 0x4e401480130246 0x21c03d802d001e 0x1c216836b08da)) (q (w 0x3e00680250cc2 0x94009c3750851 0xa401d80348053 0x3c041801f0032) (w 0x841b7841300ae 0x3e00680250cc2 0x3c411080ef0069 0x841b7841300ae))))) (q (q (q (q (w 0x3c18d800d0852 0x942148375004a 0x4940258094801f 0x25200cc16d02de) (w 0xb200fc129030a 0x7c0b68019021a 0x7b400b81e50616 0x108c23681cd085a)) (q (w 0x3400783030852 0x80c017401786d6 0x261b58009011e 0x7940048017010d) (w 0x9c003836b03da 0x3c181800d0cc2 0x2420880348013 0x2418180128013))) (q (q (w 0x541544009801e 0x129424d400f86ea 0x6a009c0890496 0x4c40cd846902a6) (w 0x3c009801503d6 0x1c02b800d0012 0x741b7846d0826 0x7420e8050800f)) (q (w 0xbdc00e8015000e 0xc3654009800e 0x26004800c801f 0x18d40f2841d04b9) (w 0x89c027800c8027 0x2407d8035000e 0x5e001820a802b 0x4a00ac015006a)))) (q (q (q (w 0x3ec00e81e50822 0x1c00a80350012 0x10dc0084007801a 0x5ca003c007003a) (w 0x401a400980fe 0x77c171400186e2 0xc02385408023 0xc437e4013806a)) (q (w 0xc09d80550346 0x114298401583ca 0x10dc3714019891e 0x60c0bf80590022) (w 0x152008c1e50e22 0xb3200dc2270446 0xee41528341069a 0x4ec200800902c2))) (q (q (w 0x163a004c2b90036 0x541f080090002 0x4ec05781d700d2 0x18d437283f50d32) (w 0x61c00881e504c6 0x60c180590dfa 0xfc1de80190a05 0x2c023809b0056)) (q (w 0x409981870006 0x2a000c18300b2 0x79410a8001052a 0x4098803c8003) (w 0x600b80030022 0x150a004c3350ca9 0x4602380350006 0x1c5400083f50011)))))) (q (q (q (q (w 0x5da004c1050046 0x104c21f40158826 0x76209853a8033 0x68a00fc3bf0025) (w 0xdc00940218826 0x1e0038012804b 0xd40f284110031 0xd200cc20b0027)) (q (w 0x1102000c00d0002 0x6c221400d8006 0x16002853e804f 0x3c00180230031) (w 0x4c00d80088033 0x82c001800f0032 0x192438840098006 0xfc002800d078e))) (q (q (w 0x2400780110006 0x3f418383d88027 0x5400e86e50e22 0x1014020800903ca) (w 0x5c023852f0026 0x2e2004c003001e 0x4ec0ba80210c56 0x1401f8009004e)) (q (w 0xc00781e5002e 0x441e3840a8013 0x34114801f07e2 0x79400386eb004a) (w 0xa540028001007e 0x82c00480030016 0x1a800f0006 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h55 h79 h92 h95 h109 h120 h123 h125 h126 h128 h143
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u63 (R u31 Z1562 31) 63),(R u127 Z2847 127),(R (R u1 Z18 1) u2 2)⟩,⟨Z558,Z1905,Z3854,Z558⟩,⟨(R u82 Z910 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z4006,(R u82 Z910 82)⟩,⟨Z1211,Z2474,Z4094,Z1211⟩⟩,⟨⟨(R u65 Z129 65),(R u98 (R u65 Z1689 65) 98),Z2958,(R u65 Z129 65)⟩,⟨Z618,Z1990,Z3918,Z618⟩,⟨Z967,Z2223,Z4028,Z967⟩,⟨Z1282,(R u34 (R u18 Z2560 18) 34),Z4148,Z1282⟩⟩,⟨⟨Z307,Z1751,(R u126 Z3010 126),Z307⟩,⟨Z777,Z2042,Z3945,Z777⟩,⟨Z1070,Z2262,Z4047,Z1070⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2645 u123 123),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1828 98),(R u126 Z3222 126),(R u65 Z440 65)⟩,⟨Z821,Z2117,(R Z3976 u79 79),Z821⟩,⟨Z1161,Z2370,Z4066,Z1161⟩,⟨Z1528,Z2732,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 (R u31 Z1569 31) 63),(R Z2855 u120 120),(R u65 Z27 65)⟩,⟨(R Z563 u79 79),(R u98 Z1937 98),(R Z3897 u79 79),(R Z563 u79 79)⟩,⟨Z917,Z2201,Z4014,Z917⟩,⟨Z1222,(R Z2484 u128 128),Z4107,Z1222⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),(R Z190 u66 66)⟩,⟨Z650,Z2008,Z3923,Z650⟩,⟨(R u82 Z1008 82),Z2231,Z4032,(R u82 Z1008 82)⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),(R Z4162 u120 120),(R u82 Z1319 82)⟩⟩,⟨⟨Z320,Z1779,Z3086,Z320⟩,⟨Z784,(R Z2061 u120 120),(R Z3962 u79 79),Z784⟩,⟨(R u18 Z1089 18),Z2269,Z4052,(R u18 Z1089 18)⟩,⟨Z1413,Z2653,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u65 Z449 65)⟩,⟨(R Z827 u79 79),(R u98 Z2152 98),Z3981,(R Z827 u79 79)⟩,⟨Z1174,(R Z2377 u109 109),Z4070,Z1174⟩,⟨Z1534,(R Z2748 u125 125),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1606,(R (R (R Z2884 u55 55) u64 64) u184 184),(R u65 Z31 65)⟩,⟨Z598,(R u98 Z1950 98),Z3902,Z598⟩,⟨Z951,Z2209,Z4020,Z951⟩,⟨Z1262,Z2488,(R Z4120 u120 120),Z1262⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),Z2994,(R u65 Z231 65)⟩,⟨Z706,Z2019,Z3929,Z706⟩,⟨Z1051,Z2242,Z4038,Z1051⟩,⟨(R u82 Z1332 82),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z342,Z1790,Z3111,Z342⟩,⟨Z792,Z2065,(R Z3966 u79 79),Z792⟩,⟨(R u82 Z1113 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4056,(R u82 Z1113 82)⟩,⟨Z1481,(R Z2696 u120 120),Z1481,Z1481⟩⟩,⟨⟨(R Z510 u66 66),Z1854,Z3317,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3986,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1180 u95 95),(R (R Z2430 u79 79) u109 109),(R Z4075 u120 120),(R Z1180 u95 95)⟩,⟨(R u126 Z1539 126),Z2753,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1656 u95 95) u128 128),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z125 65)⟩,⟨(R Z614 u92 92),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3907,(R Z614 u92 92)⟩,⟨Z962,(R Z2219 u123 123),(R Z4024 u109 109),Z962⟩,⟨Z1273,Z2537,(R Z4137 u120 120),Z1273⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1740 98),Z3001,(R u65 Z238 65)⟩,⟨Z721,Z2028,Z3938,Z721⟩,⟨Z1063,Z2255,Z4043,Z1063⟩,⟨(R (R Z1388 u92 92) u95 95),Z2636,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R Z350 u79 79),Z1795,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z350 u79 79)⟩,⟨Z815,Z2100,(R (R Z3971 u79 79) u109 109),Z815⟩,⟨Z1129,Z2333,Z4060,Z1129⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z546,Z1882,Z3756,Z546⟩,⟨(R u82 Z902 82),Z2170,Z3996,(R u82 Z902 82)⟩,⟨Z1192,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4082,Z1192⟩,⟨(R u126 Z1546 126),(R u126 Z2799 126),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u31 Z1563 31) 63),(R u127 Z2849 127),(R u65 Z24 65)⟩,⟨(R Z559 u79 79),(R u34 Z1922 34),Z3866,(R Z559 u79 79)⟩,⟨(R u82 Z912 82),Z2197,Z4008,(R u82 Z912 82)⟩,⟨Z1213,Z2476,(R Z4096 u120 120),Z1213⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2959 u123 123) u125 125),(R u65 Z130 65)⟩,⟨Z622,Z2005,(R Z3919 u79 79),Z622⟩,⟨(R u82 Z997 82),Z2226,Z4029,(R u82 Z997 82)⟩,⟨Z1285,(R u98 (R u82 Z2577 82) 98),Z4150,Z1285⟩⟩,⟨⟨Z308,Z1763,Z3015,Z308⟩,⟨Z781,Z2052,Z3946,Z781⟩,⟨Z1072,Z2265,Z4048,Z1072⟩,⟨Z1400,(R Z2646 u123 123),Z1400,Z1400⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1829 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z443 65)⟩,⟨Z822,(R u98 Z2145 98),(R (R Z3977 u79 79) u120 120),Z822⟩,⟨Z1162,(R u126 Z2371 126),Z4067,Z1162⟩,⟨Z1529,Z2733,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 (R u31 Z1571 31) 63),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u65 Z28 65)⟩,⟨(R Z564 u79 79),(R u98 Z1942 98),Z3899,(R Z564 u79 79)⟩,⟨Z948,Z2203,Z4017,Z948⟩,⟨Z1225,(R Z2485 u128 128),(R Z4110 u120 120),Z1225⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1730 98),Z2965,(R u65 Z221 65)⟩,⟨Z652,Z2009,Z3924,Z652⟩,⟨(R u82 Z1009 82),Z2233,Z4034,(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),Z2594,(R Z4163 u120 120),(R u82 Z1322 82)⟩⟩,⟨⟨Z329,Z1780,(R (R (R Z3092 u59 59) u64 64) u188 188),Z329⟩,⟨Z786,(R Z2062 u120 120),(R Z3963 u79 79),Z786⟩,⟨(R u82 Z1103 82),Z2271,Z4053,(R u82 Z1103 82)⟩,⟨Z1447,Z2681,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1841 98),(R (R u126 Z3229 126) u128 128),(R u65 Z450 65)⟩,⟨(R Z828 u79 79),(R u98 Z2154 98),Z3982,(R Z828 u79 79)⟩,⟨(R Z1176 u95 95),(R u127 Z2414 127),Z4072,(R Z1176 u95 95)⟩,⟨(R u126 Z1535 126),(R Z2750 u125 125),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1646,Z2912,(R u65 Z32 65)⟩,⟨Z604,Z1955,Z3903,Z604⟩,⟨Z952,Z2211,Z4021,Z952⟩,⟨Z1264,Z2499,Z4122,Z1264⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),Z2995,(R u65 Z232 65)⟩,⟨Z710,Z2020,Z3931,Z710⟩,⟨Z1053,Z2250,Z4039,Z1053⟩,⟨(R u82 Z1334 82),Z2627,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z345,Z1791,(R (R Z3118 u123 123) u128 128),Z345⟩,⟨Z793,Z2076,(R Z3968 u79 79),Z793⟩,⟨(R u82 Z1115 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4057,(R u82 Z1115 82)⟩,⟨Z1490,(R Z2699 u120 120),Z1490,Z1490⟩⟩,⟨⟨Z512,Z1866,Z3632,Z512⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3988,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1181 u95 95),Z2435,Z4076,(R Z1181 u95 95)⟩,⟨Z1540,(R Z2778 u62 62),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2946,(R u65 Z126 65)⟩,⟨(R Z615 u92 92),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3909,(R Z615 u92 92)⟩,⟨Z963,(R Z2220 u123 123),Z4025,Z963⟩,⟨Z1274,Z2538,Z4139,Z1274⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1742 98),(R u126 Z3003 126),(R u65 Z239 65)⟩,⟨Z722,Z2031,(R Z3940 u79 79),Z722⟩,⟨Z1064,Z2257,Z4044,Z1064⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2641 u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R Z351 u79 79),Z1796,(R (R Z3123 u92 92) u128 128),(R Z351 u79 79)⟩,⟨Z817,Z2106,(R Z3972 u79 79),Z817⟩,⟨Z1156,Z2336,(R Z4061 u120 120),Z1156⟩,⟨(R (R Z1497 u95 95) u125 125),Z2727,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z547,Z1894,Z3773,Z547⟩,⟨(R u82 Z906 82),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3998 u109 109),(R u82 Z906 82)⟩,⟨Z1198,(R (R (R Z2460 u47 47) u64 64) u176 176),(R Z4084 u109 109),Z1198⟩,⟨Z1547,(R Z2802 u120 120),Z1547,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u31 Z1566 31) 63),(R u127 Z2850 127),(R u65 Z25 65)⟩,⟨(R Z560 u79 79),(R u98 Z1932 98),Z3895,(R Z560 u79 79)⟩,⟨(R u82 Z914 82),Z2198,(R Z4010 u120 120),(R u82 Z914 82)⟩,⟨Z1214,Z2479,Z4098,Z1214⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1694 65) 98),(R (R Z2960 u123 123) u125 125),Z139⟩,⟨Z628,Z2006,Z3921,Z628⟩,⟨(R u82 Z999 82),Z2229,(R Z4030 u120 120),(R u82 Z999 82)⟩,⟨Z1286,(R u98 (R u82 Z2583 82) 98),(R Z4154 u120 120),Z1286⟩⟩,⟨⟨Z309,Z1764,Z3071,Z309⟩,⟨Z782,Z2055,Z3950,Z782⟩,⟨Z1074,Z2266,Z4050,Z1074⟩,⟨Z1401,Z2647,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1836 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u65 Z446 65)⟩,⟨Z823,(R u98 Z2148 98),(R Z3978 u79 79),Z823⟩,⟨Z1167,(R u126 Z2374 126),Z4068,Z1167⟩,⟨(R u126 Z1530 126),Z2739,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 (R u31 Z1572 31) 63),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u65 Z29 65)⟩,⟨Z592,(R u98 Z1943 98),Z3900,Z592⟩,⟨Z949,Z2205,Z4018,Z949⟩,⟨(R Z1231 u120 120),(R Z2486 u128 128),(R Z4114 u109 109),(R Z1231 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1731 98),(R Z2990 u62 62),(R u65 Z226 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2010,Z3925,(R (R Z666 u79 79) u109 109)⟩,⟨(R Z1021 u92 92),Z2235,Z4035,(R Z1021 u92 92)⟩,⟨(R u82 Z1323 82),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z332,Z1781,(R (R (R Z3093 u59 59) u64 64) u188 188),Z332⟩,⟨Z787,(R Z2063 u120 120),(R Z3964 u79 79),Z787⟩,⟨(R u82 Z1107 82),Z2273,Z4054,(R u82 Z1107 82)⟩,⟨Z1478,Z2682,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z452 65),Z1850,(R u127 Z3260 127),(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3984,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1177 u95 95),(R u127 Z2416 127),Z4073,(R Z1177 u95 95)⟩,⟨(R u126 Z1536 126),(R Z2751 u125 125),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z2934 u59 59) u61 61) u185 185),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z612 u92 92),Z1958,Z3905,(R Z612 u92 92)⟩,⟨Z960,Z2214,Z4022,Z960⟩,⟨Z1265,Z2513,(R (R Z4129 u109 109) u120 120),Z1265⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1737 98),(R u126 Z2997 126),(R u65 Z233 65)⟩,⟨Z713,Z2021,Z3933,Z713⟩,⟨Z1057,Z2252,(R Z4040 u109 109),Z1057⟩,⟨(R Z1337 u92 92),Z2632,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R Z347 u79 79),Z1792,(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z347 u79 79)⟩,⟨Z795,Z2077,(R Z3969 u79 79),Z795⟩,⟨(R u82 Z1120 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4058,(R u82 Z1120 82)⟩,⟨(R Z1494 u95 95),Z2700,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z519,Z1867,Z3635,Z519⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2163 98),Z3992,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4077,Z1182⟩,⟨(R u126 Z1541 126),(R u126 Z2787 126),(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1668 1) 34),Z2947,(R u65 Z127 65)⟩,⟨(R Z616 u92 92),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3911,(R Z616 u92 92)⟩,⟨Z964,(R Z2221 u123 123),Z4026,Z964⟩,⟨Z1277,Z2539,Z4142,Z1277⟩⟩,⟨⟨(R Z296 u66 66),(R u98 (R Z1745 u66 66) 98),(R u126 Z3004 126),(R Z296 u66 66)⟩,⟨Z735,Z2039,Z3943,Z735⟩,⟨Z1065,Z2259,Z4045,Z1065⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2642 u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z353,(R u98 Z1826 98),(R u126 Z3220 126),Z353⟩,⟨Z819,(R Z2112 u109 109),(R Z3974 u79 79),Z819⟩,⟨Z1158,(R u126 Z2367 126),Z4062,Z1158⟩,⟨(R (R Z1499 u95 95) u125 125),Z2729,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z548,(R Z1900 u109 109),Z3813,Z548⟩,⟨(R u82 Z907 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z4000,(R u82 Z907 82)⟩,⟨Z1202,Z2465,Z4090,Z1202⟩,⟨(R u63 (R u31 Z1557 31) 63),(R u127 Z2843 127),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u31 Z1568 31) 63),(R u127 Z2852 127),(R u65 Z26 65)⟩,⟨(R Z561 u79 79),(R u98 Z1936 98),Z3896,(R Z561 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2200,Z4012,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1216,(R Z2482 u128 128),Z4100,Z1216⟩⟩,⟨⟨Z187,(R u98 (R u65 Z1695 65) 98),(R (R Z2961 u123 123) u125 125),Z187⟩,⟨Z634,Z2007,Z3922,Z634⟩,⟨(R u82 Z1000 82),Z2230,Z4031,(R u82 Z1000 82)⟩,⟨(R u18 Z1303 18),(R u98 (R u82 Z2586 82) 98),(R Z4158 u120 120),(R u18 Z1303 18)⟩⟩,⟨⟨Z310,Z1777,Z3085,Z310⟩,⟨Z783,(R Z2060 u120 120),(R Z3957 u120 120),Z783⟩,⟨Z1075,Z2268,Z4051,Z1075⟩,⟨Z1404,Z2652,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u65 Z447 65)⟩,⟨(R Z825 u79 79),(R u98 Z2151 98),(R Z3979 u79 79),(R Z825 u79 79)⟩,⟨Z1168,(R u126 Z2375 126),(R Z4069 u109 109),Z1168⟩,⟨(R u126 Z1533 126),(R Z2747 u125 125),(R u126 Z1533 126),(R u126 Z1533 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 (R u31 Z1573 31) 63),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u65 Z30 65)⟩,⟨Z596,(R u98 Z1948 98),Z3901,Z596⟩,⟨Z950,Z2207,Z4019,Z950⟩,⟨Z1235,(R Z2487 u128 128),Z4115,Z1235⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1732 98),(R u126 Z2992 126),(R u65 Z227 65)⟩,⟨Z701,Z2011,Z3927,Z701⟩,⟨Z1023,Z2240,Z4037,Z1023⟩,⟨(R u82 Z1331 82),(R (R (R Z2619 u55 55) u59 59) u179 179),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z333,Z1789,(R (R (R Z3096 u59 59) u64 64) u188 188),Z333⟩,⟨Z790,Z2064,(R Z3965 u79 79),Z790⟩,⟨(R u82 Z1109 82),Z2275,(R Z4055 u109 109),(R u82 Z1109 82)⟩,⟨Z1479,Z2693,Z1479,Z1479⟩⟩,⟨⟨(R Z509 u66 66),Z1852,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3985,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1179 u95 95),(R u127 Z2425 127),Z4074,(R Z1179 u95 95)⟩,⟨Z1538,(R Z2752 u125 125),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z116 65)⟩,⟨Z613,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3906,Z613⟩,⟨Z961,(R Z2217 u123 123),Z4023,Z961⟩,⟨Z1268,Z2525,Z4134,Z1268⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1739 98),(R u126 Z2998 126),(R u65 Z237 65)⟩,⟨Z718,Z2025,(R Z3936 u120 120),Z718⟩,⟨Z1058,Z2254,Z4041,Z1058⟩,⟨Z1381,Z2633,Z1381,Z1381⟩⟩,⟨⟨(R Z348 u79 79),Z1794,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z348 u79 79)⟩,⟨Z796,Z2093,(R Z3970 u79 79),Z796⟩,⟨Z1126,Z2329,Z4059,Z1126⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R Z2721 u55 55) u61 61) u181 181),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z541,Z1881,Z3639,Z541⟩,⟨(R u82 Z901 82),Z2166,Z3994,(R u82 Z901 82)⟩,⟨Z1191,(R (R (R Z2458 u47 47) u64 64) u176 176),Z4080,Z1191⟩,⟨(R u126 Z1542 126),(R u126 Z2788 126),(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1669 1) 34),Z2948,(R u65 Z128 65)⟩,⟨(R Z617 u92 92),Z1985,(R Z3914 u120 120),(R Z617 u92 92)⟩,⟨Z966,(R Z2222 u123 123),Z4027,Z966⟩,⟨Z1280,(R u34 (R u18 Z2551 18) 34),(R Z4146 u120 120),Z1280⟩⟩,⟨⟨Z300,Z1746,Z3007,Z300⟩,⟨(R u31 Z736 31),Z2041,Z3944,(R u31 Z736 31)⟩,⟨Z1069,Z2261,(R Z4046 u120 120),Z1069⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2644 u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1827 98),(R u126 Z3221 126),(R u65 Z434 65)⟩,⟨Z820,(R Z2115 u109 109),(R Z3975 u79 79),Z820⟩,⟨Z1159,(R u126 Z2369 126),Z4063,Z1159⟩,⟨Z1527,Z2730,Z1527,Z1527⟩⟩,⟨⟨Z554,(R Z1903 u109 109),Z3848,Z554⟩,⟨(R u82 Z909 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z4004,(R u82 Z909 82)⟩,⟨Z1210,Z2468,Z4092,Z1210⟩,⟨(R u63 (R u31 Z1560 31) 63),(R u127 Z2846 127),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
